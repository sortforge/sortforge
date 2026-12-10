module

public import HalverCore

/-!
# AlgebraicHalvers: Power-of-2 Projected Wenger Tower `W'_{m,t}(2^r)` & All-`m` Pinsker Halvers

Pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only) establishing:
1. **Explicit Power-of-2 $\mathbb{F}_2$-Projected Wenger Tower `W'_{m,t}(2^r)`**
   (Cioabă–Lazebnik–Li 2014 + $\mathbb{F}_2$-linear projection of the top coordinate,
   with exact affine planes `AG(2, 2^r) = W'_{1,0}(2^r)` at `m = 1, t = 0`):
   - Explicit matching-first factorization `wengerNet F m t` of exact size `2 ^ r * M`
     where `M = 2 ^ (r * (m + 1) + t)` (layer `c = 0` is identically `id`).
   - Pure-`Int` Walsh–Hadamard spectral proof using the nondegenerate bilinear pairing
     `bit0 (F.mul a b)` and Ruffini polynomial root counting over `BinaryField r`,
     proving `σ₂² ≤ μ * 2 ^ r` (`μ = m` if `t = 0`, else `m + 1`) and the two-sided
     division-free Tanner stray bound `M * 2 ^ r * s ≤ (k - s) * (μ * M + (2 ^ r - μ) * s)`
     (`wengerNet_tanner_bound` and `wengerNet_certified`).
   - Direct `C₄`-freeness proof `wenger1_c4free` for `W'_{1,t}(2^r)` (including all `AG(2, 2^r)`).
   - Kernel-verified field instances `gf4`, `gf8`, and `gf16` with concrete certified halver
     corollaries (`AG(2,4)` on 32 wires, `AG(2,8)` on 128, `W'_2(4)` on 128, `W'_2(8)` on 1024,
     `W'_{2,1}(8)` on 2048, `AG(2,16)` on 512, and `W'_2(16)` on 8192).
2. **Unconditional All-`m` Matching-First Pinsker Halver Existence in Pure `Nat`:**
   - Pure-`Nat` `fact`, `choose`, `fallFact`, binomial theorem, exact binary-entropy power
     bounds (`choose_entropy_upper`, `choose_entropy_lower`), and Stirling-free
     `s ^ s ≤ 3 ^ s * fact s` (`pow_self_le_three_pow_mul_fact`).
   - Exact finite counting over `(d - 1)`-tuples of bijections in `allBijs` with matching `0`
     fixed to `id` (zero probability slack relative to `d` free matchings), yielding:
     - `exists_pinsker_halver_exact_nat` (exact finite union bound `PinskerExactCond`),
     - `exists_pinsker_halver_nat` (per-`s` binomial predicate `PinskerBinomCond`),
     - `exists_pinsker_halver_entropy_nat` (pure-`Nat` entropy predicate `PinskerEntropyCond`),
     - `exists_linear_eps_halver_nat` (all-`m ≥ 1` linear `1 / (r + 1)`-halvers),
     - `exists_complete_bipartite_halver` (explicit 0-stray cyclic `K_{m,m}` for `m ≤ d`).
-/

@[expose] public section

namespace AlgebraicHalvers

open HalverCore

private theorem eagerReduce_eq {α : Type} (x : α) : eagerReduce x = x := rfl

def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => if p k then allLt k p else false

private theorem allLt_true {n : Nat} {p : Nat → Bool} (h : allLt n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; omega
  | succ k ih =>
    simp only [allLt] at h
    split at h
    · rename_i hpk
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hpk
      · exact ih h i (by omega)
    · cases h

/-! ### Part 1: Explicit Finite Fields of Order `2 ^ r` with XOR Addition -/

/-- Finite field of order `2 ^ r` represented on canonical naturals `< 2 ^ r` with bitwise XOR
    addition `^^^` and multiplicative identity `1`. -/
structure BinaryField (r : Nat) where
  hr : 1 ≤ r
  mul : Nat → Nat → Nat
  inv : Nat → Nat
  mul_lt : ∀ a b, a < 2 ^ r → b < 2 ^ r → mul a b < 2 ^ r
  inv_lt : ∀ a, a < 2 ^ r → inv a < 2 ^ r
  mul_zero : ∀ a, a < 2 ^ r → mul a 0 = 0
  mul_one : ∀ a, a < 2 ^ r → mul a 1 = a
  mul_comm : ∀ a b, a < 2 ^ r → b < 2 ^ r → mul a b = mul b a
  mul_assoc : ∀ a b c, a < 2 ^ r → b < 2 ^ r → c < 2 ^ r → mul (mul a b) c = mul a (mul b c)
  mul_xor_left : ∀ a b c, a < 2 ^ r → b < 2 ^ r → c < 2 ^ r →
    mul a (b ^^^ c) = mul a b ^^^ mul a c
  mul_inv_cancel : ∀ a, a < 2 ^ r → a ≠ 0 → mul a (inv a) = 1

namespace BinaryField

variable {r : Nat} (F : BinaryField r)
include F

theorem zero_lt : 0 < 2 ^ r := by have _ := F; exact Nat.two_pow_pos r

theorem one_lt : 1 < 2 ^ r := Nat.one_lt_pow (by have := F.hr; omega) (by omega)

theorem zero_mul {a : Nat} (ha : a < 2 ^ r) : F.mul 0 a = 0 := by
  rw [F.mul_comm 0 a F.zero_lt ha, F.mul_zero a ha]

theorem one_mul {a : Nat} (ha : a < 2 ^ r) : F.mul 1 a = a := by
  rw [F.mul_comm 1 a F.one_lt ha, F.mul_one a ha]

theorem mul_xor_right {a b c : Nat} (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hc : c < 2 ^ r) :
    F.mul (a ^^^ b) c = F.mul a c ^^^ F.mul b c := by
  have hab : a ^^^ b < 2 ^ r := Nat.xor_lt_two_pow ha hb
  rw [F.mul_comm _ c hab hc, F.mul_xor_left c a b hc ha hb,
      F.mul_comm c a hc ha, F.mul_comm c b hc hb]

theorem mul_eq_zero_iff {a b : Nat} (ha : a < 2 ^ r) (hb : b < 2 ^ r) :
    F.mul a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have hi := F.inv_lt a ha
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc _ a b hi ha hb, F.mul_comm _ a hi ha,
          F.mul_inv_cancel a ha ha0, F.one_mul hb, F.mul_zero _ hi] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact F.zero_mul hb
    · exact F.mul_zero a ha

/-- Field exponentiation `a ^ k` in `F`. -/
def fpow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => F.mul (fpow a k) a

theorem fpow_lt {a : Nat} (ha : a < 2 ^ r) (k : Nat) : F.fpow a k < 2 ^ r := by
  induction k with
  | zero => exact F.one_lt
  | succ k ih => exact F.mul_lt _ a ih ha

end BinaryField

/-- Carryless binary field multiplication modulo irreducible polynomial `poly` of degree `r`. -/
def gf2MulAux (r poly : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | steps + 1, a, b, acc =>
    let acc' := if (b &&& 1) == 1 then acc ^^^ a else acc
    let a1 := a <<< 1
    let a' := if (a1 >>> r) == 1 then a1 ^^^ poly else a1
    gf2MulAux r poly steps a' (b >>> 1) acc'

/-- Multiplication in `GF(2^r)` defined by `poly`. -/
def gf2Mul (r poly a b : Nat) : Nat :=
  eagerReduce (gf2MulAux r poly r a b 0)

def gf2Pow (r poly a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => gf2Mul r poly (gf2Pow r poly a k) a

/-- Multiplicative inverse in `GF(2^r)` via `a ^ (2 ^ r - 2)` (mapping `0 ↦ 0`). -/
def gf2Inv (r poly a : Nat) : Nat :=
  if a == 0 then 0 else gf2Pow r poly a (2 ^ r - 2)

def checkBinaryField (r : Nat) (mul inv : Nat → Nat → Nat) (invf : Nat → Nat) : Bool :=
  let _ := inv
  let q := 2 ^ r
  allLt q (fun a =>
    invf a < q &&
    (mul a 0 == 0) &&
    (mul a 1 == a) &&
    (if a == 0 then true else mul a (invf a) == 1) &&
    allLt q (fun b =>
      mul a b < q &&
      (mul a b == mul b a) &&
      allLt q (fun c =>
        (mul (mul a b) c == mul a (mul b c)) &&
        (mul a (b ^^^ c) == (mul a b ^^^ mul a c)))))

def mkBinaryField (r : Nat) (hr : 1 ≤ r) (mul : Nat → Nat → Nat) (inv : Nat → Nat)
    (hchk : checkBinaryField r mul mul inv = true) : BinaryField r where
  hr := hr
  mul := mul
  inv := inv
  mul_lt a b ha hb := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have h2 := allLt_true h1.2 b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1.1
  inv_lt a ha := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.1
  mul_zero a ha := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1.2
  mul_one a ha := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.2
  mul_comm a b ha hb := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true] at h1
    have h2 := allLt_true h1.2 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact h2.1.2
  mul_assoc a b c ha hb hc := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true] at h1
    have h2 := allLt_true h1.2 b hb
    simp only [Bool.and_eq_true] at h2
    have h3 := allLt_true h2.2 c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    exact h3.1
  mul_xor_left a b c ha hb hc := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true] at h1
    have h2 := allLt_true h1.2 b hb
    simp only [Bool.and_eq_true] at h2
    have h3 := allLt_true h2.2 c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    exact h3.2
  mul_inv_cancel a ha hne := by
    have h1 := allLt_true hchk a ha
    simp only [Bool.and_eq_true] at h1
    have hi := h1.1.2
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hi
    exact hi

theorem gf4_chk : checkBinaryField 2 (gf2Mul 2 7) (gf2Mul 2 7) (gf2Inv 2 7) = true := rfl
theorem gf8_chk : checkBinaryField 3 (gf2Mul 3 11) (gf2Mul 3 11) (gf2Inv 3 11) = true := rfl
theorem gf16_chk : checkBinaryField 4 (gf2Mul 4 19) (gf2Mul 4 19) (gf2Inv 4 19) = true := by decide +kernel

/-- Explicit kernel-verified field `GF(4) = F₂[x] / (x² + x + 1)`. -/
def gf4 : BinaryField 2 := mkBinaryField 2 (by omega) (gf2Mul 2 7) (gf2Inv 2 7) gf4_chk

/-- Explicit kernel-verified field `GF(8) = F₂[x] / (x³ + x + 1)`. -/
def gf8 : BinaryField 3 := mkBinaryField 3 (by omega) (gf2Mul 3 11) (gf2Inv 3 11) gf8_chk

/-- Explicit kernel-verified field `GF(16) = F₂[x] / (x⁴ + x + 1)`. -/
def gf16 : BinaryField 4 := mkBinaryField 4 (by omega) (gf2Mul 4 19) (gf2Inv 4 19) gf16_chk

/-! ### Part 2: Bitwise Chunk Packing, Linear Projection, and Walsh Characters in `Int` -/

/-- Least-significant bit functional `x ↦ x₀ ∈ Bool`. -/
def bit0 (x : Nat) : Bool := (x &&& 1) == 1

theorem bit0_zero : bit0 0 = false := rfl
theorem bit0_one : bit0 1 = true := rfl

theorem bit0_eq_testBit (x : Nat) : bit0 x = x.testBit 0 := by
  unfold bit0
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
  match h : x % 2 with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

theorem bit0_xor (a b : Nat) : bit0 (a ^^^ b) = xor (bit0 a) (bit0 b) := by
  rw [bit0_eq_testBit, bit0_eq_testBit, bit0_eq_testBit, Nat.testBit_xor]

/-- Integer sign character `false ↦ 1`, `true ↦ -1`. -/
def chiSign (b : Bool) : Int := if b then -1 else 1

theorem chiSign_xor (a b : Bool) : chiSign (xor a b) = chiSign a * chiSign b := by
  cases a <;> cases b <;> rfl

theorem chiSign_sq (b : Bool) : chiSign b * chiSign b = 1 := by
  cases b <;> rfl

theorem isPerm_xor (n c : Nat) (hc : c < 2 ^ n) : IsPerm (2 ^ n) (fun x => x ^^^ c) := by
  refine ⟨fun x hx => Nat.xor_lt_two_pow hx hc, ?_, ?_⟩
  · intro x y _ _ h
    have h' := congrArg (· ^^^ c) h
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h'
  · intro y hy
    exact ⟨y ^^^ c, Nat.xor_lt_two_pow hy hc, by simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩

theorem sumFinInt_xor_perm (n c : Nat) (hc : c < 2 ^ n) (f : Nat → Int) :
    sumFinInt (2 ^ n) (fun x => f (x ^^^ c)) = sumFinInt (2 ^ n) f :=
  sumFinInt_perm (isPerm_xor n c hc) f

/-- Orthogonality of any `F₂`-linear character `ψ : {0, …, 2^n - 1} → Bool`. -/
theorem sumFinInt_linear_char (n : Nat) (ψ : Nat → Bool)
    (hlin : ∀ a b, a < 2 ^ n → b < 2 ^ n → ψ (a ^^^ b) = xor (ψ a) (ψ b)) :
    (∀ a, a < 2 ^ n → ψ a = false) ∧ sumFinInt (2 ^ n) (fun a => chiSign (ψ a)) = (2 ^ n : Int) ∨
    (∃ a, a < 2 ^ n ∧ ψ a = true) ∧ sumFinInt (2 ^ n) (fun a => chiSign (ψ a)) = 0 := by
  by_cases hall : ∀ a, a < 2 ^ n → ψ a = false
  · left
    refine ⟨hall, ?_⟩
    rw [sumFinInt_congr (g := fun _ => (1 : Int)) fun a ha => by rw [hall a ha]; rfl,
        sumFinInt_const, Int.mul_one]
    exact Int.natCast_pow 2 n
  · right
    have hex : ∃ a, a < 2 ^ n ∧ ψ a = true := Classical.byContradiction fun hno => hall fun a ha => by
      cases hpa : ψ a
      · rfl
      · exact absurd ⟨a, ha, hpa⟩ hno
    rcases hex with ⟨a0, ha0, hpa0⟩
    refine ⟨⟨a0, ha0, hpa0⟩, ?_⟩
    have hshift := sumFinInt_xor_perm n a0 ha0 (fun a => chiSign (ψ a))
    have hneg : sumFinInt (2 ^ n) (fun a => chiSign (ψ (a ^^^ a0))) =
        -sumFinInt (2 ^ n) (fun a => chiSign (ψ a)) := by
      rw [← sumFinInt_neg]
      apply sumFinInt_congr
      intro a ha
      rw [hlin a a0 ha ha0, hpa0, chiSign_xor]
      change chiSign (ψ a) * (-1) = -chiSign (ψ a)
      omega
    omega

/-- Bitwise dot product of the lowest `t` bits of `w` and `y`. -/
def dotBits : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | j + 1, w, y => xor (dotBits j w y) (w.testBit j && y.testBit j)

theorem dotBits_xor_left (t w1 w2 y : Nat) :
    dotBits t (w1 ^^^ w2) y = xor (dotBits t w1 y) (dotBits t w2 y) := by
  induction t with
  | zero => rfl
  | succ j ih =>
    simp only [dotBits, ih, Nat.testBit_xor]
    cases dotBits j w1 y <;> cases dotBits j w2 y <;>
      cases w1.testBit j <;> cases w2.testBit j <;> cases y.testBit j <;> rfl

theorem dotBits_xor_right (t w y1 y2 : Nat) :
    dotBits t w (y1 ^^^ y2) = xor (dotBits t w y1) (dotBits t w y2) := by
  induction t with
  | zero => rfl
  | succ j ih =>
    simp only [dotBits, ih, Nat.testBit_xor]
    cases dotBits j w y1 <;> cases dotBits j w y2 <;>
      cases w.testBit j <;> cases y1.testBit j <;> cases y2.testBit j <;> rfl

/-- Test bit of `a + b * 2 ^ w` when `a < 2 ^ w`. -/
private theorem testBit_add_mul_two_pow {w a b i : Nat} (ha : a < 2 ^ w) :
    (a + b * 2 ^ w).testBit i = if i < w then a.testBit i else b.testBit (i - w) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < w
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hd : 2 ^ i * 2 ∣ 2 ^ w := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hd with ⟨q, hq⟩
    rw [hq, show b * (2 ^ i * 2 * q) = 2 ^ i * (2 * (b * q)) by
          simp only [Nat.mul_assoc, Nat.mul_comm],
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hw : w ≤ i := Nat.le_of_not_lt hi
    have hsplit : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hw]
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem add_mul_two_pow_xor {w a1 a2 b1 b2 : Nat} (h1 : a1 < 2 ^ w) (h2 : a2 < 2 ^ w) :
    (a1 + b1 * 2 ^ w) ^^^ (a2 + b2 * 2 ^ w) = (a1 ^^^ a2) + (b1 ^^^ b2) * 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_add_mul_two_pow h1, testBit_add_mul_two_pow h2,
      testBit_add_mul_two_pow (Nat.xor_lt_two_pow h1 h2)]
  by_cases hi : i < w <;> simp [hi, Nat.testBit_xor]

private theorem add_mul_two_pow_lt {w v a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ v) :
    a + b * 2 ^ w < 2 ^ (w + v) := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ w) (2 ^ v)]
  have : (b + 1) * 2 ^ w ≤ 2 ^ v * 2 ^ w := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Surjective `F₂`-linear projection `π_t : GF(2^r) → {0, …, 2^t - 1}` whose `j`-th output bit
    is `bit0 (F.mul (2 ^ j) x)`. -/
def projBits {r : Nat} (F : BinaryField r) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, x => projBits F j x + (if bit0 (F.mul (2 ^ j) x) then 1 else 0) * 2 ^ j

theorem projBits_lt {r : Nat} (F : BinaryField r) (t x : Nat) : projBits F t x < 2 ^ t := by
  induction t with
  | zero => simp [projBits]
  | succ j ih =>
    simp only [projBits, Nat.pow_succ]
    cases bit0 (F.mul (2 ^ j) x) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul] <;> omega

theorem projBits_zero {r : Nat} (F : BinaryField r) {t : Nat} (ht : t ≤ r) : projBits F t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ j ih =>
    have hj : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    simp [projBits, ih (by omega), F.mul_zero _ hj, bit0_zero]

theorem projBits_xor {r : Nat} (F : BinaryField r) {t a b : Nat}
    (ht : t ≤ r) (ha : a < 2 ^ r) (hb : b < 2 ^ r) :
    projBits F t (a ^^^ b) = projBits F t a ^^^ projBits F t b := by
  induction t with
  | zero => simp [projBits]
  | succ j ih =>
    have hj : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [projBits]
    rw [add_mul_two_pow_xor (projBits_lt F j a) (projBits_lt F j b), ih (by omega),
        F.mul_xor_left _ a b hj ha hb, bit0_xor]
    cases bit0 (F.mul (2 ^ j) a) <;> cases bit0 (F.mul (2 ^ j) b) <;> rfl

theorem testBit_projBits {r : Nat} (F : BinaryField r) {t j : Nat} (hj : j < t) (x : Nat) :
    (projBits F t x).testBit j = bit0 (F.mul (2 ^ j) x) := by
  induction t with
  | zero => omega
  | succ k ih =>
    simp only [projBits]
    rw [testBit_add_mul_two_pow (projBits_lt F k x)]
    by_cases hjk : j < k
    · simp [hjk, ih hjk]
    · have heq : j = k := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
      cases bit0 (F.mul (2 ^ j) x) <;> rfl

theorem dotBits_projBits {r : Nat} (F : BinaryField r) {t w x : Nat}
    (ht : t ≤ r) (hw : w < 2 ^ t) (hx : x < 2 ^ r) :
    dotBits t w (projBits F t x) = bit0 (F.mul w x) := by
  induction t generalizing w with
  | zero =>
    have hw0 : w = 0 := by omega
    subst hw0
    simp [dotBits, F.zero_mul hx, bit0_zero]
  | succ j ih =>
    have hdiv : w = w % 2 ^ j + (w / 2 ^ j) * 2 ^ j := by
      rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod w (2 ^ j)).symm
    have hlo : w % 2 ^ j < 2 ^ j := Nat.mod_lt w (Nat.two_pow_pos j)
    have hhi : w / 2 ^ j < 2 := by
      have hlt : w < 2 ^ j * 2 := by simpa [Nat.pow_succ] using hw
      exact Nat.div_lt_of_lt_mul hlt
    have hjr : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlor : w % 2 ^ j < 2 ^ r := Nat.lt_trans hlo hjr
    have hbit : w.testBit j = decide (w / 2 ^ j = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hhi]
    have hdot_lo : dotBits j w (projBits F (j + 1) x) = dotBits j (w % 2 ^ j) (projBits F j x) := by
      have haux : ∀ k, k ≤ j → dotBits k w (projBits F (j + 1) x) = dotBits k (w % 2 ^ j) (projBits F j x) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ i ihi =>
          simp only [dotBits, ihi (by omega), Nat.testBit_mod_two_pow, show i < j by omega,
            decide_true, Bool.true_and, testBit_projBits F (by omega : i < j + 1),
            testBit_projBits F (by omega : i < j)]
      exact haux j (Nat.le_refl j)
    have hxor_w : w = (w % 2 ^ j) ^^^ ((w / 2 ^ j) * 2 ^ j) := by
      have := add_mul_two_pow_xor hlo (Nat.two_pow_pos j) (b1 := 0) (b2 := w / 2 ^ j)
      simpa [Nat.xor_zero, Nat.zero_xor, ← hdiv] using this.symm
    simp only [dotBits, hdot_lo, ih (by omega) hlo, testBit_projBits F (Nat.lt_succ_self j), hbit]
    match hq : w / 2 ^ j, hhi with
    | 0, _ =>
      have hweq : w = w % 2 ^ j := by rw [hq, Nat.zero_mul, Nat.add_zero] at hdiv; exact hdiv
      simp [← hweq]
    | 1, _ =>
      rw [hq, Nat.one_mul] at hxor_w
      have hrw : bit0 (F.mul w x) = xor (bit0 (F.mul (w % 2 ^ j) x)) (bit0 (F.mul (2 ^ j) x)) :=
        (congrArg (fun t => bit0 (F.mul t x)) hxor_w).trans (by rw [F.mul_xor_right hlor hjr hx, bit0_xor])
      rw [hrw]
      rfl
    | _ + 2, hh => omega

/-! ### Part 3: Explicit `W'_{m,t}(2^r)` Matching-First Network & Pure-`Int` Spectral Bound -/

/-- Half-size `M = 2 ^ (r * (m + 1) + t)` of `W'_{m,t}(2^r)`. -/
def wengerHalfSize (r m t : Nat) : Nat := 2 ^ (r * (m + 1) + t)

/-- Extract the `k`-th `r`-bit field coordinate from packed vertex index `x`. -/
def coord (r x k : Nat) : Nat := (x >>> (r * k)) % 2 ^ r

/-- Extract the top `t`-bit projected coordinate from packed vertex index `x`. -/
def extraCoord (r m x : Nat) : Nat := x >>> (r * (m + 1))

theorem coord_lt (r x k : Nat) : coord r x k < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)

theorem extraCoord_lt {r m t x : Nat} (hx : x < wengerHalfSize r m t) :
    extraCoord r m x < 2 ^ t := by
  unfold extraCoord wengerHalfSize at *
  rw [Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_add] at hx
  exact Nat.div_lt_of_lt_mul hx

theorem coord_xor (r x y k : Nat) : coord r (x ^^^ y) k = coord r x k ^^^ coord r y k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [coord, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < r <;> simp [hi]

theorem extraCoord_xor (r m x y : Nat) :
    extraCoord r m (x ^^^ y) = extraCoord r m x ^^^ extraCoord r m y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [extraCoord, Nat.testBit_xor, Nat.testBit_shiftRight]

/-- Packed moment-curve prefix `(a, a·u, …, a·u^k)` occupying the lowest `r * (k + 1)` bits. -/
def wengerPolyPack {r : Nat} (F : BinaryField r) (a u : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => wengerPolyPack F a u k + F.mul a (F.fpow u (k + 1)) * 2 ^ (r * (k + 1))

theorem wengerPolyPack_lt {r : Nat} (F : BinaryField r) {a u : Nat}
    (ha : a < 2 ^ r) (hu : u < 2 ^ r) (k : Nat) :
    wengerPolyPack F a u k < 2 ^ (r * (k + 1)) := by
  induction k with
  | zero => simpa [wengerPolyPack] using ha
  | succ k ih =>
    simpa [wengerPolyPack, Nat.mul_add, Nat.mul_one] using
      add_mul_two_pow_lt ih (F.mul_lt a _ ha (F.fpow_lt hu (k + 1)))

theorem wengerPolyPack_zero {r : Nat} (F : BinaryField r) {u : Nat} (hu : u < 2 ^ r) (k : Nat) :
    wengerPolyPack F 0 u k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wengerPolyPack, ih, F.zero_mul (F.fpow_lt hu (k + 1))]

theorem wengerPolyPack_xor {r : Nat} (F : BinaryField r) {a b u : Nat}
    (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hu : u < 2 ^ r) (k : Nat) :
    wengerPolyPack F (a ^^^ b) u k = wengerPolyPack F a u k ^^^ wengerPolyPack F b u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wengerPolyPack]
    rw [add_mul_two_pow_xor (wengerPolyPack_lt F ha hu k) (wengerPolyPack_lt F hb hu k),
        ih, F.mul_xor_right ha hb (F.fpow_lt hu (k + 1))]

theorem coord_wengerPolyPack {r : Nat} (F : BinaryField r) {a u m k : Nat}
    (ha : a < 2 ^ r) (hu : u < 2 ^ r) (hk : k ≤ m) :
    coord r (wengerPolyPack F a u m) k = F.mul a (F.fpow u k) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [coord, wengerPolyPack, BinaryField.fpow, F.mul_one a ha, Nat.mod_eq_of_lt ha]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [← ih hkm]
      simp only [coord, wengerPolyPack, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi : i < r
      · rw [testBit_add_mul_two_pow (wengerPolyPack_lt F ha hu m)]
        have : r * k + i < r * (m + 1) := by
          have : r * k + r ≤ r * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_right (Nat.mul_le_mul_left r hkm) r
          omega
        simp [hi, this]
      · simp [hi]
    · have heq : k = m + 1 := by omega
      subst heq
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [coord, wengerPolyPack, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi : i < r
      · rw [testBit_add_mul_two_pow (wengerPolyPack_lt F ha hu m)]
        simp [hi, show ¬ (r * (m + 1) + i < r * (m + 1)) by omega]
      · simp only [hi, decide_false, Bool.false_and]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (F.mul_lt a _ ha (F.fpow_lt hu (m + 1)))
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))).symm

/-- Full projected Wenger step offset `(a, a·u, …, a·u^m, π_t(a·u^{m+1}))`. -/
def wengerOffset {r : Nat} (F : BinaryField r) (m t a u : Nat) : Nat :=
  wengerPolyPack F a u m + projBits F t (F.mul a (F.fpow u (m + 1))) * 2 ^ (r * (m + 1))

theorem wengerOffset_lt {r : Nat} (F : BinaryField r) {m t a u : Nat}
    (ha : a < 2 ^ r) (hu : u < 2 ^ r) :
    wengerOffset F m t a u < wengerHalfSize r m t :=
  add_mul_two_pow_lt (wengerPolyPack_lt F ha hu m) (projBits_lt F t _)

theorem wengerOffset_zero {r : Nat} (F : BinaryField r) {m t u : Nat}
    (ht : t ≤ r) (hu : u < 2 ^ r) : wengerOffset F m t 0 u = 0 := by
  simp [wengerOffset, wengerPolyPack_zero F hu m, F.zero_mul (F.fpow_lt hu (m + 1)), projBits_zero F ht]

theorem wengerOffset_xor {r : Nat} (F : BinaryField r) {m t a b u : Nat}
    (ht : t ≤ r) (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hu : u < 2 ^ r) :
    wengerOffset F m t (a ^^^ b) u = wengerOffset F m t a u ^^^ wengerOffset F m t b u := by
  simp only [wengerOffset]
  rw [add_mul_two_pow_xor (wengerPolyPack_lt F ha hu m) (wengerPolyPack_lt F hb hu m),
      wengerPolyPack_xor F ha hb hu m,
      F.mul_xor_right ha hb (F.fpow_lt hu (m + 1)),
      projBits_xor F ht (F.mul_lt a _ ha (F.fpow_lt hu (m + 1))) (F.mul_lt b _ hb (F.fpow_lt hu (m + 1)))]

theorem coord_wengerOffset {r : Nat} (F : BinaryField r) {m t a u k : Nat}
    (ha : a < 2 ^ r) (hu : u < 2 ^ r) (hk : k ≤ m) :
    coord r (wengerOffset F m t a u) k = F.mul a (F.fpow u k) := by
  rw [← coord_wengerPolyPack F ha hu hk]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [coord, wengerOffset, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < r
  · rw [testBit_add_mul_two_pow (wengerPolyPack_lt F ha hu m)]
    have : r * k + i < r * (m + 1) := by
      have : r * k + r ≤ r * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_right (Nat.mul_le_mul_left r hk) r
      omega
    simp [hi, this]
  · simp [hi]

theorem extraCoord_wengerOffset {r : Nat} (F : BinaryField r) {m t a u : Nat}
    (ha : a < 2 ^ r) (hu : u < 2 ^ r) :
    extraCoord r m (wengerOffset F m t a u) = projBits F t (F.mul a (F.fpow u (m + 1))) := by
  unfold extraCoord wengerOffset
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (wengerPolyPack_lt F ha hu m), Nat.zero_add]

/-- Explicit `c`-th perfect matching bijection of `W'_{m,t}(2^r)` (with `c = 0` equal to `id`). -/
def wengerPerm {r : Nat} (F : BinaryField r) (m t c p : Nat) : Nat :=
  p ^^^ wengerOffset F m t c (coord r p 0)

/-- Explicit 1-line inverse of `wengerPerm F m t c`. -/
def wengerPermInv {r : Nat} (F : BinaryField r) (m t c l : Nat) : Nat :=
  l ^^^ wengerOffset F m t c (coord r l 0 ^^^ c)

theorem wengerPerm_zero {r : Nat} (F : BinaryField r) {m t : Nat} (ht : t ≤ r) (p : Nat) :
    wengerPerm F m t 0 p = p := by
  simp [wengerPerm, wengerOffset_zero F ht (coord_lt r p 0)]

theorem wengerPerm_inv_left {r : Nat} (F : BinaryField r) {m t c : Nat} (hc : c < 2 ^ r) (p : Nat) :
    wengerPermInv F m t c (wengerPerm F m t c p) = p := by
  have hc0 : coord r (wengerPerm F m t c p) 0 = coord r p 0 ^^^ c := by
    rw [wengerPerm, coord_xor, coord_wengerOffset F hc (coord_lt r p 0) (Nat.zero_le m)]
    simp [BinaryField.fpow, F.mul_one c hc]
  rw [wengerPermInv, hc0, wengerPerm, Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_self, Nat.xor_zero]

theorem wengerPerm_inv_right {r : Nat} (F : BinaryField r) {m t c : Nat} (hc : c < 2 ^ r) (l : Nat) :
    wengerPerm F m t c (wengerPermInv F m t c l) = l := by
  have hlc : coord r l 0 ^^^ c < 2 ^ r := Nat.xor_lt_two_pow (coord_lt r l 0) hc
  have hc0 : coord r (wengerPermInv F m t c l) 0 = coord r l 0 ^^^ c := by
    rw [wengerPermInv, coord_xor, coord_wengerOffset F hc hlc (Nat.zero_le m)]
    simp [BinaryField.fpow, F.mul_one c hc]
  rw [wengerPerm, hc0, wengerPermInv, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem wengerPerm_lt {r : Nat} (F : BinaryField r) {m t c p : Nat}
    (hc : c < 2 ^ r) (hp : p < wengerHalfSize r m t) :
    wengerPerm F m t c p < wengerHalfSize r m t :=
  Nat.xor_lt_two_pow hp (wengerOffset_lt F hc (coord_lt r p 0))

theorem wengerPerm_isPerm {r : Nat} (F : BinaryField r) {m t c : Nat} (hc : c < 2 ^ r) :
    IsPerm (wengerHalfSize r m t) (wengerPerm F m t c) := by
  refine ⟨fun p hp => wengerPerm_lt F hc hp, ?_, ?_⟩
  · intro p1 p2 _ _ h
    have := congrArg (wengerPermInv F m t c) h
    rwa [wengerPerm_inv_left F hc p1, wengerPerm_inv_left F hc p2] at this
  · intro l hl
    have hlc : coord r l 0 ^^^ c < 2 ^ r := Nat.xor_lt_two_pow (coord_lt r l 0) hc
    exact ⟨wengerPermInv F m t c l, Nat.xor_lt_two_pow hl (wengerOffset_lt F hc hlc),
      wengerPerm_inv_right F hc l⟩

theorem wengerPerm_inj_shift {r : Nat} (F : BinaryField r) {m t c1 c2 p : Nat}
    (hc1 : c1 < 2 ^ r) (hc2 : c2 < 2 ^ r)
    (h : wengerPerm F m t c1 p = wengerPerm F m t c2 p) : c1 = c2 := by
  have hc := congrArg (fun x => coord r x 0) h
  simp only [wengerPerm, coord_xor, coord_wengerOffset F hc1 (coord_lt r p 0) (Nat.zero_le m),
    coord_wengerOffset F hc2 (coord_lt r p 0) (Nat.zero_le m), BinaryField.fpow,
    F.mul_one c1 hc1, F.mul_one c2 hc2] at hc
  have := congrArg (coord r p 0 ^^^ ·) hc
  simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this

/-- Explicit depth-`2 ^ r` matching-first comparator network for `W'_{m,t}(2^r)` on
    `2 * wengerHalfSize r m t` wires. Specializing `m = 1, t = 0` yields `AG(2, 2^r)`. -/
def wengerNet {r : Nat} (F : BinaryField r) (m t : Nat) : List (Nat × Nat) :=
  (List.range (2 ^ r)).flatMap fun c => matchingLayer (wengerHalfSize r m t) (wengerPerm F m t c)

/-- Explicit affine-plane halver `AG(2, 2^r) = W'_{1,0}(2^r)` on `2 * 4^r` wires of depth `2^r`. -/
def affinePlaneNet {r : Nat} (F : BinaryField r) : List (Nat × Nat) :=
  wengerNet F 1 0

theorem wengerNet_length {r : Nat} (F : BinaryField r) (m t : Nat) :
    (wengerNet F m t).length = 2 ^ r * wengerHalfSize r m t := by
  have haux : ∀ k, ((List.range k).flatMap fun c =>
      matchingLayer (wengerHalfSize r m t) (wengerPerm F m t c)).length = k * wengerHalfSize r m t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ih, matchingLayer_length, Nat.succ_mul]
  exact haux (2 ^ r)

theorem wengerNet_bipartite {r : Nat} (F : BinaryField r) (m t : Nat) :
    IsBipartiteNet (wengerHalfSize r m t) (wengerNet F m t) := by
  intro g hg
  simp only [wengerNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨c, hc, p, hp, rfl⟩
  have hl := wengerPerm_lt F hc hp
  exact ⟨hp, by omega, by omega⟩

theorem wengerNet_matchingFirst {r : Nat} (F : BinaryField r) {m t : Nat} (ht : t ≤ r) :
    IsMatchingFirstBipartite (wengerHalfSize r m t) (wengerNet F m t) := by
  refine ⟨wengerNet_bipartite F m t, id,
    ((List.range (2 ^ r - 1)).map (· + 1)).flatMap fun c =>
      matchingLayer (wengerHalfSize r m t) (wengerPerm F m t c),
    isPerm_id _, ?_⟩
  have hq : 2 ^ r = (2 ^ r - 1) + 1 := (Nat.sub_add_cancel F.zero_lt).symm
  unfold wengerNet
  have hrng : List.range (2 ^ r) = 0 :: (List.range (2 ^ r - 1)).map (· + 1) := by
    have hr := List.range_succ_eq_map (n := 2 ^ r - 1)
    rwa [← hq] at hr
  rw [hrng, List.flatMap_cons]
  congr 1
  simp only [matchingLayer, List.map_inj_left, List.mem_range]
  intro p _
  rw [wengerPerm_zero F ht p]; rfl

theorem hasEdge_wengerNet_iff {r : Nat} (F : BinaryField r) {m t p l : Nat}
    (hp : p < wengerHalfSize r m t) :
    hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l = true ↔
      ∃ c, c < 2 ^ r ∧ wengerPerm F m t c p = l := by
  rw [hasEdge_iff]
  simp only [wengerNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, p', _, rfl, hl⟩
    exact ⟨c, hc, by omega⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, p, hp, rfl, rfl⟩

/-- Every left vertex has exact degree `2 ^ r` in `wengerNet F m t`. -/
theorem wengerNet_leftDeg {r : Nat} (F : BinaryField r) {m t p : Nat}
    (hp : p < wengerHalfSize r m t) :
    sumFin (wengerHalfSize r m t) (fun l => if hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l then 1 else 0) =
      2 ^ r := by
  have heq : ∀ l, l < wengerHalfSize r m t →
      (if hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l then 1 else 0) =
      sumFin (2 ^ r) (fun c => if wengerPerm F m t c p = l then 1 else 0) := by
    intro l _
    by_cases h : hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l = true
    · rcases (hasEdge_wengerNet_iff F hp).mp h with ⟨c0, hc0, hcl⟩
      simp only [h, ↓reduceIte]
      rw [sumFin_congr (g := fun c => if c = c0 then 1 else 0) fun c hc => by
            by_cases hcc : c = c0
            · subst hcc; simp [hcl]
            · have hne : wengerPerm F m t c p ≠ l := fun he => hcc (wengerPerm_inj_shift F hc hc0 (he.trans hcl.symm))
              simp [hcc, hne],
          sumFin_single (2 ^ r) c0 1 hc0]
    · simp only [h]
      symm
      exact (sumFin_congr (g := fun _ => 0) fun c hc => by
        have hne : wengerPerm F m t c p ≠ l := fun he => h ((hasEdge_wengerNet_iff F hp).mpr ⟨c, hc, he⟩)
        simp [hne]).trans (sumFin_zero _)
  rw [sumFin_congr heq, sumFin_swap]
  exact (sumFin_congr (g := fun _ => 1) fun c hc => by
    have hl := wengerPerm_lt F hc hp
    rw [sumFin_congr (g := fun l => if l = wengerPerm F m t c p then 1 else 0) fun l _ => by
          by_cases h : l = wengerPerm F m t c p <;> simp [h, Ne.symm],
        sumFin_single _ _ 1 hl]).trans (by rw [sumFin_const, Nat.mul_one])

/-- Every right vertex has exact degree `2 ^ r` in `wengerNet F m t`. -/
theorem wengerNet_rightDeg {r : Nat} (F : BinaryField r) {m t l : Nat}
    (hl : l < wengerHalfSize r m t) :
    sumFin (wengerHalfSize r m t) (fun p => if hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l then 1 else 0) =
      2 ^ r := by
  have heq : ∀ p, p < wengerHalfSize r m t →
      (if hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l then 1 else 0) =
      sumFin (2 ^ r) (fun c => if wengerPerm F m t c p = l then 1 else 0) := by
    intro p hp
    by_cases h : hasEdge (wengerHalfSize r m t) (wengerNet F m t) p l = true
    · rcases (hasEdge_wengerNet_iff F hp).mp h with ⟨c0, hc0, hcl⟩
      simp only [h, ↓reduceIte]
      rw [sumFin_congr (g := fun c => if c = c0 then 1 else 0) fun c hc => by
            by_cases hcc : c = c0
            · subst hcc; simp [hcl]
            · have hne : wengerPerm F m t c p ≠ l := fun he => hcc (wengerPerm_inj_shift F hc hc0 (he.trans hcl.symm))
              simp [hcc, hne],
          sumFin_single (2 ^ r) c0 1 hc0]
    · simp only [h]
      symm
      exact (sumFin_congr (g := fun _ => 0) fun c hc => by
        have hne : wengerPerm F m t c p ≠ l := fun he => h ((hasEdge_wengerNet_iff F hp).mpr ⟨c, hc, he⟩)
        simp [hne]).trans (sumFin_zero _)
  rw [sumFin_congr heq, sumFin_swap]
  exact (sumFin_congr (g := fun _ => 1) fun c hc => by
    have hinv_lt : wengerPermInv F m t c l < wengerHalfSize r m t :=
      Nat.xor_lt_two_pow hl (wengerOffset_lt F hc (Nat.xor_lt_two_pow (coord_lt r l 0) hc))
    rw [sumFin_congr (g := fun p => if p = wengerPermInv F m t c l then 1 else 0) fun p hp => by
          have hiff : wengerPerm F m t c p = l ↔ p = wengerPermInv F m t c l :=
            ⟨fun e => by rw [← e, wengerPerm_inv_left F hc p], fun e => by rw [e, wengerPerm_inv_right F hc l]⟩
          simp only [hiff],
        sumFin_single _ _ 1 hinv_lt]).trans (by rw [sumFin_const, Nat.mul_one])

/-- Degree-1 Walsh pairing inner product on `W'_{m,t}(2^r)` via `bit0 (F.mul · ·)`. -/
def polyDot {r : Nat} (F : BinaryField r) (w x : Nat) : Nat → Bool
  | 0 => bit0 (F.mul (coord r w 0) (coord r x 0))
  | k + 1 => xor (polyDot F w x k) (bit0 (F.mul (coord r w (k + 1)) (coord r x (k + 1))))

def wengerDot {r : Nat} (F : BinaryField r) (m t w x : Nat) : Bool :=
  xor (polyDot F w x m) (dotBits t (extraCoord r m w) (extraCoord r m x))

def walsh {r : Nat} (F : BinaryField r) (m t w x : Nat) : Int :=
  chiSign (wengerDot F m t w x)

private theorem polyDot_xor_left {r : Nat} (F : BinaryField r) (w1 w2 x k : Nat) :
    polyDot F (w1 ^^^ w2) x k = xor (polyDot F w1 x k) (polyDot F w2 x k) := by
  induction k with
  | zero =>
    simp only [polyDot, coord_xor, F.mul_xor_right (coord_lt r w1 0) (coord_lt r w2 0) (coord_lt r x 0), bit0_xor]
  | succ k ih =>
    simp only [polyDot, ih, coord_xor,
      F.mul_xor_right (coord_lt r w1 (k + 1)) (coord_lt r w2 (k + 1)) (coord_lt r x (k + 1)), bit0_xor]
    cases polyDot F w1 x k <;> cases polyDot F w2 x k <;>
      cases bit0 (F.mul (coord r w1 (k + 1)) (coord r x (k + 1))) <;>
      cases bit0 (F.mul (coord r w2 (k + 1)) (coord r x (k + 1))) <;> rfl

private theorem polyDot_xor_right {r : Nat} (F : BinaryField r) (w x1 x2 k : Nat) :
    polyDot F w (x1 ^^^ x2) k = xor (polyDot F w x1 k) (polyDot F w x2 k) := by
  induction k with
  | zero =>
    simp only [polyDot, coord_xor, F.mul_xor_left _ _ _ (coord_lt r w 0) (coord_lt r x1 0) (coord_lt r x2 0), bit0_xor]
  | succ k ih =>
    simp only [polyDot, ih, coord_xor,
      F.mul_xor_left _ _ _ (coord_lt r w (k + 1)) (coord_lt r x1 (k + 1)) (coord_lt r x2 (k + 1)), bit0_xor]
    cases polyDot F w x1 k <;> cases polyDot F w x2 k <;>
      cases bit0 (F.mul (coord r w (k + 1)) (coord r x1 (k + 1))) <;>
      cases bit0 (F.mul (coord r w (k + 1)) (coord r x2 (k + 1))) <;> rfl

private theorem wengerDot_xor_left {r : Nat} (F : BinaryField r) (m t w1 w2 x : Nat) :
    wengerDot F m t (w1 ^^^ w2) x = xor (wengerDot F m t w1 x) (wengerDot F m t w2 x) := by
  simp only [wengerDot, polyDot_xor_left, extraCoord_xor, dotBits_xor_left]
  cases polyDot F w1 x m <;> cases polyDot F w2 x m <;>
    cases dotBits t (extraCoord r m w1) (extraCoord r m x) <;>
    cases dotBits t (extraCoord r m w2) (extraCoord r m x) <;> rfl

private theorem wengerDot_xor_right {r : Nat} (F : BinaryField r) (m t w x1 x2 : Nat) :
    wengerDot F m t w (x1 ^^^ x2) = xor (wengerDot F m t w x1) (wengerDot F m t w x2) := by
  simp only [wengerDot, polyDot_xor_right, extraCoord_xor, dotBits_xor_right]
  cases polyDot F w x1 m <;> cases polyDot F w x2 m <;>
    cases dotBits t (extraCoord r m w) (extraCoord r m x1) <;>
    cases dotBits t (extraCoord r m w) (extraCoord r m x2) <;> rfl

private theorem wengerDot_zero_left {r : Nat} (F : BinaryField r) (m t x : Nat) :
    wengerDot F m t 0 x = false := by
  have hp : ∀ k, polyDot F 0 x k = false := by
    intro k
    induction k with
    | zero => rw [polyDot, show coord r 0 0 = 0 by simp [coord], F.zero_mul (coord_lt r x 0), bit0_zero]
    | succ k ih => rw [polyDot, ih, show coord r 0 (k + 1) = 0 by simp [coord], F.zero_mul (coord_lt r x (k + 1)), bit0_zero]; rfl
  have hd : ∀ k y, dotBits k 0 y = false := by
    intro k y; induction k with | zero => rfl | succ k ih => simp [dotBits, ih]
  simp [wengerDot, hp m, extraCoord, hd]

private theorem wengerDot_nondeg {r : Nat} (F : BinaryField r) {m t x : Nat}
    (hx : x < wengerHalfSize r m t) (hne : x ≠ 0) :
    ∃ w, w < wengerHalfSize r m t ∧ wengerDot F m t w x = true := by
  have hexBit : ∃ b, b < r * (m + 1) + t ∧ x.testBit b = true :=
    Classical.byContradiction fun hno => hne <| Nat.eq_of_testBit_eq fun b => by
      simp only [Nat.zero_testBit]
      by_cases hb : b < r * (m + 1) + t
      · cases h : x.testBit b
        · rfl
        · exact absurd ⟨b, hb, h⟩ hno
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
  rcases hexBit with ⟨b, hb, hxb⟩
  by_cases hlow : b < r * (m + 1)
  · have hrpos : 0 < r := F.hr
    let k0 := b / r
    have hk0 : k0 ≤ m := by
      have : b / r < m + 1 := Nat.div_lt_of_lt_mul hlow
      omega
    have hck_ne : coord r x k0 ≠ 0 := by
      intro hz
      have htb := congrArg (fun n => n.testBit (b % r)) hz
      simp only [coord, k0, Nat.testBit_mod_two_pow, Nat.mod_lt b hrpos, decide_true, Bool.true_and,
        Nat.testBit_shiftRight, Nat.div_add_mod, Nat.zero_testBit] at htb
      rw [hxb] at htb; cases htb
    let v0 := F.inv (coord r x k0)
    have hv0 : v0 < 2 ^ r := F.inv_lt _ (coord_lt r x k0)
    let w := v0 * 2 ^ (r * k0)
    have hw_lt : w < wengerHalfSize r m t := by
      unfold wengerHalfSize
      have h1 : v0 * 2 ^ (r * k0) < 2 ^ r * 2 ^ (r * k0) :=
        Nat.mul_lt_mul_of_pos_right hv0 (Nat.two_pow_pos _)
      have h2 : 2 ^ r * 2 ^ (r * k0) ≤ 2 ^ (r * (m + 1) + t) := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right (by omega)
        have : r * k0 + r ≤ r * (m + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_right (Nat.mul_le_mul_left r hk0) r
        omega
      omega
    have hwc : ∀ k, coord r w k = if k = k0 then v0 else 0 := by
      intro k
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [coord, w, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi : i < r
      · simp only [hi, decide_true, Bool.true_and]
        rw [show v0 * 2 ^ (r * k0) = 0 + v0 * 2 ^ (r * k0) by omega,
            testBit_add_mul_two_pow (Nat.two_pow_pos _)]
        by_cases hkk : k = k0
        · subst hkk; simp
        · simp only [hkk, ↓reduceIte, Nat.zero_testBit]
          by_cases hlt : r * k + i < r * k0
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]
            have hge : k0 + 1 ≤ k := by
              have : ¬ (k < k0) := fun hkl => by
                have : r * k + r ≤ r * k0 := by
                  have := Nat.mul_le_mul_left r (show k + 1 ≤ k0 by omega)
                  rwa [Nat.mul_add, Nat.mul_one] at this
                omega
              omega
            have hdiff : r ≤ r * k + i - r * k0 := by
              have := Nat.mul_le_mul_left r hge
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv0 (Nat.pow_le_pow_right (by omega) hdiff))
      · simp only [hi, decide_false, Bool.false_and]
        by_cases hkk : k = k0
        · simp only [hkk, ↓reduceIte]
          exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv0 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))).symm
        · simp [hkk]
    have hwe : extraCoord r m w = 0 := by
      unfold extraCoord w
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_eq_of_lt
      have h1 : v0 * 2 ^ (r * k0) < 2 ^ (r + r * k0) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hv0 (Nat.two_pow_pos _)
      have h2 : r + r * k0 ≤ r * (m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; have := Nat.mul_le_mul_left r hk0; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
    have hpd : ∀ n, polyDot F w x n = decide (k0 ≤ n) := by
      intro n
      induction n with
      | zero =>
        simp only [polyDot, hwc 0]
        by_cases h0 : k0 = 0
        · simp only [h0, ↓reduceIte, show v0 = F.inv (coord r x 0) by simp [v0, h0],
              F.mul_comm _ _ (F.inv_lt _ (coord_lt r x 0)) (coord_lt r x 0),
              F.mul_inv_cancel _ (coord_lt r x 0) (by simpa [h0] using hck_ne), bit0_one]; rfl
        · simp only [Ne.symm h0, ↓reduceIte, F.zero_mul (coord_lt r x 0), bit0_zero]
          have hnz : ¬ (k0 ≤ 0) := Nat.not_le.mpr (Nat.pos_of_ne_zero h0)
          exact (decide_eq_false hnz).symm
      | succ n ihn =>
        simp only [polyDot, ihn, hwc (n + 1)]
        by_cases hkn : n + 1 = k0
        · simp only [hkn, ↓reduceIte, F.mul_comm _ _ hv0 (coord_lt r x k0)]
          have hlt : ¬ (k0 ≤ n) := by omega
          rw [show F.mul (coord r x k0) v0 = 1 from F.mul_inv_cancel _ (coord_lt r x k0) hck_ne,
              bit0_one, decide_eq_false hlt, decide_eq_true (Nat.le_refl k0)]; rfl
        · simp [hkn, F.zero_mul (coord_lt r x (n + 1)), bit0_zero, show (k0 ≤ n + 1) ↔ (k0 ≤ n) by omega]
    have hd0 : ∀ k y, dotBits k 0 y = false := by
      intro k y; induction k with | zero => rfl | succ k ih => simp [dotBits, ih]
    exact ⟨w, hw_lt, by simp [wengerDot, hpd m, hk0, hwe, hd0]⟩
  · let j0 := b - r * (m + 1)
    have hj0 : j0 < t := by omega
    let w := 2 ^ b
    have hw_lt : w < wengerHalfSize r m t := Nat.pow_lt_pow_right (by omega) hb
    have hwc : ∀ k, k ≤ m → coord r w k = 0 := by
      intro k hk
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [coord, w, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : i < r
      · have hlt : r * k + i < b := by
          have := Nat.mul_le_mul_left r hk
          rw [Nat.mul_add, Nat.mul_one] at hlow; omega
        simp [hi, show b ≠ r * k + i by omega]
      · simp [hi]
    have hpd : ∀ n, n ≤ m → polyDot F w x n = false := by
      intro n hn
      induction n with
      | zero => simp [polyDot, hwc 0 hn, F.zero_mul (coord_lt r x 0), bit0_zero]
      | succ n ihn => simp [polyDot, ihn (by omega), hwc (n + 1) hn, F.zero_mul (coord_lt r x (n + 1)), bit0_zero]
    have hwe : extraCoord r m w = 2 ^ j0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [extraCoord, w, Nat.testBit_shiftRight, Nat.testBit_two_pow, decide_eq_decide]
      dsimp only [j0]; omega
    have hdot : ∀ k, dotBits k (2 ^ j0) (extraCoord r m x) = decide (j0 < k) := by
      intro k
      induction k with
      | zero => simp [dotBits]
      | succ k ihk =>
        simp only [dotBits, ihk, Nat.testBit_two_pow]
        by_cases hjk : j0 = k
        · subst hjk
          have hxbit : (extraCoord r m x).testBit j0 = true := by
            simp only [extraCoord, Nat.testBit_shiftRight, show r * (m + 1) + j0 = b by omega, hxb]
          simp [hxbit]
        · simp [hjk, show (j0 < k + 1) ↔ (j0 < k) by omega]
    exact ⟨w, hw_lt, by simp [wengerDot, hpd m (Nat.le_refl m), hwe, hdot t, hj0]⟩

/-- Walsh–Hadamard orthogonality in `Int`. -/
theorem walsh_orth {r : Nat} (F : BinaryField r) {m t x y : Nat}
    (hx : x < wengerHalfSize r m t) (hy : y < wengerHalfSize r m t) :
    sumFinInt (wengerHalfSize r m t) (fun w => walsh F m t w x * walsh F m t w y) =
      if x = y then (wengerHalfSize r m t : Int) else 0 := by
  have heq : sumFinInt (wengerHalfSize r m t) (fun w => walsh F m t w x * walsh F m t w y) =
      sumFinInt (wengerHalfSize r m t) (fun w => chiSign (wengerDot F m t w (x ^^^ y))) :=
    sumFinInt_congr fun w _ => by rw [walsh, walsh, ← chiSign_xor, wengerDot_xor_right]
  rw [heq]
  rcases sumFinInt_linear_char (r * (m + 1) + t) (fun w => wengerDot F m t w (x ^^^ y))
      (fun w1 w2 _ _ => wengerDot_xor_left F m t w1 w2 (x ^^^ y)) with ⟨hall, hsum⟩ | ⟨⟨w0, hw0, hwt⟩, hsum⟩
  · have hxy : x = y := Classical.byContradiction fun hne => by
      have hxz : x ^^^ y ≠ 0 := fun h => hne (by
        apply Nat.eq_of_testBit_eq; intro i
        have hi := congrArg (fun z => z.testBit i) h
        simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
        revert hi; cases x.testBit i <;> cases y.testBit i <;> decide)
      rcases wengerDot_nondeg F (Nat.xor_lt_two_pow hx hy) hxz with ⟨w, hw, hwt⟩
      rw [hall w hw] at hwt; cases hwt
    simp only [hxy, ↓reduceIte]
    simpa [hxy, wengerHalfSize, Int.natCast_pow] using hsum
  · have hxy : x ≠ y := by
      rintro rfl
      rw [Nat.xor_self] at hwt
      have hz : wengerDot F m t w0 0 = false := by
        have h := wengerDot_xor_right F m t w0 0 0
        rw [Nat.xor_zero] at h
        cases hc : wengerDot F m t w0 0
        · rfl
        · rw [hc] at h; cases h
      rw [hz] at hwt; cases hwt
    simp only [hxy, ↓reduceIte]
    exact hsum

/-! ### Part 4: Polynomial Root Counting over `BinaryField r` -/

/-- Evaluate `∑_{k=0}^d coeff k * u ^ k` in `F`. -/
def evalPoly {r : Nat} (F : BinaryField r) (coeff : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => coeff 0
  | d + 1 => evalPoly F coeff u d ^^^ F.mul (coeff (d + 1)) (F.fpow u (d + 1))

theorem evalPoly_lt {r : Nat} (F : BinaryField r) {coeff : Nat → Nat} {u d : Nat}
    (hc : ∀ k, k ≤ d → coeff k < 2 ^ r) (hu : u < 2 ^ r) :
    evalPoly F coeff u d < 2 ^ r := by
  induction d with
  | zero => exact hc 0 (Nat.le_refl 0)
  | succ d ih =>
    exact Nat.xor_lt_two_pow (ih fun k hk => hc k (by omega))
      (F.mul_lt _ _ (hc (d + 1) (Nat.le_refl _)) (F.fpow_lt hu (d + 1)))

/-- Synthetic division quotient of degree `d` when dividing `∑_{k=0}^{d+1} coeff k X^k` by `X - u0`. -/
private def synQuot {r : Nat} (F : BinaryField r) (coeff : Nat → Nat) (u0 d : Nat) : Nat → Nat :=
  fun k =>
    if _hk : k ≤ d then go (d - k) else 0
where
  go : Nat → Nat
    | 0 => coeff (d + 1)
    | step + 1 => coeff (d - step) ^^^ F.mul u0 (go step)

private theorem synQuot_top {r : Nat} (F : BinaryField r) (coeff : Nat → Nat) (u0 d : Nat) :
    synQuot F coeff u0 d d = coeff (d + 1) := by
  simp [synQuot, synQuot.go]

private theorem synQuot_step {r : Nat} (F : BinaryField r) (coeff : Nat → Nat) (u0 d k : Nat)
    (hk : k < d) :
    synQuot F coeff u0 d k = coeff (k + 1) ^^^ F.mul u0 (synQuot F coeff u0 d (k + 1)) := by
  have hk1 : k ≤ d := by omega
  have hk2 : k + 1 ≤ d := by omega
  simp only [synQuot, hk1, hk2, ↓reduceDIte]
  rw [show d - k = (d - (k + 1)) + 1 by omega, synQuot.go, show d - (d - (k + 1)) = k + 1 by omega]

private theorem synQuot_lt {r : Nat} (F : BinaryField r) {coeff : Nat → Nat} {u0 d : Nat}
    (hc : ∀ k, k ≤ d + 1 → coeff k < 2 ^ r) (hu0 : u0 < 2 ^ r) (k : Nat) (hk : k ≤ d) :
    synQuot F coeff u0 d k < 2 ^ r := by
  obtain ⟨s, hs⟩ : ∃ s, k = d - s ∧ s ≤ d := ⟨d - k, by omega, by omega⟩
  rcases hs with ⟨rfl, hsd⟩
  clear hk
  induction s with
  | zero => simpa [synQuot_top] using hc (d + 1) (Nat.le_refl _)
  | succ s ih =>
    rw [synQuot_step F coeff u0 d (d - (s + 1)) (by omega),
        show d - (s + 1) + 1 = d - s by omega]
    exact Nat.xor_lt_two_pow (hc _ (by omega)) (F.mul_lt u0 _ hu0 (ih (by omega)))

/-- Correct telescoping Ruffini identity for `u^(k+1) - u0^(k+1)` summed over `k`. -/
private theorem fpow_xor_factor {r : Nat} (F : BinaryField r) {u u0 : Nat}
    (hu : u < 2 ^ r) (hu0 : u0 < 2 ^ r) (n : Nat) :
    F.fpow u (n + 1) ^^^ F.fpow u0 (n + 1) =
      F.mul (u ^^^ u0) (evalPoly F (fun j => F.fpow u0 (n - j)) u n) := by
  induction n with
  | zero => simp [BinaryField.fpow, evalPoly, F.one_mul hu, F.one_mul hu0, F.mul_one _ (Nat.xor_lt_two_pow hu hu0)]
  | succ n ih =>
    have hsplit : evalPoly F (fun j => F.fpow u0 (n + 1 - j)) u (n + 1) =
        F.mul u0 (evalPoly F (fun j => F.fpow u0 (n - j)) u n) ^^^ F.fpow u (n + 1) := by
      simp only [evalPoly, Nat.sub_self, BinaryField.fpow]
      rw [F.one_mul (F.mul_lt _ _ (F.fpow_lt hu n) hu)]
      congr 1
      have hscale : ∀ k, k ≤ n →
          evalPoly F (fun j => F.fpow u0 (n + 1 - j)) u k =
          F.mul u0 (evalPoly F (fun j => F.fpow u0 (n - j)) u k) := by
        intro k hk
        induction k with
        | zero =>
          simp only [evalPoly, Nat.sub_zero, BinaryField.fpow]
          exact F.mul_comm _ u0 (F.fpow_lt hu0 n) hu0
        | succ k ihk =>
          simp only [evalPoly, ihk (by omega)]
          rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, BinaryField.fpow,
              F.mul_comm _ u0 (F.fpow_lt hu0 _) hu0,
              F.mul_assoc u0 _ _ hu0 (F.fpow_lt hu0 _) (F.fpow_lt hu _),
              ← F.mul_xor_left u0 _ _ hu0
                (evalPoly_lt F (fun j _ => F.fpow_lt hu0 _) hu)
                (F.mul_lt _ _ (F.fpow_lt hu0 _) (F.fpow_lt hu _))]
      exact hscale n (Nat.le_refl n)
    rw [hsplit, F.mul_xor_left _ _ _ (Nat.xor_lt_two_pow hu hu0)
          (F.mul_lt u0 _ hu0 (evalPoly_lt F (fun j _ => F.fpow_lt hu0 _) hu))
          (F.fpow_lt hu (n + 1)),
        ← F.mul_assoc _ u0 _ (Nat.xor_lt_two_pow hu hu0) hu0 (evalPoly_lt F (fun j _ => F.fpow_lt hu0 _) hu),
        F.mul_comm (u ^^^ u0) u0 (Nat.xor_lt_two_pow hu hu0) hu0,
        F.mul_assoc u0 _ _ hu0 (Nat.xor_lt_two_pow hu hu0) (evalPoly_lt F (fun j _ => F.fpow_lt hu0 _) hu),
        ← ih, F.mul_xor_left u0 _ _ hu0 (F.fpow_lt hu (n + 1)) (F.fpow_lt hu0 (n + 1)),
        F.mul_xor_right hu hu0 (F.fpow_lt hu (n + 1)),
        F.mul_comm u0 (F.fpow u (n + 1)) hu0 (F.fpow_lt hu (n + 1)),
        F.mul_comm u (F.fpow u (n + 1)) hu (F.fpow_lt hu (n + 1)),
        F.mul_comm u0 (F.fpow u0 (n + 1)) hu0 (F.fpow_lt hu0 (n + 1))]
    simp only [BinaryField.fpow]
    set_option linter.unusedVariables false in
    have : ∀ x y z : Nat, (x ^^^ y) ^^^ (z ^^^ x) = z ^^^ y := by
      intro x y z
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
    exact (this _ _ _).symm

/-- Quotient of `∑_{k=0}^{d+1} coeff k X^k` by `X ⊕ u₀` via `fpow_xor_factor`. -/
private def quotCoeff {r : Nat} (F : BinaryField r) (coeff : Nat → Nat) (u0 d j : Nat) : Nat :=
  evalPoly F (fun t => if t ≤ d - j then F.mul (coeff (j + 1 + t)) (F.fpow u0 t) else 0) 1 d

private theorem xorSum_fn {r : Nat} (F : BinaryField r) (g : Nat → Nat) (d : Nat) :
    evalPoly F g 1 d = match d with | 0 => g 0 | k + 1 => evalPoly F g 1 k ^^^ F.mul (g (k + 1)) 1 := by
  cases d with
  | zero => rfl
  | succ m =>
    have h1 : ∀ t, F.fpow 1 t = 1 := by
      intro t; induction t with
      | zero => rfl
      | succ k ih => simp [BinaryField.fpow, ih, F.mul_one 1 F.one_lt]
    simp [evalPoly, h1]

/-- Explicit XOR-fold `g 0 ^^^ g 1 ^^^ ... ^^^ g (n - 1)`. -/
private def xorFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => xorFin n g ^^^ g n

private theorem xorFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    xorFin n f = xorFin n g := by
  induction n with | zero => rfl | succ k ih => simp [xorFin, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem xorFin_lt {r n : Nat} {g : Nat → Nat} (h : ∀ i, i < n → g i < 2 ^ r) :
    xorFin n g < 2 ^ r := by
  induction n with
  | zero => exact Nat.two_pow_pos r
  | succ k ih => exact Nat.xor_lt_two_pow (ih fun i hi => h i (by omega)) (h k (by omega))

private theorem xorFin_zero (n : Nat) : xorFin n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ k ih => simp [xorFin, ih]

private theorem xorFin_xor (n : Nat) (f g : Nat → Nat) :
    xorFin n (fun i => f i ^^^ g i) = xorFin n f ^^^ xorFin n g := by
  induction n with
  | zero => simp [xorFin]
  | succ k ih =>
    simp only [xorFin, ih]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (xorFin k f).testBit i <;> cases (xorFin k g).testBit i <;>
      cases (f k).testBit i <;> cases (g k).testBit i <;> rfl

private theorem xorFin_swap (m n : Nat) (f : Nat → Nat → Nat) :
    xorFin m (fun i => xorFin n (fun j => f i j)) = xorFin n (fun j => xorFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [xorFin, xorFin_zero]
  | succ k ih => simp only [xorFin, ih, xorFin_xor]

private theorem mul_xorFin_left {r n a : Nat} (F : BinaryField r) (ha : a < 2 ^ r)
    {g : Nat → Nat} (hg : ∀ i, i < n → g i < 2 ^ r) :
    F.mul a (xorFin n g) = xorFin n (fun i => F.mul a (g i)) := by
  induction n with
  | zero => exact F.mul_zero a ha
  | succ k ih =>
    simp only [xorFin]
    rw [F.mul_xor_left a _ _ ha (xorFin_lt fun i hi => hg i (by omega)) (hg k (by omega)),
        ih fun i hi => hg i (by omega)]

private theorem evalPoly_eq_xorFin {r : Nat} (F : BinaryField r) {coeff : Nat → Nat} {u d : Nat}
    (hc0 : coeff 0 < 2 ^ r) :
    evalPoly F coeff u d = xorFin (d + 1) (fun k => F.mul (coeff k) (F.fpow u k)) := by
  induction d with
  | zero => simp [evalPoly, xorFin, BinaryField.fpow, F.mul_one _ hc0, Nat.zero_xor]
  | succ d ih => simp [evalPoly, xorFin, ih]

private theorem evalPoly_root_factor {r : Nat} (F : BinaryField r) {coeff : Nat → Nat} {u0 d : Nat}
    (hc : ∀ k, k ≤ d + 1 → coeff k < 2 ^ r) (hu0 : u0 < 2 ^ r) :
    ∃ q : Nat → Nat, (∀ j, j ≤ d → q j < 2 ^ r) ∧ q d = coeff (d + 1) ∧
      ∀ u, u < 2 ^ r → evalPoly F coeff u (d + 1) ^^^ evalPoly F coeff u0 (d + 1) =
        F.mul (u ^^^ u0) (evalPoly F q u d) := by
  let q : Nat → Nat := fun j =>
    xorFin (d + 1) (fun n => if j ≤ n then F.mul (coeff (n + 1)) (F.fpow u0 (n - j)) else 0)
  have hq_lt : ∀ j, j ≤ d → q j < 2 ^ r := fun j _ =>
    xorFin_lt fun n hn => by
      split
      · exact F.mul_lt _ _ (hc (n + 1) (by omega)) (F.fpow_lt hu0 _)
      · exact F.zero_lt
  refine ⟨q, hq_lt, ?_, ?_⟩
  · have hsingle : ∀ n, n < d + 1 →
        (if d ≤ n then F.mul (coeff (n + 1)) (F.fpow u0 (n - d)) else 0) =
        if n = d then coeff (d + 1) else 0 := by
      intro n hn
      by_cases hnd : n = d
      · subst hnd; simp [BinaryField.fpow, F.mul_one _ (hc (n + 1) (Nat.le_refl _))]
      · simp [hnd, show ¬ (d ≤ n) by omega]
    dsimp only [q]
    rw [xorFin_congr hsingle]
    simp only [xorFin, ↓reduceIte]
    rw [xorFin_congr (g := fun _ => 0) fun i hi => by simp [Nat.ne_of_lt hi], xorFin_zero, Nat.zero_xor]
  · intro u hu
    rw [evalPoly_eq_xorFin F (hc 0 (Nat.zero_le _)),
        evalPoly_eq_xorFin F (hc 0 (Nat.zero_le _)),
        ← xorFin_xor, evalPoly_eq_xorFin F (hq_lt 0 (Nat.zero_le d)),
        mul_xorFin_left F (Nat.xor_lt_two_pow hu hu0) fun j hj => F.mul_lt _ _ (hq_lt j (by omega)) (F.fpow_lt hu j)]
    have hbody : xorFin (d + 2) (fun k => F.mul (coeff k) (F.fpow u k) ^^^ F.mul (coeff k) (F.fpow u0 k)) =
        xorFin (d + 1) (fun n => xorFin (d + 1) (fun j =>
          if j ≤ n then F.mul (u ^^^ u0) (F.mul (F.mul (coeff (n + 1)) (F.fpow u0 (n - j))) (F.fpow u j)) else 0)) := by
      have h0 : ∀ m (g : Nat → Nat), g 0 = 0 → xorFin (m + 1) g = xorFin m (fun n => g (n + 1)) := by
        intro m g hg0
        induction m with
        | zero => simp [xorFin, hg0]
        | succ m ihm => change xorFin (m + 1) g ^^^ g (m + 1) = _; rw [ihm]; rfl
      rw [h0 (d + 1) (fun k => F.mul (coeff k) (F.fpow u k) ^^^ F.mul (coeff k) (F.fpow u0 k)) (Nat.xor_self _)]
      apply xorFin_congr
      intro n hn
      rw [← F.mul_xor_left _ _ _ (hc (n + 1) (by omega)) (F.fpow_lt hu _) (F.fpow_lt hu0 _),
          fpow_xor_factor F hu hu0 n,
          evalPoly_eq_xorFin F (F.fpow_lt hu0 n)]
      have hsum_lt := xorFin_lt fun j (_ : j < n + 1) => F.mul_lt _ _ (F.fpow_lt hu0 (n - j)) (F.fpow_lt hu j)
      have hxu := Nat.xor_lt_two_pow hu hu0
      rw [← F.mul_assoc _ _ _ (hc (n + 1) (by omega)) hxu hsum_lt,
          F.mul_comm (coeff (n + 1)) (u ^^^ u0) (hc (n + 1) (by omega)) hxu,
          F.mul_assoc (u ^^^ u0) (coeff (n + 1)) _ hxu (hc (n + 1) (by omega)) hsum_lt,
          mul_xorFin_left F (hc (n + 1) (by omega)) fun j _ => F.mul_lt _ _ (F.fpow_lt hu0 (n - j)) (F.fpow_lt hu j),
          mul_xorFin_left F hxu fun j _ => F.mul_lt _ _ (hc (n + 1) (by omega)) (F.mul_lt _ _ (F.fpow_lt hu0 (n - j)) (F.fpow_lt hu j))]
      have hpad : ∀ M (g : Nat → Nat), n + 1 ≤ M →
          xorFin (n + 1) g = xorFin M (fun j => if j ≤ n then g j else 0) := by
        intro M g hM
        induction M with
        | zero => omega
        | succ M ihM =>
          by_cases hlt : n + 1 ≤ M
          · simp only [xorFin, show ¬ (M ≤ n) by omega, ↓reduceIte, Nat.xor_zero]; exact ihM hlt
          · have heq : M = n := by omega
            subst M
            exact xorFin_congr fun j hj => by simp [show j ≤ n by omega]
      rw [hpad (d + 1) _ (by omega)]
      exact xorFin_congr fun j _ => by
        by_cases hjn : j ≤ n
        · simp only [hjn, ↓reduceIte]
          rw [F.mul_assoc (coeff (n + 1)) (F.fpow u0 (n - j)) (F.fpow u j) (hc (n + 1) (by omega)) (F.fpow_lt hu0 _) (F.fpow_lt hu j)]
        · simp [hjn]
    rw [hbody, xorFin_swap]
    apply xorFin_congr
    intro j hj
    dsimp only [q]
    have hterm_lt : ∀ n, n < d + 1 →
        (if j ≤ n then F.mul (coeff (n + 1)) (F.fpow u0 (n - j)) else 0) < 2 ^ r := fun n hn => by
      split
      · exact F.mul_lt _ _ (hc (n + 1) (by omega)) (F.fpow_lt hu0 _)
      · exact F.zero_lt
    have hq_lt_j := xorFin_lt hterm_lt
    rw [F.mul_comm _ (F.fpow u j) hq_lt_j (F.fpow_lt hu j),
        mul_xorFin_left F (F.fpow_lt hu j) hterm_lt,
        mul_xorFin_left F (Nat.xor_lt_two_pow hu hu0) fun n hn => F.mul_lt _ _ (F.fpow_lt hu j) (hterm_lt n hn)]
    exact xorFin_congr fun n hn => by
      by_cases hjn : j ≤ n
      · simp only [hjn, ↓reduceIte]
        rw [F.mul_comm (F.fpow u j) _ (F.fpow_lt hu j) (F.mul_lt _ _ (hc (n + 1) (by omega)) (F.fpow_lt hu0 _))]
      · simp [hjn, F.mul_zero _ (F.fpow_lt hu j), F.mul_zero _ (Nat.xor_lt_two_pow hu hu0)]

/-- A nonzero polynomial of degree `≤ d` over `BinaryField r` has at most `d` roots in `GF(2^r)`. -/
theorem poly_root_count_le {r : Nat} (F : BinaryField r) :
    ∀ d (coeff : Nat → Nat),
      (∀ k, k ≤ d → coeff k < 2 ^ r) →
      (∃ k, k ≤ d ∧ coeff k ≠ 0) →
      sumFin (2 ^ r) (fun u => if evalPoly F coeff u d == 0 then 1 else 0) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro coeff _ ⟨k, hk, hne⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [sumFin_congr (g := fun _ => 0) fun u _ => by simp [evalPoly, beq_false_of_ne hne], sumFin_zero]
    exact Nat.le_refl 0
  | succ d ih =>
    intro coeff hc ⟨k, hk, hne⟩
    by_cases htop : coeff (d + 1) = 0
    · have hk' : k ≤ d := by
        by_cases hkd : k = d + 1
        · subst hkd; exact absurd htop hne
        · omega
      have hsame : ∀ u, u < 2 ^ r → evalPoly F coeff u (d + 1) = evalPoly F coeff u d := fun u hu => by
        simp [evalPoly, htop, F.zero_mul (F.fpow_lt hu (d + 1))]
      rw [sumFin_congr fun u hu => by rw [hsame u hu]]
      exact Nat.le_trans (ih coeff (fun j hj => hc j (by omega)) ⟨k, hk', hne⟩) (Nat.le_succ d)
    · by_cases hroot : ∃ u0, u0 < 2 ^ r ∧ evalPoly F coeff u0 (d + 1) = 0
      · rcases hroot with ⟨u0, hu0, hzu0⟩
        rcases evalPoly_root_factor F hc hu0 with ⟨q, hq_lt, hqd, hfac⟩
        have hq_le := ih q hq_lt ⟨d, Nat.le_refl d, by rwa [hqd]⟩
        have hpt : ∀ u, u < 2 ^ r →
            (if evalPoly F coeff u (d + 1) == 0 then 1 else 0) ≤
            (if u = u0 then 1 else 0) + (if evalPoly F q u d == 0 then 1 else 0) := by
          intro u hu
          by_cases huu : u = u0
          · subst huu; simp [hzu0]
          · simp only [huu, ↓reduceIte, Nat.zero_add]
            by_cases hzu : evalPoly F coeff u (d + 1) = 0
            · have hf := hfac u hu
              rw [hzu, hzu0, Nat.xor_self] at hf
              have hnz : u ^^^ u0 ≠ 0 := fun h => huu (by
                apply Nat.eq_of_testBit_eq; intro i
                have hi := congrArg (fun z => z.testBit i) h
                simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
                revert hi; cases u.testBit i <;> cases u0.testBit i <;> decide)
              rcases (F.mul_eq_zero_iff (Nat.xor_lt_two_pow hu hu0) (evalPoly_lt F hq_lt hu)).mp hf.symm with h1 | h2
              · exact absurd h1 hnz
              · simp [hzu, h2]
            · simp [beq_false_of_ne hzu]
        have htot := sumFin_le hpt
        rw [sumFin_add, sumFin_single (2 ^ r) u0 1 hu0] at htot
        omega
      · rw [sumFin_congr (g := fun _ => 0) fun u hu => by
              have hnz : evalPoly F coeff u (d + 1) ≠ 0 := fun hz => hroot ⟨u, hu, hz⟩
              simp [beq_false_of_ne hnz],
            sumFin_zero]
        exact Nat.zero_le _

/-- Dual polynomial coefficients `w₀, w₁, …, w_m, w_ex` attached to Walsh frequency `w`. -/
def walshPolyCoeff (r m w : Nat) (k : Nat) : Nat :=
  if k ≤ m then coord r w k else extraCoord r m w

private theorem wengerDot_offset {r : Nat} (F : BinaryField r) {m t w a u : Nat}
    (ht : t ≤ r) (hw : w < wengerHalfSize r m t) (ha : a < 2 ^ r) (hu : u < 2 ^ r) :
    wengerDot F m t w (wengerOffset F m t a u) =
      bit0 (F.mul (evalPoly F (walshPolyCoeff r m w) u (m + 1)) a) := by
  have hp : ∀ k, k ≤ m →
      polyDot F w (wengerOffset F m t a u) k =
        bit0 (F.mul (evalPoly F (walshPolyCoeff r m w) u k) a) := by
    intro k hk
    induction k with
    | zero =>
      simp only [polyDot, evalPoly, walshPolyCoeff, Nat.zero_le, ↓reduceIte,
        coord_wengerOffset F ha hu (Nat.zero_le m), BinaryField.fpow, F.mul_one a ha]
    | succ k ihk =>
      simp only [polyDot, ihk (by omega), evalPoly, walshPolyCoeff, hk, ↓reduceIte,
        coord_wengerOffset F ha hu hk]
      have hprev := evalPoly_lt F (coeff := walshPolyCoeff r m w) (d := k)
        (fun j hj => by simp [walshPolyCoeff, show j ≤ m by omega, coord_lt]) hu
      have hcw := coord_lt r w (k + 1)
      have hfu := F.fpow_lt hu (k + 1)
      rw [F.mul_xor_right hprev (F.mul_lt _ _ hcw hfu) ha, bit0_xor,
          F.mul_assoc (coord r w (k + 1)) (F.fpow u (k + 1)) a hcw hfu ha,
          F.mul_comm (F.fpow u (k + 1)) a hfu ha]
  have hex_lt_t : extraCoord r m w < 2 ^ t := extraCoord_lt hw
  have hex_lt_r : extraCoord r m w < 2 ^ r := Nat.lt_of_lt_of_le hex_lt_t (Nat.pow_le_pow_right (by omega) ht)
  have hprev := evalPoly_lt F (coeff := walshPolyCoeff r m w) (d := m)
    (fun j hj => by simp [walshPolyCoeff, hj, coord_lt]) hu
  have hfu := F.fpow_lt hu (m + 1)
  unfold wengerDot
  rw [hp m (Nat.le_refl m), extraCoord_wengerOffset F ha hu,
      dotBits_projBits F ht hex_lt_t (F.mul_lt a _ ha hfu)]
  simp only [evalPoly, walshPolyCoeff, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
  rw [F.mul_xor_right hprev (F.mul_lt _ _ hex_lt_r hfu) ha, bit0_xor,
      F.mul_assoc (extraCoord r m w) (F.fpow u (m + 1)) a hex_lt_r hfu ha,
      F.mul_comm (F.fpow u (m + 1)) a hfu ha]

/-- Effective degree parameter `μ = m` when `t = 0`, else `m + 1`, giving `σ₂² ≤ μ · 2^r`. -/
def wengerMu (m t : Nat) : Nat := if t = 0 then m else m + 1

/-- Pure-`Int` Cayley eigenvalue bound on `N Nᵀ` for nonzero Walsh frequencies `w`. -/
private theorem wenger_walsh_eig_bound {r : Nat} (F : BinaryField r) {m t w : Nat}
    (ht : t ≤ r) (hw : w < wengerHalfSize r m t) :
    let lam := sumFinInt (2 ^ r) (fun u => sumFinInt (2 ^ r) (fun a => walsh F m t w (wengerOffset F m t a u)))
    (w = 0 → lam = (2 ^ r : Int) * (2 ^ r : Int)) ∧
    (0 ≤ lam) ∧
    (w ≠ 0 → lam ≤ (wengerMu m t : Int) * (2 ^ r : Int)) := by
  let lam := sumFinInt (2 ^ r) (fun u => sumFinInt (2 ^ r) (fun a => walsh F m t w (wengerOffset F m t a u)))
  have hcoeff_lt : ∀ k, k ≤ m + 1 → walshPolyCoeff r m w k < 2 ^ r := fun k _ => by
    unfold walshPolyCoeff
    split
    · exact coord_lt r w k
    · exact Nat.lt_of_lt_of_le (extraCoord_lt hw) (Nat.pow_le_pow_right (by omega) ht)
  have hinner : ∀ u, u < 2 ^ r →
      sumFinInt (2 ^ r) (fun a => walsh F m t w (wengerOffset F m t a u)) =
      if evalPoly F (walshPolyCoeff r m w) u (m + 1) == 0 then (2 ^ r : Int) else 0 := by
    intro u hu
    let val := evalPoly F (walshPolyCoeff r m w) u (m + 1)
    have hval_lt : val < 2 ^ r := evalPoly_lt F hcoeff_lt hu
    rw [sumFinInt_congr fun a ha => by rw [walsh, wengerDot_offset F ht hw ha hu]]
    rcases sumFinInt_linear_char r (fun a => bit0 (F.mul val a))
        (fun a b ha hb => by rw [F.mul_xor_left val a b hval_lt ha hb, bit0_xor]) with ⟨hall, hs⟩ | ⟨⟨a0, ha0, hta⟩, hs⟩
    · have hv0 : val = 0 := Classical.byContradiction fun hne => by
        have := hall (F.inv val) (F.inv_lt val hval_lt)
        rw [F.mul_inv_cancel val hval_lt hne, bit0_one] at this; cases this
      simpa [val, hv0] using hs
    · have hv0 : val ≠ 0 := by
        rintro h; rw [h, F.zero_mul ha0, bit0_zero] at hta; cases hta
      simpa [val, beq_false_of_ne hv0] using hs
  have hlam_eq : lam = ((sumFin (2 ^ r) (fun u =>
      if evalPoly F (walshPolyCoeff r m w) u (m + 1) == 0 then 1 else 0) : Nat) : Int) * (2 ^ r : Int) := by
    dsimp only [lam]
    rw [sumFinInt_congr hinner, ← sumFinInt_ofNat, ← sumFinInt_mul_right]
    exact sumFinInt_congr fun u _ => by cases evalPoly F (walshPolyCoeff r m w) u (m + 1) == 0 <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [sumFinInt_congr (g := fun _ => (2 ^ r : Int)) fun u _ => by
          rw [sumFinInt_congr (g := fun _ => (1 : Int)) fun a _ => by simp [walsh, wengerDot_zero_left, chiSign],
              sumFinInt_const, Int.mul_one]
          exact Int.natCast_pow 2 r,
        sumFinInt_const]
    exact congrArg (· * (2 ^ r : Int)) (Int.natCast_pow 2 r)
  · change 0 ≤ lam
    rw [hlam_eq]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · intro hwne
    change lam ≤ _
    rw [hlam_eq]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    apply Int.ofNat_le.mpr
    have hexNz : ∃ k, k ≤ wengerMu m t ∧ walshPolyCoeff r m w k ≠ 0 :=
      Classical.byContradiction fun hno => hwne <| Nat.eq_of_testBit_eq fun b => by
        simp only [Nat.zero_testBit]
        by_cases hb : b < r * (m + 1) + t
        · by_cases hlow : b < r * (m + 1)
          · let k := b / r
            have hk : k ≤ m := by have := Nat.div_lt_of_lt_mul hlow; omega
            have hkm : k ≤ wengerMu m t := by unfold wengerMu; split <;> omega
            have hcz : walshPolyCoeff r m w k = 0 := Classical.byContradiction fun h => hno ⟨k, hkm, h⟩
            simp only [walshPolyCoeff, hk, ↓reduceIte] at hcz
            have htb := congrArg (fun n => n.testBit (b % r)) hcz
            simpa [coord, k, Nat.testBit_mod_two_pow, Nat.mod_lt b F.hr, Nat.testBit_shiftRight,
              Nat.div_add_mod] using htb
          · have htpos : t ≠ 0 := by omega
            have hkm : m + 1 ≤ wengerMu m t := by simp [wengerMu, htpos]
            have hcz : walshPolyCoeff r m w (m + 1) = 0 := Classical.byContradiction fun h => hno ⟨m + 1, hkm, h⟩
            simp only [walshPolyCoeff, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte] at hcz
            have htb := congrArg (fun n => n.testBit (b - r * (m + 1))) hcz
            simpa [extraCoord, Nat.testBit_shiftRight, show r * (m + 1) + (b - r * (m + 1)) = b by omega] using htb
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
    by_cases ht0 : t = 0
    · have hex0 : extraCoord r m w = 0 := by have := extraCoord_lt hw; rw [ht0] at this; omega
      have hsame : ∀ u, u < 2 ^ r →
          evalPoly F (walshPolyCoeff r m w) u (m + 1) = evalPoly F (walshPolyCoeff r m w) u m := fun u hu => by
        simp only [evalPoly, walshPolyCoeff, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, hex0,
          F.zero_mul (F.fpow_lt hu (m + 1)), Nat.xor_zero]
      rw [sumFin_congr fun u hu => by rw [hsame u hu]]
      simpa [wengerMu, ht0] using poly_root_count_le F m (walshPolyCoeff r m w)
        (fun k hk => hcoeff_lt k (by omega)) (by simpa [wengerMu, ht0] using hexNz)
    · simpa [wengerMu, ht0] using poly_root_count_le F (m + 1) (walshPolyCoeff r m w) hcoeff_lt
        (by simpa [wengerMu, ht0] using hexNz)

/-- Exact line-side `N Nᵀ` quadratic-form identity for `W'_{m,t}(2^r)` in `Int`. -/
private theorem wenger_line_quad_eq {r : Nat} (F : BinaryField r) {m t : Nat} (ht : t ≤ r)
    (x : Nat → Int) :
    let M := wengerHalfSize r m t
    let q := 2 ^ r
    sumFinInt M (fun p =>
      (sumFinInt q (fun c => x (wengerPerm F m t c p))) *
      (sumFinInt q (fun c => x (wengerPerm F m t c p)))) =
    sumFinInt M (fun l => x l * sumFinInt q (fun u => sumFinInt q (fun a =>
      x (l ^^^ wengerOffset F m t a u)))) := by
  let M := wengerHalfSize r m t
  let q := 2 ^ r
  have hexp : sumFinInt M (fun p =>
      (sumFinInt q (fun c => x (wengerPerm F m t c p))) *
      (sumFinInt q (fun c => x (wengerPerm F m t c p)))) =
      sumFinInt q (fun c1 => sumFinInt q (fun c2 =>
        sumFinInt M (fun p => x (wengerPerm F m t c1 p) * x (wengerPerm F m t c2 p)))) := by
    have h1 : ∀ p, (sumFinInt q (fun c => x (wengerPerm F m t c p))) *
        (sumFinInt q (fun c => x (wengerPerm F m t c p))) =
        sumFinInt q (fun c1 => sumFinInt q (fun c2 =>
          x (wengerPerm F m t c1 p) * x (wengerPerm F m t c2 p))) := fun p => by
      rw [← sumFinInt_mul_right]
      exact sumFinInt_congr fun c1 _ => (sumFinInt_mul_left ..).symm
    rw [sumFinInt_congr fun p _ => h1 p, sumFinInt_swap]
    exact sumFinInt_congr fun c1 _ => sumFinInt_swap ..
  dsimp only
  rw [hexp]
  have hsub : ∀ c1, c1 < q → ∀ c2, c2 < q →
      sumFinInt M (fun p => x (wengerPerm F m t c1 p) * x (wengerPerm F m t c2 p)) =
      sumFinInt M (fun l => x l * x (l ^^^ wengerOffset F m t (c1 ^^^ c2) (coord r l 0 ^^^ c1))) := by
    intro c1 hc1 c2 hc2
    rw [← sumFinInt_perm (wengerPerm_isPerm F (m := m) (t := t) hc1)
      (fun l => x l * x (l ^^^ wengerOffset F m t (c1 ^^^ c2) (coord r l 0 ^^^ c1)))]
    apply sumFinInt_congr
    intro p _
    congr 2
    have hc0 : coord r (wengerPerm F m t c1 p) 0 ^^^ c1 = coord r p 0 := by
      rw [wengerPerm, coord_xor, coord_wengerOffset F hc1 (coord_lt r p 0) (Nat.zero_le m),
          BinaryField.fpow, F.mul_one c1 hc1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hc0, wengerOffset_xor F ht hc1 hc2 (coord_lt r p 0), wengerPerm, wengerPerm,
        ← Nat.xor_assoc, Nat.xor_assoc p, Nat.xor_self, Nat.xor_zero]
  rw [sumFinInt_congr fun c1 hc1 => sumFinInt_congr fun c2 hc2 => hsub c1 hc1 c2 hc2]
  rw [sumFinInt_swap]
  rw [sumFinInt_congr fun c2 _ => sumFinInt_swap .., sumFinInt_swap]
  apply sumFinInt_congr
  intro l _
  rw [sumFinInt_congr (g := fun c2 => x l * sumFinInt q fun c1 => x (l ^^^ wengerOffset F m t (c1 ^^^ c2) (coord r l 0 ^^^ c1))) fun c2 _ => sumFinInt_mul_left .., sumFinInt_mul_left]
  congr 1
  rw [sumFinInt_swap]
  have hin : ∀ c1, c1 < q →
      sumFinInt q (fun c2 => x (l ^^^ wengerOffset F m t (c1 ^^^ c2) (coord r l 0 ^^^ c1))) =
      sumFinInt q (fun a => x (l ^^^ wengerOffset F m t a (coord r l 0 ^^^ c1))) := by
    intro c1 hc1
    rw [← sumFinInt_xor_perm r c1 hc1 (fun a => x (l ^^^ wengerOffset F m t a (coord r l 0 ^^^ c1)))]
    exact sumFinInt_congr fun c2 _ => by rw [Nat.xor_comm c2 c1]
  rw [sumFinInt_congr hin,
      ← sumFinInt_xor_perm r (coord r l 0) (coord_lt r l 0)
        (fun u => sumFinInt q (fun a => x (l ^^^ wengerOffset F m t a u)))]
  exact sumFinInt_congr fun c1 _ => by rw [Nat.xor_comm c1 (coord r l 0)]

/-- Spectral bound on the line-side operator `Nᵀ` for any vector `x : Nat → Int`. -/
private theorem wenger_Nt_sq_bound {r : Nat} (F : BinaryField r) {m t : Nat} (ht : t ≤ r)
    (x : Nat → Int) :
    let M := wengerHalfSize r m t
    let q := 2 ^ r
    let μ := wengerMu m t
    (M : Int) * sumFinInt M (fun p =>
      (sumFinInt q (fun c => x (wengerPerm F m t c p))) *
      (sumFinInt q (fun c => x (wengerPerm F m t c p)))) ≤
    ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) * (sumFinInt M x) * (sumFinInt M x) +
      (μ : Int) * (q : Int) * (M : Int) * sumFinInt M (fun l => x l * x l) := by
  let M := wengerHalfSize r m t
  let q := 2 ^ r
  let μ := wengerMu m t
  let xhat : Nat → Int := fun w => sumFinInt M (fun l => x l * walsh F m t w l)
  let lam : Nat → Int := fun w =>
    sumFinInt q (fun u => sumFinInt q (fun a => walsh F m t w (wengerOffset F m t a u)))
  have hdiag : (M : Int) * sumFinInt M (fun l => x l * sumFinInt q (fun u => sumFinInt q (fun a =>
      x (l ^^^ wengerOffset F m t a u)))) =
      sumFinInt M (fun w => lam w * (xhat w * xhat w)) := by
    have hrhs : sumFinInt M (fun w => lam w * (xhat w * xhat w)) =
        sumFinInt M (fun l1 => sumFinInt M (fun l2 => x l1 * x l2 *
          sumFinInt q (fun u => sumFinInt q (fun a =>
            sumFinInt M (fun w => walsh F m t w (l1 ^^^ wengerOffset F m t a u) * walsh F m t w l2))))) := by
      have ht1 : ∀ w, lam w * (xhat w * xhat w) =
          sumFinInt M (fun l1 => sumFinInt M (fun l2 => x l1 * x l2 *
            sumFinInt q (fun u => sumFinInt q (fun a =>
              walsh F m t w (l1 ^^^ wengerOffset F m t a u) * walsh F m t w l2)))) := fun w => by
        have hxh : xhat w * xhat w = sumFinInt M (fun l1 => sumFinInt M (fun l2 =>
            (x l1 * walsh F m t w l1) * (x l2 * walsh F m t w l2))) := by
          dsimp only [xhat]
          rw [← sumFinInt_mul_right]
          exact sumFinInt_congr fun l1 _ => (sumFinInt_mul_left ..).symm
        rw [hxh, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro l1 _
        rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro l2 _
        dsimp only [lam]
        rw [← sumFinInt_mul_right, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro u _
        rw [← sumFinInt_mul_right, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro a _
        have hwx : walsh F m t w (l1 ^^^ wengerOffset F m t a u) =
            walsh F m t w l1 * walsh F m t w (wengerOffset F m t a u) := by
          simp only [walsh, wengerDot_xor_right, chiSign_xor]
        rw [hwx]
        simp only [Int.mul_left_comm, Int.mul_comm]
      rw [sumFinInt_congr fun w _ => ht1 w, sumFinInt_swap]
      apply sumFinInt_congr; intro l1 _
      rw [sumFinInt_swap]
      apply sumFinInt_congr; intro l2 _
      rw [sumFinInt_mul_left, sumFinInt_swap]
      congr 1
      exact sumFinInt_congr fun u _ => sumFinInt_swap ..
    rw [hrhs, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro l1 hl1
    rw [Int.mul_left_comm]
    have hinner : sumFinInt q (fun u => sumFinInt q (fun a =>
        sumFinInt M (fun l2 => x l1 * x l2 *
          sumFinInt M (fun w => walsh F m t w (l1 ^^^ wengerOffset F m t a u) * walsh F m t w l2)))) =
        x l1 * ((M : Int) * sumFinInt q (fun u => sumFinInt q (fun a =>
          x (l1 ^^^ wengerOffset F m t a u)))) := by
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
      apply sumFinInt_congr; intro u hu
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
      apply sumFinInt_congr; intro a ha
      have hsh_lt : l1 ^^^ wengerOffset F m t a u < M :=
        Nat.xor_lt_two_pow hl1 (wengerOffset_lt F ha hu)
      rw [sumFinInt_congr (g := fun l2 => if l2 = l1 ^^^ wengerOffset F m t a u then
            x l1 * x (l1 ^^^ wengerOffset F m t a u) * (M : Int) else 0) fun l2 hl2 => by
          rw [walsh_orth F hsh_lt hl2]
          by_cases h : l2 = l1 ^^^ wengerOffset F m t a u
          · subst h; simp only [↓reduceIte]; rfl
          · simp [h, Ne.symm h],
        sumFinInt_single M _ _ hsh_lt]
      simp [Int.mul_assoc, Int.mul_comm]
    symm
    have hl2 : ∀ l2, x l1 * x l2 *
        (sumFinInt q fun u => sumFinInt q fun a => sumFinInt M fun w =>
          walsh F m t w (l1 ^^^ wengerOffset F m t a u) * walsh F m t w l2) =
        sumFinInt q fun u => sumFinInt q fun a =>
          x l1 * x l2 * sumFinInt M fun w =>
            walsh F m t w (l1 ^^^ wengerOffset F m t a u) * walsh F m t w l2 := fun l2 => by
      rw [← sumFinInt_mul_left]
      exact sumFinInt_congr fun u _ => (sumFinInt_mul_left ..).symm
    rw [sumFinInt_congr fun l2 _ => hl2 l2, sumFinInt_swap]
    rw [sumFinInt_congr fun u _ => sumFinInt_swap ..]
    exact hinner
  have hparseval : sumFinInt M (fun w => xhat w * xhat w) =
      (M : Int) * sumFinInt M (fun l => x l * x l) := by
    have h1 : ∀ w, xhat w * xhat w = sumFinInt M (fun l1 => sumFinInt M (fun l2 =>
        x l1 * x l2 * (walsh F m t w l1 * walsh F m t w l2))) := fun w => by
      dsimp only [xhat]
      rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro l1 _
      rw [← sumFinInt_mul_left]
      exact sumFinInt_congr fun l2 _ => by simp [Int.mul_left_comm, Int.mul_comm]
    rw [sumFinInt_congr fun w _ => h1 w, sumFinInt_swap, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro l1 hl1
    rw [sumFinInt_swap]
    rw [sumFinInt_congr (g := fun l2 => if l2 = l1 then x l1 * x l1 * (M : Int) else 0) fun l2 hl2 => by
          rw [sumFinInt_mul_left, walsh_orth F hl1 hl2]
          by_cases h : l2 = l1
          · subst h; simp only [↓reduceIte]; rfl
          · simp [h, Ne.symm h],
        sumFinInt_single M l1 _ hl1, Int.mul_comm]
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hxhat0 : xhat 0 = sumFinInt M x :=
    sumFinInt_congr fun l _ => by simp [walsh, wengerDot_zero_left, chiSign]
  have hbound : sumFinInt M (fun w => lam w * (xhat w * xhat w)) ≤
      ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) * (xhat 0 * xhat 0) +
        (μ : Int) * (q : Int) * sumFinInt M (fun w => xhat w * xhat w) := by
    rw [← sumFinInt_mul_left]
    have hupd := sumFinInt_update (n := M) (k := 0) hMpos
      (((q : Int) * (q : Int)) * (xhat 0 * xhat 0))
      (fun w => (μ : Int) * (q : Int) * (xhat w * xhat w))
    have hle : sumFinInt M (fun w => lam w * (xhat w * xhat w)) ≤
        sumFinInt M (fun w => if w = 0 then (q : Int) * (q : Int) * (xhat 0 * xhat 0)
          else (μ : Int) * (q : Int) * (xhat w * xhat w)) := by
      apply sumFinInt_le
      intro w hw
      have ⟨he0, _, hele⟩ := wenger_walsh_eig_bound F ht hw
      by_cases hw0 : w = 0
      · subst hw0; simp only [↓reduceIte, lam]; rw [he0 rfl]; simp only [q, Int.natCast_pow]; exact Int.le_refl _
      · simp only [hw0, ↓reduceIte]
        have hsq : 0 ≤ xhat w * xhat w := by
          cases Int.le_total 0 (xhat w) with
          | inl h => exact Int.mul_nonneg h h
          | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
        exact Int.mul_le_mul_of_nonneg_right (hele hw0) hsq
    have heq_sum : sumFinInt M (fun w => if w = 0 then (q : Int) * (q : Int) * (xhat 0 * xhat 0)
        else (μ : Int) * (q : Int) * (xhat w * xhat w)) =
        ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) * (xhat 0 * xhat 0) +
        sumFinInt M (fun w => (μ : Int) * (q : Int) * (xhat w * xhat w)) := by
      have hu : (sumFinInt M (fun w => if w = 0 then (q : Int) * (q : Int) * (xhat 0 * xhat 0)
          else (μ : Int) * (q : Int) * (xhat w * xhat w))) + (μ : Int) * (q : Int) * (xhat 0 * xhat 0) =
          sumFinInt M (fun w => (μ : Int) * (q : Int) * (xhat w * xhat w)) + (q : Int) * (q : Int) * (xhat 0 * xhat 0) := hupd
      rw [Int.sub_mul]
      omega
    rw [sumFinInt_mul_left] at heq_sum
    exact Int.le_trans hle (Int.le_of_eq (by
      simpa only [xhat, ← sumFinInt_mul_left] using heq_sum))
  dsimp only
  change (M : Int) * sumFinInt M (fun p => (sumFinInt q (fun c => x (wengerPerm F m t c p))) * (sumFinInt q (fun c => x (wengerPerm F m t c p)))) ≤ _
  rw [wenger_line_quad_eq F ht x, hdiag, ← hxhat0]
  have hp' : (μ : Int) * (q : Int) * (M : Int) * sumFinInt M (fun l => x l * x l) =
      (μ : Int) * (q : Int) * sumFinInt M (fun w => xhat w * xhat w) := by
    rw [hparseval, Int.mul_assoc]
  have h1 : ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) * xhat 0 * xhat 0 =
      ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) * (xhat 0 * xhat 0) := Int.mul_assoc _ _ _
  exact Int.le_trans hbound (Int.le_of_eq (by dsimp only [M, q, μ] at hp' h1 ⊢; rw [← h1, hp']))

/-- Line-side pure-`Nat` Tanner second-moment bound for `wengerNet F m t`. -/
theorem wenger_line_tanner_quad {r : Nat} (F : BinaryField r) {m t : Nat}
    (ht : t ≤ r) (hμ : wengerMu m t ≤ 2 ^ r) (T : Nat → Bool) :
    let M := wengerHalfSize r m t
    let q := 2 ^ r
    let μ := wengerMu m t
    let s := sumFin M (fun l => if T l then 1 else 0)
    M * sumFin M (fun p => codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p *
                           codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p) ≤
      M * (μ * q) * s + (q ^ 2 - μ * q) * s * s := by
  let M := wengerHalfSize r m t
  let q := 2 ^ r
  let μ := wengerMu m t
  let x : Nat → Int := fun l => if T l then 1 else 0
  have hcd : ∀ p, p < M →
      (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int) =
      sumFinInt q (fun c => x (wengerPerm F m t c p)) := by
    intro p hp
    unfold codegFrom
    rw [← sumFinInt_ofNat]
    have hpt : ∀ l, l < M →
        ((if T l && hasEdge M (wengerNet F m t) p l then 1 else 0 : Nat) : Int) =
        sumFinInt q (fun c => if wengerPerm F m t c p = l then x l else 0) := by
      intro l _
      by_cases h : hasEdge M (wengerNet F m t) p l = true
      · rcases (hasEdge_wengerNet_iff F hp).mp h with ⟨c0, hc0, hcl⟩
        rw [h, Bool.and_true]
        rw [sumFinInt_congr (g := fun c => if c = c0 then x l else 0) fun c hc => by
              by_cases hcc : c = c0
              · subst hcc; simp [hcl]
              · have hne : wengerPerm F m t c p ≠ l := fun he => hcc (wengerPerm_inj_shift F hc hc0 (he.trans hcl.symm))
                simp [hcc, hne],
            sumFinInt_single q c0 (x l) hc0]
        by_cases ht' : T l = true <;> simp [x, ht']
      · simp only [Bool.eq_false_iff.mpr h, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero]
        exact (sumFinInt_congr (g := fun _ => 0) fun c hc => by
          have hne : wengerPerm F m t c p ≠ l := fun he => h ((hasEdge_wengerNet_iff F hp).mpr ⟨c, hc, he⟩)
          simp [hne]).trans (sumFinInt_zero _) |>.symm
    rw [sumFinInt_congr hpt, sumFinInt_swap]
    exact sumFinInt_congr fun c hc => by
      have hl := wengerPerm_lt F hc hp
      rw [sumFinInt_congr (g := fun l => if l = wengerPerm F m t c p then x (wengerPerm F m t c p) else 0) fun l _ => by
            by_cases h : l = wengerPerm F m t c p
            · subst h; simp
            · simp [h, Ne.symm h],
          sumFinInt_single M _ _ hl]
  have hnb := wenger_Nt_sq_bound F (m := m) (t := t) ht x
  have hs_eq : sumFinInt M x = (sumFin M (fun l => if T l then 1 else 0) : Int) := by
    rw [← sumFinInt_ofNat]; exact sumFinInt_congr fun l _ => by by_cases h : T l = true <;> simp [x, h]
  have hsq_eq : sumFinInt M (fun l => x l * x l) = (sumFin M (fun l => if T l then 1 else 0) : Int) := by
    rw [← sumFinInt_ofNat]; exact sumFinInt_congr fun l _ => by by_cases h : T l = true <;> simp [x, h]
  have hμq : μ * q ≤ q ^ 2 := by
    rw [show q ^ 2 = q * q by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul_right q hμ
  dsimp only at hnb
  have hnb1 : sumFinInt M (fun p => (sumFinInt q fun c => x (wengerPerm F m t c p)) *
      (sumFinInt q fun c => x (wengerPerm F m t c p))) =
      sumFinInt M (fun p => (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int) *
        (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int)) :=
    sumFinInt_congr fun p hp => by rw [← hcd p hp]
  rw [show wengerHalfSize r m t = M from rfl, show 2 ^ r = q from rfl, show wengerMu m t = μ from rfl, hnb1, hs_eq, hsq_eq] at hnb
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hnb ⊢
  rw [← sumFinInt_ofNat]
  have hsame : sumFinInt M (fun p =>
      ((codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p *
        codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Nat) : Int)) =
      sumFinInt M (fun p =>
        (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int) *
        (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int)) :=
    sumFinInt_congr fun p _ => by simp
  rw [hsame]
  change (M : Int) * sumFinInt M (fun p => (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int) *
      (codegFrom M (fun l p => hasEdge M (wengerNet F m t) p l) T p : Int)) ≤
    (M : Int) * ((μ : Int) * (q : Int)) * (sumFin M fun l => if T l = true then 1 else 0) +
    ((q ^ 2 - μ * q : Nat) : Int) * (sumFin M fun l => if T l = true then 1 else 0) *
      (sumFin M fun l => if T l = true then 1 else 0)
  rw [Int.natCast_sub hμq, show ((q ^ 2 : Nat) : Int) = (q : Int) * (q : Int) by rw [Int.natCast_pow, Int.pow_succ, Int.pow_one], Int.natCast_mul]
  have hr : ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) *
      (sumFin M fun l => if T l = true then 1 else 0) * (sumFin M fun l => if T l = true then 1 else 0) +
      (μ : Int) * (q : Int) * (M : Int) * (sumFin M fun l => if T l = true then 1 else 0) =
      (M : Int) * ((μ : Int) * (q : Int)) * (sumFin M fun l => if T l = true then 1 else 0) +
      ((q : Int) * (q : Int) - (μ : Int) * (q : Int)) * (sumFin M fun l => if T l = true then 1 else 0) *
        (sumFin M fun l => if T l = true then 1 else 0) := by
    rw [Int.add_comm]; congr 1; simp [Int.mul_comm]
  exact Int.le_trans (by simpa only [M, q, μ, Int.natCast_pow] using hnb) (Int.le_of_eq (by
    simpa only [M, q, μ, Int.natCast_pow] using hr))

/-- Point-side pure-`Nat` Tanner second-moment bound for `wengerNet F m t`, obtained from
    `wenger_Nt_sq_bound` via 2-line `Int` Cauchy–Schwarz transpose `‖N u‖⁴ ≤ ‖u‖² ‖Nᵀ N u‖²`. -/
theorem wenger_point_tanner_quad {r : Nat} (F : BinaryField r) {m t : Nat}
    (ht : t ≤ r) (hμ : wengerMu m t ≤ 2 ^ r) (S : Nat → Bool) :
    let M := wengerHalfSize r m t
    let q := 2 ^ r
    let μ := wengerMu m t
    let s := sumFin M (fun p => if S p then 1 else 0)
    M * sumFin M (fun l => codegFrom M (hasEdge M (wengerNet F m t)) S l *
                           codegFrom M (hasEdge M (wengerNet F m t)) S l) ≤
      M * (μ * q) * s + (q ^ 2 - μ * q) * s * s := by
  let M := wengerHalfSize r m t
  let q := 2 ^ r
  let μ := wengerMu m t
  let s := sumFin M (fun p => if S p then 1 else 0)
  let u : Nat → Int := fun p => (M : Int) * (if S p then 1 else 0) - (s : Int)
  let Nu : Nat → Int := fun l => sumFinInt q (fun c => u (wengerPermInv F m t c l))
  let NtNu : Nat → Int := fun p => sumFinInt q (fun c => Nu (wengerPerm F m t c p))
  have hMpos : 0 < (M : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hu_sum : sumFinInt M u = 0 := by
    dsimp only [u]
    rw [sumFinInt_sub, sumFinInt_mul_left, sumFinInt_const]
    have hsi : sumFinInt M (fun p => if S p = true then (1 : Int) else 0) = (s : Int) := by
      rw [← sumFinInt_ofNat]; exact sumFinInt_congr fun p _ => by cases S p <;> rfl
    rw [hsi]; omega
  have hNu_sum : sumFinInt M Nu = 0 := by
    dsimp only [Nu]
    rw [sumFinInt_swap]
    exact (sumFinInt_congr (g := fun _ => 0) fun c hc => by
      have hpinv : IsPerm M (wengerPermInv F m t c) := by
        refine ⟨fun l hl => Nat.xor_lt_two_pow hl (wengerOffset_lt F hc (Nat.xor_lt_two_pow (coord_lt r l 0) hc)),
          fun l1 l2 _ _ h => by have := congrArg (wengerPerm F m t c) h; rwa [wengerPerm_inv_right F hc, wengerPerm_inv_right F hc] at this,
          fun p hp => ⟨wengerPerm F m t c p, wengerPerm_lt F hc hp, wengerPerm_inv_left F hc p⟩⟩
      rw [sumFinInt_perm hpinv u, hu_sum]).trans (sumFinInt_zero _)
  have hnt := wenger_Nt_sq_bound F (m := m) (t := t) ht Nu
  dsimp only at hnt
  rw [hNu_sum] at hnt
  have hnorm_NtNu : sumFinInt M (fun p => NtNu p * NtNu p) ≤
      (μ : Int) * (q : Int) * sumFinInt M (fun l => Nu l * Nu l) := by
    apply Int.le_of_mul_le_mul_left _ hMpos
    simp only [Int.mul_zero, Int.zero_add] at hnt
    exact Int.le_trans hnt (Int.le_of_eq (by dsimp only [M, q, μ, Nu, NtNu]; simp only [Int.natCast_pow, Int.mul_assoc, Int.mul_comm]))
  have hadj : sumFinInt M (fun p => u p * NtNu p) = sumFinInt M (fun l => Nu l * Nu l) := by
    dsimp only [NtNu]
    rw [sumFinInt_congr fun p _ => (sumFinInt_mul_left ..).symm, sumFinInt_swap]
    have hch : ∀ c, c < q →
        sumFinInt M (fun p => u p * Nu (wengerPerm F m t c p)) =
        sumFinInt M (fun l => u (wengerPermInv F m t c l) * Nu l) := by
      intro c hc
      rw [← sumFinInt_perm (wengerPerm_isPerm F (m := m) (t := t) hc)
        (fun l => u (wengerPermInv F m t c l) * Nu l)]
      exact sumFinInt_congr fun p _ => by rw [wengerPerm_inv_left F hc p]
    rw [sumFinInt_congr hch, sumFinInt_swap]
    exact sumFinInt_congr fun l _ => sumFinInt_mul_right ..
  have hcs := int_cauchy_schwarz M u NtNu
  rw [hadj] at hcs
  set_option linter.unusedVariables false in
  have hNu_le : sumFinInt M (fun l => Nu l * Nu l) ≤ (μ : Int) * (q : Int) * sumFinInt M (fun p => u p * u p) := by
    let A := sumFinInt M (fun l => Nu l * Nu l)
    let B := sumFinInt M (fun p => u p * u p)
    have hAnn : 0 ≤ A := sumFinInt_nonneg fun l _ => by
      cases Int.le_total 0 (Nu l) with
      | inl h => exact Int.mul_nonneg h h
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have hBnn : 0 ≤ B := sumFinInt_nonneg fun p _ => by
      cases Int.le_total 0 (u p) with
      | inl h => exact Int.mul_nonneg h h
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    by_cases hA0 : A = 0
    · change A ≤ (μ : Int) * (q : Int) * B
      rw [hA0]; exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hBnn
    · have hApos : 0 < A := by omega
      have hsq : A * A ≤ ((μ : Int) * (q : Int) * B) * A := by
        have h1 : A * A ≤ B * sumFinInt M (fun p => NtNu p * NtNu p) := by
          simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using hcs
        have h2 := Int.mul_le_mul_of_nonneg_left hnorm_NtNu hBnn
        have h3 : B * ((μ : Int) * (q : Int) * A) = ((μ : Int) * (q : Int) * B) * A := by
          rw [Int.mul_left_comm B, ← Int.mul_assoc]
        exact Int.le_trans h1 (h3 ▸ h2)
      exact Int.le_of_mul_le_mul_right hsq hApos
  have hNu_cd : ∀ l, l < M → Nu l = (M : Int) * (codegFrom M (hasEdge M (wengerNet F m t)) S l : Int) - (q : Int) * (s : Int) := by
    intro l hl
    dsimp only [Nu, u]
    rw [sumFinInt_sub, sumFinInt_mul_left, sumFinInt_const]
    congr 2
    symm
    unfold codegFrom
    rw [← sumFinInt_ofNat]
    have hpt : ∀ p, p < M →
        ((if S p && hasEdge M (wengerNet F m t) p l then 1 else 0 : Nat) : Int) =
        sumFinInt q (fun c => if wengerPermInv F m t c l = p then (if S p then 1 else 0) else 0) := by
      intro p hp
      by_cases h : hasEdge M (wengerNet F m t) p l = true
      · rcases (hasEdge_wengerNet_iff F hp).mp h with ⟨c0, hc0, hcl⟩
        have hpi0 : wengerPermInv F m t c0 l = p := by rw [← hcl, wengerPerm_inv_left F hc0 p]
        rw [h, Bool.and_true]
        rw [sumFinInt_congr (g := fun c => if c = c0 then (if S p then (1 : Int) else 0) else 0) fun c hc => by
              by_cases hcc : c = c0
              · subst hcc; simp [hpi0]
              · have hne : wengerPermInv F m t c l ≠ p := fun he => hcc (wengerPerm_inj_shift F (m := m) (t := t) hc hc0 (p := p) (by have h1 := congrArg (wengerPerm F m t c) he; rw [wengerPerm_inv_right F hc l] at h1; exact h1.symm.trans hcl.symm))
                simp [hcc, hne],
            sumFinInt_single q c0 _ hc0]
        by_cases hs' : S p = true <;> simp [hs']
      · simp only [Bool.eq_false_iff.mpr h, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero]
        exact (sumFinInt_congr (g := fun _ => 0) fun c hc => by
          have hne : wengerPermInv F m t c l ≠ p := fun he => h ((hasEdge_wengerNet_iff F hp).mpr ⟨c, hc, by rw [← he, wengerPerm_inv_right F hc l]⟩)
          simp [hne]).trans (sumFinInt_zero _) |>.symm
    rw [sumFinInt_congr hpt, sumFinInt_swap]
    exact sumFinInt_congr fun c hc => by
      have hlt : wengerPermInv F m t c l < M :=
        Nat.xor_lt_two_pow hl (wengerOffset_lt F hc (Nat.xor_lt_two_pow (coord_lt r l 0) hc))
      rw [sumFinInt_congr (g := fun p => if p = wengerPermInv F m t c l then (if S (wengerPermInv F m t c l) then 1 else 0) else 0) fun p _ => by
            by_cases h : p = wengerPermInv F m t c l
            · subst h; simp
            · simp [h, Ne.symm h],
          sumFinInt_single M _ _ hlt]
  let Q := sumFin M (fun l => codegFrom M (hasEdge M (wengerNet F m t)) S l *
                              codegFrom M (hasEdge M (wengerNet F m t)) S l)
  have hsum_cd : sumFin M (codegFrom M (hasEdge M (wengerNet F m t)) S) = s * q := by
    unfold codegFrom
    rw [sumFin_swap, sumFin_congr (g := fun p => if S p = true then q else 0) fun p hp => by
      by_cases hSp : S p = true
      · simp only [hSp, Bool.true_and, ↓reduceIte]; exact wengerNet_leftDeg F hp
      · simp only [hSp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact sumFin_zero M]
    rw [sumFin_congr (g := fun p => (if S p = true then 1 else 0) * q) fun p _ => by by_cases hSp : S p = true <;> simp [hSp],
        sumFin_mul_right]
  have hLHS : sumFinInt M (fun l => Nu l * Nu l) =
      (M : Int) * ((M : Int) * (Q : Int) - (q : Int) * (q : Int) * (s : Int) * (s : Int)) := by
    rw [sumFinInt_congr fun l hl => by rw [hNu_cd l hl, Int.sub_mul, Int.mul_sub, Int.mul_sub]]
    rw [sumFinInt_sub, sumFinInt_sub, sumFinInt_sub]
    have h1 : sumFinInt M (fun l => (M : Int) * (codegFrom M (hasEdge M (wengerNet F m t)) S l : Int) *
        ((M : Int) * (codegFrom M (hasEdge M (wengerNet F m t)) S l : Int))) = (M : Int) * (M : Int) * (Q : Int) := by
      rw [← sumFinInt_ofNat, ← sumFinInt_mul_left]
      exact sumFinInt_congr fun l _ => by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h2 : sumFinInt M (fun l => (M : Int) * (codegFrom M (hasEdge M (wengerNet F m t)) S l : Int) *
        ((q : Int) * (s : Int))) = (M : Int) * ((q : Int) * (q : Int) * (s : Int) * (s : Int)) := by
      rw [sumFinInt_mul_right, sumFinInt_mul_left, sumFinInt_ofNat, hsum_cd]
      simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h3 : sumFinInt M (fun l => (q : Int) * (s : Int) *
        ((M : Int) * (codegFrom M (hasEdge M (wengerNet F m t)) S l : Int))) =
        (M : Int) * ((q : Int) * (q : Int) * (s : Int) * (s : Int)) := by
      rw [sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_ofNat, hsum_cd]
      simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h4 : sumFinInt M (fun _ => (q : Int) * (s : Int) * ((q : Int) * (s : Int))) =
        (M : Int) * ((q : Int) * (q : Int) * (s : Int) * (s : Int)) := by
      rw [sumFinInt_const]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [h1, h2, h3, h4, Int.mul_sub, Int.mul_assoc]
    omega
  have hRHS : sumFinInt M (fun p => u p * u p) =
      (M : Int) * ((M : Int) * (s : Int) - (s : Int) * (s : Int)) := by
    dsimp only [u]
    rw [sumFinInt_congr fun p _ => by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]]
    rw [sumFinInt_sub, sumFinInt_sub, sumFinInt_sub]
    have hsi : sumFinInt M (fun p => if S p = true then (1 : Int) else 0) = (s : Int) := by
      rw [← sumFinInt_ofNat]; exact sumFinInt_congr fun p _ => by cases S p <;> rfl
    have h1 : sumFinInt M (fun p => (M : Int) * (if S p = true then (1 : Int) else 0) *
        ((M : Int) * (if S p = true then (1 : Int) else 0))) = (M : Int) * (M : Int) * (s : Int) := by
      rw [← hsi, ← sumFinInt_mul_left]
      exact sumFinInt_congr fun p _ => by cases S p <;> simp
    have h2 : sumFinInt M (fun p => (M : Int) * (if S p = true then (1 : Int) else 0) * (s : Int)) =
        (M : Int) * ((s : Int) * (s : Int)) := by
      rw [sumFinInt_mul_right, sumFinInt_mul_left, hsi, Int.mul_assoc]
    have h3 : sumFinInt M (fun p => (s : Int) * ((M : Int) * (if S p = true then (1 : Int) else 0))) =
        (M : Int) * ((s : Int) * (s : Int)) := by
      rw [sumFinInt_mul_left, sumFinInt_mul_left, hsi]; simp [Int.mul_left_comm]
    have h4 : sumFinInt M (fun _ => (s : Int) * (s : Int)) = (M : Int) * ((s : Int) * (s : Int)) :=
      sumFinInt_const M _
    rw [h1, h2, h3, h4, Int.mul_sub, Int.mul_assoc]
    omega
  rw [hLHS, hRHS] at hNu_le
  rw [Int.mul_left_comm ((μ : Int) * (q : Int)) (M : Int)] at hNu_le
  have hcancel := Int.le_of_mul_le_mul_left hNu_le hMpos
  have hμq : μ * q ≤ q ^ 2 := by
    rw [show q ^ 2 = q * q by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul_right q hμ
  apply Int.ofNat_le.mp
  have hμq' : ((q ^ 2 - μ * q : Nat) : Int) = (q : Int) * (q : Int) - (μ : Int) * (q : Int) := by
    rw [Int.natCast_sub hμq, Int.natCast_pow, Int.natCast_mul, Int.pow_succ, Int.pow_one]
  change (M : Int) * (Q : Int) ≤ (M : Int) * ((μ : Int) * (q : Int)) * (s : Int) + ((q ^ 2 - μ * q : Nat) : Int) * (s : Int) * (s : Int)
  rw [hμq', Int.sub_mul, Int.sub_mul]
  rw [Int.mul_sub] at hcancel
  have c1 : (μ : Int) * (q : Int) * ((M : Int) * (s : Int)) = (M : Int) * ((μ : Int) * (q : Int)) * (s : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have c2 : (μ : Int) * (q : Int) * ((s : Int) * (s : Int)) = (μ : Int) * (q : Int) * (s : Int) * (s : Int) := by
    simp [Int.mul_assoc]
  omega

/-- **Division-Free Tanner Stray Theorem for `W'_{m,t}(2^r)` (Both Sides):**
    With `M = 2 ^ (r * (m + 1) + t)`, `q = 2 ^ r`, `μ = if t = 0 then m else m + 1` (`μ ≤ q`),
    every Boolean input satisfies:
    - `M * q * s ≤ (k - s) * (μ * M + (q - μ) * s)` for output 1-strays `s` in `[0, M)`,
    - `M * q * zOut ≤ (z - zOut) * (μ * M + (q - μ) * zOut)` for output 0-strays `zOut` in `[M, 2 * M)`. -/
theorem wengerNet_tanner_bound {r : Nat} (F : BinaryField r) {m t : Nat}
    (ht : t ≤ r) (hμ : wengerMu m t ≤ 2 ^ r) (v : Nat → Bool) :
    let M := wengerHalfSize r m t
    let q := 2 ^ r
    let μ := wengerMu m t
    let y := applyCEs (wengerNet F m t) v
    let k := countOnesRange 0 (2 * M) v
    let s := countOnesRange 0 M y
    let z := countZerosRange 0 (2 * M) v
    let zOut := countZerosRange M M y
    M * q * s ≤ (k - s) * (μ * M + (q - μ) * s) ∧
    M * q * zOut ≤ (z - zOut) * (μ * M + (q - μ) * zOut) := by
  let M := wengerHalfSize r m t
  let q := 2 ^ r
  let μ := wengerMu m t
  have hμq : μ * q ≤ q ^ 2 := by
    rw [show q ^ 2 = q * q by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul_right q hμ
  have hqpos : 0 < q := Nat.two_pow_pos r
  have hkeep : pruneBipartite M (fun _ => true) (fun _ => true) (wengerNet F m t) = wengerNet F m t := by
    simp [pruneBipartite]
  have hfactor : ∀ k' s', M * q ^ 2 * s' ≤ (k' - s') * (M * (μ * q) + (q ^ 2 - μ * q) * s') →
      M * q * s' ≤ (k' - s') * (μ * M + (q - μ) * s') := by
    intro k' s' h
    apply Nat.le_of_mul_le_mul_right _ hqpos
    have hl : M * q * s' * q = M * q ^ 2 * s' := by
      simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hr : (k' - s') * (μ * M + (q - μ) * s') * q =
        (k' - s') * (M * (μ * q) + (q ^ 2 - μ * q) * s') := by
      rw [Nat.mul_assoc]
      congr 1
      have h1 : (q - μ) * s' * q = (q * q - μ * q) * s' := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_right_comm q s' q, Nat.mul_right_comm μ s' q, Nat.sub_mul]
      rw [Nat.add_mul, h1, show q ^ 2 = q * q by simp [Nat.pow_succ, Nat.pow_zero]]
      simp only [Nat.mul_assoc, Nat.mul_comm]
    rwa [hl, hr]
  constructor
  · have hb := tanner_induced_stray_bound (d := q) (dA := q) (sig2Sq := μ * q)
      (keepA := fun _ => true) (keepB := fun _ => true) hμq (wengerNet_bipartite F m t)
      (wenger_point_tanner_quad F ht hμ)
      (fun p hp _ => Nat.le_of_eq (wengerNet_leftDeg F hp).symm) v
    dsimp only at hb
    rw [hkeep] at hb
    have hk_eq : sumFin M (fun a => if (true && v a) = true then 1 else 0) +
        sumFin M (fun b => if (true && v (M + b)) = true then 1 else 0) = countOnesRange 0 (2 * M) v := by
      have hs := countOnesRange_add 0 M M v
      rw [show M + M = 2 * M by omega] at hs
      rw [hs]; unfold countOnesRange
      congr 1
      · exact sumFin_congr fun a _ => by simp
      · exact sumFin_congr fun b _ => by simp
    have hs_eq0 : sumFin M (fun a => if (true && applyCEs (wengerNet F m t) v a) = true then 1 else 0) =
        countOnesRange 0 M (applyCEs (wengerNet F m t) v) :=
      sumFin_congr fun a _ => by simp
    rw [hk_eq, hs_eq0] at hb
    exact hfactor _ _ hb
  · let net := wengerNet F m t
    have hbip := wengerNet_bipartite F m t
    let v' : Nat → Bool := fun w => !v (flipHalf M w)
    have hkeepD : pruneBipartite M (fun _ => true) (fun _ => true) (dualBipNet M net) = dualBipNet M net := by
      simp [pruneBipartite]
    have htD : ∀ T : Nat → Bool,
        let s := sumFin M (fun a => if T a then 1 else 0)
        M * sumFin M (fun b => codegFrom M (hasEdge M (dualBipNet M net)) T b *
                               codegFrom M (hasEdge M (dualBipNet M net)) T b) ≤
          M * (μ * q) * s + (q ^ 2 - μ * q) * s * s := by
      intro T
      dsimp only
      have hcd : ∀ p, p < M →
          codegFrom M (hasEdge M (dualBipNet M net)) T p =
          codegFrom M (fun l p => hasEdge M net p l) T p := fun p hp =>
        sumFin_congr fun l hl => by rw [hasEdge_dualBipNet hp hl hbip]
      rw [sumFin_congr (g := fun p => codegFrom M (fun l p => hasEdge M net p l) T p * codegFrom M (fun l p => hasEdge M net p l) T p) fun p hp => by rw [hcd p hp]]
      exact wenger_line_tanner_quad F ht hμ T
    have hdegD : ∀ l, l < M → true = true →
        q ≤ sumFin M (fun p => if true && hasEdge M (dualBipNet M net) l p then 1 else 0) := by
      intro l hl _
      rw [sumFin_congr (g := fun p => if hasEdge M net p l = true then 1 else 0) fun p hp => by
        rw [Bool.true_and, hasEdge_dualBipNet hp hl hbip]]
      exact Nat.le_of_eq (wengerNet_rightDeg F hl).symm
    have hb := tanner_induced_stray_bound (d := q) (dA := q) (sig2Sq := μ * q)
      (keepA := fun _ => true) (keepB := fun _ => true) hμq (dualBipNet_bipartite hbip) htD hdegD v'
    dsimp only at hb
    rw [hkeepD] at hb
    have hk_eq : sumFin M (fun a => if (true && v' a) = true then 1 else 0) +
        sumFin M (fun b => if (true && v' (M + b)) = true then 1 else 0) = countZerosRange 0 (2 * M) v := by
      have hs := countZerosRange_add 0 M M v
      rw [show M + M = 2 * M by omega, Nat.zero_add] at hs
      rw [hs, Nat.add_comm]
      congr 1
      · exact sumFin_congr fun a ha => by
          simp only [Bool.true_and, v', flipHalf, show ¬ (M + a < M) by omega, show M + a < 2 * M by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add]
          by_cases h : v a = true <;> simp [h]
      · exact sumFin_congr fun b hb => by
          simp only [Bool.true_and, v', flipHalf, hb, ↓reduceIte]
          by_cases h : v (M + b) = true <;> simp [h]
    have hs_eq : sumFin M (fun a => if (true && applyCEs (dualBipNet M net) v' a) = true then 1 else 0) =
        countZerosRange M M (applyCEs net v) := by
      apply sumFin_congr
      intro a ha
      have hd := applyCEs_dualBipNet hbip v (M + a)
      have hfm : flipHalf M (M + a) = a := by unfold flipHalf; simp [show ¬ (M + a < M) by omega, show M + a < 2 * M by omega]
      rw [hfm] at hd
      simp only [Bool.true_and]
      change (if applyCEs (dualBipNet M net) v' a = true then 1 else 0) = _
      rw [hd]
      cases applyCEs net v (M + a) <;> rfl
    rw [hk_eq, hs_eq] at hb
    exact hfactor _ _ hb

/-- Division-free Tanner stray curve ceiling function `max { s ≤ k : M * q * s ≤ (k - s) * (μ * M + (q - μ) * s) }`. -/
def wengerStrayAux (q μ M k : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if M * q * (s + 1) ≤ (k - (s + 1)) * (μ * M + (q - μ) * (s + 1)) then s + 1
             else wengerStrayAux q μ M k s

def wengerStrayBound (q μ M k : Nat) : Nat :=
  wengerStrayAux q μ M k k

private theorem le_wengerStrayAux {q μ M k s n : Nat} (hsn : s ≤ n)
    (hsat : M * q * s ≤ (k - s) * (μ * M + (q - μ) * s)) :
    s ≤ wengerStrayAux q μ M k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [wengerStrayAux]
    split
    · omega
    · rename_i hfail
      have hne : s ≠ n + 1 := fun h => hfail (h ▸ hsat)
      exact ih (by omega)

/-- Complete `IsCertifiedHalver` theorem for the explicit `W'_{m,t}(2^r)` bitwise XOR network. -/
theorem wengerNet_certified {r : Nat} (F : BinaryField r) {m t : Nat}
    (ht : t ≤ r) (hμ : wengerMu m t ≤ 2 ^ r) :
    IsCertifiedHalver (wengerHalfSize r m t) (2 ^ r)
      (wengerStrayBound (2 ^ r) (wengerMu m t)) (wengerNet F m t) := by
  refine ⟨wengerNet_matchingFirst F ht, Nat.le_of_eq (wengerNet_length F m t), ?_⟩
  intro v k _
  have ⟨h1, h2⟩ := wengerNet_tanner_bound F ht hμ v
  let M := wengerHalfSize r m t
  let y := applyCEs (wengerNet F m t) v
  constructor
  · intro hvk
    have hsle : countOnesRange 0 M y ≤ k := by
      have htot := countOnesRange_applyCEs (isBipartiteNet_inRange (wengerNet_bipartite F m t)) v
      have hsp := countOnesRange_add 0 M M y
      rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp
      have ht' : countOnesRange 0 (2 * M) y ≤ k := htot ▸ hvk
      omega
    exact le_wengerStrayAux hsle (Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega)))
  · intro hvk
    have hzle : countZerosRange M M y ≤ k := by
      have htot := countZerosRange_applyCEs (isBipartiteNet_inRange (wengerNet_bipartite F m t)) v
      have hsp := countZerosRange_add 0 M M y
      rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp
      have ht' : countZerosRange 0 (2 * M) y ≤ k := htot ▸ hvk
      omega
    exact le_wengerStrayAux hzle (Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega)))

/-- Direct `C₄`-freeness of `W'_{1,t}(2^r)` (including all power-of-2 affine planes `AG(2, 2^r)`). -/
theorem wenger1_c4free {r : Nat} (F : BinaryField r) {t : Nat} :
    IsC4Free (wengerHalfSize r 1 t) (hasEdge (wengerHalfSize r 1 t) (wengerNet F 1 t)) := by
  let M := wengerHalfSize r 1 t
  intro p1 p2 hp1 hp2 hne
  by_cases hcommon : ∃ l0, l0 < M ∧
      hasEdge M (wengerNet F 1 t) p1 l0 = true ∧ hasEdge M (wengerNet F 1 t) p2 l0 = true
  · rcases hcommon with ⟨l0, hl0, he1, he2⟩
    rcases (hasEdge_wengerNet_iff F hp1).mp he1 with ⟨c1, hc1, hl0_1⟩
    rcases (hasEdge_wengerNet_iff F hp2).mp he2 with ⟨c2, hc2, hl0_2⟩
    have hunique : ∀ l, l < M →
        hasEdge M (wengerNet F 1 t) p1 l = true → hasEdge M (wengerNet F 1 t) p2 l = true → l = l0 := by
      intro l _ h1 h2
      rcases (hasEdge_wengerNet_iff F hp1).mp h1 with ⟨d1, hd1, hl_1⟩
      rcases (hasEdge_wengerNet_iff F hp2).mp h2 with ⟨d2, hd2, hl_2⟩
      let x1 := coord r p1 0
      let x2 := coord r p2 0
      have hx1 : x1 < 2 ^ r := coord_lt r p1 0
      have hx2 : x2 < 2 ^ r := coord_lt r p2 0
      have hc0_a : x1 ^^^ c1 = x2 ^^^ c2 := by
        have := congrArg (fun z => coord r z 0) (hl0_1.trans hl0_2.symm)
        simpa [x1, x2, wengerPerm, coord_xor, coord_wengerOffset F hc1 hx1 (Nat.zero_le 1),
          coord_wengerOffset F hc2 hx2 (Nat.zero_le 1), BinaryField.fpow, F.mul_one _ hc1, F.mul_one _ hc2] using this
      have hc0_b : x1 ^^^ d1 = x2 ^^^ d2 := by
        have := congrArg (fun z => coord r z 0) (hl_1.trans hl_2.symm)
        simpa [x1, x2, wengerPerm, coord_xor, coord_wengerOffset F hd1 hx1 (Nat.zero_le 1),
          coord_wengerOffset F hd2 hx2 (Nat.zero_le 1), BinaryField.fpow, F.mul_one _ hd1, F.mul_one _ hd2] using this
      have hcd : c1 ^^^ d1 = c2 ^^^ d2 := by
        apply Nat.eq_of_testBit_eq; intro i
        have ha := congrArg (fun z => z.testBit i) hc0_a
        have hb := congrArg (fun z => z.testBit i) hc0_b
        simp only [Nat.testBit_xor] at ha hb ⊢
        revert ha hb
        cases x1.testBit i <;> cases x2.testBit i <;> cases c1.testBit i <;> cases c2.testBit i <;>
          cases d1.testBit i <;> cases d2.testBit i <;> decide
      by_cases hx12 : x1 = x2
      · have hce : c1 = c2 := by
          have := congrArg (x1 ^^^ ·) hc0_a
          rw [← hx12] at this
          simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
        have hp_eq : p1 = p2 := by
          have := congrArg (wengerPermInv F 1 t c1) (hl0_1.trans (hce ▸ hl0_2.symm))
          rwa [wengerPerm_inv_left F hc1 p1, wengerPerm_inv_left F hc1 p2] at this
        exact absurd hp_eq hne
      · have hc1_a : coord r p1 1 ^^^ F.mul c1 x1 = coord r p2 1 ^^^ F.mul c2 x2 := by
          have := congrArg (fun z => coord r z 1) (hl0_1.trans hl0_2.symm)
          simpa [x1, x2, wengerPerm, coord_xor, coord_wengerOffset F hc1 hx1 (Nat.le_refl 1),
            coord_wengerOffset F hc2 hx2 (Nat.le_refl 1), BinaryField.fpow, F.one_mul hx1, F.one_mul hx2] using this
        have hc1_b : coord r p1 1 ^^^ F.mul d1 x1 = coord r p2 1 ^^^ F.mul d2 x2 := by
          have := congrArg (fun z => coord r z 1) (hl_1.trans hl_2.symm)
          simpa [x1, x2, wengerPerm, coord_xor, coord_wengerOffset F hd1 hx1 (Nat.le_refl 1),
            coord_wengerOffset F hd2 hx2 (Nat.le_refl 1), BinaryField.fpow, F.one_mul hx1, F.one_mul hx2] using this
        have hmul_eq : F.mul (c1 ^^^ d1) x1 = F.mul (c2 ^^^ d2) x2 := by
          rw [F.mul_xor_right hc1 hd1 hx1, F.mul_xor_right hc2 hd2 hx2]
          apply Nat.eq_of_testBit_eq; intro i
          have ha := congrArg (fun z => z.testBit i) hc1_a
          have hb := congrArg (fun z => z.testBit i) hc1_b
          simp only [Nat.testBit_xor] at ha hb ⊢
          revert ha hb
          cases (coord r p1 1).testBit i <;> cases (coord r p2 1).testBit i <;>
            cases (F.mul c1 x1).testBit i <;> cases (F.mul c2 x2).testBit i <;>
            cases (F.mul d1 x1).testBit i <;> cases (F.mul d2 x2).testBit i <;> decide
        rw [← hcd] at hmul_eq
        have hzero : F.mul (c1 ^^^ d1) (x1 ^^^ x2) = 0 := by
          rw [F.mul_xor_left _ _ _ (Nat.xor_lt_two_pow hc1 hd1) hx1 hx2, hmul_eq, Nat.xor_self]
        rcases (F.mul_eq_zero_iff (Nat.xor_lt_two_pow hc1 hd1) (Nat.xor_lt_two_pow hx1 hx2)).mp hzero with hz1 | hz2
        · have hd1c1 : d1 = c1 := by
            apply Nat.eq_of_testBit_eq; intro i
            have := congrArg (fun z => z.testBit i) hz1
            simp only [Nat.testBit_xor, Nat.zero_testBit] at this
            revert this; cases c1.testBit i <;> cases d1.testBit i <;> decide
          rw [← hl_1, hd1c1, hl0_1]
        · exact absurd (by
            apply Nat.eq_of_testBit_eq; intro i
            have := congrArg (fun z => z.testBit i) hz2
            simp only [Nat.testBit_xor, Nat.zero_testBit] at this
            revert this; cases x1.testBit i <;> cases x2.testBit i <;> decide) hx12
    have hle : sumFin M (fun l => if hasEdge M (wengerNet F 1 t) p1 l && hasEdge M (wengerNet F 1 t) p2 l then 1 else 0) ≤
        sumFin M (fun l => if l = l0 then 1 else 0) :=
      sumFin_le fun l hl => by
        by_cases h : (hasEdge M (wengerNet F 1 t) p1 l && hasEdge M (wengerNet F 1 t) p2 l) = true
        · simp only [Bool.and_eq_true] at h
          rw [hunique l hl h.1 h.2]; simp only [ite_true]; split <;> omega
        · simp only [h]; exact Nat.zero_le _
    rwa [sumFin_single M l0 1 hl0] at hle
  · rw [sumFin_congr (g := fun _ => 0) fun l hl => by
          by_cases h : (hasEdge M (wengerNet F 1 t) p1 l && hasEdge M (wengerNet F 1 t) p2 l) = true
          · simp only [Bool.and_eq_true] at h
            exact absurd ⟨l, hl, h.1, h.2⟩ hcommon
          · rw [Bool.eq_false_iff.mpr h]; rfl,
        sumFin_zero]
    exact Nat.zero_le 1

/-! #### Flagship Concrete Power-of-2 Instantiations (`GF(4)`, `GF(8)`, `GF(16)`) -/

/-- `AG(2, 4)` halver: 32 wires (`m = 16`), depth `4` (`64` CEs), `σ₂² ≤ 4`, `C₄`-free. -/
theorem ag2_4_halver_certified :
    IsCertifiedHalver 16 4 (wengerStrayBound 4 1) (affinePlaneNet gf4) ∧
    (affinePlaneNet gf4).length = 64 ∧
    IsC4Free 16 (hasEdge 16 (affinePlaneNet gf4)) :=
  ⟨wengerNet_certified gf4 (m := 1) (t := 0) (by omega) (by decide),
   wengerNet_length gf4 1 0, wenger1_c4free gf4 (t := 0)⟩

/-- `AG(2, 8)` halver: 128 wires (`m = 64`), depth `8` (`512` CEs), `σ₂² ≤ 8`, `C₄`-free. -/
theorem ag2_8_halver_certified :
    IsCertifiedHalver 64 8 (wengerStrayBound 8 1) (affinePlaneNet gf8) ∧
    (affinePlaneNet gf8).length = 512 ∧
    IsC4Free 64 (hasEdge 64 (affinePlaneNet gf8)) :=
  ⟨wengerNet_certified gf8 (m := 1) (t := 0) (by omega) (by decide),
   wengerNet_length gf8 1 0, wenger1_c4free gf8 (t := 0)⟩

/-- Super-Ramanujan Wenger `W'_2(4)` halver: 128 wires (`m = 64`), depth `4` (`256` CEs), `σ₂² ≤ 8`. -/
theorem wenger_W2_4_certified :
    IsCertifiedHalver 64 4 (wengerStrayBound 4 2) (wengerNet gf4 2 0) ∧
    (wengerNet gf4 2 0).length = 256 :=
  ⟨wengerNet_certified gf4 (m := 2) (t := 0) (by omega) (by decide), wengerNet_length gf4 2 0⟩

/-- Super-Ramanujan Wenger `W'_2(8)` halver: 1024 wires (`m = 512`), depth `8` (`4096` CEs), `σ₂² ≤ 16`. -/
theorem wenger_W2_8_certified :
    IsCertifiedHalver 512 8 (wengerStrayBound 8 2) (wengerNet gf8 2 0) ∧
    (wengerNet gf8 2 0).length = 4096 :=
  ⟨wengerNet_certified gf8 (m := 2) (t := 0) (by omega) (by decide), wengerNet_length gf8 2 0⟩

/-- Super-Ramanujan projected Wenger `W'_{2,1}(8)` halver: 2048 wires (`m = 1024`), depth `8` (`8192` CEs), `σ₂² ≤ 24`. -/
theorem wenger_W2_1_8_certified :
    IsCertifiedHalver 1024 8 (wengerStrayBound 8 3) (wengerNet gf8 2 1) ∧
    (wengerNet gf8 2 1).length = 8192 :=
  ⟨wengerNet_certified gf8 (m := 2) (t := 1) (by omega) (by decide), wengerNet_length gf8 2 1⟩

/-- `AG(2, 16)` halver: 512 wires (`m = 256`), depth `16` (`4096` CEs), `σ₂² ≤ 16`, `C₄`-free. -/
theorem ag2_16_halver_certified :
    IsCertifiedHalver 256 16 (wengerStrayBound 16 1) (affinePlaneNet gf16) ∧
    (affinePlaneNet gf16).length = 4096 ∧
    IsC4Free 256 (hasEdge 256 (affinePlaneNet gf16)) :=
  ⟨wengerNet_certified gf16 (m := 1) (t := 0) (by omega) (by decide),
   wengerNet_length gf16 1 0, wenger1_c4free gf16 (t := 0)⟩

/-- Super-Ramanujan Wenger `W'_2(16)` halver: 8192 wires (`m = 4096`), depth `16` (`65536` CEs), `σ₂² ≤ 32`. -/
theorem wenger_W2_16_certified :
    IsCertifiedHalver 4096 16 (wengerStrayBound 16 2) (wengerNet gf16 2 0) ∧
    (wengerNet gf16 2 0).length = 65536 :=
  ⟨wengerNet_certified gf16 (m := 2) (t := 0) (by omega) (by decide), wengerNet_length gf16 2 0⟩

/-! ### Part 5: Pure-`Nat` Factorials, Binomial Coefficients, and Entropy Power Bounds -/

/-- Factorial `n!` in pure `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient `C(n, k)` in pure `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Falling factorial `n * (n - 1) * ⋯ * (n - k + 1)` in pure `Nat`. -/
def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fallFact (n - 1) k

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz : ∀ a b, a < b → choose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha => intro b hb; cases b with | zero => omega | succ b => simp [choose, iha b (by omega), iha (b + 1) (by omega)]
    simp [choose, ih, hz n (n + 1) (Nat.lt_succ_self n)]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [choose, ih (show n < k by omega), ih (show n < k + 1 by omega)]

theorem fallFact_eq_zero_of_lt {n k : Nat} (h : n < k) : fallFact n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => simp [fallFact]
    | succ n => simp [fallFact, ih (show n < k by omega)]

theorem fallFact_step_right (n k : Nat) :
    fallFact n (k + 1) = fallFact n k * (n - k) := by
  induction k generalizing n with
  | zero => simp [fallFact]
  | succ k ih =>
    cases n with
    | zero => simp [fallFact]
    | succ n =>
      rw [fallFact, Nat.add_sub_cancel, ih n, fallFact, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, Nat.mul_assoc]

theorem fallFact_pascal (n t s : Nat) (hs : s ≤ n) (ht : t ≤ n + 1) :
    t * fallFact (t - 1) s + (n + 1 - t) * fallFact t s = (n + 1 - s) * fallFact t s := by
  have h1 : t * fallFact (t - 1) s = fallFact t (s + 1) := rfl
  rw [h1, fallFact_step_right]
  by_cases hst : s ≤ t
  · rw [Nat.mul_comm (fallFact t s) (t - s), ← Nat.add_mul,
        show t - s + (n + 1 - t) = n + 1 - s by omega]
  · rw [fallFact_eq_zero_of_lt (by omega : t < s)]; simp

theorem fallFact_eq_choose_mul_fact (n k : Nat) :
    fallFact n k = choose n k * fact k := by
  induction n generalizing k with
  | zero => cases k <;> simp [fallFact, choose, fact]
  | succ n ih =>
    cases k with
    | zero => simp [fallFact, choose, fact]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [choose, fact, Nat.add_mul]
      have hstep : (n + 1) * fallFact n k = (k + 1) * fallFact n k + (n - k) * fallFact n k := by
        by_cases hkn : k ≤ n
        · rw [← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]
        · rw [fallFact_eq_zero_of_lt (by omega : n < k)]; simp
      have hl : fallFact (n + 1) (k + 1) = (n + 1) * fallFact n k := rfl
      have htail : (n - k) * fallFact n k = choose n (k + 1) * fact (k + 1) := by
        rw [Nat.mul_comm (n - k), ← fallFact_step_right, h2]
      rw [hl, hstep, htail, h1]
      simp only [fact, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem fallFact_mul_fact_sub {n k : Nat} (hk : k ≤ n) :
    fallFact n k * fact (n - k) = fact n := by
  induction k generalizing n with
  | zero => simp [fallFact]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [fallFact, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, Nat.mul_assoc, ih (show k ≤ n by omega), fact]

theorem choose_mul_fact_mul_fact {n k : Nat} (hk : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  rw [← fallFact_eq_choose_mul_fact, fallFact_mul_fact_sub hk]

theorem choose_pos {n k : Nat} (hk : k ≤ n) : 0 < choose n k := by
  have h := choose_mul_fact_mul_fact hk
  have hp := fact_pos n
  by_cases hc : choose n k = 0
  · rw [hc] at h; simp at h; omega
  · omega

theorem choose_succ_identity (n k : Nat) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := fallFact_eq_choose_mul_fact n (k + 1)
  rw [fallFact_step_right, fallFact_eq_choose_mul_fact n k, fact] at h1
  apply Nat.eq_of_mul_eq_mul_right (fact_pos k)
  calc
    (k + 1) * choose n (k + 1) * fact k = choose n (k + 1) * ((k + 1) * fact k) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    _ = choose n k * fact k * (n - k) := h1.symm
    _ = (n - k) * choose n k * fact k := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Pure-`Nat` binomial theorem. -/
theorem binom_theorem (a b n : Nat) :
    (a + b) ^ n = sumFin (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k)) := by
  induction n with
  | zero => simp [sumFin, choose]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, ← sumFin_mul_right, ← sumFin_mul_right]
    have ha : sumFin (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k) * a) =
        sumFin (n + 2) (fun k => match k with | 0 => 0 | j + 1 => choose n j * a ^ (j + 1) * b ^ (n - j)) := by
      have haux : ∀ m, sumFin m (fun k => choose n k * a ^ k * b ^ (n - k) * a) =
          sumFin (m + 1) (fun k => match k with | 0 => 0 | j + 1 => choose n j * a ^ (j + 1) * b ^ (n - j)) := by
        intro m
        induction m with
        | zero => simp [sumFin]
        | succ m ihm =>
          simp only [sumFin, ihm]
          congr 1
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact haux (n + 1)
    have hb : sumFin (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k) * b) =
        sumFin (n + 2) (fun k => choose n k * a ^ k * b ^ (n + 1 - k)) := by
      have htop : sumFin (n + 2) (fun k => choose n k * a ^ k * b ^ (n + 1 - k)) =
          sumFin (n + 1) (fun k => choose n k * a ^ k * b ^ (n + 1 - k)) := by
        rw [sumFin, choose_eq_zero_of_lt (Nat.lt_succ_self n)]
        simp
      rw [htop]
      apply sumFin_congr
      intro k hk
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
    rw [ha, hb, ← sumFin_add]
    apply sumFin_congr
    intro k _
    cases k with
    | zero => simp [choose]
    | succ j => simp only [choose, Nat.succ_sub_succ_eq_sub, Nat.add_mul]

/-- Pure-`Nat` binary-entropy upper bound on `choose n k` (2-line binomial theorem corollary). -/
theorem choose_entropy_upper (n k : Nat) (hk : k ≤ n) :
    choose n k * k ^ k * (n - k) ^ (n - k) ≤ n ^ n := by
  have h := binom_theorem k (n - k) n
  rw [Nat.add_sub_cancel' hk] at h
  rw [h]
  exact sumFin_le_of_eq_zero_outside (by omega : k < n + 1)
    (fun j => choose n j * k ^ j * (n - k) ^ (n - j))

/-- Pure-`Nat` binary-entropy lower bound on `choose n k` (maximum term of the binomial sum). -/
theorem choose_entropy_lower (n k : Nat) (hk : k ≤ n) :
    n ^ n ≤ (n + 1) * choose n k * k ^ k * (n - k) ^ (n - k) := by
  let term : Nat → Nat := fun j => choose n j * k ^ j * (n - k) ^ (n - j)
  have hup : ∀ j, j < k → term j ≤ term (j + 1) := by
    intro j hj
    dsimp only [term]
    rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.pow_succ (n - k), Nat.pow_succ k]
    have hc := choose_succ_identity n j
    have hmul : (j + 1) * (choose n j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) ≤
        (j + 1) * (choose n (j + 1) * (k ^ j * k) * (n - k) ^ (n - (j + 1))) := by
      have hl : (j + 1) * (choose n j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) =
          ((j + 1) * (n - k)) * (choose n j * k ^ j * (n - k) ^ (n - (j + 1))) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hr : (j + 1) * (choose n (j + 1) * (k ^ j * k) * (n - k) ^ (n - (j + 1))) =
          ((n - j) * k) * (choose n j * k ^ j * (n - k) ^ (n - (j + 1))) := by
        have : (j + 1) * choose n (j + 1) = (n - j) * choose n j := hc
        calc
          _ = ((j + 1) * choose n (j + 1)) * k * k ^ j * (n - k) ^ (n - (j + 1)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = ((n - j) * choose n j) * k * k ^ j * (n - k) ^ (n - (j + 1)) := by rw [this]
          _ = _ := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hl, hr]
      apply Nat.mul_le_mul_right
      have hcmp : (j + 1) * (n - k) ≤ (n - j) * k := by
        have e1 : (j + 1) * (n - k) + (j + 1) * k = (j + 1) * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hk]
        have e2 : (n - j) * k + j * k = n * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have : (j + 1) * k = j * k + k := Nat.succ_mul j k
        have hjk : (j + 1) * n ≤ n * k := by
          rw [Nat.mul_comm n k]; exact Nat.mul_le_mul_right n hj
        omega
      exact hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hdn : ∀ j, k ≤ j → j < n → term (j + 1) ≤ term j := by
    intro j hkj hjn
    dsimp only [term]
    rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.pow_succ (n - k), Nat.pow_succ k]
    have hc := choose_succ_identity n j
    have hmul : (j + 1) * (choose n (j + 1) * (k ^ j * k) * (n - k) ^ (n - (j + 1))) ≤
        (j + 1) * (choose n j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) := by
      have hl : (j + 1) * (choose n (j + 1) * (k ^ j * k) * (n - k) ^ (n - (j + 1))) =
          ((n - j) * k) * (choose n j * k ^ j * (n - k) ^ (n - (j + 1))) := by
        calc
          _ = ((j + 1) * choose n (j + 1)) * k * k ^ j * (n - k) ^ (n - (j + 1)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = ((n - j) * choose n j) * k * k ^ j * (n - k) ^ (n - (j + 1)) := by rw [hc]
          _ = _ := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hr : (j + 1) * (choose n j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) =
          ((j + 1) * (n - k)) * (choose n j * k ^ j * (n - k) ^ (n - (j + 1))) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hl, hr]
      apply Nat.mul_le_mul_right
      have e1 : (j + 1) * (n - k) + (j + 1) * k = (j + 1) * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hk]
      have e2 : (n - j) * k + j * k = n * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hnk : n * k ≤ j * n := by
        rw [Nat.mul_comm n k]; exact Nat.mul_le_mul_right n hkj
      have e3 : (j + 1) * k = j * k + k := Nat.succ_mul j k
      have e4 : (j + 1) * n = j * n + n := Nat.succ_mul j n
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hmax : ∀ j, j ≤ n → term j ≤ term k := by
    intro j hj
    by_cases hjk : j ≤ k
    · obtain ⟨d, hd⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
      have hinc : ∀ d, j + d ≤ k → term j ≤ term (j + d) := by
        intro d
        induction d with
        | zero => intro _; exact Nat.le_refl _
        | succ d ih => intro hle; exact Nat.le_trans (ih (by omega)) (hup (j + d) (by omega))
      rw [hd]; exact hinc d (by omega)
    · obtain ⟨d, hd⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
      have hdec : ∀ d, k + d ≤ n → term (k + d) ≤ term k := by
        intro d
        induction d with
        | zero => intro _; exact Nat.le_refl _
        | succ d ih => intro hle; exact Nat.le_trans (hdn (k + d) (by omega) (by omega)) (ih (by omega))
      rw [hd]; exact hdec d (by omega)
  have hb := binom_theorem k (n - k) n
  rw [Nat.add_sub_cancel' hk] at hb
  rw [hb]
  calc
    sumFin (n + 1) term ≤ sumFin (n + 1) (fun _ => term k) := sumFin_le fun j hj => hmax j (by omega)
    _ = (n + 1) * term k := sumFin_const (n + 1) (term k)
    _ = (n + 1) * choose n k * k ^ k * (n - k) ^ (n - k) := by simp [term, Nat.mul_assoc]

theorem two_pow_pred_le_fact : ∀ k, 1 ≤ k → 2 ^ (k - 1) ≤ fact k
  | 0, h => by omega
  | 1, _ => Nat.le_refl 1
  | k + 2, _ => by
    have ih := two_pow_pred_le_fact (k + 1) (by omega)
    have ih' : 2 ^ k ≤ fact (k + 1) := by simpa only [Nat.add_sub_cancel] using ih
    rw [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ 2 k, show fact (k + 2) = (k + 2) * fact (k + 1) from rfl, Nat.mul_comm (2 ^ k) 2]
    exact Nat.mul_le_mul (by omega) ih'

theorem fallFact_le_pow (n k : Nat) : fallFact n k ≤ n ^ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [fallFact, Nat.pow_succ]
    rw [Nat.mul_comm (n ^ k) n]
    exact Nat.mul_le_mul_left n (Nat.le_trans (ih (n - 1)) (Nat.pow_le_pow_left (Nat.sub_le n 1) k))

theorem succ_pow_le_three_mul_pow (s : Nat) : (s + 1) ^ s ≤ 3 * s ^ s := by
  rw [Nat.add_comm, binom_theorem]
  have h2pos : 0 < 2 ^ s := Nat.two_pow_pos s
  apply Nat.le_of_mul_le_mul_left _ h2pos
  rw [← sumFin_mul_left]
  have hterm : ∀ k, k < s + 1 →
      2 ^ s * (choose s k * 1 ^ k * s ^ (s - k)) ≤
      (if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) * s ^ s := by
    intro k hk
    rw [Nat.one_pow, Nat.mul_one]
    by_cases hk0 : k = 0
    · subst hk0; simp [choose]
    · simp only [hk0, ↓reduceIte]
      have hfpos : 0 < fact k := fact_pos k
      apply Nat.le_of_mul_le_mul_right _ hfpos
      have hff : choose s k * fact k ≤ s ^ k := by
        rw [← fallFact_eq_choose_mul_fact]; exact fallFact_le_pow s k
      have h2k : 2 ^ s = 2 ^ (s + 1 - k) * 2 ^ (k - 1) := by
        rw [← Nat.pow_add, show s + 1 - k + (k - 1) = s by omega]
      calc
        2 ^ s * (choose s k * s ^ (s - k)) * fact k
            = 2 ^ s * ((choose s k * fact k) * s ^ (s - k)) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ s * (s ^ k * s ^ (s - k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hff)
        _ = 2 ^ s * s ^ s := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        _ = 2 ^ (s + 1 - k) * s ^ s * 2 ^ (k - 1) := by rw [h2k]; simp [Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ (s + 1 - k) * s ^ s * fact k := Nat.mul_le_mul_left _ (two_pow_pred_le_fact k (by omega))
  refine Nat.le_trans (sumFin_le hterm) ?_
  rw [sumFin_mul_right]
  have hgeom : ∀ n, sumFin (n + 1) (fun k => if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) ≤ 3 * 2 ^ n := by
    intro n
    have hshift : sumFin (n + 1) (fun k => if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) =
        2 ^ n + sumFin n (fun j => 2 ^ (n - j)) := by
      clear hterm
      have haux : ∀ m, m ≤ n →
          sumFin (m + 1) (fun k => if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) =
          2 ^ n + sumFin m (fun j => 2 ^ (n - j)) := by
        intro m hm
        induction m with
        | zero => simp [sumFin]
        | succ m ihm =>
          have h1 : sumFin (m + 2) (fun k => if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) =
              sumFin (m + 1) (fun k => if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) + 2 ^ (n - m) := by
            rw [sumFin]; simp [show n + 1 - (m + 1) = n - m by omega]
          rw [h1, ihm (by omega), sumFin, Nat.add_assoc]
      exact haux n (Nat.le_refl n)
    have hpowsum : ∀ m, sumFin m (fun j => 2 ^ (m - j)) + 2 = 2 ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp [sumFin]
      | succ m ihm =>
        rw [show sumFin (m + 1) (fun j => 2 ^ (m + 1 - j)) =
            sumFin m (fun j => 2 * 2 ^ (m - j)) + 2 by
          rw [sumFin, show m + 1 - m = 1 by omega, Nat.pow_one]
          congr 1
          exact sumFin_congr fun j hj => by rw [show m + 1 - j = (m - j) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
        rw [sumFin_mul_left, Nat.pow_succ]
        omega
    have := hpowsum n
    rw [Nat.pow_succ] at this
    omega
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right (s ^ s) (by rw [Nat.mul_comm (2 ^ s) 3]; exact hgeom s)

/-- Stirling-free pure-`Nat` bound `s ^ s ≤ 3 ^ s * s!`. -/
theorem pow_self_le_three_pow_mul_fact (s : Nat) : s ^ s ≤ 3 ^ s * fact s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ (s + 1), Nat.pow_succ 3, fact]
    calc
      (s + 1) ^ s * (s + 1) ≤ (3 * s ^ s) * (s + 1) := Nat.mul_le_mul_right _ (succ_pow_le_three_mul_pow s)
      _ ≤ (3 * (3 ^ s * fact s)) * (s + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
      _ = 3 ^ s * 3 * ((s + 1) * fact s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Classic pure-`Nat` binomial bound `C(m, s) * s ^ s ≤ (3 * m) ^ s`. -/
theorem choose_mul_pow_le (m s : Nat) : choose m s * s ^ s ≤ (3 * m) ^ s := by
  apply Nat.le_of_mul_le_mul_right _ (fact_pos s)
  have hff : choose m s * fact s ≤ m ^ s := by
    rw [← fallFact_eq_choose_mul_fact]; exact fallFact_le_pow m s
  calc
    choose m s * s ^ s * fact s = (choose m s * fact s) * s ^ s := by simp [Nat.mul_right_comm]
    _ ≤ m ^ s * (3 ^ s * fact s) := Nat.mul_le_mul hff (pow_self_le_three_pow_mul_fact s)
    _ = (3 * m) ^ s * fact s := by rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_comm (m ^ s) (3 ^ s)]

/-- Falling-factorial ratio monotonicity: for `t ≤ m`, `C(t, s) * m ^ s ≤ C(m, s) * t ^ s`. -/
theorem choose_ratio_le_pow (m t s : Nat) (ht : t ≤ m) :
    choose t s * m ^ s ≤ choose m s * t ^ s := by
  apply Nat.le_of_mul_le_mul_right _ (fact_pos s)
  rw [Nat.mul_right_comm (choose t s), Nat.mul_right_comm (choose m s),
      ← fallFact_eq_choose_mul_fact, ← fallFact_eq_choose_mul_fact]
  induction s with
  | zero => simp [fallFact]
  | succ s ih =>
    rw [fallFact_step_right t s, fallFact_step_right m s, Nat.pow_succ m, Nat.pow_succ t]
    have hstep : (t - s) * m ≤ (m - s) * t := by
      by_cases hst : s ≤ t
      · have e1 : (t - s) * m + s * m = t * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hst]
        have e2 : (m - s) * t + s * t = m * t := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have e3 : s * t ≤ s * m := Nat.mul_le_mul_left s ht
        rw [Nat.mul_comm t m] at e1
        omega
      · rw [show t - s = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
    calc
      fallFact t s * (t - s) * (m ^ s * m) = (fallFact t s * m ^ s) * ((t - s) * m) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (fallFact m s * t ^ s) * ((m - s) * t) := Nat.mul_le_mul ih hstep
      _ = fallFact m s * (m - s) * (t ^ s * t) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-! ### Part 6: Finite Enumeration of Bijections, Subsets, and Tuples -/

private def allBijs : List Nat → List Nat → List (List (Nat × Nat))
  | [], _ => [[]]
  | x :: xs, cod => cod.flatMap fun y => (allBijs xs (cod.erase y)).map ((x, y) :: ·)

private def allSubsets : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (allSubsets xs k).map (x :: ·) ++ allSubsets xs (k + 1)

private def allTuples {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | r + 1 => xs.flatMap fun x => (allTuples xs r).map (x :: ·)

private theorem length_flatMap_eq_const {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (List.mem_cons_self ..),
        ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem nodup_erase {a : Nat} {xs : List Nat} (h : xs.Nodup) : (xs.erase a).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    rw [List.erase_cons]
    cases hbeq : (x == a)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩
    · simp only [↓reduceIte]; exact h.2

private theorem length_erase_of_mem {a : Nat} {xs : List Nat} (hm : a ∈ xs) :
    (xs.erase a).length + 1 = xs.length := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; rw [beq_self_eq_true]; simp only [↓reduceIte, List.length_cons]
    · simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact absurd rfl hxa
      · have := ih hmem; omega

private theorem filter_erase_len {a : Nat} {xs : List Nat} (hnd : xs.Nodup) (hm : a ∈ xs) (P : Nat → Bool) :
    ((xs.erase a).filter P).length + (if P a then 1 else 0) = (xs.filter P).length := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rw [List.erase_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa; rw [beq_self_eq_true]; simp only [↓reduceIte]; cases P x <;> simp
    · simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact absurd rfl hxa
      · have := ih hnd.2 hmem
        cases P x <;> simp <;> omega

private theorem allBijs_length (dom cod : List Nat) (hd : dom.Nodup) (hc : cod.Nodup)
    (hlen : dom.length = cod.length) : (allBijs dom cod).length = fact dom.length := by
  induction dom generalizing cod with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.nodup_cons] at hd
    simp only [allBijs]
    rw [length_flatMap_eq_const cod _ (fact xs.length) fun y hy => by
      rw [List.length_map, ih (cod.erase y) hd.2 (nodup_erase hc) (by have := length_erase_of_mem hy; simp at hlen; omega)]]
    rw [← hlen, List.length_cons, fact]

private theorem allBijs_count_mapsInto (dom cod : List Nat) (hd : dom.Nodup) (hc : cod.Nodup)
    (hlen : dom.length = cod.length) (S T : Nat → Bool) :
    ((allBijs dom cod).filter fun b => b.all fun p => !S p.1 || T p.2).length =
      fallFact (cod.filter T).length (dom.filter S).length *
        fact (dom.length - (dom.filter S).length) := by
  induction dom generalizing cod with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.nodup_cons] at hd
    simp only [allBijs, List.filter_flatMap]
    have hsum : ∀ (ys : List Nat), (ys.flatMap fun y =>
        ((allBijs xs (cod.erase y)).filter (fun b => (!S x || T y) && b.all fun p => !S p.1 || T p.2)).map ((x, y) :: ·)).length =
        (ys.map fun y =>
          if (!S x || T y) then
            ((allBijs xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length
          else 0).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons, ihy]
        congr 1
        cases (!S x || T y) <;> simp
    have hfmap : (cod.flatMap fun y =>
        List.filter (fun b => List.all b fun p => !S p.1 || T p.2)
          (List.map (fun t => (x, y) :: t) (allBijs xs (cod.erase y)))).length =
        (cod.map fun y =>
          if (!S x || T y) then
            ((allBijs xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length
          else 0).sum := by
      have := hsum cod
      simpa [List.filter_map, Function.comp_def, List.all_cons] using this
    rw [hfmap]
    let s := (xs.filter S).length
    let t := (cod.filter T).length
    have hsplit_sum : ∀ (ys : List Nat) (vT vF : Nat),
        (∀ y ∈ ys, T y = true → (if (!S x || T y) then
          ((allBijs xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length else 0) = vT) →
        (∀ y ∈ ys, T y = false → (if (!S x || T y) then
          ((allBijs xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length else 0) = vF) →
        (ys.map fun y =>
          if (!S x || T y) then
            ((allBijs xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length
          else 0).sum =
        (ys.filter T).length * vT + (ys.length - (ys.filter T).length) * vF := by
      intro ys vT vF hT hF
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        have hlen_f : (ys.filter T).length ≤ ys.length := List.length_filter_le T ys
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        have hrec := ihy (fun z hz => hT z (List.mem_cons_of_mem _ hz)) (fun z hz => hF z (List.mem_cons_of_mem _ hz))
        cases hTy : T y with
        | false =>
          have hfy := hF y (List.mem_cons_self ..) hTy
          rw [hTy] at hfy; rw [hfy, hrec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show ys.length + 1 - (ys.filter T).length = (ys.length - (ys.filter T).length) + 1 by omega,
              Nat.succ_mul]
          omega
        | true =>
          have hty := hT y (List.mem_cons_self ..) hTy
          rw [hTy] at hty; rw [hty, hrec]
          simp only [↓reduceIte, List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.succ_mul]
          omega
    cases hSx : S x
    · have hsp := hsplit_sum cod (fallFact (t - 1) s * fact (xs.length - s)) (fallFact t s * fact (xs.length - s))
      rw [hSx] at hsp
      rw [hsp]
      · simp only [List.filter_cons, hSx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [← hlen, List.length_cons, show xs.length + 1 - s = (xs.length - s) + 1 by
              have := List.length_filter_le S xs; omega,
            fact, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
        have hfp := fallFact_pascal xs.length t s (List.length_filter_le S xs)
          (by have := List.length_filter_le T cod; simp only [List.length_cons] at hlen; omega)
        rw [hfp, show xs.length + 1 - s = (xs.length - s) + 1 by
              have := List.length_filter_le S xs; omega]
        simp [Nat.mul_left_comm, Nat.mul_comm]; rfl
      · intro y hy hTy
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        rw [ih (cod.erase y) hd.2 (nodup_erase hc) (by have := length_erase_of_mem hy; simp at hlen; omega)]
        have hfe := filter_erase_len hc hy T
        simp only [hTy, ↓reduceIte] at hfe
        have : (List.filter T (cod.erase y)).length = t - 1 := by dsimp only [t]; omega
        rw [this]
      · intro y hy hTy
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        rw [ih (cod.erase y) hd.2 (nodup_erase hc) (by have := length_erase_of_mem hy; simp at hlen; omega)]
        have hfe := filter_erase_len hc hy T
        simp only [hTy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfe
        rw [hfe]
    · have hsp := hsplit_sum cod (fallFact (t - 1) s * fact (xs.length - s)) 0
      rw [hSx] at hsp
      rw [hsp]
      · simp only [List.filter_cons, hSx, ↓reduceIte, List.length_cons, Nat.succ_sub_succ_eq_sub,
          Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]
        rfl
      · intro y hy hTy
        simp only [hTy, Bool.or_true, ↓reduceIte]
        rw [ih (cod.erase y) hd.2 (nodup_erase hc) (by have := length_erase_of_mem hy; simp at hlen; omega)]
        have hfe := filter_erase_len hc hy T
        simp only [hTy, ↓reduceIte] at hfe
        have : (List.filter T (cod.erase y)).length = t - 1 := by dsimp only [t]; omega
        rw [this]
      · intro y _ hTy
        simp [hTy]

private theorem allBijs_count_mapsRev {m : Nat} (S T : Nat → Bool)
    (hs : (List.filter S (List.range m)).length ≤ (List.filter T (List.range m)).length) :
    ((allBijs (List.range m) (List.range m)).filter fun b => b.all fun p => !S p.2 || T p.1).length =
      fallFact (List.filter T (List.range m)).length (List.filter S (List.range m)).length *
        fact (m - (List.filter S (List.range m)).length) := by
  have hcontra : (fun b : List (Nat × Nat) => b.all fun p => !S p.2 || T p.1) =
      (fun b : List (Nat × Nat) => b.all fun p => !(!T p.1) || (!S p.2)) := by
    funext b; congr 1; funext p; cases S p.2 <;> cases T p.1 <;> rfl
  rw [hcontra, allBijs_count_mapsInto (List.range m) (List.range m) List.nodup_range List.nodup_range rfl (fun x => !T x) (fun x => !S x)]
  have hcomp : ∀ P : Nat → Bool, (List.filter (fun x => !P x) (List.range m)).length +
      (List.filter P (List.range m)).length = m := by
    intro P
    have haux : ∀ xs : List Nat, (xs.filter fun x => !P x).length + (xs.filter P).length = xs.length := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [List.filter_cons]; cases P x <;> simp <;> omega
    simpa using haux (List.range m)
  have h1 := hcomp S
  have h2 := hcomp T
  rw [List.length_range]
  let s := (List.filter S (List.range m)).length
  let t := (List.filter T (List.range m)).length
  have hts : t - s ≤ m - s := by omega
  apply Nat.eq_of_mul_eq_mul_right (fact_pos (t - s))
  rw [show (List.filter (fun x => !S x) (List.range m)).length = m - s by omega,
      show (List.filter (fun x => !T x) (List.range m)).length = m - t by omega,
      show m - (m - t) = t by omega]
  calc
    fallFact (m - s) (m - t) * fact t * fact (t - s)
        = (fallFact (m - s) (m - t) * fact (t - s)) * fact t := by simp [Nat.mul_right_comm]
    _ = fact (m - s) * fact t := by
        rw [show t - s = (m - s) - (m - t) by omega, fallFact_mul_fact_sub (by omega)]
    _ = fact t * fact (m - s) := Nat.mul_comm _ _
    _ = (fallFact t s * fact (t - s)) * fact (m - s) := by rw [fallFact_mul_fact_sub hs]
    _ = fallFact t s * fact (m - s) * fact (t - s) := by simp [Nat.mul_right_comm]

private theorem allSubsets_length (xs : List Nat) (k : Nat) :
    (allSubsets xs k).length = choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [allSubsets, ih k, ih (k + 1), choose]

private theorem allSubsets_mem_sub {xs ys : List Nat} {k : Nat} (h : ys ∈ allSubsets xs k) :
    ∀ x ∈ ys, x ∈ xs := by
  induction xs generalizing ys k with
  | nil =>
    cases k with
    | zero => simp [allSubsets] at h; subst h; intro _ hx; cases hx
    | succ _ => simp [allSubsets] at h
  | cons a xs ih =>
    cases k with
    | zero => simp [allSubsets] at h; subst h; intro _ hx; cases hx
    | succ k =>
      simp only [allSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hys
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih hzs x hmem)
      · intro x hx; exact List.mem_cons_of_mem _ (ih hys x hx)

private theorem allSubsets_complete (xs : List Nat) (hnd : xs.Nodup) (P : Nat → Bool) :
    ∃ ys ∈ allSubsets xs (xs.filter P).length, ∀ x ∈ xs, (x ∈ ys ↔ P x = true) := by
  induction xs with
  | nil => exact ⟨[], List.mem_cons_self .., fun _ h => by cases h⟩
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨ys, hys, hiff⟩
    rw [List.filter_cons]
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ys, ?_, fun x hx => ?_⟩
      · cases hlen : (xs.filter P).length
        · rw [hlen] at hys; simp only [allSubsets] at hys ⊢; exact hys
        · rw [hlen] at hys; exact List.mem_append_right _ hys
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨fun hm => absurd (allSubsets_mem_sub hys x hm) hnd.1, fun h => by rw [hPa] at h; cases h⟩
        · exact hiff x hmem
    · simp only [↓reduceIte, List.length_cons, allSubsets]
      refine ⟨a :: ys, List.mem_append_left _ (List.mem_map.mpr ⟨ys, hys, rfl⟩), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [hPa]
      · simp only [List.mem_cons, hiff x hmem]
        exact ⟨fun h => h.elim (fun e => absurd (e ▸ hmem) hnd.1) id, Or.inr⟩

private theorem allTuples_length {α : Type} (xs : List α) (r : Nat) :
    (allTuples xs r).length = xs.length ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [allTuples]
    rw [length_flatMap_eq_const xs _ (xs.length ^ r) fun _ _ => by rw [List.length_map, ih],
        Nat.pow_succ, Nat.mul_comm]

private theorem allTuples_mem {α : Type} {xs : List α} {r : Nat} {t : List α}
    (h : t ∈ allTuples xs r) : t.length = r ∧ ∀ x ∈ t, x ∈ xs := by
  induction r generalizing t with
  | zero => simp [allTuples] at h; subst h; simp
  | succ r ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨x, hx, rest, hrest, rfl⟩
    have ⟨hl, hm⟩ := ih hrest
    exact ⟨by simp [hl], fun y hy => (List.mem_cons.mp hy).elim (· ▸ hx) (hm y)⟩

private theorem allTuples_filter_all {α : Type} (xs : List α) (r : Nat) (p : α → Bool) :
    ((allTuples xs r).filter fun t => t.all p).length = (xs.filter p).length ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [allTuples, List.filter_flatMap]
    have haux : ∀ (ys : List α),
        (ys.flatMap fun x => List.filter (fun t => List.all t p)
          (List.map (fun rest => x :: rest) (allTuples xs r))).length =
        (ys.filter p).length * (xs.filter p).length ^ r := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.length_append, List.filter_cons, ihy]
        rw [List.filter_map, List.length_map]
        cases hpy : p y
        · simp only [Function.comp_def, List.all_cons, hpy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [show (List.filter (fun _ => false) (allTuples xs r)).length = 0 by simp, Nat.zero_add]
        · simp only [Function.comp_def, List.all_cons, hpy, Bool.true_and, ↓reduceIte, List.length_cons, ih, Nat.succ_mul]
          exact Nat.add_comm _ _
    rw [haux xs, Nat.pow_succ, Nat.mul_comm]

private theorem filter_any_le_sum {α β : Type} (xs : List α) (ys : List β) (bad : α → β → Bool) :
    (xs.filter fun x => ys.any fun y => bad x y).length ≤
      (ys.map fun y => (xs.filter fun x => bad x y).length).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    have hor : ∀ (l : List α) (p q : α → Bool),
        (l.filter fun x => p x || q x).length ≤ (l.filter p).length + (l.filter q).length := by
      intro l p q
      induction l with
      | nil => exact Nat.le_refl 0
      | cons a l ihl => simp only [List.filter_cons]; cases p a <;> cases q a <;> simp <;> omega
    exact Nat.le_trans (hor xs (fun x => bad x y) (fun x => ys.any fun y' => bad x y'))
      (Nat.add_le_add_left ih _)

private theorem sum_map_le_const {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem exists_of_filter_lt {α : Type} {xs : List α} {bad : α → Bool}
    (h : (xs.filter bad).length < xs.length) : ∃ x ∈ xs, bad x = false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons] at h
    cases hx : bad x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · simp only [hx, ↓reduceIte, List.length_cons] at h
      rcases ih (by omega) with ⟨y, hy, hby⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hby⟩

private def bijLookup : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, i => if a = i then b else bijLookup rest i

private theorem allBijs_perm (dom cod : List Nat) (hd : dom.Nodup) (hc : cod.Nodup)
    (hlen : dom.length = cod.length) {b : List (Nat × Nat)} (hb : b ∈ allBijs dom cod) :
    (∀ i ∈ dom, (i, bijLookup b i) ∈ b ∧ bijLookup b i ∈ cod) ∧
    (∀ p ∈ b, p.1 ∈ dom ∧ p.2 ∈ cod ∧ bijLookup b p.1 = p.2) ∧
    (∀ i j, i ∈ dom → j ∈ dom → bijLookup b i = bijLookup b j → i = j) := by
  induction dom generalizing cod b with
  | nil =>
    simp [allBijs] at hb; subst hb
    refine ⟨?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ h _ _; cases h
  | cons x xs ih =>
    simp only [List.nodup_cons] at hd
    simp only [allBijs, List.mem_flatMap, List.mem_map] at hb
    rcases hb with ⟨y, hy, rest, hrest, rfl⟩
    have ⟨h1, h2, h3⟩ := ih (cod.erase y) hd.2 (nodup_erase hc)
      (by have := length_erase_of_mem hy; simp at hlen; omega) hrest
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact ⟨by simp [bijLookup], by simpa [bijLookup] using hy⟩
      · have hne : x ≠ i := fun e => hd.1 (e ▸ hmem)
        have ⟨hm1, hm2⟩ := h1 i hmem
        exact ⟨List.mem_cons_of_mem _ (by simpa [bijLookup, hne] using hm1),
          by simpa [bijLookup, hne] using List.mem_of_mem_erase hm2⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨List.mem_cons_self .., hy, by simp [bijLookup]⟩
      · have ⟨hm1, hm2, hm3⟩ := h2 p hmem
        have hne : x ≠ p.1 := fun e => hd.1 (e ▸ hm1)
        exact ⟨List.mem_cons_of_mem _ hm1, List.mem_of_mem_erase hm2, by simpa [bijLookup, hne] using hm3⟩
    · intro i j hi hj heq
      rcases List.mem_cons.mp hi with rfl | him <;> rcases List.mem_cons.mp hj with rfl | hjm
      · rfl
      · have hne : i ≠ j := fun e => hd.1 (e ▸ hjm)
        simp only [bijLookup, ↓reduceIte, hne] at heq
        have hyin : y ∈ cod.erase y := heq ▸ (h1 j hjm).2
        exact absurd hyin (nodup_erase_getElem_aux hc hy)
      · have hne : j ≠ i := fun e => hd.1 (e ▸ him)
        simp only [bijLookup, ↓reduceIte, hne] at heq
        have hyin : y ∈ cod.erase y := heq.symm ▸ (h1 i him).2
        exact absurd hyin (nodup_erase_getElem_aux hc hy)
      · have hni : x ≠ i := fun e => hd.1 (e ▸ him)
        have hnj : x ≠ j := fun e => hd.1 (e ▸ hjm)
        simp only [bijLookup, hni, hnj, ↓reduceIte] at heq
        exact h3 i j him hjm heq
where
  nodup_erase_getElem_aux {a : Nat} {l : List Nat} (hnd : l.Nodup) : a ∈ l → a ∉ l.erase a := by
    induction l with
    | nil => intro h; cases h
    | cons z zs ih =>
      simp only [List.nodup_cons] at hnd
      intro hm
      rw [List.erase_cons]
      by_cases hza : z = a
      · subst hza; simpa using hnd.1
      · simp only [beq_eq_false_iff_ne.mpr hza, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
        exact ⟨Ne.symm hza, ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hza))⟩

private theorem filter_range_length (m : Nat) (P : Nat → Bool) :
    (List.filter P (List.range m)).length = sumFin m (fun i => if P i then 1 else 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append, ih, sumFin]
    cases P m <;> simp

private theorem allSubsets_nodup {xs ys : List Nat} {k : Nat} (hnd : xs.Nodup) (h : ys ∈ allSubsets xs k) :
    ys.Nodup := by
  induction xs generalizing ys k with
  | nil =>
    cases k with
    | zero => simp [allSubsets] at h; subst h; exact List.nodup_nil
    | succ _ => simp [allSubsets] at h
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    cases k with
    | zero => simp [allSubsets] at h; subst h; exact List.nodup_nil
    | succ k =>
      simp only [allSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hys
      · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (allSubsets_mem_sub hzs a hm), ih hnd.2 hzs⟩
      · exact ih hnd.2 hys

private theorem allSubsets_mem_len {xs ys : List Nat} {k : Nat} (h : ys ∈ allSubsets xs k) :
    ys.length = k := by
  induction xs generalizing ys k with
  | nil =>
    cases k with
    | zero => simp [allSubsets] at h; subst h; rfl
    | succ _ => simp [allSubsets] at h
  | cons a xs ih =>
    cases k with
    | zero => simp [allSubsets] at h; subst h; rfl
    | succ k =>
      simp only [allSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hys
      · simp [ih hzs]
      · exact ih hys

private theorem filter_range_mem_len {m : Nat} {ys : List Nat}
    (hnd : ys.Nodup) (hsub : ∀ x ∈ ys, x < m) :
    (List.filter (fun x => ys.contains x) (List.range m)).length = ys.length := by
  have haux : ∀ (xs : List Nat), xs.Nodup → (∀ y ∈ ys, y ∈ xs) →
      (xs.filter fun x => ys.contains x).length = ys.length := by
    induction ys with
    | nil => intro xs _ _; simp
    | cons y ys ih =>
      intro xs hxs hinc
      simp only [List.nodup_cons] at hnd
      have hyx : y ∈ xs := hinc y (List.mem_cons_self ..)
      have hfe := filter_erase_len hxs hyx (fun x => (y :: ys).contains x)
      have hsame : (xs.erase y).filter (fun x => (y :: ys).contains x) =
          (xs.erase y).filter (fun x => ys.contains x) := by
        apply List.filter_congr
        intro x hx
        have hxy : x ≠ y := by
          intro h; rw [h] at hx
          exact allBijs_perm.nodup_erase_getElem_aux hxs hyx hx
        rw [List.contains_cons, beq_eq_false_iff_ne.mpr hxy, Bool.false_or]
      have hinc' : ∀ z ∈ ys, z ∈ xs.erase y := by
        intro z hz
        have hzy : z ≠ y := fun e => hnd.1 (e ▸ hz)
        exact List.mem_erase_of_ne hzy |>.mpr (hinc z (List.mem_cons_of_mem _ hz))
      rw [hsame, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) (xs.erase y) (nodup_erase hxs) hinc'] at hfe
      simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte, List.length_cons] at hfe ⊢
      exact hfe.symm
  exact haux (List.range m) List.nodup_range fun y hy => List.mem_range.mpr (hsub y hy)

/-! ### Part 7: Pure-`Nat` Unconditional All-`m` Matching-First Halver Existence -/

/-- Helper computing the largest witness neighborhood size `t = k - s` (`1 ≤ k ≤ m`) violating
    `sb k ≥ s` (returns `0` if none exists). -/
def maxBadTAux (sb : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if sb (k + 1) < s then (k + 1) - s else maxBadTAux sb s k

/-- Largest `t = k - s` over `k ≤ m` where `sb k < s`. -/
def maxBadT (m : Nat) (sb : Nat → Nat) (s : Nat) : Nat :=
  maxBadTAux sb s m

private theorem maxBadTAux_spec (sb : Nat → Nat) (s : Nat) :
    ∀ n, maxBadTAux sb s n ≤ n - s ∧ ∀ k, 1 ≤ k → k ≤ n → sb k < s → k - s ≤ maxBadTAux sb s n := by
  intro n
  induction n with
  | zero => exact ⟨by simp [maxBadTAux], fun _ h1 h2 => by omega⟩
  | succ n ih =>
    simp only [maxBadTAux]
    split
    · exact ⟨Nat.le_refl _, fun k _ hk _ => by omega⟩
    · refine ⟨by omega, fun k h1 hk hlt => ?_⟩
      by_cases hkn : k = n + 1
      · subst hkn; contradiction
      · exact ih.2 k h1 (by omega) hlt

/-- Exact union-bound summand (scaled by `(m!)^(d - 1)`) for one stray level `s` with cap `t`. -/
def pinskerTerm (m d s t : Nat) : Nat :=
  if s ≤ t ∧ s + t ≤ m then
    choose m t * choose t s * (fallFact t s * fact (m - s)) ^ (d - 1)
  else 0

/-- Exact lossless finite union-bound predicate matching `Sym(m)^(d - 1)` with matching `0 = id`. -/
def PinskerExactCond (m d : Nat) (sBound : Nat → Nat → Nat) : Prop :=
  2 * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) < (fact m) ^ (d - 1)

/-- Clean per-`s` pure-`Nat` binomial union-bound predicate implying `PinskerExactCond`. -/
def PinskerBinomCond (m d : Nat) (sBound : Nat → Nat → Nat) : Prop :=
  ∀ s, 1 ≤ s → s ≤ m →
    let t := maxBadT m (sBound m) s
    s ≤ t → s + t ≤ m →
      m * choose m t * (choose t s) ^ d < (choose m s) ^ (d - 1)

/-- Pure-`Nat` hybrid binomial / binary-entropy power predicate implying `PinskerBinomCond`. -/
def PinskerEntropyCond (m d : Nat) (sBound : Nat → Nat → Nat) : Prop :=
  ∀ s, 1 ≤ s → s ≤ m →
    let t := maxBadT m (sBound m) s
    s ≤ t → s + t ≤ m →
      m * choose m t * (choose t s) ^ d < (choose m s) ^ (d - 1) ∨
      m * (m + 1) ^ (d - 1) * t ^ ((d - 1) * t) * (m - s) ^ ((d - 1) * (m - s)) <
        s ^ s * (t - s) ^ (d * (t - s)) * (m - t) ^ (m - t) * m ^ ((d - 2) * m)

private def netOfTuple (m : Nat) (tup : List (List (Nat × Nat))) : List (Nat × Nat) :=
  matchingLayer m id ++ tup.flatMap fun b => matchingLayer m (bijLookup b)

/-- **Exact Finite Matching-First Pinsker Existence Theorem (Pure `Nat`, Zero Slack):**
    Whenever `PinskerExactCond m d sBound` holds (`m ≥ 1, d ≥ 1`), there exists a matching-first
    bipartite network `net` of exact size `d * m` (first matching `id`) satisfying
    `IsCertifiedHalver m d sBound net`. -/
theorem exists_pinsker_halver_exact_nat (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerExactCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  have _ := hm
  let rng := List.range m
  let bijs := allBijs rng rng
  let r := d - 1
  let tups := allTuples bijs r
  have hbijs_len : bijs.length = fact m := by
    simpa [bijs, rng] using allBijs_length rng rng List.nodup_range List.nodup_range rfl
  have htups_len : tups.length = (fact m) ^ r := by
    rw [allTuples_length, hbijs_len]
  let pairLists (s : Nat) : List (List Nat × List Nat) :=
    let t := maxBadT m (sBound m) s
    if s ≤ t ∧ s + t ≤ m then
      (allSubsets rng t).flatMap fun ts => (allSubsets ts s).map fun ss => (ss, ts)
    else []
  let allPairs : List (List Nat × List Nat) :=
    (List.range m).flatMap fun i => pairLists (i + 1)
  let badLeft (tup : List (List (Nat × Nat))) (pr : List Nat × List Nat) : Bool :=
    tup.all fun b => b.all fun p => !pr.1.contains p.1 || pr.2.contains p.2
  let badRight (tup : List (List (Nat × Nat))) (pr : List Nat × List Nat) : Bool :=
    tup.all fun b => b.all fun p => !pr.1.contains p.2 || pr.2.contains p.1
  let isBad (tup : List (List (Nat × Nat))) : Bool :=
    allPairs.any (badLeft tup) || allPairs.any (badRight tup)
  have hor_len : ∀ p q : List (List (Nat × Nat)) → Bool,
      (tups.filter fun x => p x || q x).length ≤ (tups.filter p).length + (tups.filter q).length := by
    intro p q
    induction tups with
    | nil => exact Nat.le_refl 0
    | cons a l ihl => simp only [List.filter_cons]; cases p a <;> cases q a <;> simp <;> omega
  have hpair_count : ∀ (isRev : Bool),
      (allPairs.map fun pr => (tups.filter fun tup => if isRev then badRight tup pr else badLeft tup pr).length).sum ≤
        sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) := by
    intro isRev
    have haux : ∀ k, k ≤ m →
        (((List.range k).flatMap fun i => pairLists (i + 1)).map fun pr =>
          (tups.filter fun tup => if isRev then badRight tup pr else badLeft tup pr).length).sum ≤
        sumFin k (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) := by
      intro k hk
      induction k with
      | zero => simp [sumFin]
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_append, List.sum_append, sumFin]
        apply Nat.add_le_add (ih (by omega))
        let s := k + 1
        let t := maxBadT m (sBound m) s
        simp only [pairLists, pinskerTerm]
        by_cases hst : s ≤ t ∧ s + t ≤ m
        · simp only [s, t, hst, and_self, ↓reduceIte]
          have hplen : ((allSubsets rng t).flatMap fun ts => (allSubsets ts s).map fun ss => (ss, ts)).length =
              choose m t * choose t s := by
            rw [length_flatMap_eq_const _ _ (choose t s) fun ts hts => by
              rw [List.length_map, allSubsets_length, allSubsets_mem_len hts],
              allSubsets_length, List.length_range]
          rw [← hplen]
          apply sum_map_le_const
          intro pr hpr
          simp only [List.mem_flatMap, List.mem_map] at hpr
          rcases hpr with ⟨ts, hts, ss, hss, rfl⟩
          have hts_nd : ts.Nodup := allSubsets_nodup List.nodup_range hts
          have hss_nd : ss.Nodup := allSubsets_nodup hts_nd hss
          have hts_sub : ∀ x ∈ ts, x < m := fun x hx => List.mem_range.mp (allSubsets_mem_sub hts x hx)
          have hss_sub : ∀ x ∈ ss, x < m := fun x hx => hts_sub x (allSubsets_mem_sub hss x hx)
          have hts_len : (List.filter (fun x => ts.contains x) rng).length = t :=
            (filter_range_mem_len hts_nd hts_sub).trans (allSubsets_mem_len hts)
          have hss_len : (List.filter (fun x => ss.contains x) rng).length = s :=
            (filter_range_mem_len hss_nd hss_sub).trans (allSubsets_mem_len hss)
          cases isRev
          · simp only [Bool.false_eq_true, ↓reduceIte, badLeft, tups, allTuples_filter_all]
            rw [allBijs_count_mapsInto rng rng List.nodup_range List.nodup_range rfl, hts_len, hss_len, List.length_range]
            exact Nat.le_refl _
          · simp only [↓reduceIte, badRight, tups, allTuples_filter_all]
            rw [allBijs_count_mapsRev _ _ (by rw [← show rng = List.range m from rfl, hss_len, hts_len]; exact hst.1), hts_len, hss_len]
            exact Nat.le_refl _
        · simp [s, t, hst]
    exact haux m (Nat.le_refl m)
  have hbad_lt : (tups.filter isBad).length < tups.length := by
    have h1 := hor_len (fun tup => allPairs.any (badLeft tup)) (fun tup => allPairs.any (badRight tup))
    have h2 := filter_any_le_sum tups allPairs badLeft
    have h3 := filter_any_le_sum tups allPairs badRight
    have h4 := hpair_count false
    have h5 := hpair_count true
    simp only [Bool.false_eq_true, ↓reduceIte] at h4
    simp only [↓reduceIte] at h5
    unfold PinskerExactCond at hcond
    have htl : tups.length = (fact m) ^ r := by
      dsimp only [tups]
      rw [allTuples_length, allBijs_length rng rng List.nodup_range List.nodup_range rfl, List.length_range]
    dsimp only [r] at htl h4 h5 ⊢
    rw [htl]
    have h1' : (tups.filter isBad).length ≤ (tups.filter fun tup => allPairs.any (badLeft tup)).length +
        (tups.filter fun tup => allPairs.any (badRight tup)).length := h1
    have h4' : (allPairs.map fun pr => (tups.filter fun tup => badLeft tup pr).length).sum ≤
        sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) := h4
    have h5' : (allPairs.map fun pr => (tups.filter fun tup => badRight tup pr).length).sum ≤
        sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) := h5
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1' (Nat.add_le_add (Nat.le_trans h2 h4') (Nat.le_trans h3 h5'))) (by omega)
  rcases exists_of_filter_lt hbad_lt with ⟨tup, htup_mem, htup_ok⟩
  have ⟨htup_len, htup_bijs⟩ := allTuples_mem htup_mem
  let net := netOfTuple m tup
  have hbip : IsBipartiteNet m net := by
    intro g hg
    simp only [net, netOfTuple, List.mem_append, List.mem_flatMap, matchingLayer, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨i, hi, rfl⟩ | ⟨b, hb, i, hi, rfl⟩
    · exact ⟨hi, Nat.le_add_right m i, by simp only [id]; omega⟩
    · have hlt := List.mem_range.mp ((allBijs_perm rng rng List.nodup_range List.nodup_range rfl (htup_bijs b hb)).1 i (List.mem_range.mpr hi)).2
      exact ⟨hi, Nat.le_add_right m _, by simp only; omega⟩
  have hmf : IsMatchingFirstBipartite m net := ⟨hbip, id, _, isPerm_id m, rfl⟩
  have hlen : net.length ≤ d * m := by
    have htail : (tup.flatMap fun b => matchingLayer m (bijLookup b)).length = r * m := by
      rw [length_flatMap_eq_const tup _ m fun _ _ => matchingLayer_length m _, htup_len]
    simp only [net, netOfTuple, List.length_append, matchingLayer_length, htail]
    rw [show d = r + 1 by omega, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_refl _
  refine ⟨net, hmf, hlen, ?_⟩
  have hextend : ∀ (T0 : Nat → Bool) (t : Nat), t ≤ m →
      sumFin m (fun j => if T0 j then 1 else 0) ≤ t →
      ∃ T : Nat → Bool, sumFin m (fun j => if T j then 1 else 0) = t ∧
        ∀ j, j < m → T0 j = true → T j = true := fun T0 t ht hle => by
    rcases exists_superset_weight ht T0 (by simpa [countOnesRange] using hle) with ⟨T, hTc, hTs⟩
    exact ⟨T, by simpa [countOnesRange] using hTc, hTs⟩
  intro v k hk
  constructor
  · intro hvk
    exact Classical.byContradiction fun hgt => by
      let y := applyCEs net v
      let s := countOnesRange 0 m y
      have hsb_lt : sBound m k < s := Nat.lt_of_not_ge hgt
      have hs_pos : 1 ≤ s := by omega
      have htot := bipartite_ones_plus_nbr_le hbip v
      have hnb_le : nbrCount m net y ≤ k - s := by dsimp only [y, s]; omega
      have hid_sub : ∀ i, i < m → y i = true → inNbrhood m net y i = true := fun i hi hyi =>
        inNbrhood_iff.mpr ⟨i, hi, hyi, hasEdge_iff.mpr <|
          List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩
      have hs_le_nb : s ≤ nbrCount m net y :=
        sumFin_le (n := m) (f := fun i => if y (0 + i) = true then 1 else 0) (g := fun i => if inNbrhood m net y i = true then 1 else 0) fun i hi => by
          rw [Nat.zero_add]
          by_cases hyi : y i = true
          · simp [hyi, hid_sub i hi hyi]
          · simp [hyi]
      have hsm : s ≤ m := countOnesRange_le 0 m y
      let t := maxBadT m (sBound m) s
      have hspec := maxBadTAux_spec (sBound m) s m
      have hk_pos : 1 ≤ k := by omega
      have hks_le_t : k - s ≤ t := hspec.2 k hk_pos hk hsb_lt
      have htm : t ≤ m - s := hspec.1
      have hst : s ≤ t ∧ s + t ≤ m := ⟨by omega, by omega⟩
      rcases hextend (inNbrhood m net y) t (by omega) (by dsimp only [nbrCount] at hnb_le; omega) with ⟨T, hTcnt, hTsub⟩
      have hTlen : (List.filter T rng).length = t := (filter_range_length m T).trans hTcnt
      rcases allSubsets_complete rng List.nodup_range T with ⟨ts, hts, hts_iff⟩
      rw [hTlen] at hts
      have hts_nd : ts.Nodup := allSubsets_nodup List.nodup_range hts
      have hSsub_T : ∀ i, i < m → y i = true → T i = true := fun i hi hyi => hTsub i hi (hid_sub i hi hyi)
      have hSlen_ts : (ts.filter y).length = s := by
        have h1 : (rng.filter y).length = s := (filter_range_length m y).trans (sumFin_congr fun i _ => by rw [Nat.zero_add])
        rw [← h1]
        have haux : ∀ (ls xs : List Nat), ls.Nodup → xs.Nodup → (∀ x ∈ ls, x ∈ xs) →
            (∀ x ∈ xs, y x = true → x ∈ ls) → (ls.filter y).length = (xs.filter y).length := by
          intro ls
          induction ls with
          | nil =>
            intro xs _ _ _ hback
            symm; apply List.eq_nil_iff_length_eq_zero.mp
            exact List.filter_eq_nil_iff.mpr fun x hx hyx => absurd (hback x hx hyx) (by simp)
          | cons a rest ihr =>
            intro xs hls_nd hxs hinc hback
            simp only [List.nodup_cons] at hls_nd
            have hax : a ∈ xs := hinc a (List.mem_cons_self ..)
            have hfe := filter_erase_len hxs hax y
            rw [List.filter_cons]
            have hrec := ihr (xs.erase a) hls_nd.2 (nodup_erase hxs)
              (fun z hz => (List.mem_erase_of_ne (fun (e : z = a) => hls_nd.1 (e ▸ hz))).mpr (hinc z (List.mem_cons_of_mem _ hz)))
              (fun z hz hyz => by
                have hza : z ≠ a := fun e => allBijs_perm.nodup_erase_getElem_aux hxs hax (e ▸ hz)
                exact (List.mem_cons.mp (hback z (List.mem_of_mem_erase hz) hyz)).resolve_left hza)
            by_cases hya : y a = true <;> simp [hya] at hfe ⊢ <;> omega
        exact haux ts rng hts_nd List.nodup_range (allSubsets_mem_sub hts) fun x hx hyx =>
          (hts_iff x hx).mpr (hSsub_T x (List.mem_range.mp hx) hyx)
      rcases allSubsets_complete ts hts_nd y with ⟨ss, hss, hss_iff⟩
      rw [hSlen_ts] at hss
      have hmem_pair : (ss, ts) ∈ allPairs := by
        simp only [allPairs, List.mem_flatMap, List.mem_range]
        refine ⟨s - 1, by omega, ?_⟩
        simp only [show s - 1 + 1 = s by omega, pairLists]
        split
        · simp only [List.mem_flatMap, List.mem_map]
          exact ⟨ts, hts, ss, hss, rfl⟩
        · exact absurd hst ‹_›
      have hbl : badLeft tup (ss, ts) = true := by
        simp only [badLeft, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        intro b hb p hp
        have ⟨hp1, hp2, hlu⟩ := (allBijs_perm rng rng List.nodup_range List.nodup_range rfl (htup_bijs b hb)).2.1 p hp
        by_cases hpss : ss.contains p.1 = true
        · right
          have hp1_ss : p.1 ∈ ss := List.contains_iff_mem.mp hpss
          have hp1_ts : p.1 ∈ ts := allSubsets_mem_sub hss p.1 hp1_ss
          have hyp1 : y p.1 = true := (hss_iff p.1 hp1_ts).mp hp1_ss
          have hedge : hasEdge m net p.1 p.2 = true := by
            apply hasEdge_iff.mpr
            apply List.mem_append_right
            simp only [List.mem_flatMap, matchingLayer, List.mem_map, List.mem_range]
            exact ⟨b, hb, p.1, List.mem_range.mp hp1, by rw [hlu]⟩
          have hnbp2 : inNbrhood m net y p.2 = true :=
            inNbrhood_iff.mpr ⟨p.1, List.mem_range.mp hp1, hyp1, hedge⟩
          exact List.contains_iff_mem.mpr ((hts_iff p.2 hp2).mpr (hTsub p.2 (List.mem_range.mp hp2) hnbp2))
        · left; exact Bool.eq_false_iff.mpr hpss
      have hbad_true : isBad tup = true := by
        simp only [isBad, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨(ss, ts), hmem_pair, hbl⟩
      rw [hbad_true] at htup_ok; cases htup_ok
  · intro hvk
    exact Classical.byContradiction fun hgt => by
      let y := applyCEs net v
      let Z : Nat → Bool := fun j => !y (m + j)
      let s := countZerosRange m m y
      have hsb_lt : sBound m k < s := Nat.lt_of_not_ge hgt
      have hs_pos : 1 ≤ s := by omega
      have htot := bipartite_zeros_plus_revNbr_le hbip v
      have hnb_le : revNbrCount m net Z ≤ k - s := by dsimp only [y, Z, s]; omega
      have hid_sub : ∀ j, j < m → Z j = true → inRevNbrhood m net Z j = true := fun j hj hZj =>
        inRevNbrhood_iff.mpr ⟨j, hj, hZj, hasEdge_iff.mpr <|
          List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)⟩
      have hs_eq_Z : s = sumFin m (fun j => if Z j then 1 else 0) :=
        sumFin_congr fun j _ => by by_cases h : y (m + j) = true <;> simp [Z, h]
      have hs_le_nb : s ≤ revNbrCount m net Z := by
        rw [hs_eq_Z]
        exact sumFin_le (n := m) (f := fun j => if Z j = true then 1 else 0) (g := fun j => if inRevNbrhood m net Z j = true then 1 else 0) fun j hj => by
          by_cases hZj : Z j = true
          · simp [hZj, hid_sub j hj hZj]
          · simp [hZj]
      have hsm : s ≤ m := countZerosRange_le m m y
      let t := maxBadT m (sBound m) s
      have hspec := maxBadTAux_spec (sBound m) s m
      have hks_le_t : k - s ≤ t := hspec.2 k (by omega) hk hsb_lt
      have htm : t ≤ m - s := hspec.1
      have hst : s ≤ t ∧ s + t ≤ m := ⟨by omega, by omega⟩
      rcases hextend (inRevNbrhood m net Z) t (by omega) (by dsimp only [revNbrCount] at hnb_le; omega) with ⟨T, hTcnt, hTsub⟩
      have hTlen : (List.filter T rng).length = t := (filter_range_length m T).trans hTcnt
      rcases allSubsets_complete rng List.nodup_range T with ⟨ts, hts, hts_iff⟩
      rw [hTlen] at hts
      have hts_nd : ts.Nodup := allSubsets_nodup List.nodup_range hts
      have hZsub_T : ∀ j, j < m → Z j = true → T j = true := fun j hj hZj => hTsub j hj (hid_sub j hj hZj)
      have hZlen_ts : (ts.filter Z).length = s := by
        rw [hs_eq_Z, ← filter_range_length m Z]
        have haux : ∀ (ls xs : List Nat), ls.Nodup → xs.Nodup → (∀ x ∈ ls, x ∈ xs) →
            (∀ x ∈ xs, Z x = true → x ∈ ls) → (ls.filter Z).length = (xs.filter Z).length := by
          intro ls
          induction ls with
          | nil =>
            intro xs _ _ _ hback
            symm; apply List.eq_nil_iff_length_eq_zero.mp
            exact List.filter_eq_nil_iff.mpr fun x hx hZx => absurd (hback x hx hZx) (by simp)
          | cons a rest ihr =>
            intro xs hls_nd hxs hinc hback
            simp only [List.nodup_cons] at hls_nd
            have hax : a ∈ xs := hinc a (List.mem_cons_self ..)
            have hfe := filter_erase_len hxs hax Z
            rw [List.filter_cons]
            have hrec := ihr (xs.erase a) hls_nd.2 (nodup_erase hxs)
              (fun z hz => (List.mem_erase_of_ne (fun (e : z = a) => hls_nd.1 (e ▸ hz))).mpr (hinc z (List.mem_cons_of_mem _ hz)))
              (fun z hz hZz => by
                have hza : z ≠ a := fun e => allBijs_perm.nodup_erase_getElem_aux hxs hax (e ▸ hz)
                exact (List.mem_cons.mp (hback z (List.mem_of_mem_erase hz) hZz)).resolve_left hza)
            by_cases hZa : Z a = true <;> simp [hZa] at hfe ⊢ <;> omega
        exact haux ts rng hts_nd List.nodup_range (allSubsets_mem_sub hts) fun x hx hZx =>
          (hts_iff x hx).mpr (hZsub_T x (List.mem_range.mp hx) hZx)
      rcases allSubsets_complete ts hts_nd Z with ⟨ss, hss, hss_iff⟩
      rw [hZlen_ts] at hss
      have hmem_pair : (ss, ts) ∈ allPairs := by
        simp only [allPairs, List.mem_flatMap, List.mem_range]
        refine ⟨s - 1, by omega, ?_⟩
        simp only [show s - 1 + 1 = s by omega, pairLists]
        split
        · simp only [List.mem_flatMap, List.mem_map]
          exact ⟨ts, hts, ss, hss, rfl⟩
        · exact absurd hst ‹_›
      have hbr : badRight tup (ss, ts) = true := by
        simp only [badRight, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        intro b hb p hp
        have ⟨hp1, hp2, hlu⟩ := (allBijs_perm rng rng List.nodup_range List.nodup_range rfl (htup_bijs b hb)).2.1 p hp
        by_cases hpss : ss.contains p.2 = true
        · right
          have hp2_ss : p.2 ∈ ss := List.contains_iff_mem.mp hpss
          have hp2_ts : p.2 ∈ ts := allSubsets_mem_sub hss p.2 hp2_ss
          have hZp2 : Z p.2 = true := (hss_iff p.2 hp2_ts).mp hp2_ss
          have hedge : hasEdge m net p.1 p.2 = true := by
            apply hasEdge_iff.mpr
            apply List.mem_append_right
            simp only [List.mem_flatMap, matchingLayer, List.mem_map, List.mem_range]
            exact ⟨b, hb, p.1, List.mem_range.mp hp1, by rw [hlu]⟩
          have hnbp1 : inRevNbrhood m net Z p.1 = true :=
            inRevNbrhood_iff.mpr ⟨p.2, List.mem_range.mp hp2, hZp2, hedge⟩
          exact List.contains_iff_mem.mpr ((hts_iff p.1 hp1).mpr (hTsub p.1 (List.mem_range.mp hp1) hnbp1))
        · left; exact Bool.eq_false_iff.mpr hpss
      have hbad_true : isBad tup = true := by
        simp only [isBad, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨(ss, ts), hmem_pair, hbr⟩
      rw [hbad_true] at htup_ok; cases htup_ok

private theorem pinskerTerm_mul_choose {m d s t : Nat} (hd : 1 ≤ d) (hst : s ≤ t ∧ s + t ≤ m) :
    pinskerTerm m d s t * (choose m s) ^ (d - 1) =
      choose m t * (choose t s) ^ d * (fact m) ^ (d - 1) := by
  simp only [pinskerTerm, hst, and_self, ↓reduceIte]
  rw [Nat.mul_assoc, ← Nat.mul_pow, fallFact_eq_choose_mul_fact t s]
  have hfact : choose t s * fact s * fact (m - s) * choose m s = choose t s * fact m := by
    have hf := choose_mul_fact_mul_fact (show s ≤ m by omega)
    calc
      choose t s * fact s * fact (m - s) * choose m s
          = choose t s * (choose m s * fact s * fact (m - s)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = choose t s * fact m := by rw [hf]
  rw [hfact, Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_assoc (choose m t),
      show choose t s * (choose t s) ^ (d - 1) = (choose t s) ^ d by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hd]]

/-- **Per-`s` Pure-`Nat` Binomial Pinsker Existence Theorem (`exists_pinsker_halver_nat`):**
    If every active stray level `s ∈ [1, m/2]` satisfies
    `m * choose m t * (choose t s) ^ d < (choose m s) ^ (d - 1)` for `t = maxBadT m (sBound m) s`,
    then there exists a certified matching-first degree-`d` halver for `sBound` on `2 * m` wires. -/
theorem exists_pinsker_halver_nat (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerBinomCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  apply exists_pinsker_halver_exact_nat m d hm hd sBound
  unfold PinskerExactCond
  by_cases hm1 : m = 1
  · subst hm1
    have : pinskerTerm 1 d 1 (maxBadT 1 (sBound 1) 1) = 0 := by simp only [pinskerTerm]; split <;> omega
    simp [sumFin, this, fact]
  · have hhalf : sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) =
        sumFin (m / 2) (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) := by
      have hsp := sumFin_split (m / 2) (m - m / 2) (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1)))
      rw [show m / 2 + (m - m / 2) = m by omega] at hsp
      have hz : sumFin (m - m / 2) (fun i => pinskerTerm m d (m / 2 + i + 1) (maxBadT m (sBound m) (m / 2 + i + 1))) = 0 :=
        (sumFin_congr (g := fun _ => 0) fun i _ => by simp only [pinskerTerm]; split <;> omega).trans (sumFin_zero _)
      rw [hsp, hz, Nat.add_zero]
    rw [hhalf]
    have hlt_each : ∀ i, i < m / 2 →
        m * pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1)) < (fact m) ^ (d - 1) := by
      intro i hi
      let s := i + 1
      let t := maxBadT m (sBound m) s
      by_cases hst : s ≤ t ∧ s + t ≤ m
      · have hpos : 0 < (choose m s) ^ (d - 1) := Nat.pow_pos (choose_pos (by omega))
        apply Nat.lt_of_mul_lt_mul_right (a := (choose m s) ^ (d - 1))
        change m * pinskerTerm m d s t * (choose m s) ^ (d - 1) < (fact m) ^ (d - 1) * (choose m s) ^ (d - 1)
        rw [Nat.mul_assoc, pinskerTerm_mul_choose hd hst, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm ((fact m) ^ (d - 1))]
        exact Nat.mul_lt_mul_of_pos_right (hcond s (by omega) (by omega) hst.1 hst.2)
          (Nat.pow_pos (fact_pos m))
      · change m * pinskerTerm m d s t < (fact m) ^ (d - 1)
        simp only [pinskerTerm, hst, ↓reduceIte, Nat.mul_zero]
        exact Nat.pow_pos (fact_pos m)
    have hmul_lt : m * sumFin (m / 2) (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) <
        (m / 2) * (fact m) ^ (d - 1) := by
      rw [← sumFin_mul_left, ← sumFin_const]
      exact sumFin_lt_of_le_of_lt (j := 0) (by omega)
        (fun i hi => Nat.le_of_lt (hlt_each i hi)) (hlt_each 0 (by omega))
    have h2 : 2 * (m / 2) ≤ m := by omega
    have hstep : m * (2 * sumFin (m / 2) (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1)))) <
        m * (fact m) ^ (d - 1) := by
      calc
        m * (2 * sumFin (m / 2) (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))))
            = 2 * (m * sumFin (m / 2) (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1)))) := by
              rw [Nat.mul_left_comm]
        _ < 2 * ((m / 2) * (fact m) ^ (d - 1)) := Nat.mul_lt_mul_of_pos_left hmul_lt (by omega)
        _ = (2 * (m / 2)) * (fact m) ^ (d - 1) := (Nat.mul_assoc ..).symm
        _ ≤ m * (fact m) ^ (d - 1) := Nat.mul_le_mul_right _ h2
    exact Nat.lt_of_mul_lt_mul_left hstep

/-- Pure-`Nat` entropy criterion implies the per-`s` binomial inequality `choose_entropy_upper/lower`. -/
theorem pinsker_binom_of_entropy {m d s t : Nat} (hd : 2 ≤ d) (hs : 1 ≤ s) (hst : s ≤ t)
    (htm : s + t ≤ m)
    (hent : m * (m + 1) ^ (d - 1) * t ^ ((d - 1) * t) * (m - s) ^ ((d - 1) * (m - s)) <
      s ^ s * (t - s) ^ (d * (t - s)) * (m - t) ^ (m - t) * m ^ ((d - 2) * m)) :
    m * choose m t * (choose t s) ^ d < (choose m s) ^ (d - 1) := by
  have h1 := choose_entropy_upper m t (by omega)
  have h2 := Nat.pow_le_pow_left (choose_entropy_upper t s hst) d
  have h3 := Nat.pow_le_pow_left (choose_entropy_lower m s (by omega)) (d - 1)
  have hcomb : choose m t * (choose t s) ^ d *
      (s ^ (d * s) * (t - s) ^ (d * (t - s)) * t ^ t * (m - t) ^ (m - t)) * m ^ ((d - 1) * m) ≤
      (choose m s) ^ (d - 1) *
        ((m + 1) ^ (d - 1) * s ^ ((d - 1) * s) * (m - s) ^ ((d - 1) * (m - s))) * (m ^ m * t ^ (d * t)) := by
    have h2' : (choose t s) ^ d * (s ^ (d * s) * (t - s) ^ (d * (t - s))) ≤ t ^ (d * t) := by
      simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm, Nat.mul_assoc] using h2
    have h3' : m ^ ((d - 1) * m) ≤
        (choose m s) ^ (d - 1) * ((m + 1) ^ (d - 1) * s ^ ((d - 1) * s) * (m - s) ^ ((d - 1) * (m - s))) := by
      simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h3
    have h12 : choose m t * (choose t s) ^ d *
        (s ^ (d * s) * (t - s) ^ (d * (t - s)) * t ^ t * (m - t) ^ (m - t)) ≤ m ^ m * t ^ (d * t) := by
      calc
        _ = (choose m t * t ^ t * (m - t) ^ (m - t)) *
              ((choose t s) ^ d * (s ^ (d * s) * (t - s) ^ (d * (t - s)))) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ m ^ m * t ^ (d * t) := Nat.mul_le_mul h1 h2'
    calc
      _ ≤ (m ^ m * t ^ (d * t)) * m ^ ((d - 1) * m) := Nat.mul_le_mul_right _ h12
      _ ≤ (m ^ m * t ^ (d * t)) *
            ((choose m s) ^ (d - 1) * ((m + 1) ^ (d - 1) * s ^ ((d - 1) * s) * (m - s) ^ ((d - 1) * (m - s)))) :=
          Nat.mul_le_mul_left _ h3'
      _ = _ := by rw [Nat.mul_comm]
  let factor := s ^ ((d - 1) * s) * t ^ t * m ^ m
  have hfpos : 0 < factor := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hs_split : s ^ (d * s) = s ^ ((d - 1) * s) * s ^ s := by
    rw [← Nat.pow_add, show (d - 1) * s + s = d * s by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
  have ht_split : t ^ (d * t) = t ^ t * t ^ ((d - 1) * t) := by
    rw [← Nat.pow_add, show t + (d - 1) * t = d * t by rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
  have hm_split : m ^ ((d - 1) * m) = m ^ m * m ^ ((d - 2) * m) := by
    rw [← Nat.pow_add, show m + (d - 2) * m = (d - 1) * m by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, show d - 2 + 1 = d - 1 by omega]]
  let W := s ^ s * (t - s) ^ (d * (t - s)) * (m - t) ^ (m - t) * m ^ ((d - 2) * m)
  have hWpos : 0 < W := by
    have := Nat.lt_of_le_of_lt (Nat.zero_le _) hent; exact this
  have hreduced : choose m t * (choose t s) ^ d * W ≤
      (choose m s) ^ (d - 1) * ((m + 1) ^ (d - 1) * t ^ ((d - 1) * t) * (m - s) ^ ((d - 1) * (m - s))) := by
    apply Nat.le_of_mul_le_mul_right _ hfpos
    rw [hs_split, ht_split, hm_split] at hcomb
    simpa [W, factor, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcomb
  apply Nat.lt_of_mul_lt_mul_right (a := W)
  calc
    m * choose m t * (choose t s) ^ d * W = m * (choose m t * (choose t s) ^ d * W) := by
      simp [Nat.mul_assoc]
    _ ≤ m * ((choose m s) ^ (d - 1) * ((m + 1) ^ (d - 1) * t ^ ((d - 1) * t) * (m - s) ^ ((d - 1) * (m - s)))) :=
        Nat.mul_le_mul_left m hreduced
    _ = (choose m s) ^ (d - 1) * (m * (m + 1) ^ (d - 1) * t ^ ((d - 1) * t) * (m - s) ^ ((d - 1) * (m - s))) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
    _ < (choose m s) ^ (d - 1) * W :=
        Nat.mul_lt_mul_of_pos_left hent (Nat.pow_pos (choose_pos (by omega)))

/-- **Pure-`Nat` Binary-Entropy Pinsker Existence Theorem (`exists_pinsker_halver_entropy_nat`):**
    Matches the exact Bassalygo–Pinsker exponent `(1 - d) H(a) + H(b) + d b H(a / b) < 0` in
    division-free `Nat` powers with zero reals or logarithms. -/
theorem exists_pinsker_halver_entropy_nat (m d : Nat) (hm : 0 < m) (hd : 2 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerEntropyCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  apply exists_pinsker_halver_nat m d hm (by omega) sBound
  intro s hs hsm _ hst htm
  rcases hcond s hs hsm hst htm with hbin | hent
  · exact hbin
  · exact pinsker_binom_of_entropy hd hs hst htm hent

/-- **Unconditional All-`m ≥ 1` Linear `1 / (r + 1)`-Halver Existence (`exists_linear_eps_halver_nat`):**
    Whenever `1 ≤ r`, `r + 1 ≤ d`, and `4 * 3 ^ (r + 1) * r * r ^ (d - 1 - r) ≤ (r + 1) ^ (d - 1 - r)`,
    for **every** `m ≥ 1` there exists a certified matching-first degree-`d` halver on `2 * m`
    wires with `sBound m k = k / (r + 1)`. -/
theorem exists_linear_eps_halver_nat (m r d : Nat) (hm : 0 < m) (hr : 1 ≤ r) (hd : r + 1 ≤ d)
    (hconst : 4 * 3 ^ (r + 1) * r * r ^ (d - 1 - r) ≤ (r + 1) ^ (d - 1 - r)) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d (fun _ k => k / (r + 1)) net := by
  apply exists_pinsker_halver_exact_nat m d hm (by omega)
  unfold PinskerExactCond
  -- Show each term satisfies `4 ^ s * pinskerTerm m d s t ≤ (m!) ^ (d - 1)`
  have hgeo_term : ∀ s, 1 ≤ s → s ≤ m →
      4 ^ s * pinskerTerm m d s (maxBadT m (fun k => k / (r + 1)) s) ≤ (fact m) ^ (d - 1) := by
    intro s hs hsm
    let t := maxBadT m (fun k => k / (r + 1)) s
    by_cases hst : s ≤ t ∧ s + t ≤ m
    · have hlt_k : ∃ k, 1 ≤ k ∧ k ≤ m ∧ k / (r + 1) < s ∧ t = k - s := by
        have hrec : ∀ n, 1 ≤ maxBadTAux (fun k => k / (r + 1)) s n →
            ∃ k, 1 ≤ k ∧ k ≤ n ∧ k / (r + 1) < s ∧ maxBadTAux (fun k => k / (r + 1)) s n = k - s := by
          intro n hn
          induction n with
          | zero => simp [maxBadTAux] at hn
          | succ n ihn =>
            simp only [maxBadTAux] at hn ⊢
            split at hn
            · rename_i hdiv; exact ⟨n + 1, by omega, Nat.le_refl _, hdiv, by simp [hdiv]⟩
            · rename_i hdiv; simp only [hdiv, ↓reduceIte]; rcases ihn hn with ⟨k, h1, h2, h3, h4⟩
              exact ⟨k, h1, by omega, h3, h4⟩
        exact hrec m (by dsimp only [t, maxBadT] at hst; omega)
      rcases hlt_k with ⟨k, hk1, hkm, hdiv, ht_eq⟩
      have hks : k + 1 ≤ s * (r + 1) := by
        have hdm := Nat.div_add_mod k (r + 1)
        have hmd := Nat.mod_lt k (by omega : 0 < r + 1)
        have hle : (r + 1) * (k / (r + 1) + 1) ≤ (r + 1) * s := Nat.mul_le_mul_left _ hdiv
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (r + 1) s] at hle
        omega
      have ht_rs : t ≤ r * s := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm s r] at hks; omega
      have htrm : (r + 1) * t ≤ r * m := by
        have hk' : s + t = k := by dsimp only [t] at hst ht_eq ⊢; rw [ht_eq] at hst ⊢; omega
        have h2 : (r + 1) * k = s * (r + 1) + (r + 1) * t := by rw [← hk', Nat.mul_add, Nat.mul_comm (r + 1) s]
        have h3 : (r + 1) * k ≤ r * k + s * (r + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 : r * k ≤ r * m := Nat.mul_le_mul_left r hkm
        omega
      have hpos : 0 < (choose m s) ^ (d - 1) := Nat.pow_pos (choose_pos hsm)
      apply Nat.le_of_mul_le_mul_right _ hpos
      change 4 ^ s * pinskerTerm m d s t * (choose m s) ^ (d - 1) ≤ (fact m) ^ (d - 1) * (choose m s) ^ (d - 1)
      rw [Nat.mul_assoc, pinskerTerm_mul_choose (by omega) hst, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm ((fact m) ^ (d - 1))]
      apply Nat.mul_le_mul_right ((fact m) ^ (d - 1))
      -- Need `4^s * choose m t * (choose t s)^d ≤ (choose m s)^(d - 1)`
      have hc_mt := choose_mul_pow_le m t
      have hc_ts := choose_mul_pow_le t s
      have hratio := Nat.pow_le_pow_left (choose_ratio_le_pow m t s (by omega)) (d - 1)
      rw [Nat.mul_pow, Nat.mul_pow] at hratio
      let e := (d - 1) * s - t
      have ht_le_ds : t ≤ (d - 1) * s := Nat.le_trans ht_rs (Nat.mul_le_mul_right s (by omega))
      have he_ge : (d - 1 - r) * s ≤ e := by
        have : (d - 1 - r) * s + r * s = (d - 1) * s := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have htpos : 0 < t := by omega
      have hscale_pos : 0 < m ^ ((d - 1) * s) * t ^ t * s ^ s :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos htpos)) (Nat.pow_pos (by omega))
      apply Nat.le_of_mul_le_mul_right _ hscale_pos
      have hstep1 : 4 ^ s * choose m t * (choose t s) ^ d * (m ^ ((d - 1) * s) * t ^ t * s ^ s) ≤
          (choose m s) ^ (d - 1) * (4 ^ s * 3 ^ (t + s) * m ^ t * t ^ (d * s)) := by
        have hcd : (choose t s) ^ d = choose t s * (choose t s) ^ (d - 1) := by
          rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [hcd]
        rw [Nat.mul_pow 3 m t] at hc_mt
        rw [Nat.mul_pow 3 t s] at hc_ts
        calc
          4 ^ s * choose m t * (choose t s * (choose t s) ^ (d - 1)) * (m ^ ((d - 1) * s) * t ^ t * s ^ s)
              = 4 ^ s * (choose m t * t ^ t) * (choose t s * s ^ s) * ((choose t s) ^ (d - 1) * m ^ ((d - 1) * s)) := by
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 4 ^ s * (3 ^ t * m ^ t) * (3 ^ s * t ^ s) * ((choose m s) ^ (d - 1) * t ^ ((d - 1) * s)) := by
                have ha := Nat.mul_le_mul hc_mt hc_ts
                have hb := Nat.mul_le_mul ha (by simpa only [← Nat.pow_mul, Nat.mul_comm s (d - 1)] using hratio)
                have := Nat.mul_le_mul_left (4 ^ s) hb
                simpa only [Nat.mul_assoc] using this
          _ = (choose m s) ^ (d - 1) * (4 ^ s * 3 ^ (t + s) * m ^ t * t ^ (d * s)) := by
                rw [Nat.pow_add 3 t s,
                    show t ^ (d * s) = t ^ s * t ^ ((d - 1) * s) by
                      rw [← Nat.pow_add, Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hstep2 : 4 ^ s * 3 ^ (t + s) * t ^ e * (r + 1) ^ e ≤ m ^ e * (r + 1) ^ e := by
        have htm_e : t ^ e * (r + 1) ^ e ≤ r ^ e * m ^ e := by
          rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm t (r + 1)]
          exact Nat.pow_le_pow_left htrm e
        have h3 : 3 ^ (t + s) ≤ 3 ^ ((r + 1) * s) :=
          Nat.pow_le_pow_right (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
        have hc_pow : (4 * 3 ^ (r + 1) * r) ^ s * r ^ e ≤ (r + 1) ^ e := by
          have hbase := Nat.pow_le_pow_left hconst s
          rw [Nat.mul_pow, ← Nat.pow_mul] at hbase
          have hbase' : (4 * 3 ^ (r + 1) * r) ^ s * r ^ ((d - 1 - r) * s) ≤ (r + 1) ^ ((d - 1 - r) * s) := by
            rwa [← Nat.pow_mul (r + 1)] at hbase
          let gap := e - (d - 1 - r) * s
          have heq_e : e = (d - 1 - r) * s + gap := (Nat.add_sub_cancel' he_ge).symm
          rw [heq_e, Nat.pow_add r, Nat.pow_add (r + 1), ← Nat.mul_assoc]
          exact Nat.mul_le_mul hbase' (Nat.pow_le_pow_left (by omega) gap)
        have h1s : 1 ≤ r ^ s := Nat.pow_pos (by omega)
        calc
          4 ^ s * 3 ^ (t + s) * t ^ e * (r + 1) ^ e
              = 4 ^ s * 3 ^ (t + s) * (t ^ e * (r + 1) ^ e) := by rw [Nat.mul_assoc]
          _ ≤ 4 ^ s * 3 ^ ((r + 1) * s) * (r ^ e * m ^ e) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) htm_e
          _ ≤ (4 * 3 ^ (r + 1) * r) ^ s * (r ^ e * m ^ e) := by
              rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
              exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1s)
          _ = ((4 * 3 ^ (r + 1) * r) ^ s * r ^ e) * m ^ e := (Nat.mul_assoc ..).symm
          _ ≤ (r + 1) ^ e * m ^ e := Nat.mul_le_mul_right _ hc_pow
          _ = m ^ e * (r + 1) ^ e := Nat.mul_comm _ _
      have hstep3 : 4 ^ s * 3 ^ (t + s) * m ^ t * t ^ (d * s) ≤ m ^ ((d - 1) * s) * t ^ t * s ^ s := by
        have hcore : 4 ^ s * 3 ^ (t + s) * r ^ s * t ^ e ≤ m ^ e := by
          apply Nat.le_of_mul_le_mul_right (c := (r + 1) ^ e) _ (Nat.pow_pos (by omega : 0 < r + 1))
          have htm_e : t ^ e * (r + 1) ^ e ≤ r ^ e * m ^ e := by
            rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm t (r + 1)]
            exact Nat.pow_le_pow_left htrm e
          have h3 : 3 ^ (t + s) ≤ 3 ^ ((r + 1) * s) :=
            Nat.pow_le_pow_right (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
          have hc_pow : (4 * 3 ^ (r + 1) * r) ^ s * r ^ e ≤ (r + 1) ^ e := by
            have hbase := Nat.pow_le_pow_left hconst s
            rw [Nat.mul_pow, ← Nat.pow_mul] at hbase
            have hbase' : (4 * 3 ^ (r + 1) * r) ^ s * r ^ ((d - 1 - r) * s) ≤ (r + 1) ^ ((d - 1 - r) * s) := by
              rwa [← Nat.pow_mul (r + 1)] at hbase
            let gap := e - (d - 1 - r) * s
            have heq_e : e = (d - 1 - r) * s + gap := (Nat.add_sub_cancel' he_ge).symm
            rw [heq_e, Nat.pow_add r, Nat.pow_add (r + 1), ← Nat.mul_assoc]
            exact Nat.mul_le_mul hbase' (Nat.pow_le_pow_left (by omega) gap)
          calc
            4 ^ s * 3 ^ (t + s) * r ^ s * t ^ e * (r + 1) ^ e
                = (4 ^ s * 3 ^ (t + s) * r ^ s) * (t ^ e * (r + 1) ^ e) := by rw [Nat.mul_assoc]
            _ ≤ (4 * 3 ^ (r + 1) * r) ^ s * (r ^ e * m ^ e) := by
                rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
                exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)) htm_e
            _ = ((4 * 3 ^ (r + 1) * r) ^ s * r ^ e) * m ^ e := (Nat.mul_assoc ..).symm
            _ ≤ (r + 1) ^ e * m ^ e := Nat.mul_le_mul_right _ hc_pow
            _ = m ^ e * (r + 1) ^ e := Nat.mul_comm _ _
        have hts_pow : t ^ s ≤ r ^ s * s ^ s := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left ht_rs s
        have htds : t ^ (d * s) = t ^ s * t ^ e * t ^ t := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          have : e + t = (d - 1) * s := Nat.sub_add_cancel ht_le_ds
          have heq_d : d * s = (d - 1) * s + s := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          omega
        have hmds : m ^ ((d - 1) * s) = m ^ t * m ^ e := by
          rw [← Nat.pow_add, show t + e = (d - 1) * s by omega]
        rw [htds, hmds]
        calc
          4 ^ s * 3 ^ (t + s) * m ^ t * (t ^ s * t ^ e * t ^ t)
              = (4 ^ s * 3 ^ (t + s) * t ^ e * m ^ t * t ^ t) * t ^ s := by
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (4 ^ s * 3 ^ (t + s) * t ^ e * m ^ t * t ^ t) * (r ^ s * s ^ s) :=
              Nat.mul_le_mul_left _ hts_pow
          _ = (4 ^ s * 3 ^ (t + s) * r ^ s * t ^ e) * (m ^ t * t ^ t * s ^ s) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ m ^ e * (m ^ t * t ^ t * s ^ s) := Nat.mul_le_mul_right _ hcore
          _ = m ^ t * m ^ e * t ^ t * s ^ s := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have _ := hstep2
      exact Nat.le_trans hstep1 (Nat.mul_le_mul_left _ hstep3)
    · change 4 ^ s * pinskerTerm m d s t ≤ (fact m) ^ (d - 1)
      simp [pinskerTerm, hst]
  -- Sum geometric tail `2 * ∑_{s=1}^m 1 / 4^s = 2/3 * (1 - 4^{-m}) < 1` in pure `Nat`
  let F := (fact m) ^ (d - 1)
  have hFpos : 0 < F := Nat.pow_pos (fact_pos m)
  apply Nat.lt_of_mul_lt_mul_left (a := 4 ^ m)
  have hsum_le : 4 ^ m * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (fun k => k / (r + 1)) (i + 1))) ≤
      sumFin m (fun i => 4 ^ (m - (i + 1))) * F := by
    rw [← sumFin_mul_left, ← sumFin_mul_right]
    apply sumFin_le
    intro i hi
    rw [show 4 ^ m = 4 ^ (m - (i + 1)) * 4 ^ (i + 1) by rw [← Nat.pow_add, Nat.sub_add_cancel hi],
        Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hgeo_term (i + 1) (by omega) hi)
  have hgeom4 : ∀ n, 3 * sumFin n (fun i => 4 ^ (n - (i + 1))) + 1 = 4 ^ n := by
    intro n
    induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      rw [sumFin, Nat.sub_self, Nat.pow_zero,
          show sumFin n (fun i => 4 ^ (n + 1 - (i + 1))) = 4 * sumFin n (fun i => 4 ^ (n - (i + 1))) by
            rw [← sumFin_mul_left]
            exact sumFin_congr fun i hi => by rw [show n + 1 - (i + 1) = (n - (i + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
      rw [Nat.pow_succ]
      omega
  have hg := hgeom4 m
  calc
    4 ^ m * (2 * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (fun k => k / (r + 1)) (i + 1))))
        = 2 * (4 ^ m * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (fun k => k / (r + 1)) (i + 1)))) := by
          rw [Nat.mul_left_comm]
    _ ≤ 2 * (sumFin m (fun i => 4 ^ (m - (i + 1))) * F) := Nat.mul_le_mul_left 2 hsum_le
    _ = (2 * sumFin m (fun i => 4 ^ (m - (i + 1)))) * F := (Nat.mul_assoc ..).symm
    _ < 4 ^ m * F := Nat.mul_lt_mul_of_pos_right (by omega) hFpos

/-- Explicit matching-first complete bipartite halver `K_{m, m}` for all `m ≤ d`, achieving exact
    0 strays on both sides for every `k ≤ m`. -/
theorem exists_complete_bipartite_halver (m d : Nat) (hmd : m ≤ d) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d (fun _ _ => 0) net := by
  let net := bipCircNet m (List.range m)
  have hbip : IsBipartiteNet m net := by
    intro g hg
    simp only [net, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨s, hs, i, hi, rfl⟩
    exact ⟨hi, by omega, by have := Nat.mod_lt (i + s) (by omega : 0 < m); omega⟩
  have hmf : IsMatchingFirstBipartite m net := by
    cases m with
    | zero => exact ⟨hbip, id, [], isPerm_id 0, rfl⟩
    | succ m' =>
      refine ⟨hbip, id, bipCircNet (m' + 1) ((List.range m').map (· + 1)), isPerm_id _, ?_⟩
      simp only [net, bipCircNet, List.range_succ_eq_map, List.flatMap_cons]
      congr 1
      simp only [matchingLayer, List.map_inj_left, List.mem_range]
      intro i hi
      simp [Nat.mod_eq_of_lt hi]
  have hlen : net.length ≤ d * m := by
    have heq : ∀ l : List Nat, (bipCircNet m l).length = l.length * m := fun l =>
      length_flatMap_eq_const l _ m fun _ _ => matchingLayer_length m _
    rw [heq, List.length_range]
    exact Nat.mul_le_mul_right m hmd
  have hall_edge : ∀ i j, i < m → j < m → hasEdge m net i j = true := by
    intro i j hi hj
    apply hasEdge_iff.mpr
    simp only [net, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
    let s := (j + m - i) % m
    refine ⟨s, Nat.mod_lt _ (by omega), i, hi, ?_⟩
    congr 2
    dsimp only [s]
    rw [Nat.add_mod_mod, show i + (j + m - i) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  refine ⟨net, hmf, hlen, ?_⟩
  intro v k hk
  constructor
  · intro hvk
    exact Classical.byContradiction fun hne => by
      have hpos : 0 < sumFin m (fun i => if applyCEs net v (0 + i) = true then 1 else 0) :=
        Nat.pos_of_ne_zero (by dsimp only at hne; unfold countOnesRange at hne; omega)
      rcases exists_of_sumFin_indicator_pos hpos with ⟨i, hi, hit⟩
      simp only [Nat.zero_add] at hit
      have hnb : nbrCount m net (applyCEs net v) = m := by
        unfold nbrCount
        exact (sumFin_congr (g := fun _ => 1) fun j hj => by
          simp [inNbrhood_iff.mpr ⟨i, hi, hit, hall_edge i j hi hj⟩]).trans (by rw [sumFin_const, Nat.mul_one])
      have htot := bipartite_ones_plus_nbr_le hbip v
      omega
  · intro hvk
    exact Classical.byContradiction fun hne => by
      let Z : Nat → Bool := fun j => !(applyCEs net v (m + j))
      have hpos : 0 < sumFin m (fun j => if Z j then 1 else 0) := by
        have heq : countZerosRange m m (applyCEs net v) = sumFin m (fun j => if Z j then 1 else 0) :=
          sumFin_congr fun j _ => by by_cases h : applyCEs net v (m + j) = true <;> simp [Z, h]
        dsimp only at hne
        omega
      rcases exists_of_sumFin_indicator_pos hpos with ⟨j, hj, hjt⟩
      have hnb : revNbrCount m net Z = m := by
        unfold revNbrCount
        exact (sumFin_congr (g := fun _ => 1) fun i hi => by
          simp [inRevNbrhood_iff.mpr ⟨j, hj, hjt, hall_edge i j hi hj⟩]).trans (by rw [sumFin_const, Nat.mul_one])
      have htot := bipartite_zeros_plus_revNbr_le hbip v
      dsimp only [Z] at hnb
      omega

end AlgebraicHalvers
