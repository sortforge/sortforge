module

public import ReserveLiftOpenMean

/-!
# `ReserveLiftOpenMeanGrid`: Fast Integer Grid Verifier for `binomDev`

Pure core Lean 4.35.0. Connects `ReserveLiftOpenMean.binomDev g (z / q)` to a pure
`Nat` Pascal-row evaluator `binomDevNumRow` and proves soundness of `checkGridBound`
for kernel verification in `ReserveLiftOpenMeanCert`.
-/

@[expose] public section

namespace ReserveLiftOpenMeanGrid

open DarbouxLog SubtreeBudgetComb ReserveLiftOpenMean

def nextBinomRowAux : Nat → List Nat → List Nat
  | prev, [] => [prev]
  | prev, c :: cs => (prev + c) :: nextBinomRowAux c cs

def binomRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => nextBinomRowAux 0 (binomRow n)

private theorem nextBinomRowAux_length (prev : Nat) (l : List Nat) :
    (nextBinomRowAux prev l).length = l.length + 1 := by
  induction l generalizing prev with | nil => rfl | cons c cs ih => simp [nextBinomRowAux, ih]

theorem binomRow_length (g : Nat) : (binomRow g).length = g + 1 := by
  induction g with | zero => rfl | succ m ih => simp [binomRow, nextBinomRowAux_length, ih]

private theorem nextBinomRowAux_getElem (prev : Nat) (l : List Nat) :
    ∀ k (hk : k < (nextBinomRowAux prev l).length),
      (nextBinomRowAux prev l)[k] =
        (if h0 : k = 0 then prev else l[k - 1]'(by rw [nextBinomRowAux_length] at hk; omega)) +
        (if h : k < l.length then l[k] else 0) := by
  induction l generalizing prev with
  | nil => intro k hk; have hk0 : k = 0 := by simp [nextBinomRowAux] at hk; omega
           subst hk0; simp [nextBinomRowAux]
  | cons c cs ih =>
    intro k hk; cases k with
    | zero => simp [nextBinomRowAux]
    | succ j =>
      simp only [nextBinomRowAux, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [ih c j (by simp [nextBinomRowAux] at hk; omega)]
      cases j with
      | zero => simp
      | succ i => simp

theorem binomRow_getElem (g k : Nat) (hk : k < (binomRow g).length) :
    (binomRow g)[k] = choose g k := by
  induction g generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp [binomRow] at hk; omega
    subst hk0; rfl
  | succ m ih =>
    simp only [binomRow] at hk ⊢
    rw [nextBinomRowAux_getElem 0 (binomRow m) k hk]
    cases k with
    | zero =>
      simp only [↓reduceDIte, Nat.zero_add, binomRow_length, Nat.zero_lt_succ]
      have h0 := ih 0 (by rw [binomRow_length]; omega)
      rw [show choose m 0 = 1 from by cases m <;> rfl] at h0; exact h0
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [ih j (by rw [nextBinomRowAux_length, binomRow_length] at hk; rw [binomRow_length]; omega)]
      by_cases hjm : j + 1 < (binomRow m).length
      · simp only [hjm, ↓reduceDIte, ih (j + 1) hjm]; rfl
      · simp only [hjm, ↓reduceDIte, Nat.add_zero]
        have hgt : m < j + 1 := by rw [binomRow_length] at hjm; omega
        rw [show choose (m + 1) (j + 1) = choose m j + choose m (j + 1) from rfl, choose_gt hgt, Nat.add_zero]

def binomDevNumRowAux (g q z r a : Nat) : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | c :: cs, k, zPow, acc =>
    let term := c * zPow * (q - z) ^ (g - k) * ((q - a) * natAbsDiff k r + a * natAbsDiff k (r + 1))
    binomDevNumRowAux g q z r a cs (k + 1) (zPow * z) (acc + term)

def binomDevNumRow (row : List Nat) (g q z : Nat) : Nat :=
  binomDevNumRowAux g q z ((g * z) / q) ((g * z) % q) row 0 1 0

def binomDevNum (g q z : Nat) : Nat := binomDevNumRow (binomRow g) g q z

private theorem binomDevNumRowAux_eq (g q z r a : Nat) :
    ∀ (l : List Nat) (k zPow acc : Nat), zPow = z ^ k →
      (binomDevNumRowAux g q z r a l k zPow acc : Rat) = (acc : Rat) +
        sumRange l.length fun j =>
          (((l[j]?.getD 0) * z ^ (k + j) * (q - z) ^ (g - (k + j)) *
            ((q - a) * natAbsDiff (k + j) r + a * natAbsDiff (k + j) (r + 1)) : Nat) : Rat)
  | [], _, _, acc, _ => by simp only [binomDevNumRowAux, List.length_nil, sumRange]; grind
  | c :: cs, k, zPow, acc, hzp => by
    simp only [binomDevNumRowAux, List.length_cons]
    rw [binomDevNumRowAux_eq g q z r a cs (k + 1) (zPow * z) _ (by rw [hzp, Nat.pow_succ]), sumRange_shift]
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, Rat.natCast_add]
    rw [hzp]
    have hcon : sumRange cs.length (fun j =>
        (((cs[j]?.getD 0) * z ^ (k + 1 + j) * (q - z) ^ (g - (k + 1 + j)) *
          ((q - a) * natAbsDiff (k + 1 + j) r + a * natAbsDiff (k + 1 + j) (r + 1)) : Nat) : Rat)) =
      sumRange cs.length (fun j =>
        (((cs[j]?.getD 0) * z ^ (k + (j + 1)) * (q - z) ^ (g - (k + (j + 1))) *
          ((q - a) * natAbsDiff (k + (j + 1)) r + a * natAbsDiff (k + (j + 1)) (r + 1)) : Nat) : Rat)) :=
      sumRange_congr cs.length _ _ fun j _ => by rw [show k + 1 + j = k + (j + 1) by omega]
    rw [hcon]; grind

private theorem nat_pow_cast (a k : Nat) : ((a ^ k : Nat) : Rat) = (a : Rat) ^ k := by
  induction k with | zero => rfl | succ m ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]

private theorem rat_inv_mul_pair {u v : Rat} (hu : u ≠ 0) (hv : v ≠ 0) : (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  have huv : u * v ≠ 0 := fun h => by
    have := congrArg (u⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hu, Rat.one_mul, Rat.mul_zero] at this; exact hv this
  have hmul : (u * v) * (u⁻¹ * v⁻¹) = 1 := by
    calc (u * v) * (u⁻¹ * v⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hu, Rat.mul_inv_cancel _ hv]
      _ = 1 := by grind
  have := congrArg ((u * v)⁻¹ * ·) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ huv, Rat.one_mul, Rat.mul_one] at this; exact this.symm

private theorem rat_one_sub_div_nat {q x : Nat} (hq : 0 < q) (hx : x ≤ q) :
    1 - (x : Rat) / (q : Rat) = ((q - x : Nat) : Rat) / (q : Rat) := by
  have hqne : (q : Rat) ≠ 0 := by have := rat_natCast_pos hq; grind
  have h1 : ((q - x : Nat) : Rat) + (x : Rat) = (q : Rat) := by rw [← Rat.natCast_add, Nat.sub_add_cancel hx]
  have hself : (q : Rat) / (q : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ hqne]
  rw [← hself, rat_div_sub_div, show (q : Rat) - (x : Rat) = ((q - x : Nat) : Rat) by grind]

theorem binomDev_div_eq {g q z : Nat} (hg : 0 < g) (hq : 0 < q) (hz : z ≤ q) :
    binomDev g ((z : Rat) / (q : Rat)) =
      (binomDevNum g q z : Rat) / ((2 * g * q ^ (g + 1) : Nat) : Rat) := by
  have hq_rat : (0 : Rat) < (q : Rat) := rat_natCast_pos hq
  have hq_ne : (q : Rat) ≠ 0 := by grind
  let r := (g * z) / q; let a := (g * z) % q
  have ham : a < q := Nat.mod_lt (g * z) hq
  have hgp : (g : Rat) * ((z : Rat) / (q : Rat)) = (r : Rat) + (a : Rat) / (q : Rat) := by
    have h1 := congrArg (fun x : Nat => (x : Rat)) (Nat.div_add_mod (g * z) q)
    simp only [Rat.natCast_add, Rat.natCast_mul] at h1
    rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, ← h1, ← rat_div_add_div,
        Rat.mul_comm (q : Rat) (r : Rat), rat_mul_div_cancel hq_ne]
  have hfl : ratFloorNat ((g : Rat) * ((z : Rat) / (q : Rat))) = r := by
    refine ratFloorNat_unique (by rw [hgp]; have := rat_div_nonneg (rat_natCast_nonneg a) hq_rat; grind) ?_
    rw [hgp]; have h1 := Rat.natCast_le_natCast.mpr (show a + 1 ≤ q by omega); rw [Rat.natCast_add] at h1
    have h2 := rat_div_le_div_of_pos_right h1 hq_rat
    rw [← rat_div_add_div, show (q : Rat) / (q : Rat) = 1 by rw [Rat.div_def, Rat.mul_inv_cancel _ hq_ne]] at h2
    have := rat_div_pos (by decide : (0 : Rat) < 1) hq_rat; grind
  unfold binomDev binomDevNum binomDevNumRow
  rw [hfl, binomDevNumRowAux_eq g q z r a (binomRow g) 0 1 0 rfl, binomRow_length]
  simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_add, Nat.zero_add]
  have hpow_div : ∀ (x : Rat) (k : Nat), (x / (q : Rat)) ^ k = x ^ k / (q : Rat) ^ k := fun x k => by
    induction k with
    | zero => simp only [Rat.pow_zero]; grind
    | succ m ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  have hqpow_ne : (q : Rat) ^ (g + 1) ≠ 0 := by have := rat_pow_pos hq_rat (g + 1); grind
  have hsum : sumRange (g + 1) (fun k =>
      (choose g k : Rat) * ((z : Rat) / (q : Rat)) ^ k * (1 - (z : Rat) / (q : Rat)) ^ (g - k) *
        ((1 - ((g : Rat) * ((z : Rat) / (q : Rat)) - (r : Rat))) * ratAbs ((k : Rat) - (r : Rat)) +
          ((g : Rat) * ((z : Rat) / (q : Rat)) - (r : Rat)) * ratAbs ((k : Rat) - ((r + 1 : Nat) : Rat)))) =
    (1 / (q : Rat) ^ (g + 1)) * sumRange (g + 1) (fun k =>
      ((((binomRow g)[k]?.getD 0) * z ^ k * (q - z) ^ (g - k) *
        ((q - a) * natAbsDiff k r + a * natAbsDiff k (r + 1)) : Nat) : Rat)) := by
    rw [← sumRange_smul]
    refine sumRange_congr (g + 1) _ _ fun k hk => ?_
    have hklen : k < (binomRow g).length := by rw [binomRow_length]; exact hk
    rw [show (binomRow g)[k]?.getD 0 = choose g k by rw [List.getElem?_eq_getElem hklen]; exact binomRow_getElem g k hklen,
        hgp, show (r : Rat) + (a : Rat) / (q : Rat) - (r : Rat) = (a : Rat) / (q : Rat) by grind,
        rat_one_sub_div_nat hq hz, rat_one_sub_div_nat hq (show a ≤ q by omega), hpow_div, hpow_div,
        ← natAbsDiff_cast k r, ← natAbsDiff_cast k (r + 1)]
    simp only [Rat.natCast_mul, Rat.natCast_add, nat_pow_cast]
    have hq_exp : (q : Rat) ^ (g + 1) = (q : Rat) ^ k * (q : Rat) ^ (g - k) * (q : Rat) := by
      rw [Rat.pow_succ]; congr 1
      have hpa : ∀ m n : Nat, (q : Rat) ^ (m + n) = (q : Rat) ^ m * (q : Rat) ^ n := fun m n => by
        induction n with | zero => simp [Nat.add_zero, Rat.mul_one] | succ t ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]
      rw [← hpa, Nat.add_sub_of_le (by omega)]
    have hq1 : (q : Rat) ^ k ≠ 0 := by have := rat_pow_pos hq_rat k; grind
    have hq2 : (q : Rat) ^ (g - k) ≠ 0 := by have := rat_pow_pos hq_rat (g - k); grind
    have hq12 : (q : Rat) ^ k * (q : Rat) ^ (g - k) ≠ 0 := by
      have := rat_mul_pos (rat_pow_pos hq_rat k) (rat_pow_pos hq_rat (g - k)); grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, hq_exp,
        rat_inv_mul_pair hq12 hq_ne, rat_inv_mul_pair hq1 hq2]; grind
  rw [hsum, ← Rat.mul_assoc, show ((2 * g * q ^ (g + 1) : Nat) : Rat) = ((2 * g : Nat) : Rat) * (q : Rat) ^ (g + 1) by rw [Rat.natCast_mul, nat_pow_cast],
      Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_pair (by have := rat_natCast_pos (show 0 < 2 * g by omega); grind) hqpow_ne]; grind

def checkGridLoop (row : List Nat) (g q gq den rhs : Nat) : Nat → Bool
  | 0 => decide (den * (binomDevNumRow row g q 0 + gq) ≤ rhs)
  | z + 1 => decide (den * (binomDevNumRow row g q (z + 1) + gq) ≤ rhs) && checkGridLoop row g q gq den rhs z

def checkGridBound (g h num den : Nat) : Bool :=
  let q := 2 * h
  checkGridLoop (binomRow g) g q (g * q ^ g) den (num * (2 * g * q ^ (g + 1))) h

private theorem checkGridLoop_sound (row : List Nat) (g q gq den rhs : Nat) :
    ∀ m, checkGridLoop row g q gq den rhs m = true →
      ∀ z, z ≤ m → den * (binomDevNumRow row g q z + gq) ≤ rhs
  | 0, h, z, hz => by
    have hz0 : z = 0 := by omega
    subst hz0; exact decide_eq_true_eq.mp h
  | m + 1, h, z, hz => by
    simp only [checkGridLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hzm : z = m + 1; · subst hzm; exact h.1
    · exact checkGridLoop_sound row g q gq den rhs m h.2 z (by omega)

theorem binomDev_le_of_checkGridBound {g h num den : Nat} (hg : 0 < g) (hh : 0 < h) (hden : 0 < den)
    (hchk : checkGridBound g h num den = true) {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomDev g p ≤ (num : Rat) / (den : Rat) := by
  let q := 2 * h; have hq : 0 < q := by omega
  have h1 := binomDev_le_grid hg hh (M := (num : Rat) / (den : Rat) - 1 / ((4 * h : Nat) : Rat))
    (fun z hz => by
      have hle := checkGridLoop_sound (binomRow g) g q (g * q ^ g) den (num * (2 * g * q ^ (g + 1))) h hchk z hz
      rw [binomDev_div_eq hg hq (by omega)]
      have hcast := Rat.natCast_le_natCast.mpr hle
      simp only [Rat.natCast_mul, Rat.natCast_add] at hcast
      have hden_pos : (0 : Rat) < (den : Rat) := rat_natCast_pos hden
      have hD_pos : (0 : Rat) < ((2 * g * q ^ (g + 1) : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos (by omega) (Nat.pow_pos hq))
      have h12q : 1 / ((4 * h : Nat) : Rat) = ((g * q ^ g : Nat) : Rat) / ((2 * g * q ^ (g + 1) : Nat) : Rat) := by
        have heq : 4 * h * (g * q ^ g) = 2 * g * q ^ (g + 1) := by dsimp only [q]; rw [Nat.pow_succ]; grind
        have hce := congrArg (fun x : Nat => (x : Rat)) heq; rw [Rat.natCast_mul] at hce
        have h4pos : (0 : Rat) < ((4 * h : Nat) : Rat) := rat_natCast_pos (by omega)
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        have hmul : ((4 * h : Nat) : Rat)⁻¹ * ((2 * g * q ^ (g + 1) : Nat) : Rat) = ((g * q ^ g : Nat) : Rat) := by
          rw [← hce, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]
        have := congrArg (· * ((2 * g * q ^ (g + 1) : Nat) : Rat)⁻¹) hmul
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this
      suffices (binomDevNum g q z : Rat) / ((2 * g * q ^ (g + 1) : Nat) : Rat) + 1 / ((4 * h : Nat) : Rat) ≤ (num : Rat) / (den : Rat) by grind
      rw [h12q, rat_div_add_div, rat_div_le_iff hD_pos,
          show (num : Rat) / (den : Rat) * ((2 * g * q ^ (g + 1) : Nat) : Rat) =
            ((num : Rat) * ((2 * g * q ^ (g + 1) : Nat) : Rat)) / (den : Rat) by rw [Rat.div_def, Rat.div_def]; grind,
          rat_le_div_iff hden_pos]
      change ((binomDevNumRow (binomRow g) g q z : Rat) + ((g * q ^ g : Nat) : Rat)) * (den : Rat) ≤ _
      simp only [Rat.natCast_mul] at hcast ⊢; grind) hp0 hp1
  grind

end ReserveLiftOpenMeanGrid

end
