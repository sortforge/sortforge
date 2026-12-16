module

public import SubtreeBudgetComb

/-!
# `ReserveLiftOpenMean`: Binomial Absolute Deviation Bounds for Opening

Pure core Lean 4.35.0. Defines `binomDev g p` for `g` i.i.d. Bernoulli(`p`) bits
against unbiased integer rounding of `g * p`, and proves symmetry (`binomDev_symm`),
1-Lipschitz continuity (`binomDev_lipschitz`), and half-grid reduction (`binomDev_le_grid`).
-/

@[expose] public section

namespace ReserveLiftOpenMean

open DarbouxLog SubtreeBudgetComb

def ratAbs (x : Rat) : Rat := if 0 ≤ x then x else -x
def ratFloorNat (q : Rat) : Nat := q.num.toNat / q.den
def natAbsDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by unfold ratAbs; split <;> grind
theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by unfold ratAbs; split <;> split <;> grind
theorem ratAbs_le_iff {x b : Rat} : ratAbs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by unfold ratAbs; split <;> grind

theorem natAbsDiff_cast (a b : Nat) : (natAbsDiff a b : Rat) = ratAbs ((a : Rat) - (b : Rat)) := by
  unfold natAbsDiff ratAbs
  by_cases h : a ≤ b
  · have hcast : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h
    have hsub : ((b - a : Nat) : Rat) + (a : Rat) = (b : Rat) := by rw [← Rat.natCast_add, Nat.sub_add_cancel h]
    simp only [h, ↓reduceIte]; split <;> grind
  · have h1 := Rat.natCast_le_natCast.mpr (show b + 1 ≤ a by omega); rw [Rat.natCast_add] at h1
    have hsub : ((a - b : Nat) : Rat) + (b : Rat) = (a : Rat) := by rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]
    simp only [h, ↓reduceIte]; split <;> grind
theorem ratFloorNat_spec {q : Rat} (hq : 0 ≤ q) : (ratFloorNat q : Rat) ≤ q ∧ q < (ratFloorNat q : Rat) + 1 := by
  have hden_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hden_rat : (0 : Rat) < (q.den : Rat) := rat_natCast_pos hden_pos
  have hnum_nn : 0 ≤ q.num := by
    by_cases hnn : 0 ≤ q.num
    · exact hnn
    · exfalso; let k : Nat := (-q.num).toNat
      have hk_pos : 0 < k := by dsimp only [k]; omega
      have hcast : (q.num : Rat) = -(k : Rat) := by rw [show q.num = -(k : Int) by dsimp only [k]; omega, Rat.intCast_neg, Rat.intCast_natCast]
      have hq' := rat_eq_num_div_den q; have hdiv := rat_div_pos (rat_natCast_pos hk_pos) hden_rat
      rw [hq', hcast, Rat.div_def] at hq; rw [Rat.div_def] at hdiv; grind
  have hq_eq : q = (q.num.toNat : Rat) / (q.den : Rat) := by
    rw [← show (q.num : Rat) = (q.num.toNat : Rat) by rw [← Rat.intCast_natCast]; congr 1; omega]; exact rat_eq_num_div_den q
  unfold ratFloorNat; constructor
  · conv => rhs; rw [hq_eq]
    rw [rat_le_div_iff hden_rat, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self q.num.toNat q.den)
  · conv => lhs; rw [hq_eq]
    have hlt : q.num.toNat < (q.num.toNat / q.den + 1) * q.den := by
      have := Nat.div_add_mod q.num.toNat q.den; have := Nat.mod_lt q.num.toNat hden_pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q.num.toNat / q.den) q.den]; omega
    have h1 := Rat.natCast_le_natCast.mpr (show q.num.toNat + 1 ≤ (q.num.toNat / q.den + 1) * q.den by omega)
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_add] at h1; have hinv := rat_inv_pos hden_rat
    have h3 := rat_mul_le_mul_of_nonneg_right (a := (q.num.toNat : Rat) + 1)
      (b := (((q.num.toNat / q.den : Nat) : Rat) + 1) * (q.den : Rat)) (by grind) (by grind : 0 ≤ (q.den : Rat)⁻¹)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h3; rw [Rat.div_def]; grind
theorem ratFloorNat_unique {q : Rat} {r : Nat} (h1 : (r : Rat) ≤ q) (h2 : q < (r : Rat) + 1) : ratFloorNat q = r := by
  have ⟨hf1, hf2⟩ := ratFloorNat_spec (show (0 : Rat) ≤ q by have := rat_natCast_nonneg r; grind)
  by_cases hlt : ratFloorNat q < r
  · exfalso; have := Rat.natCast_le_natCast.mpr (show ratFloorNat q + 1 ≤ r by omega); rw [Rat.natCast_add] at this; grind
  · by_cases hgt : r < ratFloorNat q
    · exfalso; have := Rat.natCast_le_natCast.mpr (show r + 1 ≤ ratFloorNat q by omega); rw [Rat.natCast_add] at this; grind
    · omega
def binomDev (g : Nat) (p : Rat) : Rat :=
  let r := ratFloorNat ((g : Rat) * p); let a := (g : Rat) * p - (r : Rat)
  (1 / ((2 * g : Nat) : Rat)) * sumRange (g + 1) fun k =>
    (choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) *
      ((1 - a) * ratAbs ((k : Rat) - (r : Rat)) + a * ratAbs ((k : Rat) - ((r + 1 : Nat) : Rat)))
private theorem choose_symm {g k : Nat} (hk : k ≤ g) : choose g (g - k) = choose g k := by
  have h1 := choose_mul_fact hk; have h2 := choose_mul_fact (n := g) (k := g - k) (by omega)
  rw [show g - (g - k) = k by omega] at h2
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (g - k)))
  calc choose g (g - k) * (fact k * fact (g - k)) = choose g (g - k) * fact (g - k) * fact k := by rw [Nat.mul_comm (fact k), Nat.mul_assoc]
    _ = fact g := h2
    _ = choose g k * fact k * fact (g - k) := h1.symm
    _ = choose g k * (fact k * fact (g - k)) := by rw [Nat.mul_assoc]
theorem sumRange_shift (f : Nat → Rat) (k : Nat) : sumRange (k + 1) f = f 0 + sumRange k (fun j => f (j + 1)) := by
  induction k with | zero => simp only [sumRange]; grind | succ t iht => rw [sumRange, iht, sumRange]; grind
private theorem sumRange_reverse (n : Nat) (f : Nat → Rat) : sumRange (n + 1) (fun k => f (n - k)) = sumRange (n + 1) f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_shift (fun k => f (m + 1 - k)) (m + 1), Nat.sub_zero,
        show sumRange (m + 2) f = sumRange (m + 1) f + f (m + 1) from rfl,
        sumRange_congr (m + 1) _ (fun j => f (m - j)) (fun j _ => by rw [show m + 1 - (j + 1) = m - j by omega]), ih]; grind

theorem binomDev_symm {g : Nat} {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binomDev g (1 - p) = binomDev g p := by
  let r := ratFloorNat ((g : Rat) * p); let a := (g : Rat) * p - (r : Rat)
  have hgp_le : (g : Rat) * p ≤ (g : Rat) := by have := rat_mul_le_mul_of_nonneg_right hp1 (rat_natCast_nonneg g); grind
  have ⟨hr1, hr2⟩ := ratFloorNat_spec (rat_mul_nonneg (rat_natCast_nonneg g) hp0)
  change (r : Rat) ≤ (g : Rat) * p at hr1; change (g : Rat) * p < (r : Rat) + 1 at hr2
  have hr_le : r ≤ g := Rat.natCast_le_natCast.mp (by grind)
  have hsub_nat : ∀ x y : Nat, y ≤ x → ((x - y : Nat) : Rat) = (x : Rat) - (y : Rat) := fun x y hxy => by
    have := congrArg (fun t : Nat => (t : Rat)) (Nat.sub_add_cancel hxy); rw [Rat.natCast_add] at this; grind
  unfold binomDev; dsimp only; congr 1; rw [← sumRange_reverse g]
  by_cases ha0 : a = 0
  · have hgp_eq : (g : Rat) * p = (r : Rat) := by dsimp only [a] at ha0; grind
    have h1mp_eq : (g : Rat) * (1 - p) = ((g - r : Nat) : Rat) := by rw [hsub_nat g r hr_le]; grind
    have hfl : ratFloorNat ((g : Rat) * (1 - p)) = g - r := ratFloorNat_unique (by grind) (by grind)
    rw [hfl, show ratFloorNat ((g : Rat) * p) = r from rfl, h1mp_eq, hgp_eq]
    refine sumRange_congr (g + 1) _ _ fun k hk => ?_
    have hkg : k ≤ g := by omega
    rw [choose_symm hkg, show g - (g - k) = k by omega, show 1 - (1 - p) = p by grind]
    have habs : ratAbs (((g - k : Nat) : Rat) - ((g - r : Nat) : Rat)) = ratAbs ((k : Rat) - (r : Rat)) := by
      rw [hsub_nat g k hkg, hsub_nat g r hr_le, show (g : Rat) - (k : Rat) - ((g : Rat) - (r : Rat)) = -((k : Rat) - (r : Rat)) by grind, ratAbs_neg]
    rw [habs]; grind
  · have hr_lt : r < g := by
      by_cases hlt : r < g
      · exact hlt
      · exfalso; have hrg : (r : Rat) = (g : Rat) := congrArg (fun x : Nat => (x : Rat)) (show r = g by omega)
        dsimp only [a] at ha0; grind
    have hsub1 : ((g - 1 - r : Nat) : Rat) = (g : Rat) - 1 - (r : Rat) := by
      have := congrArg (fun t : Nat => (t : Rat)) (show g - 1 - r + r + 1 = g by omega); simp only [Rat.natCast_add] at this; grind
    have hfl : ratFloorNat ((g : Rat) * (1 - p)) = g - 1 - r :=
      ratFloorNat_unique (by dsimp only [a] at ha0; grind) (by dsimp only [a] at ha0; grind)
    rw [hfl, show ratFloorNat ((g : Rat) * p) = r from rfl]
    refine sumRange_congr (g + 1) _ _ fun k hk => ?_
    have hkg : k ≤ g := by omega
    rw [choose_symm hkg, show g - (g - k) = k by omega, show 1 - (1 - p) = p by grind]
    have habs1 : ratAbs (((g - k : Nat) : Rat) - ((g - 1 - r : Nat) : Rat)) = ratAbs ((k : Rat) - ((r + 1 : Nat) : Rat)) := by
      rw [hsub_nat g k hkg, hsub1, Rat.natCast_add,
          show (g : Rat) - (k : Rat) - ((g : Rat) - 1 - (r : Rat)) = -((k : Rat) - ((r : Rat) + (1 : Nat))) by grind, ratAbs_neg]
    have habs2 : ratAbs (((g - k : Nat) : Rat) - ((g - 1 - r + 1 : Nat) : Rat)) = ratAbs ((k : Rat) - (r : Rat)) := by
      rw [hsub_nat g k hkg, Rat.natCast_add, hsub1,
          show (g : Rat) - (k : Rat) - ((g : Rat) - 1 - (r : Rat) + (1 : Nat)) = -((k : Rat) - (r : Rat)) by grind, ratAbs_neg]
    rw [habs1, habs2, hsub1]; grind

def binomExpect : Nat → Rat → (Nat → Rat) → Rat
  | 0, _, f => f 0
  | n + 1, p, f => (1 - p) * binomExpect n p f + p * binomExpect n p (fun k => f (k + 1))

private theorem binomExpect_eq_sumRange (n : Nat) (p : Rat) (f : Nat → Rat) :
    binomExpect n p f = sumRange (n + 1) (fun k => (choose n k : Rat) * p ^ k * (1 - p) ^ (n - k) * f k) := by
  induction n generalizing f with
  | zero => simp only [binomExpect, sumRange, choose, Rat.pow_zero, Nat.sub_self]; grind
  | succ m ih =>
    simp only [binomExpect]; rw [ih f, ih (fun k => f (k + 1)), ← sumRange_smul, ← sumRange_smul]
    have hA : sumRange (m + 1) (fun k => (1 - p) * ((choose m k : Rat) * p ^ k * (1 - p) ^ (m - k) * f k)) =
        (1 - p) ^ (m + 1) * f 0 + sumRange m (fun j => (choose m (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1)) := by
      rw [sumRange_shift]; simp only [choose, Rat.pow_zero, Nat.sub_zero, Rat.pow_succ]; congr 1
      · grind
      · exact sumRange_congr m _ _ fun j hj => by rw [show m - j = (m - (j + 1)) + 1 by omega, Rat.pow_succ]; grind
    have hB : sumRange (m + 1) (fun k => p * ((choose m k : Rat) * p ^ k * (1 - p) ^ (m - k) * f (k + 1))) =
        sumRange m (fun j => (choose m j : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1)) + p ^ (m + 1) * f (m + 1) := by
      rw [show sumRange (m + 1) (fun k => p * ((choose m k : Rat) * p ^ k * (1 - p) ^ (m - k) * f (k + 1))) =
          sumRange m (fun k => p * ((choose m k : Rat) * p ^ k * (1 - p) ^ (m - k) * f (k + 1))) +
          p * ((choose m m : Rat) * p ^ m * (1 - p) ^ (m - m) * f (m + 1)) from rfl,
          choose_self, Nat.sub_self, Rat.pow_zero, Rat.pow_succ]
      congr 1; · exact sumRange_congr m _ _ fun j _ => by rw [Rat.pow_succ]; grind
      · grind
    have hR : sumRange (m + 2) (fun k => (choose (m + 1) k : Rat) * p ^ k * (1 - p) ^ (m + 1 - k) * f k) =
        (1 - p) ^ (m + 1) * f 0 + sumRange m (fun j => (choose (m + 1) (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1)) +
        p ^ (m + 1) * f (m + 1) := by
      rw [sumRange_shift _ (m + 1),
          show sumRange (m + 1) (fun j => (choose (m + 1) (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) * f (j + 1)) =
          sumRange m (fun j => (choose (m + 1) (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) * f (j + 1)) +
          (choose (m + 1) (m + 1) : Rat) * p ^ (m + 1) * (1 - p) ^ (m + 1 - (m + 1)) * f (m + 1) from rfl,
          choose_self, Nat.sub_zero, Nat.sub_self, Rat.pow_zero,
          sumRange_congr m _ (fun j => (choose (m + 1) (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1))
            (fun j _ => by rw [show m + 1 - (j + 1) = m - j by omega]), show choose (m + 1) 0 = 1 from rfl]; grind
    have hmid :
        sumRange m (fun j => (choose m (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1)) +
        sumRange m (fun j => (choose m j : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1)) =
        sumRange m (fun j => (choose (m + 1) (j + 1) : Rat) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (j + 1)) := by
      rw [← sumRange_add]; exact sumRange_congr m _ _ fun j _ => by rw [show choose (m + 1) (j + 1) = choose m j + choose m (j + 1) from rfl, Rat.natCast_add]; grind
    rw [hA, hB, hR]; grind

def coupleExpect : Nat → Rat → Rat → (Nat → Nat → Rat) → Rat
  | 0, _, _, F => F 0 0
  | n + 1, p, q, F => (1 - q) * coupleExpect n p q F + (q - p) * coupleExpect n p q (fun x y => F x (y + 1)) +
      p * coupleExpect n p q (fun x y => F (x + 1) (y + 1))
private theorem coupleExpect_add (n : Nat) (p q : Rat) (F G : Nat → Nat → Rat) :
    coupleExpect n p q (fun x y => F x y + G x y) = coupleExpect n p q F + coupleExpect n p q G := by
  induction n generalizing F G with | zero => rfl | succ m ih => simp only [coupleExpect, ih]; grind
private theorem coupleExpect_sub (n : Nat) (p q : Rat) (F G : Nat → Nat → Rat) :
    coupleExpect n p q (fun x y => F x y - G x y) = coupleExpect n p q F - coupleExpect n p q G := by
  have := coupleExpect_add n p q (fun x y => F x y - G x y) G
  rw [show (fun x y : Nat => F x y - G x y + G x y) = F from funext fun _ => funext fun _ => by grind] at this; grind
private theorem coupleExpect_const (n : Nat) (p q c : Rat) : coupleExpect n p q (fun _ _ => c) = c := by
  induction n with | zero => rfl | succ m ih => simp only [coupleExpect, ih]; grind
private theorem coupleExpect_left (n : Nat) (p q : Rat) (f : Nat → Rat) :
    coupleExpect n p q (fun x _ => f x) = binomExpect n p f := by
  induction n generalizing f with | zero => rfl | succ m ih => simp only [coupleExpect, binomExpect, ih]; grind
private theorem coupleExpect_right (n : Nat) (p q : Rat) (f : Nat → Rat) :
    coupleExpect n p q (fun _ y => f y) = binomExpect n q f := by
  induction n generalizing f with | zero => rfl | succ m ih => simp only [coupleExpect, binomExpect, ih]; grind
private theorem coupleExpect_diff (n : Nat) (p q : Rat) :
    coupleExpect n p q (fun x y => (y : Rat) - (x : Rat)) = (n : Rat) * (q - p) := by
  induction n with
  | zero => simp only [coupleExpect]; grind
  | succ m ih =>
    simp only [coupleExpect, Rat.natCast_add, ih]
    have h1 : coupleExpect m p q (fun x y => ((y : Rat) + 1) - (x : Rat)) = (m : Rat) * (q - p) + 1 := by
      rw [show (fun x y : Nat => ((y : Rat) + 1) - (x : Rat)) = (fun x y : Nat => ((y : Rat) - (x : Rat)) + 1) from
          funext fun _ => funext fun _ => by grind, coupleExpect_add, ih, coupleExpect_const]
    have h2 : coupleExpect m p q (fun x y => ((y : Rat) + 1) - ((x : Rat) + 1)) = (m : Rat) * (q - p) := by
      rw [show (fun x y : Nat => ((y : Rat) + 1) - ((x : Rat) + 1)) = (fun x y : Nat => (y : Rat) - (x : Rat)) from
          funext fun _ => funext fun _ => by grind, ih]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, h1, h2]; grind
private theorem coupleExpect_mono_le {n : Nat} {p q : Rat} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {F G : Nat → Nat → Rat} (h : ∀ x y, x ≤ y → F x y ≤ G x y) : coupleExpect n p q F ≤ coupleExpect n p q G := by
  induction n generalizing F G with
  | zero => exact h 0 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [coupleExpect]
    have h1 := Rat.mul_le_mul_of_nonneg_left (ih h) (by grind : 0 ≤ 1 - q)
    have h2 := Rat.mul_le_mul_of_nonneg_left (ih (fun x y hxy => h x (y + 1) (by omega))) (by grind : 0 ≤ q - p)
    have h3 := Rat.mul_le_mul_of_nonneg_left (ih (fun x y hxy => h (x + 1) (y + 1) (by omega))) hp0; grind
private theorem abs_diff_step {x y u v : Rat} (hxy : x ≤ y) (huv : u ≤ v) :
    -((y - x) + (v - u)) ≤ ratAbs (y - v) - ratAbs (x - u) ∧ ratAbs (y - v) - ratAbs (x - u) ≤ (y - x) + (v - u) := by
  unfold ratAbs; split <;> split <;> grind

private theorem round_diff_abs_le {rp rq x y : Nat} {ap aq : Rat}
    (hap0 : 0 ≤ ap) (hap1 : ap < 1) (haq0 : 0 ≤ aq) (haq1 : aq < 1) (hxy : x ≤ y) (hmean : (rp : Rat) + ap ≤ (rq : Rat) + aq) :
    ratAbs (((1 - aq) * ratAbs ((y : Rat) - (rq : Rat)) + aq * ratAbs ((y : Rat) - ((rq + 1 : Nat) : Rat))) -
      ((1 - ap) * ratAbs ((x : Rat) - (rp : Rat)) + ap * ratAbs ((x : Rat) - ((rp + 1 : Nat) : Rat)))) ≤
      ((y : Rat) - (x : Rat)) + (((rq : Rat) + aq) - ((rp : Rat) + ap)) := by
  have hxy_r : (x : Rat) ≤ (y : Rat) := Rat.natCast_le_natCast.mpr hxy
  rw [Rat.natCast_add rq 1, Rat.natCast_add rp 1, show ((1 : Nat) : Rat) = 1 from rfl, ratAbs_le_iff]
  let d00 := ratAbs ((y : Rat) - (rq : Rat)) - ratAbs ((x : Rat) - (rp : Rat))
  let d01 := ratAbs ((y : Rat) - ((rq : Rat) + 1)) - ratAbs ((x : Rat) - (rp : Rat))
  let d10 := ratAbs ((y : Rat) - (rq : Rat)) - ratAbs ((x : Rat) - ((rp : Rat) + 1))
  let d11 := ratAbs ((y : Rat) - ((rq : Rat) + 1)) - ratAbs ((x : Rat) - ((rp : Rat) + 1))
  by_cases hlt : rp < rq
  · have h1 := abs_diff_step hxy_r (Rat.natCast_le_natCast.mpr (show rp ≤ rq by omega))
    have h2 := abs_diff_step hxy_r (show (rp : Rat) ≤ (rq : Rat) + 1 by have := Rat.natCast_le_natCast.mpr (show rp ≤ rq by omega); grind)
    have h3 := abs_diff_step hxy_r (show (rp : Rat) + 1 ≤ (rq : Rat) by have := Rat.natCast_le_natCast.mpr (show rp + 1 ≤ rq by omega); rw [Rat.natCast_add] at this; grind)
    have h4 := abs_diff_step hxy_r (show (rp : Rat) + 1 ≤ (rq : Rat) + 1 by have := Rat.natCast_le_natCast.mpr (show rp ≤ rq by omega); grind)
    have w1 := rat_mul_nonneg (show (0 : Rat) ≤ 1 - ap by grind) (show (0 : Rat) ≤ 1 - aq by grind)
    have w2 := rat_mul_nonneg (show (0 : Rat) ≤ 1 - ap by grind) haq0
    have w3 := rat_mul_nonneg hap0 (show (0 : Rat) ≤ 1 - aq by grind); have w4 := rat_mul_nonneg hap0 haq0
    have hcomb := by
      have : ((1 - aq) * ratAbs ((y : Rat) - (rq : Rat)) + aq * ratAbs ((y : Rat) - ((rq : Rat) + 1))) -
          ((1 - ap) * ratAbs ((x : Rat) - (rp : Rat)) + ap * ratAbs ((x : Rat) - ((rp : Rat) + 1))) =
          (1 - ap) * (1 - aq) * d00 + (1 - ap) * aq * d01 + ap * (1 - aq) * d10 + ap * aq * d11 := by
        dsimp only [d00, d01, d10, d11]; grind
      exact this
    rw [hcomb]; constructor
    · have m1 := Rat.mul_le_mul_of_nonneg_left h1.1 w1; have m2 := Rat.mul_le_mul_of_nonneg_left h2.1 w2
      have m3 := Rat.mul_le_mul_of_nonneg_left h3.1 w3; have m4 := Rat.mul_le_mul_of_nonneg_left h4.1 w4
      change _ ≤ (1 - ap) * (1 - aq) * d00 at m1; change _ ≤ (1 - ap) * aq * d01 at m2; change _ ≤ ap * (1 - aq) * d10 at m3; change _ ≤ ap * aq * d11 at m4; grind
    · have m1 := Rat.mul_le_mul_of_nonneg_left h1.2 w1; have m2 := Rat.mul_le_mul_of_nonneg_left h2.2 w2
      have m3 := Rat.mul_le_mul_of_nonneg_left h3.2 w3; have m4 := Rat.mul_le_mul_of_nonneg_left h4.2 w4
      change (1 - ap) * (1 - aq) * d00 ≤ _ at m1; change (1 - ap) * aq * d01 ≤ _ at m2; change ap * (1 - aq) * d10 ≤ _ at m3; change ap * aq * d11 ≤ _ at m4; grind
  · have hr_eq : rp = rq := by
      by_cases hgt : rq < rp
      · exfalso; have := Rat.natCast_le_natCast.mpr (show rq + 1 ≤ rp by omega); rw [Rat.natCast_add] at this; grind
      · omega
    subst hr_eq
    have h1 := abs_diff_step hxy_r (Rat.le_refl (a := (rp : Rat)))
    have h2 := abs_diff_step hxy_r (show (rp : Rat) ≤ (rp : Rat) + 1 by grind)
    have h3 := abs_diff_step hxy_r (Rat.le_refl (a := (rp : Rat) + 1))
    rw [show ((1 - aq) * ratAbs ((y : Rat) - (rp : Rat)) + aq * ratAbs ((y : Rat) - ((rp : Rat) + 1))) -
        ((1 - ap) * ratAbs ((x : Rat) - (rp : Rat)) + ap * ratAbs ((x : Rat) - ((rp : Rat) + 1))) =
        (1 - aq) * d00 + (aq - ap) * d01 + ap * d11 by dsimp only [d00, d01, d11]; grind]
    constructor
    · have m1 := Rat.mul_le_mul_of_nonneg_left h1.1 (by grind : 0 ≤ 1 - aq); have m2 := Rat.mul_le_mul_of_nonneg_left h2.1 (by grind : 0 ≤ aq - ap)
      have m3 := Rat.mul_le_mul_of_nonneg_left h3.1 hap0; change _ ≤ (1 - aq) * d00 at m1; change _ ≤ (aq - ap) * d01 at m2; change _ ≤ ap * d11 at m3; grind
    · have m1 := Rat.mul_le_mul_of_nonneg_left h1.2 (by grind : 0 ≤ 1 - aq); have m2 := Rat.mul_le_mul_of_nonneg_left h2.2 (by grind : 0 ≤ aq - ap)
      have m3 := Rat.mul_le_mul_of_nonneg_left h3.2 hap0; change (1 - aq) * d00 ≤ _ at m1; change (aq - ap) * d01 ≤ _ at m2; change ap * d11 ≤ _ at m3; grind

theorem binomDev_lipschitz {g : Nat} (hg : 0 < g) {p q : Rat} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    ratAbs (binomDev g q - binomDev g p) ≤ q - p := by
  let rp := ratFloorNat ((g : Rat) * p); let ap := (g : Rat) * p - (rp : Rat)
  let rq := ratFloorNat ((g : Rat) * q); let aq := (g : Rat) * q - (rq : Rat)
  have ⟨hrp1, hrp2⟩ := ratFloorNat_spec (rat_mul_nonneg (rat_natCast_nonneg g) hp0)
  have ⟨hrq1, hrq2⟩ := ratFloorNat_spec (rat_mul_nonneg (rat_natCast_nonneg g) (show (0 : Rat) ≤ q by grind))
  change (rp : Rat) ≤ (g : Rat) * p at hrp1; change (g : Rat) * p < (rp : Rat) + 1 at hrp2
  change (rq : Rat) ≤ (g : Rat) * q at hrq1; change (g : Rat) * q < (rq : Rat) + 1 at hrq2
  let fp : Nat → Rat := fun k => (1 - ap) * ratAbs ((k : Rat) - (rp : Rat)) + ap * ratAbs ((k : Rat) - ((rp + 1 : Nat) : Rat))
  let fq : Nat → Rat := fun k => (1 - aq) * ratAbs ((k : Rat) - (rq : Rat)) + aq * ratAbs ((k : Rat) - ((rq + 1 : Nat) : Rat))
  have hbp : binomDev g p = (1 / ((2 * g : Nat) : Rat)) * binomExpect g p fp := by unfold binomDev; rw [binomExpect_eq_sumRange]
  have hbq : binomDev g q = (1 / ((2 * g : Nat) : Rat)) * binomExpect g q fq := by unfold binomDev; rw [binomExpect_eq_sumRange]
  have hdiff_eq : binomExpect g q fq - binomExpect g p fp = coupleExpect g p q (fun x y => fq y - fp x) := by
    rw [← coupleExpect_right g p q fq, ← coupleExpect_left g p q fp, ← coupleExpect_sub]
  have hbound_pt : ∀ x y : Nat, x ≤ y →
      -(((y : Rat) - (x : Rat)) + (g : Rat) * (q - p)) ≤ fq y - fp x ∧
      fq y - fp x ≤ ((y : Rat) - (x : Rat)) + (g : Rat) * (q - p) := fun x y hxy => by
    have hmean : (rp : Rat) + ap ≤ (rq : Rat) + aq := by
      have := Rat.mul_le_mul_of_nonneg_left hpq (rat_natCast_nonneg g); dsimp only [ap, aq]; grind
    have hpt := round_diff_abs_le (rp := rp) (rq := rq) (x := x) (y := y)
      (by dsimp only [ap]; grind) (by dsimp only [ap]; grind) (by dsimp only [aq]; grind) (by dsimp only [aq]; grind) hxy hmean
    rwa [ratAbs_le_iff, show ((rq : Rat) + aq) - ((rp : Rat) + ap) = (g : Rat) * (q - p) by dsimp only [ap, aq]; grind] at hpt
  have hhi := coupleExpect_mono_le (n := g) hp0 hpq hq1 (fun x y hxy => (hbound_pt x y hxy).2)
  have hlo := coupleExpect_mono_le (n := g) hp0 hpq hq1 (fun x y hxy => (hbound_pt x y hxy).1)
  rw [coupleExpect_add, coupleExpect_diff, coupleExpect_const] at hhi
  have hneg : coupleExpect g p q (fun x y => -(((y : Rat) - (x : Rat)) + (g : Rat) * (q - p))) =
      -((g : Rat) * (q - p) + (g : Rat) * (q - p)) := by
    have h0 := coupleExpect_add g p q (fun x y => -(((y : Rat) - (x : Rat)) + (g : Rat) * (q - p)))
      (fun x y => ((y : Rat) - (x : Rat)) + (g : Rat) * (q - p))
    rw [show (fun x y : Nat => -(((y : Rat) - (x : Rat)) + (g : Rat) * (q - p)) + (((y : Rat) - (x : Rat)) + (g : Rat) * (q - p))) =
        fun _ _ => 0 from funext fun _ => funext fun _ => by grind,
        coupleExpect_const, coupleExpect_add, coupleExpect_diff, coupleExpect_const] at h0; grind
  rw [hneg] at hlo
  have hinv_nn : (0 : Rat) ≤ 1 / ((2 * g : Nat) : Rat) := rat_div_nonneg (by grind) (rat_natCast_pos (by omega))
  have hcancel : (1 / ((2 * g : Nat) : Rat)) * ((g : Rat) * (q - p) + (g : Rat) * (q - p)) = q - p := by
    rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl, Rat.div_def, Rat.one_mul]
    have hgne : (g : Rat) ≠ 0 := by have := rat_natCast_pos hg; grind
    rw [show (2 * (g : Rat))⁻¹ * ((g : Rat) * (q - p) + (g : Rat) * (q - p)) =
        ((2 * (g : Rat))⁻¹ * (2 * (g : Rat))) * (q - p) by grind, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]
  rw [hbp, hbq, show 1 / ((2 * g : Nat) : Rat) * binomExpect g q fq - 1 / ((2 * g : Nat) : Rat) * binomExpect g p fp =
      1 / ((2 * g : Nat) : Rat) * (binomExpect g q fq - binomExpect g p fp) by grind, hdiff_eq, ratAbs_le_iff]
  exact ⟨by have := Rat.mul_le_mul_of_nonneg_left hlo hinv_nn; grind,
         by have := Rat.mul_le_mul_of_nonneg_left hhi hinv_nn; grind⟩

theorem binomDev_le_grid {g h : Nat} (hg : 0 < g) (hh : 0 < h) {M : Rat}
    (hgrid : ∀ z, z ≤ h → binomDev g ((z : Rat) / ((2 * h : Nat) : Rat)) ≤ M)
    {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binomDev g p ≤ M + 1 / ((4 * h : Nat) : Rat) := by
  suffices hhalf : ∀ p' : Rat, 0 ≤ p' → p' ≤ 1 / 2 → binomDev g p' ≤ M + 1 / ((4 * h : Nat) : Rat) by
    by_cases hp : p ≤ 1 / 2; · exact hhalf p hp0 hp
    · rw [← binomDev_symm hp0 hp1]; exact hhalf (1 - p) (by grind) (by grind)
  intro p' hp0' hp1'; let q := 2 * h
  have hq_pos : (0 : Rat) < (q : Rat) := rat_natCast_pos (by omega)
  have hqp_le : (q : Rat) * p' ≤ (h : Rat) := by
    have hq_eq : (q : Rat) = 2 * (h : Rat) := by dsimp only [q]; rw [Rat.natCast_mul]; rfl
    have hmul := Rat.mul_le_mul_of_nonneg_left hp1' (rat_natCast_nonneg q); rw [hq_eq] at hmul ⊢; grind
  let z0 := ratFloorNat ((q : Rat) * p')
  have ⟨hz1, hz2⟩ := ratFloorNat_spec (rat_mul_nonneg (rat_natCast_nonneg q) hp0')
  change (z0 : Rat) ≤ (q : Rat) * p' at hz1; change (q : Rat) * p' < (z0 : Rat) + 1 at hz2
  have hz0_le : z0 ≤ h := Rat.natCast_le_natCast.mp (by grind)
  have h4h : ((4 * h : Nat) : Rat) = 2 * (q : Rat) := by dsimp only [q]; rw [Rat.natCast_mul, Rat.natCast_mul]; grind
  have hmul2 : ∀ n : Nat, (n : Rat) / (q : Rat) * (2 * (q : Rat)) = 2 * (n : Rat) := fun n => by
    rw [Rat.div_def, Rat.mul_comm 2 (q : Rat), ← Rat.mul_assoc, Rat.mul_assoc (n : Rat), Rat.inv_mul_cancel _ (by grind)]; grind
  by_cases hmid : (q : Rat) * p' - (z0 : Rat) ≤ 1 / 2
  · have hp_ge : (z0 : Rat) / (q : Rat) ≤ p' := (rat_div_le_iff hq_pos).mpr (by grind)
    have hlip := binomDev_lipschitz hg (rat_div_nonneg (rat_natCast_nonneg z0) hq_pos) hp_ge (by grind)
    rw [ratAbs_le_iff] at hlip
    have hdist : p' - (z0 : Rat) / (q : Rat) ≤ 1 / ((4 * h : Nat) : Rat) := by
      rw [h4h, rat_le_div_iff (by grind : 0 < 2 * (q : Rat)), show (p' - (z0 : Rat) / (q : Rat)) * (2 * (q : Rat)) = p' * (2 * (q : Rat)) - (z0 : Rat) / (q : Rat) * (2 * (q : Rat)) by grind, hmul2 z0]; grind
    have hgz := hgrid z0 hz0_le; grind
  · have hz0_lt : z0 < h := by
      by_cases hlt : z0 < h
      · exact hlt
      · exfalso; have heq : (z0 : Rat) = (h : Rat) := congrArg (fun x : Nat => (x : Rat)) (show z0 = h by omega); grind
    have hp_le : p' ≤ ((z0 + 1 : Nat) : Rat) / (q : Rat) := by rw [rat_le_div_iff hq_pos, Rat.natCast_add]; grind
    have hz1_le1 : ((z0 + 1 : Nat) : Rat) / (q : Rat) ≤ 1 := by rw [rat_div_le_iff hq_pos, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (by omega)
    have hlip := binomDev_lipschitz hg hp0' hp_le hz1_le1
    rw [ratAbs_le_iff] at hlip
    have hdist : ((z0 + 1 : Nat) : Rat) / (q : Rat) - p' ≤ 1 / ((4 * h : Nat) : Rat) := by
      rw [h4h, rat_le_div_iff (by grind : 0 < 2 * (q : Rat)), show (((z0 + 1 : Nat) : Rat) / (q : Rat) - p') * (2 * (q : Rat)) = ((z0 + 1 : Nat) : Rat) / (q : Rat) * (2 * (q : Rat)) - p' * (2 * (q : Rat)) by grind, hmul2 (z0 + 1), Rat.natCast_add]; grind
    have hgz := hgrid (z0 + 1) (by omega); grind

end ReserveLiftOpenMean

end
