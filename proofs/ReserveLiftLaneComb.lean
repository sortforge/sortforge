module

public import ReserveLiftLaneRestrict

/-!
# `ReserveLiftLaneComb`: Binomial Lane-Split Recurrence for `G`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- `binom`, `binom_self`, `binom_fact`: binomial coefficients and `C(a, k) * k! * (a - k)! = a!`
- `allFinMaps_split_last`: binomial splitting of `allFinMaps a (W + 1)` by hits to `Fin.last W`
- `G_succ_W`: exact recurrence for `G v a b (W + 1)` in terms of `G v (a - k) (b - m) W`
- `G_nonneg`, `G_zero_W`: nonnegativity and `W = 0` base case
-/

@[expose] public section

namespace ReserveLiftLaneComb

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords ReserveSweepProb
open PolarSweepConc PolarSweepProdConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly ReserveLiftLaneRestrict

/-! ### Binomial Coefficients -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ a b, a < b → binom a b = 0 := fun a => by
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ r ihr =>
        intro b hb; cases b with | zero => omega | succ s =>
          simp only [binom, ihr s (by omega), ihr (s + 1) (by omega)]
    simp only [binom, ih, hgt k (k + 1) (by omega)]

theorem binom_fact (a k : Nat) (hk : k ≤ a) :
    binom a k * (fact k * fact (a - k)) = fact a := by
  induction a generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero => simp only [binom, fact, Nat.sub_zero, Nat.one_mul]
    | succ j =>
      by_cases hj : j = n
      · subst hj; rw [binom_self, Nat.sub_self]; simp [fact]
      · have h1 := ih j (by omega)
        have h2 := ih (j + 1) (by omega)
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        have hstep1 : binom n j * (fact (j + 1) * fact (n - j)) = (j + 1) * fact n := by
          conv => lhs; arg 2; arg 1; rw [fact]
          rw [show binom n j * ((j + 1) * fact j * fact (n - j)) =
              (j + 1) * (binom n j * (fact j * fact (n - j))) by ac_rfl, h1]
        have hstep2 : binom n (j + 1) * (fact (j + 1) * fact (n - j)) = (n - j) * fact n := by
          conv => lhs; arg 2; arg 2; rw [hsub, fact]
          rw [hsub, show binom n (j + 1) * (fact (j + 1) * ((n - (j + 1) + 1) * fact (n - (j + 1)))) =
              (n - (j + 1) + 1) * (binom n (j + 1) * (fact (j + 1) * fact (n - (j + 1)))) by ac_rfl, h2]
        rw [binom, Nat.add_mul, show n + 1 - (j + 1) = n - j by omega, hstep1, hstep2, ← Nat.add_mul,
            show j + 1 + (n - j) = n + 1 by omega, fact]

private theorem sumRange_pascal (a : Nat) (T : Nat → Rat) :
    sumRange (a + 1) (fun k => (binom a k : Rat) * T k) +
    sumRange (a + 1) (fun k => (binom a k : Rat) * T (k + 1)) =
    sumRange (a + 2) (fun k => (binom (a + 1) k : Rat) * T k) := by
  rw [sumRange_succ_shift a (fun k => (binom a k : Rat) * T k),
      sumRange_succ_shift (a + 1) (fun k => (binom (a + 1) k : Rat) * T k)]
  conv => lhs; arg 2; rw [sumRange]
  conv => rhs; arg 2; rw [sumRange]
  have hmid : sumRange a (fun k => (binom a (k + 1) : Rat) * T (k + 1)) +
      sumRange a (fun k => (binom a k : Rat) * T (k + 1)) =
      sumRange a (fun k => (binom (a + 1) (k + 1) : Rat) * T (k + 1)) := by
    rw [← sumRange_add]; refine sumRange_congr a _ _ fun k _ => ?_
    rw [binom, Rat.natCast_add]; grind
  have hb0 : binom a 0 = 1 := by cases a <;> rfl
  have hb0' : binom (a + 1) 0 = 1 := rfl
  rw [hb0, hb0', binom_self a, binom_self (a + 1)]; grind

/-! ### Splitting `allFinMaps a (W + 1)` by Hits to `Fin.last W` -/

def countLast {a W : Nat} (c : Fin a → Fin (W + 1)) : Nat :=
  (List.finRange a).countP fun i => c i == Fin.last W

def maskFirst {a W : Nat} (c : Fin a → Fin (W + 1)) (l : Fin W) : Bool :=
  (List.finRange a).any fun i => c i == l.castSucc

def maskAll {a W : Nat} (c : Fin a → Fin W) (l : Fin W) : Bool :=
  (List.finRange a).any fun i => c i == l

private theorem countLast_snoc_last {n W : Nat} (g : Fin n → Fin (W + 1)) :
    countLast (snocFin g (Fin.last W)) = countLast g + 1 := by
  unfold countLast; rw [finRange_succ_last, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
  have h1 : (List.finRange n).countP ((fun i => snocFin g (Fin.last W) i == Fin.last W) ∘ Fin.castSucc) =
      (List.finRange n).countP (fun i => g i == Fin.last W) :=
    List.countP_congr fun i _ => by simp [Function.comp, snocFin, Fin.castSucc, i.isLt]
  rw [h1]; simp [snocFin]

private theorem maskFirst_snoc_last {n W : Nat} (g : Fin n → Fin (W + 1)) :
    maskFirst (snocFin g (Fin.last W)) = maskFirst g := by
  funext l; unfold maskFirst; rw [finRange_succ_last, List.any_append, List.any_map, List.any_cons, List.any_nil]
  have h1 : (List.finRange n).any ((fun i => snocFin g (Fin.last W) i == l.castSucc) ∘ Fin.castSucc) =
      (List.finRange n).any (fun i => g i == l.castSucc) :=
    Bool.eq_iff_iff.mpr (by simp [Function.comp, snocFin, Fin.castSucc])
  have hne : Fin.last W ≠ l.castSucc := fun e => by have := congrArg Fin.val e; simp [Fin.last, Fin.castSucc] at this; omega
  rw [h1]; simp [snocFin, beq_eq_false_iff_ne.mpr hne]

private theorem countLast_snoc_cast {n W : Nat} (g : Fin n → Fin (W + 1)) (u' : Fin W) :
    countLast (snocFin g u'.castSucc) = countLast g := by
  unfold countLast; rw [finRange_succ_last, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
  have h1 : (List.finRange n).countP ((fun i => snocFin g u'.castSucc i == Fin.last W) ∘ Fin.castSucc) =
      (List.finRange n).countP (fun i => g i == Fin.last W) :=
    List.countP_congr fun i _ => by simp [Function.comp, snocFin, Fin.castSucc, i.isLt]
  have hne : u'.castSucc ≠ Fin.last W := fun e => by have := congrArg Fin.val e; simp [Fin.last, Fin.castSucc] at this; omega
  rw [h1]; simp [snocFin, beq_eq_false_iff_ne.mpr hne]

private theorem maskFirst_snoc_cast {n W : Nat} (g : Fin n → Fin (W + 1)) (u' : Fin W) :
    maskFirst (snocFin g u'.castSucc) = fun l => maskFirst g l || (u' == l) := by
  funext l; unfold maskFirst; rw [finRange_succ_last, List.any_append, List.any_map, List.any_cons, List.any_nil]
  have h1 : (List.finRange n).any ((fun i => snocFin g u'.castSucc i == l.castSucc) ∘ Fin.castSucc) =
      (List.finRange n).any (fun i => g i == l.castSucc) :=
    Bool.eq_iff_iff.mpr (by simp [Function.comp, snocFin, Fin.castSucc])
  have hbeq : (u'.castSucc == l.castSucc) = (u' == l) :=
    Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff, Fin.castSucc])
  rw [h1]; simp [snocFin, hbeq]

theorem allFinMaps_split_last {W : Nat} :
    ∀ (a : Nat) (F : Nat → (Fin W → Bool) → Rat),
      sumListRat (fun c => F (countLast c) (maskFirst c)) (allFinMaps a (W + 1)) =
      sumRange (a + 1) fun k => (binom a k : Rat) *
        sumListRat (fun c' => F k (maskAll c')) (allFinMaps (a - k) W) := by
  intro a
  induction a with
  | zero =>
    intro F
    have hm : maskFirst (W := W) Fin.elim0 = maskAll (W := W) Fin.elim0 := funext fun _ => rfl
    simp only [allFinMaps, sumListRat, sumRange, binom, countLast, List.finRange_zero, List.countP_nil,
      Nat.sub_zero, hm, Rat.zero_add, Rat.add_zero, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
  | succ n ih =>
    intro F
    rw [allFinMaps_succ_sum, sumListRat_finRange_succ]
    have hterm2 : sumListRat (fun g => F (countLast (snocFin g (Fin.last W))) (maskFirst (snocFin g (Fin.last W)))) (allFinMaps n (W + 1)) =
        sumRange (n + 1) (fun k => (binom n k : Rat) * sumListRat (fun c' => F (k + 1) (maskAll c')) (allFinMaps (n - k) W)) := by
      rw [sumListRat_congr fun g _ => by rw [countLast_snoc_last g, maskFirst_snoc_last g]]
      exact ih (fun k m => F (k + 1) m)
    have hterm1 : sumListRat (fun u' => sumListRat (fun g => F (countLast (snocFin g u'.castSucc)) (maskFirst (snocFin g u'.castSucc))) (allFinMaps n (W + 1))) (List.finRange W) =
        sumRange (n + 1) (fun k => (binom n k : Rat) * sumListRat (fun c' => F k (maskAll c')) (allFinMaps (n - k + 1) W)) := by
      have hinner : ∀ u' : Fin W, sumListRat (fun g => F (countLast (snocFin g u'.castSucc)) (maskFirst (snocFin g u'.castSucc))) (allFinMaps n (W + 1)) =
          sumRange (n + 1) (fun k => (binom n k : Rat) * sumListRat (fun c' => F k (fun l => maskAll c' l || (u' == l))) (allFinMaps (n - k) W)) := fun u' => by
        rw [sumListRat_congr fun g _ => by rw [countLast_snoc_cast g u', maskFirst_snoc_cast g u']]
        exact ih (fun k m => F k (fun l => m l || (u' == l)))
      rw [sumListRat_congr fun u' _ => hinner u', sumRange_sumListRat_swap]
      refine sumRange_congr (n + 1) _ _ fun k _ => ?_
      rw [sumListRat_smul]; congr 1; rw [allFinMaps_succ_sum]
      refine sumListRat_congr fun u' _ => sumListRat_congr fun c' _ => ?_
      congr 1; funext l; exact (any_finRange_snoc c' u' l).symm
    rw [hterm1, hterm2]
    let T : Nat → Rat := fun k => sumListRat (fun c' => F k (maskAll c')) (allFinMaps (n + 1 - k) W)
    have h1 : sumRange (n + 1) (fun k => (binom n k : Rat) * sumListRat (fun c' => F k (maskAll c')) (allFinMaps (n - k + 1) W)) =
        sumRange (n + 1) (fun k => (binom n k : Rat) * T k) :=
      sumRange_congr (n + 1) _ _ fun k hk => by dsimp only [T]; rw [show n + 1 - k = n - k + 1 by omega]
    have h2 : sumRange (n + 1) (fun k => (binom n k : Rat) * sumListRat (fun c' => F (k + 1) (maskAll c')) (allFinMaps (n - k) W)) =
        sumRange (n + 1) (fun k => (binom n k : Rat) * T (k + 1)) :=
      sumRange_congr (n + 1) _ _ fun k _ => by dsimp only [T]; rw [show n + 1 - (k + 1) = n - k by omega]
    rw [h1, h2]; exact sumRange_pascal n T

/-! ### Exact Recurrence and Base Cases for `G` -/

theorem G_succ_W (v : Rat) (a b W : Nat) :
    G v a b (W + 1) =
    sumRange (a + 1) fun k => sumRange (b + 1) fun m =>
      (binom a k : Rat) * (binom b m : Rat) *
        (if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W := by
  unfold G
  have hdh : ∀ (cA : Fin a → Fin (W + 1)) (cB : Fin b → Fin (W + 1)),
      v ^ dhPair cA cB =
      (if 0 < countLast cA && 0 < countLast cB then v else 1) *
      v ^ (List.finRange W).countP (fun l => maskFirst cA l && maskFirst cB l) := fun cA cB => by
    unfold dhPair; rw [finRange_succ_last, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
    have h1 : (List.finRange W).countP ((fun l => (List.finRange a).any (fun i => cA i == l) && (List.finRange b).any (fun j => cB j == l)) ∘ Fin.castSucc) =
        (List.finRange W).countP (fun l => maskFirst cA l && maskFirst cB l) := rfl
    have hhitA : (List.finRange a).any (fun i => cA i == Fin.last W) = decide (0 < countLast cA) := by
      unfold countLast; rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, List.countP_pos_iff]
    have hhitB : (List.finRange b).any (fun j => cB j == Fin.last W) = decide (0 < countLast cB) := by
      unfold countLast; rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, List.countP_pos_iff]
    rw [h1, hhitA, hhitB]
    cases decide (0 < countLast cA) <;> cases decide (0 < countLast cB) <;> simp [Rat.pow_succ, Rat.mul_comm]
  have hinner : ∀ cA : Fin a → Fin (W + 1),
      sumListRat (fun cB => v ^ dhPair cA cB) (allFinMaps b (W + 1)) =
      sumRange (b + 1) fun m => (binom b m : Rat) *
        sumListRat (fun cB' => (if 0 < countLast cA && 0 < m then v else 1) *
          v ^ (List.finRange W).countP (fun l => maskFirst cA l && maskAll cB' l)) (allFinMaps (b - m) W) := fun cA => by
    rw [sumListRat_congr fun cB _ => hdh cA cB]
    exact allFinMaps_split_last b (fun m mB => (if 0 < countLast cA && 0 < m then v else 1) *
      v ^ (List.finRange W).countP (fun l => maskFirst cA l && mB l))
  rw [sumListRat_congr fun cA _ => hinner cA]
  rw [allFinMaps_split_last (W := W) a (fun k mA =>
    sumRange (b + 1) fun m => (binom b m : Rat) *
      sumListRat (fun cB' => (if 0 < k && 0 < m then v else 1) *
        v ^ (List.finRange W).countP (fun l => mA l && maskAll cB' l)) (allFinMaps (b - m) W))]
  refine sumRange_congr (a + 1) _ _ fun k _ => ?_
  rw [sumRange_sumListRat_swap, ← sumRange_smul]
  refine sumRange_congr (b + 1) _ _ fun m _ => ?_
  rw [sumListRat_smul]
  have hpull : sumListRat (fun cA' => sumListRat (fun cB' =>
      (if 0 < k && 0 < m then v else 1) * v ^ (List.finRange W).countP (fun l => maskAll cA' l && maskAll cB' l))
      (allFinMaps (b - m) W)) (allFinMaps (a - k) W) =
      (if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W := by
    rw [show G v (a - k) (b - m) W = sumListRat (fun cA' => sumListRat (fun cB' =>
        v ^ (List.finRange W).countP (fun l => maskAll cA' l && maskAll cB' l)) (allFinMaps (b - m) W)) (allFinMaps (a - k) W) from rfl,
        ← sumListRat_smul]
    exact sumListRat_congr fun cA' _ => sumListRat_smul _ _ _
  rw [hpull]
  change (binom a k : Rat) * ((binom b m : Rat) * ((if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W)) =
    (binom a k : Rat) * (binom b m : Rat) * (if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W
  grind

theorem G_nonneg {v : Rat} (hv : 0 ≤ v) (a b W : Nat) : 0 ≤ G v a b W := by
  unfold G
  rw [← show sumListRat (fun _ => (0 : Rat)) (allFinMaps a W) = 0 by rw [sumListRat_const]; grind]
  refine sumListRat_mono fun cA _ => ?_
  rw [← show sumListRat (fun _ => (0 : Rat)) (allFinMaps b W) = 0 by rw [sumListRat_const]; grind]
  exact sumListRat_mono fun cB _ => rat_pow_nonneg hv _

theorem G_zero_W (v : Rat) (a b : Nat) : G v a b 0 = if a = 0 ∧ b = 0 then 1 else 0 := by
  have hnil : ∀ n : Nat, allFinMaps (n + 1) 0 = [] := fun n =>
    List.eq_nil_of_length_eq_zero (by rw [allFinMaps_length, Nat.zero_pow (Nat.succ_pos n)])
  cases a with
  | zero =>
    cases b with
    | zero =>
      simp only [G, allFinMaps, sumListRat, dhPair, List.finRange_zero, List.countP_nil,
        Rat.pow_zero, Rat.add_zero, and_self, ↓reduceIte]
    | succ b' =>
      rw [G, hnil b']
      simp only [allFinMaps, sumListRat, Rat.add_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
  | succ a' =>
    rw [G, hnil a']
    simp only [sumListRat, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and, ↓reduceIte]

end ReserveLiftLaneComb

end
