module

public import ReserveLiftLaneComb

/-!
# `ReserveLiftLaneEGFBase`: Finite Truncated Diagonal EGF Upper Bound on `G`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- `ge_one_of_pos_le_ln`: `0 < t → QReal.ofRat t ≤ ln u → 1 ≤ u`
- `egfG`, `egfG_zero_W`, `egfG_succ_W_le`, `egfG_le_pow`
- `G_diag_le_egf`: `G v x x W ≤ (x!)^2 / t^(2x) * fQuad v (truncExp x t)^W`
-/

@[expose] public section

namespace ReserveLiftLaneEGFBase

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords ReserveSweepProb
open PolarSweepConc PolarSweepProdConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly
open ReserveLiftLaneRestrict ReserveLiftLaneComb

/-! ### Helper Lemmas on `ln` and `sumRange` -/

theorem ge_one_of_pos_le_ln {t u : Rat} (ht : 0 < t) (h : QReal.ofRat t ≤ ln u) : 1 ≤ u := by
  by_cases h1 : 1 ≤ u
  · exact h1
  · exfalso
    have hln0 : ln u ≤ QReal.ofRat 0 := by
      by_cases h0 : 0 < u
      · have := ln_mono h0 (by grind : u ≤ 1); rwa [ln_one] at this
      · simp only [ln, h1, h0, ↓reduceDIte]; exact QReal.le_refl _
    have := QReal.ofRat_le_ofRat.mp (QReal.le_trans h hln0)
    grind

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumRange]; rw [sumRange_const]; grind
  | succ k ih =>
    conv => lhs; rw [sumRange]
    rw [ih, ← sumRange_add]
    exact sumRange_congr n _ _ fun j _ => rfl

private theorem sumRange_triangle_eq (N : Nat) (f : Nat → Nat → Rat) :
    sumRange (N + 1) (fun a => sumRange (a + 1) (fun k => f k (a - k))) =
    sumRange (N + 1) (fun k => sumRange (N + 1 - k) (fun p => f k p)) := by
  induction N with
  | zero => simp only [sumRange, Nat.sub_zero, Rat.zero_add]
  | succ n ih =>
    conv => lhs; rw [sumRange]
    rw [ih]
    have hsplit : sumRange (n + 2) (fun k => sumRange (n + 2 - k) (fun p => f k p)) =
        sumRange (n + 1) (fun k => sumRange (n + 1 - k) (fun p => f k p)) +
        sumRange (n + 1) (fun k => f k (n + 1 - k)) + f (n + 1) 0 := by
      conv => lhs; rw [sumRange]
      have hlast : sumRange (n + 2 - (n + 1)) (fun p => f (n + 1) p) = f (n + 1) 0 := by
        rw [show n + 2 - (n + 1) = 1 by omega]; simp only [sumRange, Rat.zero_add]
      rw [hlast, ← sumRange_add]
      congr 1
      refine sumRange_congr (n + 1) _ _ fun k hk => ?_
      rw [show n + 2 - k = (n + 1 - k) + 1 by omega, sumRange]
    rw [hsplit]
    conv => lhs; arg 2; rw [sumRange]
    rw [Nat.sub_self]; grind

private theorem sumRange_le_of_le (a b : Nat) (hab : a ≤ b) (f : Nat → Rat) (hf : ∀ k, 0 ≤ f k) :
    sumRange a f ≤ sumRange b f := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Rat.le_refl
  | succ n ih =>
    by_cases h : a ≤ n
    · rw [sumRange]; have := ih h; have := hf n; grind
    · rw [show a = n + 1 by omega]; exact Rat.le_refl

theorem sumRange_triangle_le (N : Nat) (f : Nat → Nat → Rat) (hf : ∀ k p, 0 ≤ f k p) :
    sumRange (N + 1) (fun a => sumRange (a + 1) (fun k => f k (a - k))) ≤
    sumRange (N + 1) (fun k => sumRange (N + 1) (fun p => f k p)) := by
  rw [sumRange_triangle_eq]
  exact sumRange_mono (N + 1) _ _ fun k _ => sumRange_le_of_le (N + 1 - k) (N + 1) (by omega) (f k) (hf k)

theorem sumRange_nonneg (n : Nat) (f : Nat → Rat) (hf : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumRange n f := by
  rw [← show sumRange n (fun _ => (0 : Rat)) = 0 by rw [sumRange_const]; grind]
  exact sumRange_mono n _ _ hf

/-! ### Truncated Diagonal EGF Bound on `G v a b W` -/

def egfG (N : Nat) (v t : Rat) (W : Nat) : Rat :=
  sumRange (N + 1) fun a => sumRange (N + 1) fun b =>
    G v a b W * (t ^ a / (fact a : Rat)) * (t ^ b / (fact b : Rat))

theorem egfG_zero_W (N : Nat) (v t : Rat) : egfG N v t 0 = 1 := by
  unfold egfG
  rw [sumRange_succ_shift N]
  have h0 : sumRange (N + 1) (fun b => G v 0 b 0 * (t ^ 0 / (fact 0 : Rat)) * (t ^ b / (fact b : Rat))) = 1 := by
    rw [sumRange_succ_shift N]
    have hrest : sumRange N (fun b => G v 0 (b + 1) 0 * (t ^ 0 / (fact 0 : Rat)) * (t ^ (b + 1) / (fact (b + 1) : Rat))) = 0 := by
      rw [sumRange_congr N _ (fun _ => (0 : Rat)) fun b _ => by rw [G_zero_W]; simp, sumRange_const]; grind
    rw [hrest, G_zero_W]; simp only [and_self, ↓reduceIte, fact, Rat.pow_zero]; grind
  have hrest : sumRange N (fun a => sumRange (N + 1) (fun b => G v (a + 1) b 0 * (t ^ (a + 1) / (fact (a + 1) : Rat)) * (t ^ b / (fact b : Rat)))) = 0 := by
    rw [sumRange_congr N _ (fun _ => (0 : Rat)) fun a _ => by
      rw [sumRange_congr (N + 1) _ (fun _ => (0 : Rat)) fun b _ => by rw [G_zero_W]; simp, sumRange_const]; grind,
      sumRange_const]; grind
  rw [h0, hrest, Rat.add_zero]

private theorem egf_single_lane_eq (N : Nat) (v t : Rat) :
    sumRange (N + 1) (fun k => sumRange (N + 1) (fun m =>
      (if 0 < k && 0 < m then v else 1) * (t ^ k / (fact k : Rat)) * (t ^ m / (fact m : Rat)))) =
    fQuad v (truncExp N t) := by
  let T : Rat := truncExp N t
  let c : Nat → Rat := fun k => t ^ k / (fact k : Rat)
  have hc0 : c 0 = 1 := by dsimp only [c]; simp only [fact, Rat.pow_zero]; grind
  have hsum_c : sumRange (N + 1) c = T := rfl
  have hsum_pos : sumRange (N + 1) (fun k => (if 0 < k then (1 : Rat) else 0) * c k) = T - 1 := by
    have h1 := sumRange_succ_shift N (fun k => (if 0 < k then (1 : Rat) else 0) * c k)
    have h2 := sumRange_succ_shift N c
    have h3 : sumRange N (fun k => (if 0 < k + 1 then (1 : Rat) else 0) * c (k + 1)) = sumRange N (fun k => c (k + 1)) :=
      sumRange_congr N _ _ fun k _ => by simp
    rw [h3] at h1; simp only [Nat.lt_irrefl, ↓reduceIte, Rat.zero_mul, Rat.zero_add] at h1
    rw [hc0] at h2; rw [h1]; change sumRange N (fun k => c (k + 1)) = sumRange (N + 1) c - 1; grind
  have hsplit : ∀ k m : Nat,
      (if 0 < k && 0 < m then v else 1) * c k * c m =
      c k * c m + (v - 1) * ((if 0 < k then (1 : Rat) else 0) * c k) * ((if 0 < m then (1 : Rat) else 0) * c m) := fun k m => by
    by_cases hk : 0 < k <;> by_cases hm : 0 < m <;> simp [hk, hm] <;> grind
  have hinner : ∀ k : Nat, sumRange (N + 1) (fun m => (if 0 < k && 0 < m then v else 1) * c k * c m) =
      c k * T + (v - 1) * ((if 0 < k then (1 : Rat) else 0) * c k) * (T - 1) := fun k => by
    rw [sumRange_congr (N + 1) _ _ fun m _ => hsplit k m, sumRange_add, sumRange_smul, sumRange_smul, hsum_c, hsum_pos]
  rw [sumRange_congr (N + 1) _ _ fun k _ => hinner k, sumRange_add]
  have h1 : sumRange (N + 1) (fun k => c k * T) = T * T := by
    rw [sumRange_congr (N + 1) _ (fun k => T * c k) fun _ _ => Rat.mul_comm _ _, sumRange_smul, hsum_c]
  have h2 : sumRange (N + 1) (fun k => (v - 1) * ((if 0 < k then (1 : Rat) else 0) * c k) * (T - 1)) =
      (v - 1) * (T - 1) * (T - 1) := by
    rw [sumRange_congr (N + 1) _ (fun k => ((v - 1) * (T - 1)) * ((if 0 < k then (1 : Rat) else 0) * c k)) fun _ _ => by grind,
        sumRange_smul, hsum_pos]
  rw [h1, h2]; unfold fQuad; grind

private theorem binom_term_split {t : Rat} {a k : Nat} (hk : k ≤ a) :
    (binom a k : Rat) * (t ^ a / (fact a : Rat)) =
    (t ^ k / (fact k : Rat)) * (t ^ (a - k) / (fact (a - k) : Rat)) := by
  have hbf : (binom a k : Rat) * ((fact k : Rat) * (fact (a - k) : Rat)) = (fact a : Rat) := by
    have := congrArg (fun n : Nat => (n : Rat)) (binom_fact a k hk)
    rwa [Rat.natCast_mul, Rat.natCast_mul] at this
  have hfa : (fact a : Rat) ≠ 0 := by have := rat_natCast_pos (fact_pos a); grind
  have hfk : (fact k : Rat) ≠ 0 := by have := rat_natCast_pos (fact_pos k); grind
  have hfak : (fact (a - k) : Rat) ≠ 0 := by have := rat_natCast_pos (fact_pos (a - k)); grind
  have hpow : t ^ a = t ^ k * t ^ (a - k) := by
    conv => lhs; rw [show a = k + (a - k) by omega]
    exact PolarSweepConc.rat_pow_add t k (a - k)
  rw [hpow, Rat.div_def, Rat.div_def, Rat.div_def]
  have hrat : (binom a k : Rat) * (fact a : Rat)⁻¹ = (fact k : Rat)⁻¹ * (fact (a - k) : Rat)⁻¹ := by
    have hmul : (binom a k : Rat) * (fact a : Rat)⁻¹ * ((fact k : Rat) * (fact (a - k) : Rat)) =
        (fact k : Rat)⁻¹ * (fact (a - k) : Rat)⁻¹ * ((fact k : Rat) * (fact (a - k) : Rat)) := by
      rw [show (binom a k : Rat) * (fact a : Rat)⁻¹ * ((fact k : Rat) * (fact (a - k) : Rat)) =
          ((binom a k : Rat) * ((fact k : Rat) * (fact (a - k) : Rat))) * (fact a : Rat)⁻¹ by grind,
          hbf, Rat.mul_inv_cancel _ hfa,
          show (fact k : Rat)⁻¹ * (fact (a - k) : Rat)⁻¹ * ((fact k : Rat) * (fact (a - k) : Rat)) =
          ((fact k : Rat)⁻¹ * (fact k : Rat)) * ((fact (a - k) : Rat)⁻¹ * (fact (a - k) : Rat)) by grind,
          Rat.inv_mul_cancel _ hfk, Rat.inv_mul_cancel _ hfak, Rat.mul_one]
    have h := congrArg (fun z => z * ((fact k : Rat) * (fact (a - k) : Rat))⁻¹) hmul
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one,
        Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h
    exact h
  calc (binom a k : Rat) * (t ^ k * t ^ (a - k) * (fact a : Rat)⁻¹)
      = ((binom a k : Rat) * (fact a : Rat)⁻¹) * (t ^ k * t ^ (a - k)) := by grind
    _ = ((fact k : Rat)⁻¹ * (fact (a - k) : Rat)⁻¹) * (t ^ k * t ^ (a - k)) := by rw [hrat]
    _ = t ^ k * (fact k : Rat)⁻¹ * (t ^ (a - k) * (fact (a - k) : Rat)⁻¹) := by grind

theorem egfG_succ_W_le (N : Nat) {v t : Rat} (hv : 0 ≤ v) (ht : 0 ≤ t) (W : Nat) :
    egfG N v t (W + 1) ≤ fQuad v (truncExp N t) * egfG N v t W := by
  let w : Nat → Nat → Rat := fun k m =>
    (if 0 < k && 0 < m then v else 1) * (t ^ k / (fact k : Rat)) * (t ^ m / (fact m : Rat))
  let g : Nat → Nat → Rat := fun p q =>
    G v p q W * (t ^ p / (fact p : Rat)) * (t ^ q / (fact q : Rat))
  have hw_nn : ∀ k m, 0 ≤ w k m := fun k m =>
    rat_mul_nonneg (rat_mul_nonneg (by split <;> grind) (rat_div_nonneg (rat_pow_nonneg ht k) (rat_natCast_pos (fact_pos k))))
      (rat_div_nonneg (rat_pow_nonneg ht m) (rat_natCast_pos (fact_pos m)))
  have hg_nn : ∀ p q, 0 ≤ g p q := fun p q =>
    rat_mul_nonneg (rat_mul_nonneg (G_nonneg hv p q W) (rat_div_nonneg (rat_pow_nonneg ht p) (rat_natCast_pos (fact_pos p))))
      (rat_div_nonneg (rat_pow_nonneg ht q) (rat_natCast_pos (fact_pos q)))
  have hrewrite : egfG N v t (W + 1) =
      sumRange (N + 1) (fun a => sumRange (a + 1) (fun k =>
        sumRange (N + 1) (fun b => sumRange (b + 1) (fun m => w k m * g (a - k) (b - m))))) := by
    unfold egfG; refine sumRange_congr (N + 1) _ _ fun a _ => ?_
    have hinner : ∀ b, b < N + 1 → G v a b (W + 1) * (t ^ a / (fact a : Rat)) * (t ^ b / (fact b : Rat)) =
        sumRange (a + 1) (fun k => sumRange (b + 1) (fun m => w k m * g (a - k) (b - m))) := fun b _ => by
      rw [G_succ_W]
      have pullR : ∀ (n : Nat) (f : Nat → Rat) (c : Rat), sumRange n f * c = sumRange n (fun j => f j * c) := fun n f c => by
        rw [Rat.mul_comm, ← sumRange_smul]; exact sumRange_congr n _ _ fun _ _ => Rat.mul_comm _ _
      rw [pullR, pullR]; refine sumRange_congr (a + 1) _ _ fun k hk => ?_
      rw [pullR, pullR]; refine sumRange_congr (b + 1) _ _ fun m hm => ?_
      have hba := binom_term_split (t := t) (show k ≤ a by omega)
      have hbb := binom_term_split (t := t) (show m ≤ b by omega)
      dsimp only [w, g]
      calc (binom a k : Rat) * (binom b m : Rat) * (if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W *
              (t ^ a / (fact a : Rat)) * (t ^ b / (fact b : Rat))
          = (if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W *
              ((binom a k : Rat) * (t ^ a / (fact a : Rat))) * ((binom b m : Rat) * (t ^ b / (fact b : Rat))) := by grind
        _ = (if 0 < k && 0 < m then v else 1) * G v (a - k) (b - m) W *
              ((t ^ k / (fact k : Rat)) * (t ^ (a - k) / (fact (a - k) : Rat))) *
              ((t ^ m / (fact m : Rat)) * (t ^ (b - m) / (fact (b - m) : Rat))) := by rw [hba, hbb]
        _ = _ := by grind
    rw [sumRange_congr (N + 1) _ _ hinner, sumRange_swap]
  rw [hrewrite]
  have h1 := sumRange_triangle_le N (fun k p => sumRange (N + 1) (fun b => sumRange (b + 1) (fun m => w k m * g p (b - m))))
    (fun k p => sumRange_nonneg (N + 1) _ fun b _ => sumRange_nonneg (b + 1) _ fun m _ => rat_mul_nonneg (hw_nn k m) (hg_nn p (b - m)))
  have h2 : sumRange (N + 1) (fun k => sumRange (N + 1) (fun p => sumRange (N + 1) (fun b => sumRange (b + 1) (fun m => w k m * g p (b - m))))) ≤
      sumRange (N + 1) (fun k => sumRange (N + 1) (fun p => sumRange (N + 1) (fun m => sumRange (N + 1) (fun q => w k m * g p q)))) :=
    sumRange_mono (N + 1) _ _ fun k _ => sumRange_mono (N + 1) _ _ fun p _ =>
      sumRange_triangle_le N (fun m q => w k m * g p q) fun m q => rat_mul_nonneg (hw_nn k m) (hg_nn p q)
  have hfact : sumRange (N + 1) (fun k => sumRange (N + 1) (fun p => sumRange (N + 1) (fun m => sumRange (N + 1) (fun q => w k m * g p q)))) =
      fQuad v (truncExp N t) * egfG N v t W := by
    rw [← egf_single_lane_eq N v t]
    have hfactor : ∀ k : Nat, sumRange (N + 1) (fun p => sumRange (N + 1) (fun m => sumRange (N + 1) (fun q => w k m * g p q))) =
        sumRange (N + 1) (fun m => w k m) * egfG N v t W := fun k => by
      have hi : ∀ p, p < N + 1 → sumRange (N + 1) (fun m => sumRange (N + 1) (fun q => w k m * g p q)) =
          sumRange (N + 1) (fun m => w k m) * sumRange (N + 1) (fun q => g p q) := fun p _ => by
        rw [sumRange_congr (N + 1) _ _ fun m _ => sumRange_smul (N + 1) (w k m) (fun q => g p q),
            Rat.mul_comm, ← sumRange_smul]
        exact sumRange_congr (N + 1) _ _ fun m _ => Rat.mul_comm _ _
      rw [sumRange_congr (N + 1) _ _ hi, sumRange_smul]; rfl
    rw [sumRange_congr (N + 1) _ _ fun k _ => hfactor k, Rat.mul_comm, ← sumRange_smul]
    exact sumRange_congr (N + 1) _ _ fun k _ => Rat.mul_comm _ _
  exact Rat.le_trans h1 (hfact ▸ h2)

theorem egfG_le_pow (N : Nat) {v t : Rat} (hv : 0 ≤ v) (ht : 0 ≤ t) (W : Nat) :
    egfG N v t W ≤ fQuad v (truncExp N t) ^ W := by
  induction W with
  | zero => rw [egfG_zero_W, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    have hfq : 0 ≤ fQuad v (truncExp N t) := by have := fQuad_ge_one hv (truncExp_ge_one N ht); grind
    rw [Rat.pow_succ, Rat.mul_comm]
    exact Rat.le_trans (egfG_succ_W_le N hv ht k) (Rat.mul_le_mul_of_nonneg_left ih hfq)

theorem G_diag_le_egf (x W : Nat) {v t : Rat} (hv : 0 ≤ v) (ht : 0 < t) :
    G v x x W ≤ (fact x : Rat) ^ 2 / t ^ (2 * x) * fQuad v (truncExp x t) ^ W := by
  have hterm_le : G v x x W * (t ^ x / (fact x : Rat)) * (t ^ x / (fact x : Rat)) ≤ egfG x v t W := by
    unfold egfG
    have hterm_nn : ∀ a b, 0 ≤ G v a b W * (t ^ a / (fact a : Rat)) * (t ^ b / (fact b : Rat)) := fun a b =>
      rat_mul_nonneg (rat_mul_nonneg (G_nonneg hv a b W)
        (rat_div_nonneg (rat_pow_nonneg (by grind) a) (rat_natCast_pos (fact_pos a))))
        (rat_div_nonneg (rat_pow_nonneg (by grind) b) (rat_natCast_pos (fact_pos b)))
    rw [sumRange]
    have h1 : 0 ≤ sumRange x (fun a => sumRange (x + 1) (fun b => G v a b W * (t ^ a / (fact a : Rat)) * (t ^ b / (fact b : Rat)))) :=
      sumRange_nonneg x _ fun a _ => sumRange_nonneg (x + 1) _ fun b _ => hterm_nn a b
    have h2 : G v x x W * (t ^ x / (fact x : Rat)) * (t ^ x / (fact x : Rat)) ≤
        sumRange (x + 1) (fun b => G v x b W * (t ^ x / (fact x : Rat)) * (t ^ b / (fact b : Rat))) := by
      rw [sumRange]; have := sumRange_nonneg x _ fun b _ => hterm_nn x b; grind
    grind
  have hle := Rat.le_trans hterm_le (egfG_le_pow x hv (by grind) W)
  have hfx : (0 : Rat) < (fact x : Rat) := rat_natCast_pos (fact_pos x)
  have htx : (0 : Rat) < t ^ x := rat_pow_pos ht x
  have hinv_eq : (t ^ x / (fact x : Rat)) * (t ^ x / (fact x : Rat)) * ((fact x : Rat) ^ 2 / t ^ (2 * x)) = 1 := by
    have h2x : t ^ (2 * x) = t ^ x * t ^ x := by
      rw [show 2 * x = x + x by omega]; exact PolarSweepConc.rat_pow_add t x x
    rw [h2x, Rat.div_def, Rat.div_def,
        show (t ^ x * (fact x : Rat)⁻¹) * (t ^ x * (fact x : Rat)⁻¹) * ((fact x : Rat) ^ 2 * (t ^ x * t ^ x)⁻¹) =
          ((t ^ x * t ^ x) * (t ^ x * t ^ x)⁻¹) * (((fact x : Rat) * (fact x : Rat)⁻¹) * ((fact x : Rat) * (fact x : Rat)⁻¹)) by grind,
        Rat.mul_inv_cancel _ (by have := rat_mul_pos htx htx; grind), Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.mul_one]
  have hmul := rat_mul_le_mul_of_nonneg_right hle
    (show 0 ≤ (fact x : Rat) ^ 2 / t ^ (2 * x) by have := rat_div_pos (rat_pow_pos hfx 2) (rat_pow_pos ht (2 * x)); grind)
  have hlhs : G v x x W * (t ^ x / (fact x : Rat)) * (t ^ x / (fact x : Rat)) * ((fact x : Rat) ^ 2 / t ^ (2 * x)) = G v x x W := by
    rw [show G v x x W * (t ^ x / (fact x : Rat)) * (t ^ x / (fact x : Rat)) * ((fact x : Rat) ^ 2 / t ^ (2 * x)) =
        G v x x W * ((t ^ x / (fact x : Rat)) * (t ^ x / (fact x : Rat)) * ((fact x : Rat) ^ 2 / t ^ (2 * x))) by grind,
        hinv_eq, Rat.mul_one]
  rw [hlhs, Rat.mul_comm] at hmul; exact hmul

end ReserveLiftLaneEGFBase

end
