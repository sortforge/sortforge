module

public import SplitPriceSplineCore

/-!
# `SplitPriceTilt`: Piecewise-Linear Tilt `s` and Guard Credit `G`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Defines `sShift`, `s`, `G`, proves exact agreement with `sShiftEvalFrac` and `gEvalFrac`,
antisymmetry `s (1 - p) = -s p`, guard balance `G p + G (1 - p) = V + 1 + h p`,
and Lipschitz constants `|s p - s q| ≤ |p - q|` and `|G p - G q| ≤ 33 |p - q|`.
-/

@[expose] public section

namespace SplitPriceSplineCore

open SplitPriceCert SplinePotential

def sShiftSeg (k : Nat) (p : Rat) : Rat :=
  ((sTabShift k : Rat) * (((k + 1 : Nat) : Rat) - 20 * p) + (sTabShift (k + 1) : Rat) * (20 * p - (k : Rat))) / 1000

def sShift (p : Rat) : Rat :=
  let rec go (k : Nat) : Rat :=
    if k >= 19 then sShiftSeg 19 p
    else if 20 * p < ((k + 1 : Nat) : Rat) then sShiftSeg k p
    else go (k + 1)
  go 0

def s (p : Rat) : Rat := sShift p - 213 / 1000
def G (p : Rat) : Rat := (V + 1 + h p) / 2 + s p

theorem sShift_on_seg {k : Nat} (hk : k < 20) {p : Rat}
    (h1 : (k : Rat) ≤ 20 * p) (h2 : 20 * p ≤ ((k + 1 : Nat) : Rat)) :
    sShift p = sShiftSeg k p := by
  have hrec : ∀ d j, j + d = k → sShift.go p j = sShiftSeg k p := by
    intro d; induction d with
    | zero =>
      intro j heq; have : j = k := by omega
      subst this; unfold sShift.go
      by_cases h19 : j >= 19
      · have : j = 19 := by omega
        subst this; simp
      · simp only [h19, ↓reduceIte]
        by_cases hlt : 20 * p < ((j + 1 : Nat) : Rat)
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]
          have hp_eq : 20 * p = ((j + 1 : Nat) : Rat) := by grind
          unfold sShift.go
          by_cases h19' : j + 1 >= 19
          · have : j = 18 := by omega
            subst this; simp only [h19', ↓reduceIte, sShiftSeg]; rw [hp_eq]; grind
          · simp only [h19', ↓reduceIte]
            have hlt2 : 20 * p < ((j + 1 + 1 : Nat) : Rat) := by rw [hp_eq, Rat.natCast_add]; grind
            simp only [hlt2, ↓reduceIte, sShiftSeg]; rw [hp_eq, Rat.natCast_add]; grind
    | succ d ih =>
      intro j heq; unfold sShift.go
      have h19 : ¬(j >= 19) := by omega
      have hlt : ¬(20 * p < ((j + 1 : Nat) : Rat)) := by
        have : ((j + 1 : Nat) : Rat) ≤ (k : Rat) := Rat.natCast_le_natCast.mpr (by omega); grind
      simp only [h19, hlt, ↓reduceIte]; exact ih (j + 1) (by omega)
  exact hrec k 0 (by omega)

theorem sShiftEvalFrac_eq {num den : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((sShiftEvalFrac num den : Nat) : Rat) / (1000 * (den : Rat)) = sShift ((num : Rat) / (den : Rat)) := by
  let idx := min 19 (20 * num / den)
  have hidx_lt : idx < 20 := by omega
  have hlo_n : idx * den ≤ 20 * num :=
    Nat.le_trans (Nat.mul_le_mul_right den (Nat.min_le_right _ _)) (Nat.div_mul_le_self (20 * num) den)
  have hhi_n : 20 * num ≤ (idx + 1) * den := by
    by_cases h19 : 20 * num / den ≤ 19
    · have : idx = 20 * num / den := by omega
      rw [this, Nat.add_mul, Nat.one_mul]; have := Nat.lt_div_mul_add (a := 20 * num) hden; omega
    · have : idx = 19 := by omega
      rw [this]; have := Nat.mul_le_mul_left 20 hle; omega
  have hden_pos : (0 : Rat) < (den : Rat) := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; simpa using this
  have hnd : ((num : Rat) / (den : Rat)) * (den : Rat) = (num : Rat) := Rat.div_mul_cancel (by grind)
  have h1 : (idx : Rat) ≤ 20 * ((num : Rat) / (den : Rat)) := by
    have hc : ((idx * den : Nat) : Rat) ≤ ((20 * num : Nat) : Rat) := Rat.natCast_le_natCast.mpr hlo_n
    rw [Rat.natCast_mul, Rat.natCast_mul] at hc
    have hdiv := rat_div_nonneg (show 0 ≤ 20 * (num : Rat) - (idx : Rat) * (den : Rat) by grind) hden_pos
    have hre : (20 * (num : Rat) - (idx : Rat) * (den : Rat)) / (den : Rat) = 20 * ((num : Rat) / (den : Rat)) - (idx : Rat) := by
      apply rat_mul_right_cancel (show (den : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; grind
    grind
  have h2 : 20 * ((num : Rat) / (den : Rat)) ≤ ((idx + 1 : Nat) : Rat) := by
    have hc : ((20 * num : Nat) : Rat) ≤ (((idx + 1) * den : Nat) : Rat) := Rat.natCast_le_natCast.mpr hhi_n
    rw [Rat.natCast_mul, Rat.natCast_mul] at hc
    have hdiv := rat_div_nonneg (show 0 ≤ ((idx + 1 : Nat) : Rat) * (den : Rat) - 20 * (num : Rat) by grind) hden_pos
    have hre : (((idx + 1 : Nat) : Rat) * (den : Rat) - 20 * (num : Rat)) / (den : Rat) = ((idx + 1 : Nat) : Rat) - 20 * ((num : Rat) / (den : Rat)) := by
      apply rat_mul_right_cancel (show (den : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; grind
    grind
  rw [sShift_on_seg hidx_lt h1 h2]; unfold sShiftEvalFrac sShiftSeg
  have hrem_le : 20 * num - idx * den ≤ den := by rw [Nat.add_mul, Nat.one_mul] at hhi_n; omega
  have hcast : (((sTabShift idx * (den - (20 * num - idx * den)) + sTabShift (idx + 1) * (20 * num - idx * den) : Nat) : Rat)) =
      (sTabShift idx : Rat) * (((idx + 1 : Nat) : Rat) * (den : Rat) - 20 * (num : Rat)) +
      (sTabShift (idx + 1) : Rat) * (20 * (num : Rat) - (idx : Rat) * (den : Rat)) := by
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, rat_natCast_sub hrem_le, rat_natCast_sub hlo_n,
        Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add]; grind
  change (((sTabShift idx * (den - (20 * num - idx * den)) + sTabShift (idx + 1) * (20 * num - idx * den) : Nat) : Rat)) / (1000 * (den : Rat)) = _
  rw [hcast]
  apply rat_mul_right_cancel (show 1000 * (den : Rat) ≠ 0 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  have hc := Rat.div_mul_cancel (a := (sTabShift idx : Rat) * (((idx + 1 : Nat) : Rat) - 20 * ((num : Rat) / (den : Rat))) +
      (sTabShift (idx + 1) : Rat) * (20 * ((num : Rat) / (den : Rat)) - (idx : Rat))) (show (1000 : Rat) ≠ 0 by decide)
  grind

theorem gEvalFrac_eq {num den : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((gEvalFrac num den : Nat) : Rat) / (2 * (Sh : Rat) * (D : Rat) * (den : Rat)) =
      G ((num : Rat) / (den : Rat)) := by
  have hh := h_evalFrac_eq hden hle
  have hs := sShiftEvalFrac_eq hden hle
  unfold gEvalFrac G s V
  have hden_ne : (den : Rat) ≠ 0 := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; grind
  have hSh : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hD : (D : Rat) = 131072 := by unfold D; decide
  have hVn : (Vn : Rat) = 1400002 := by unfold Vn; decide
  have hVd : (Vd : Rat) = 1000000 := by unfold Vd; decide
  rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
  apply rat_mul_right_cancel (show 2 * (Sh : Rat) * (D : Rat) * (den : Rat) ≠ 0 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  have hc1 := Rat.div_mul_cancel (a := ((hTree.evalFrac num den : Nat) : Rat)) (show (Sh : Rat) * (D : Rat) * (den : Rat) ≠ 0 by grind)
  have hc2 := Rat.div_mul_cancel (a := ((sShiftEvalFrac num den : Nat) : Rat)) (show 1000 * (den : Rat) ≠ 0 by grind)
  rw [← hh, ← hs]; grind

theorem exists_s_seg {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ k : Nat, k < 20 ∧ (k : Rat) ≤ 20 * p ∧ 20 * p ≤ ((k + 1 : Nat) : Rat) := by
  suffices ∀ n : Nat, (0 : Rat) ≤ 20 * p → 20 * p ≤ (n : Rat) → 1 ≤ n →
      ∃ k : Nat, k < n ∧ (k : Rat) ≤ 20 * p ∧ 20 * p ≤ ((k + 1 : Nat) : Rat) from this 20 (by grind) (by grind) (by omega)
  intro n; induction n with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro h0 hm _; cases m with
    | zero => exact ⟨0, by omega, h0, by simpa using hm⟩
    | succ m' =>
      by_cases hle : 20 * p ≤ ((m' + 1 : Nat) : Rat)
      · obtain ⟨k, hk, h1, h2⟩ := ih h0 hle (by omega); exact ⟨k, by omega, h1, h2⟩
      · exact ⟨m' + 1, by omega, by grind, hm⟩

private theorem sTabShift_symm : ∀ k : Fin 21, sTabShift k.val + sTabShift (20 - k.val) = 426 := by decide
private theorem sTabShift_lip : ∀ k : Fin 20, sTabShift (k.val + 1) ≤ sTabShift k.val ∧ sTabShift k.val ≤ sTabShift (k.val + 1) + 50 := by decide

theorem s_symm {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : s (1 - p) = -s p := by
  obtain ⟨k, hk, h1, h2⟩ := exists_s_seg hp0 hp1
  have h1' : ((19 - k : Nat) : Rat) ≤ 20 * (1 - p) := by rw [rat_natCast_sub (by omega), Rat.natCast_add] at *; grind
  have h2' : 20 * (1 - p) ≤ ((19 - k + 1 : Nat) : Rat) := by rw [show 19 - k + 1 = 20 - k by omega, rat_natCast_sub (by omega)]; grind
  unfold s; rw [sShift_on_seg hk h1 h2, sShift_on_seg (show 19 - k < 20 by omega) h1' h2']; unfold sShiftSeg
  have hs1 : (sTabShift k : Rat) + (sTabShift (20 - k) : Rat) = 426 := by exact_mod_cast sTabShift_symm ⟨k, by omega⟩
  have hs2 : (sTabShift (k + 1) : Rat) + (sTabShift (19 - k) : Rat) = 426 := by
    have := sTabShift_symm ⟨k + 1, by omega⟩; rw [show 20 - (k + 1) = 19 - k by omega] at this; exact_mod_cast this
  rw [show 19 - k + 1 = 20 - k by omega, rat_natCast_sub (by omega), rat_natCast_sub (by omega), Rat.natCast_add]; grind

theorem G_balance {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : G p + G (1 - p) = V + 1 + h p := by
  unfold G; rw [h_symm hp0 hp1, s_symm hp0 hp1]; grind

private theorem sShift_lip_ord {u v : Rat} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    0 ≤ sShift u - sShift v ∧ sShift u - sShift v ≤ v - u := by
  have hstep : ∀ k : Nat, k < 20 → ∀ x y : Rat, (k : Rat) ≤ 20 * x → x ≤ y → 20 * y ≤ ((k + 1 : Nat) : Rat) →
      0 ≤ sShift x - sShift y ∧ sShift x - sShift y ≤ y - x := fun k hk x y hx1 hxy hy2 => by
    rw [sShift_on_seg hk hx1 (by grind), sShift_on_seg hk (by grind) hy2]
    have ⟨hdec, h50⟩ := sTabShift_lip ⟨k, hk⟩
    have hd1 : (sTabShift (k + 1) : Rat) ≤ (sTabShift k : Rat) := Rat.natCast_le_natCast.mpr hdec
    have hd2 : (sTabShift k : Rat) - (sTabShift (k + 1) : Rat) ≤ 50 := by
      have h50' : (sTabShift k : Rat) ≤ (sTabShift (k + 1) : Rat) + 50 := (by exact_mod_cast h50)
      grind
    have hdiff : sShiftSeg k x - sShiftSeg k y = ((sTabShift k : Rat) - (sTabShift (k + 1) : Rat)) * (y - x) / 50 := by
      unfold sShiftSeg; grind
    have hnn := rat_mul_nonneg (show 0 ≤ (sTabShift k : Rat) - (sTabShift (k + 1) : Rat) by grind) (show 0 ≤ y - x by grind)
    have hub := rat_mul_nonneg (show 0 ≤ 50 - ((sTabShift k : Rat) - (sTabShift (k + 1) : Rat)) by grind) (show 0 ≤ y - x by grind)
    grind
  obtain ⟨k1, hk1, hu1, hu2⟩ := exists_s_seg hu0 (by grind)
  obtain ⟨k2, hk2, hv1', hv2'⟩ := exists_s_seg (by grind) hv1
  by_cases hle : k2 ≤ k1
  · by_cases he : k1 = k2
    · subst he; exact hstep k1 hk1 u v hu1 huv hv2'
    · have : ((k2 + 1 : Nat) : Rat) ≤ (k1 : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      have : u = v := by grind
      subst this; grind
  · have hrec : ∀ d j : Nat, j + d = k2 → j < 20 → ∀ x, (j : Rat) ≤ 20 * x → 20 * x ≤ ((j + 1 : Nat) : Rat) → x ≤ v →
        0 ≤ sShift x - sShift v ∧ sShift x - sShift v ≤ v - x := by
      intro d; induction d with
      | zero =>
        intro j heq hj x hx1 hx2 hxv; have : j = k2 := by omega
        subst this; exact hstep j hk2 x v hx1 hxv hv2'
      | succ d ih =>
        intro j heq hj x hx1 hx2 hxv
        let mid : Rat := ((j + 1 : Nat) : Rat) / 20
        have hm1 : 20 * mid = ((j + 1 : Nat) : Rat) := by grind
        have hxm : x ≤ mid := by grind
        have hmv : mid ≤ v := by
          have : ((j + 1 : Nat) : Rat) ≤ (k2 : Rat) := Rat.natCast_le_natCast.mpr (by omega); grind
        have hm_le : 20 * mid ≤ ((j + 1 + 1 : Nat) : Rat) := by rw [hm1, Rat.natCast_add]; grind
        have ⟨a1, a2⟩ := hstep j hj x mid hx1 hxm (by rw [hm1]; exact Rat.le_refl)
        have ⟨b1, b2⟩ := ih (j + 1) (by omega) (by omega) mid (by rw [hm1]; exact Rat.le_refl) hm_le hmv
        grind
    exact hrec (k2 - k1) k1 (by omega) hk1 u hu1 hu2 huv

theorem s_lipschitz {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (s p - s q).abs ≤ (p - q).abs := by
  unfold s; by_cases hpq : p ≤ q
  · have ⟨h1, h2⟩ := sShift_lip_ord hp0 hpq hq1; unfold Rat.abs; grind
  · have ⟨h1, h2⟩ := sShift_lip_ord hq0 (by grind) hp1; unfold Rat.abs; grind

theorem G_lipschitz {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (G p - G q).abs ≤ 33 * (p - q).abs := by
  have hh := h_lipschitz hp0 hp1 hq0 hq1
  have hs := s_lipschitz hp0 hp1 hq0 hq1
  unfold G; unfold Rat.abs at hh hs ⊢; grind

end SplitPriceSplineCore
