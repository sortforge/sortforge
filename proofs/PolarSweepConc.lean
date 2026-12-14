module

public import SubtreeBudgetPerm
public import ReserveSweepProb
public import SubtreeBudgetLog

/-!
# `PolarSweepConc`: Pure-`QReal` Bounded-Differences Concentration (Hoeffding–Azuma)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves rational-MGF concentration in `QReal` (via `DarbouxLog.ln`, zero `exp` or `Real`):
1. Scalar Hoeffding step `hoeffding_step_qreal` and one-step `QReal` MGF induction `mgf_avg_step`.
2. Rational-threshold Markov tail bound `qreal_markov_upper` (and lower-tail corollary).
3. Independent uniform map concentration `allFinMaps_mgf_bound`.
-/

@[expose] public section

namespace PolarSweepConc

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm ReserveSweepProb

/-! ### Section 1: Elementary `Rat` & `QReal` Helpers -/

theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [Nat.add_zero, Rat.mul_one]
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem rat_pow_mono_exp {a : Rat} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff, rat_pow_add]
  have hge1 : (1 : Rat) ≤ a ^ (n - m) := by
    have h1 : ∀ k : Nat, (1 : Rat) ^ k = 1 := fun k => by induction k with | zero => rfl | succ j ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    have := rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) ha (n - m); rwa [h1] at this
  have hm := rat_pow_nonneg (by grind : (0 : Rat) ≤ a) m
  have := rat_mul_le_mul_of_nonneg_right hge1 hm; grind

/-- Rational-MGF per-step cumulant bound `δ² / 8 + δ³ / 3` for `r = 1 + δ`. -/
def mgfConst (δ : Rat) : Rat := δ ^ 2 / 8 + δ ^ 3 / 3

theorem ln_convex_comb_ge {a r : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) :
    a • ln r ≤ ln (1 - a + a * r) := by
  let y := 1 - a + a * r
  have hy : 0 < y := by
    by_cases h : a = 0
    · dsimp only [y]; rw [h]; grind
    · have : 0 < a * r := rat_mul_pos (by grind) hr; dsimp only [y]; grind
  have h1 : ln (1 / y) ≤ QReal.ofRat (1 / y - 1) := ln_le_sub_one (rat_div_pos (by decide) hy)
  have h2 : ln (r / y) ≤ QReal.ofRat (r / y - 1) := ln_le_sub_one (rat_div_pos hr hy)
  rw [ln_div (by decide) hy, ln_one, QReal.sub_eq_add_neg, QReal.zero_add] at h1
  rw [ln_div hr hy] at h2
  have hsum := QReal.add_le_add (QReal.smul_le_smul_of_nonneg (show 0 ≤ 1 - a by grind) h1)
    (QReal.smul_le_smul_of_nonneg ha0 h2)
  have hlhs : (1 - a) • (-ln y) + a • (ln r - ln y) = a • ln r - ln y := by
    rw [QReal.smul_neg, QReal.sub_eq_add_neg, QReal.smul_add, QReal.smul_neg,
        ← QReal.add_assoc, QReal.add_comm (-((1 - a) • ln y)) (a • ln r),
        QReal.add_assoc, ← QReal.neg_add, ← QReal.add_smul, show (1 - a) + a = 1 by grind,
        QReal.one_smul, ← QReal.sub_eq_add_neg]
  have hrhs : (1 - a) • QReal.ofRat (1 / y - 1) + a • QReal.ofRat (r / y - 1) = (0 : QReal) := by
    rw [← qreal_ofRat_mul, ← qreal_ofRat_mul, ← QReal.ofRat_add]
    have hyne : y ≠ 0 := by grind
    have hmul : ((1 - a) * (1 / y - 1) + a * (r / y - 1)) * y = 0 := by
      have h1' : (1 / y - 1) * y = 1 - y := by rw [Rat.div_def]; grind
      have h2' : (r / y - 1) * y = r - y := by rw [Rat.div_def]; grind
      rw [Rat.add_mul, Rat.mul_assoc, h1', Rat.mul_assoc, h2']; dsimp only [y]; grind
    have hq : (1 - a) * (1 / y - 1) + a * (r / y - 1) = 0 := by
      have := congrArg (· * y⁻¹) hmul
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel y hyne, Rat.mul_one, Rat.zero_mul] at this
    rw [hq]; rfl
  rw [hlhs, hrhs] at hsum
  have := QReal.le_add_of_sub_le hsum; rwa [QReal.zero_add] at this

theorem hoeffding_step_qreal {a δ : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ : 0 ≤ δ) :
    ln (1 + a * δ) - a • ln (1 + δ) ≤ QReal.ofRat (mgfConst δ) := by
  have hsub := qreal_sub_le_sub (ln_one_add_le_cubic (rat_mul_nonneg ha0 hδ))
    (QReal.smul_le_smul_of_nonneg ha0 (ln_one_add_ge_quad hδ))
  rw [← qreal_ofRat_mul, ← QReal.ofRat_sub] at hsub
  refine QReal.le_trans hsub (QReal.ofRat_le_ofRat.mpr ?_)
  unfold mgfConst
  have hq1 : a * (1 - a) ≤ 1 / 4 := by
    by_cases h : 0 ≤ a - 1 / 2
    · have := rat_mul_nonneg h h; grind
    · have : 0 ≤ -(a - 1 / 2) := by grind
      have := rat_mul_nonneg this this; grind
  have hq2 : a ^ 3 ≤ 1 := by
    have h2 : a * a ≤ 1 := by have := rat_mul_le_mul_of_nonneg_right ha1 ha0; grind
    have h3 := rat_mul_le_mul_of_nonneg_right h2 ha0
    have hpow : a ^ 3 = a * a * a := by grind
    grind
  have hd2 : 0 ≤ δ ^ 2 := rat_pow_nonneg hδ 2
  have hd3 : 0 ≤ δ ^ 3 := rat_pow_nonneg hδ 3
  have hm1 := rat_mul_le_mul_of_nonneg_right hq1 hd2
  have hm2 := rat_mul_le_mul_of_nonneg_right hq2 hd3
  have hexp : a * δ - (a * δ) ^ 2 / 2 + (a * δ) ^ 3 / 3 - a * (δ - δ ^ 2 / 2) =
      (a * (1 - a)) * δ ^ 2 / 2 + a ^ 3 * δ ^ 3 / 3 := by grind
  rw [hexp]; grind

private theorem exists_min_in_list {α : Type} (f : α → Rat) :
    ∀ l : List α, l ≠ [] → ∃ u ∈ l, ∀ v ∈ l, f u ≤ f v
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, fun _ hv => by cases hv with | head => exact Rat.le_refl | tail _ h => cases h⟩
  | x :: y :: xs, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_in_list f (y :: xs) (by simp)
    by_cases h : f x ≤ f m
    · exact ⟨x, List.Mem.head _, fun v hv => by cases hv with | head => exact Rat.le_refl | tail _ h' => exact Rat.le_trans h (hmin v h')⟩
    · exact ⟨m, List.Mem.tail _ hm, fun v hv => by cases hv with | head => grind | tail _ h' => exact hmin v h'⟩

private theorem exists_max_in_list {α : Type} (f : α → Rat) :
    ∀ l : List α, l ≠ [] → ∃ u ∈ l, ∀ v ∈ l, f v ≤ f u
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, fun _ hv => by cases hv with | head => exact Rat.le_refl | tail _ h => cases h⟩
  | x :: y :: xs, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max_in_list f (y :: xs) (by simp)
    by_cases h : f m ≤ f x
    · exact ⟨x, List.Mem.head _, fun v hv => by cases hv with | head => exact Rat.le_refl | tail _ h' => exact Rat.le_trans (hmax v h') h⟩
    · exact ⟨m, List.Mem.tail _ hm, fun v hv => by cases hv with | head => grind | tail _ h' => exact hmax v h'⟩

theorem sumListRat_pos {α : Type} {f : α → Rat} {l : List α} (hl : 0 < l.length) (hf : ∀ x ∈ l, 0 < f x) :
    0 < sumListRat f l := by
  cases l with
  | nil => simp at hl
  | cons a as =>
    simp only [sumListRat]; have ha := hf a (List.Mem.head _)
    have hrest : 0 ≤ sumListRat f as := by
      rw [← show sumListRat (fun _ => (0 : Rat)) as = 0 by rw [sumListRat_const]; grind]
      exact sumListRat_mono fun x hx => by have := hf x (List.Mem.tail _ hx); grind
    grind

/-- Core one-step `QReal` MGF induction lemma (conditional expectation range `≤ 1`). -/
theorem mgf_avg_step {α : Type} {U : List α} (hU : 0 < U.length) {δ : Rat} (hδ : 0 < δ)
    {μ M : α → Rat} {B : QReal}
    (hMpos : ∀ u ∈ U, 0 < M u)
    (hrange : ∀ u ∈ U, ∀ v ∈ U, μ u - μ v ≤ 1)
    (hih : ∀ u ∈ U, ln (M u) ≤ μ u • ln (1 + δ) + B) :
    ln (sumListRat M U / (U.length : Rat)) ≤
      (sumListRat μ U / (U.length : Rat)) • ln (1 + δ) + B + QReal.ofRat (mgfConst δ) := by
  have hUne : U ≠ [] := fun h => by subst h; simp at hU
  obtain ⟨uMin, huMin, hmin⟩ := exists_min_in_list μ U hUne
  let μ0 := μ uMin; let a : α → Rat := fun u => μ u - μ0; let w : α → Rat := fun u => 1 + a u * δ
  have ha_bd : ∀ u ∈ U, 0 ≤ a u ∧ a u ≤ 1 := fun u hu =>
    ⟨by have := hmin u hu; dsimp only [a, μ0]; grind, hrange u hu uMin huMin⟩
  have hw_pos : ∀ u ∈ U, 0 < w u := fun u hu => by
    have := rat_mul_nonneg (ha_bd u hu).1 (by grind : 0 ≤ δ); dsimp only [w]; grind
  have hq_ln : ∀ u ∈ U, ln (M u / w u) ≤ μ0 • ln (1 + δ) + B := fun u hu => by
    have hconv := ln_convex_comb_ge (ha_bd u hu).1 (ha_bd u hu).2 (by grind : (0 : Rat) < 1 + δ)
    rw [show 1 - a u + a u * (1 + δ) = w u by dsimp only [w]; grind] at hconv
    rw [ln_div (hMpos u hu) (hw_pos u hu)]
    have h1 := qreal_sub_le_sub (hih u hu) hconv
    have hrew : μ u • ln (1 + δ) + B - a u • ln (1 + δ) = μ0 • ln (1 + δ) + B := by
      have hμ : μ u = μ0 + a u := by dsimp only [a, μ0]; grind
      rw [hμ, QReal.add_smul, QReal.sub_eq_add_neg]
      have : (μ0 • ln (1 + δ) + a u • ln (1 + δ)) + B + -(a u • ln (1 + δ)) =
          (μ0 • ln (1 + δ) + B) + (a u • ln (1 + δ) + -(a u • ln (1 + δ))) := by ac_rfl
      rw [this, QReal.add_neg_cancel, QReal.add_zero]
    rwa [hrew] at h1
  obtain ⟨uMax, huMax, hmax⟩ := exists_max_in_list (fun u => M u / w u) U hUne
  let qMax := M uMax / w uMax
  have hqMax_pos : 0 < qMax := rat_div_pos (hMpos uMax huMax) (hw_pos uMax huMax)
  have hUpos : (0 : Rat) < (U.length : Rat) := rat_natCast_pos hU
  have hUne0 : (U.length : Rat) ≠ 0 := by grind
  let aBar := sumListRat a U / (U.length : Rat)
  have haBar_eq : aBar = sumListRat μ U / (U.length : Rat) - μ0 := by
    have h1 : sumListRat a U = sumListRat μ U - (U.length : Rat) * μ0 := by
      have : sumListRat (fun u => a u + μ0) U = sumListRat μ U := sumListRat_congr fun u _ => by dsimp only [a]; grind
      rw [sumListRat_add, sumListRat_const] at this; grind
    dsimp only [aBar]; rw [h1, ← rat_div_sub_div, Rat.mul_comm (U.length : Rat) μ0, rat_mul_div_cancel hUne0]
  have haBar_bd : 0 ≤ aBar ∧ aBar ≤ 1 := by
    have hlo : 0 ≤ sumListRat a U := by
      rw [← show sumListRat (fun _ => (0 : Rat)) U = 0 by rw [sumListRat_const]; grind]
      exact sumListRat_mono fun u hu => (ha_bd u hu).1
    have hhi : sumListRat a U ≤ (U.length : Rat) := by
      have := sumListRat_mono (l := U) (f := a) (g := fun _ => (1 : Rat)) fun u hu => (ha_bd u hu).2
      rw [sumListRat_const] at this; grind
    exact ⟨rat_div_nonneg hlo hUpos, (rat_div_le_iff hUpos).mpr (by grind)⟩
  have hw_sum : sumListRat w U / (U.length : Rat) = 1 + aBar * δ := by
    have h1 : sumListRat w U = (U.length : Rat) + sumListRat a U * δ := by
      have : sumListRat w U = sumListRat (fun _ => (1 : Rat)) U + sumListRat (fun u => δ * a u) U := by
        rw [← sumListRat_add]; exact sumListRat_congr fun u _ => by dsimp only [w]; grind
      rw [this, sumListRat_const, sumListRat_smul]; grind
    have hself : (U.length : Rat) / (U.length : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ hUne0]
    rw [h1, ← rat_div_add_div, hself]; dsimp only [aBar]; rw [Rat.div_def, Rat.div_def]; grind
  have havg_le : sumListRat M U / (U.length : Rat) ≤ qMax * (1 + aBar * δ) := by
    have hsum := sumListRat_mono (l := U) (f := M) (g := fun u => qMax * w u) fun u hu => (rat_div_le_iff (hw_pos u hu)).mp (hmax u hu)
    rw [sumListRat_smul] at hsum
    have hdiv := rat_div_le_div_of_pos_right hsum hUpos
    rw [show qMax * sumListRat w U / (U.length : Rat) = qMax * (sumListRat w U / (U.length : Rat)) by
        rw [Rat.div_def, Rat.div_def, Rat.mul_assoc], hw_sum] at hdiv
    exact hdiv
  have hln1 := ln_mono (rat_div_pos (sumListRat_pos hU hMpos) hUpos) havg_le
  have hwBar_pos : 0 < 1 + aBar * δ := by have := rat_mul_nonneg haBar_bd.1 (by grind : 0 ≤ δ); grind
  rw [ln_mul hqMax_pos hwBar_pos] at hln1
  have hstep' : ln (1 + aBar * δ) ≤ aBar • ln (1 + δ) + QReal.ofRat (mgfConst δ) := by
    have := QReal.le_add_of_sub_le (hoeffding_step_qreal haBar_bd.1 haBar_bd.2 (show 0 ≤ δ by grind)); rwa [QReal.add_comm] at this
  have htot := QReal.le_trans hln1 (QReal.add_le_add (hq_ln uMax huMax) hstep')
  have hμ_eq : μ0 + aBar = sumListRat μ U / (U.length : Rat) := by rw [haBar_eq]; grind
  have hrhs_eq : (μ0 • ln (1 + δ) + B) + (aBar • ln (1 + δ) + QReal.ofRat (mgfConst δ)) =
      (sumListRat μ U / (U.length : Rat)) • ln (1 + δ) + B + QReal.ofRat (mgfConst δ) := by
    rw [← hμ_eq, QReal.add_smul]; ac_rfl
  rwa [hrhs_eq] at htot

/-! ### Section 2: `QReal` Markov Tail Bounds -/

theorem qreal_markov_upper {α : Type} {L : List α} (hL : 0 < L.length) {δ : Rat} (hδ : 0 < δ)
    {X : α → Nat} {μ s : Rat} {C : QReal} {t : Nat}
    (hs : 0 ≤ s) (ht : μ + s ≤ (t : Rat))
    (hmgf : ln (sumListRat (fun x => (1 + δ) ^ X x) L / (L.length : Rat)) ≤ μ • ln (1 + δ) + C)
    (hcnt : 0 < L.countP (fun x => decide (t ≤ X x))) :
    ln ((L.countP (fun x => decide (t ≤ X x)) : Rat) / (L.length : Rat)) ≤
      QReal.ofRat (-s * (δ - δ ^ 2 / 2)) + C := by
  have h1d : (1 : Rat) ≤ 1 + δ := by grind
  have h1dp : (0 : Rat) < 1 + δ := by grind
  have hsum_le : (L.countP (fun x => decide (t ≤ X x)) : Rat) * (1 + δ) ^ t ≤
      sumListRat (fun x => (1 + δ) ^ X x) L := by
    rw [← sumListRat_ind_eq_countP, Rat.mul_comm, ← sumListRat_smul]
    refine sumListRat_mono fun x _ => ?_
    by_cases htx : t ≤ X x
    · simp only [decide_eq_true htx, ↓reduceIte, Rat.mul_one]; exact rat_pow_mono_exp h1d htx
    · simp only [decide_eq_false htx, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact rat_pow_nonneg (by grind) (X x)
  have hLpos : (0 : Rat) < (L.length : Rat) := rat_natCast_pos hL
  have hdiv := rat_div_le_div_of_pos_right hsum_le hLpos
  rw [show (L.countP (fun x => decide (t ≤ X x)) : Rat) * (1 + δ) ^ t / (L.length : Rat) =
      ((L.countP (fun x => decide (t ≤ X x)) : Rat) / (L.length : Rat)) * (1 + δ) ^ t by
      rw [Rat.div_def, Rat.div_def]; grind] at hdiv
  have hprob_pos : 0 < (L.countP (fun x => decide (t ≤ X x)) : Rat) / (L.length : Rat) :=
    rat_div_pos (rat_natCast_pos hcnt) hLpos
  have hln := QReal.le_trans (ln_mono (rat_mul_pos hprob_pos (rat_pow_pos h1dp t)) hdiv) hmgf
  rw [ln_mul hprob_pos (rat_pow_pos h1dp t), ln_pow h1dp t] at hln
  have hsub : ln ((L.countP (fun x => decide (t ≤ X x)) : Rat) / (L.length : Rat)) ≤
      μ • ln (1 + δ) + C - (t : Rat) • ln (1 + δ) := by
    have := QReal.add_le_add hln (QReal.le_refl (-((t : Rat) • ln (1 + δ))))
    rwa [QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero, ← QReal.sub_eq_add_neg] at this
  have hln_nonneg : (0 : QReal) ≤ ln (1 + δ) := ln_nonneg h1d
  have hs_le : QReal.ofRat (s * (δ - δ ^ 2 / 2)) ≤ ((t : Rat) - μ) • ln (1 + δ) := by
    have hq1 : QReal.ofRat (s * (δ - δ ^ 2 / 2)) ≤ s • ln (1 + δ) := by
      rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg hs (ln_one_add_ge_quad (by grind))
    have hq2 : s • ln (1 + δ) ≤ ((t : Rat) - μ) • ln (1 + δ) := by
      have hnn := QReal.smul_le_smul_of_nonneg (show (0 : Rat) ≤ (t : Rat) - μ - s by grind) hln_nonneg
      rw [QReal.smul_zero] at hnn
      have hdiff : ((t : Rat) - μ) • ln (1 + δ) - s • ln (1 + δ) = ((t : Rat) - μ - s) • ln (1 + δ) := by
        rw [QReal.sub_eq_add_neg, ← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
      rw [← hdiff] at hnn; exact qreal_sub_nonneg_iff.mp hnn
    exact QReal.le_trans hq1 hq2
  have hrew : μ • ln (1 + δ) + C - (t : Rat) • ln (1 + δ) = -(((t : Rat) - μ) • ln (1 + δ)) + C := by
    rw [QReal.sub_eq_add_neg]
    have : μ • ln (1 + δ) + C + -((t : Rat) • ln (1 + δ)) = (μ • ln (1 + δ) + -((t : Rat) • ln (1 + δ))) + C := by ac_rfl
    rw [this, ← QReal.neg_smul, ← QReal.add_smul, ← QReal.neg_smul]; congr 2; grind
  rw [hrew] at hsub
  refine QReal.le_trans hsub (QReal.add_le_add ?_ (QReal.le_refl C))
  have := qreal_neg_le_neg hs_le
  rwa [← QReal.ofRat_neg, show -(s * (δ - δ ^ 2 / 2)) = -s * (δ - δ ^ 2 / 2) by grind] at this

/-! ### Section 3: Independent Uniform Maps (`allFinMaps k m`) -/

def updFin {k m : Nat} (g : Fin k → Fin m) (i : Fin k) (v : Fin m) : Fin k → Fin m :=
  fun j => if j = i then v else g j

theorem allFinMaps_mgf_bound {k m : Nat} (hm : 0 < m) {δ : Rat} (hδ : 0 < δ)
    (f : (Fin k → Fin m) → Nat)
    (hdiff : ∀ (g : Fin k → Fin m) (i : Fin k) (v : Fin m),
      (f g : Rat) - (f (updFin g i v) : Rat) ≤ 1) :
    ln (sumListRat (fun g => (1 + δ) ^ f g) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) ≤
      (sumListRat (fun g => (f g : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) • ln (1 + δ) +
      QReal.ofRat ((k : Rat) * mgfConst δ) := by
  induction k with
  | zero =>
    unfold allFinMaps; simp only [sumListRat, List.length_cons, List.length_nil, Nat.zero_add,
      show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero, Rat.zero_mul]
    rw [show ((1 + δ) ^ f Fin.elim0) / (1 : Rat) = (1 + δ) ^ f Fin.elim0 by grind,
        show (f Fin.elim0 : Rat) / (1 : Rat) = (f Fin.elim0 : Rat) by grind,
        ln_pow (by grind) (f Fin.elim0), show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]
    exact QReal.le_refl _
  | succ k ih =>
    have hlen : (allFinMaps (k + 1) m).length = m * (allFinMaps k m).length := by
      rw [allFinMaps_length, allFinMaps_length, Nat.pow_succ, Nat.mul_comm]
    have hfm : ∀ h : (Fin (k + 1) → Fin m) → Rat,
        sumListRat h (allFinMaps (k + 1) m) =
        sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) := fun h => by
      change sumListRat h ((allFinMaps k m).flatMap fun g => (List.finRange m).map (snocFin g)) = _
      rw [sumListRat_flatMap, sumListRat_congr (g := fun g => sumListRat (fun u => h (snocFin g u)) (List.finRange m))
          (fun g _ => sumListRat_map (snocFin g) h (List.finRange m)), sumListRat_swap]
    have hkpos : 0 < (allFinMaps k m).length := by rw [allFinMaps_length]; exact Nat.pow_pos hm
    have hkrat : (0 : Rat) < ((allFinMaps k m).length : Rat) := rat_natCast_pos hkpos
    have hmrat : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
    have havg : ∀ h : (Fin (k + 1) → Fin m) → Rat,
        sumListRat h (allFinMaps (k + 1) m) / ((allFinMaps (k + 1) m).length : Rat) =
        sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
          (List.finRange m) / ((List.finRange m).length : Rat) := fun h => by
      rw [hfm, hlen, Rat.natCast_mul, List.length_finRange, ← rat_div_div (by grind) (by grind)]
      rw [show sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) /
          (m : Rat) / ((allFinMaps k m).length : Rat) =
          sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) /
          ((allFinMaps k m).length : Rat) / (m : Rat) by
            rw [rat_div_div (by grind) (by grind), rat_div_div (by grind) (by grind), Rat.mul_comm]]
      congr 1; rw [Rat.div_def, Rat.mul_comm, ← sumListRat_smul]
      exact sumListRat_congr fun u _ => by rw [Rat.div_def, Rat.mul_comm]
    rw [havg (fun g => (1 + δ) ^ f g), havg (fun g => (f g : Rat))]
    have hstep := mgf_avg_step (U := List.finRange m) (by rw [List.length_finRange]; exact hm) hδ
      (μ := fun u => sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
      (M := fun u => sumListRat (fun g => (1 + δ) ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
      (B := QReal.ofRat ((k : Rat) * mgfConst δ))
      (fun u _ => rat_div_pos (sumListRat_pos hkpos fun g _ => rat_pow_pos (by grind) _) hkrat)
      (fun u _ v _ => by
        rw [rat_div_sub_div]; refine (rat_div_le_iff hkrat).mpr ?_
        have hle : sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) ≤
            sumListRat (fun g => (f (snocFin g v) : Rat) + 1) (allFinMaps k m) :=
          sumListRat_mono fun g _ => by
            have hupd : snocFin g v = updFin (snocFin g u) (Fin.last k) v := by
              funext j; unfold snocFin updFin Fin.last
              by_cases hj : j.val < k
              · simp [hj, Fin.ext_iff, show j.val ≠ k by omega]
              · have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                rw [hjk]; simp [Fin.last]
            have := hdiff (snocFin g u) (Fin.last k) v; rw [← hupd] at this; grind
        rw [sumListRat_add, sumListRat_const] at hle; grind)
      (fun u _ => ih (fun g => f (snocFin g u)) fun g i v => by
        have hupd : snocFin (updFin g i v) u = updFin (snocFin g u) i.castSucc v := by
          funext j; unfold snocFin updFin
          by_cases hj : j.val < k
          · simp only [hj, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc]
          · have hne : j ≠ i.castSucc := fun h => hj (by rw [h]; exact i.isLt)
            simp [hj, hne]
        rw [hupd]; exact hdiff (snocFin g u) i.castSucc v)
    refine QReal.le_trans hstep ?_
    rw [QReal.add_assoc, ← QReal.ofRat_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
        show (k : Rat) * mgfConst δ + mgfConst δ = ((k : Rat) + 1) * mgfConst δ by grind]
    exact QReal.le_refl _

end PolarSweepConc

end
