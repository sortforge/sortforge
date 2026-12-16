module

public import PolarSweepLaneProb
public import ReserveLiftHoeffding

/-!
# `ReserveLiftLaneConc`: Exact Support-Masked `allFinMaps` McDiarmid Concentration

Pure core Lean 4.35.0. Built on `ReserveLiftHoeffding.hoeffding_step_exact` and `mcdiarmid_of_mgf`:
1. `mgf_avg_step_exact`: uniform list MGF averaging step.
2. `allFinMaps_mgf_bound_support_exact`: support-masked exact subgaussian MGF bound on `allFinMaps N m`.
3. `allFinMaps_mcdiarmid_support`: exact `-2 s² / weight supp` McDiarmid tail bound on `allFinMaps N m`.
-/

@[expose] public section

namespace ReserveLiftLaneConc

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords ReserveSweepProb
open PolarSweepConc PolarSweepProdConc PolarSweepLaneProb ReserveLiftHoeffding

private theorem exists_min_list {α : Type} (f : α → Rat) : ∀ l : List α, l ≠ [] → ∃ u ∈ l, ∀ v ∈ l, f u ≤ f v
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, fun _ hv => by cases hv with | head => exact Rat.le_refl | tail _ h => cases h⟩
  | x :: y :: xs, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_list f (y :: xs) (by simp)
    by_cases h : f x ≤ f m
    · exact ⟨x, List.Mem.head _, fun v hv => by cases hv with | head => exact Rat.le_refl | tail _ h' => exact Rat.le_trans h (hmin v h')⟩
    · exact ⟨m, List.Mem.tail _ hm, fun v hv => by cases hv with | head => grind | tail _ h' => exact hmin v h'⟩

private theorem exists_max_list {α : Type} (f : α → Rat) : ∀ l : List α, l ≠ [] → ∃ u ∈ l, ∀ v ∈ l, f v ≤ f u
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, fun _ hv => by cases hv with | head => exact Rat.le_refl | tail _ h => cases h⟩
  | x :: y :: xs, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max_list f (y :: xs) (by simp)
    by_cases h : f m ≤ f x
    · exact ⟨x, List.Mem.head _, fun v hv => by cases hv with | head => exact Rat.le_refl | tail _ h' => exact Rat.le_trans (hmax v h') h⟩
    · exact ⟨m, List.Mem.tail _ hm, fun v hv => by cases hv with | head => grind | tail _ h' => exact hmax v h'⟩

theorem mgf_avg_step_exact {α : Type} {U : List α} (hU : 0 < U.length) {r lam : Rat}
    (hr : 1 ≤ r) (hlam : ln r ≤ QReal.ofRat lam)
    {μ M : α → Rat} {B : QReal} (hMpos : ∀ u ∈ U, 0 < M u)
    (hrange : ∀ u ∈ U, ∀ v ∈ U, μ u - μ v ≤ 1)
    (hih : ∀ u ∈ U, ln (M u) ≤ μ u • ln r + B) :
    ln (sumListRat M U / (U.length : Rat)) ≤
      (sumListRat μ U / (U.length : Rat)) • ln r + B + QReal.ofRat (lam ^ 2 / 8) := by
  have hUne : U ≠ [] := fun h => by subst h; simp at hU
  obtain ⟨uMin, huMin, hmin⟩ := exists_min_list μ U hUne
  let μ0 := μ uMin; let a : α → Rat := fun u => μ u - μ0; let w : α → Rat := fun u => 1 - a u + a u * r
  have ha_bd : ∀ u ∈ U, 0 ≤ a u ∧ a u ≤ 1 := fun u hu => ⟨by have := hmin u hu; dsimp only [a, μ0]; grind, hrange u hu uMin huMin⟩
  have hw_pos : ∀ u ∈ U, 0 < w u := fun u hu => by have := rat_mul_nonneg (ha_bd u hu).1 (by grind : 0 ≤ r - 1); dsimp only [w]; grind
  have hq_ln : ∀ u ∈ U, ln (M u / w u) ≤ μ0 • ln r + B := fun u hu => by
    have hconv := ln_convex_comb_ge (ha_bd u hu).1 (ha_bd u hu).2 (by grind : 0 < r)
    rw [ln_div (hMpos u hu) (hw_pos u hu)]
    have h1 := qreal_sub_le_sub (hih u hu) hconv
    have hrew : μ u • ln r + B - a u • ln r = μ0 • ln r + B := by
      rw [show μ u = μ0 + a u by dsimp only [a, μ0]; grind, QReal.add_smul, QReal.sub_eq_add_neg]
      have : (μ0 • ln r + a u • ln r) + B + -(a u • ln r) = (μ0 • ln r + B) + (a u • ln r + -(a u • ln r)) := by ac_rfl
      rw [this, QReal.add_neg_cancel, QReal.add_zero]
    rwa [hrew] at h1
  obtain ⟨uMax, huMax, hmax⟩ := exists_max_list (fun u => M u / w u) U hUne
  let qMax := M uMax / w uMax; have hqMax_pos : 0 < qMax := rat_div_pos (hMpos uMax huMax) (hw_pos uMax huMax)
  have hUpos : (0 : Rat) < (U.length : Rat) := rat_natCast_pos hU; have hUne0 : (U.length : Rat) ≠ 0 := by grind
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
  have hw_sum : sumListRat w U / (U.length : Rat) = 1 - aBar + aBar * r := by
    have h1 : sumListRat w U = (U.length : Rat) + sumListRat a U * (r - 1) := by
      have : sumListRat w U = sumListRat (fun _ => (1 : Rat)) U + sumListRat (fun u => (r - 1) * a u) U := by
        rw [← sumListRat_add]; exact sumListRat_congr fun u _ => by dsimp only [w]; grind
      rw [this, sumListRat_const, sumListRat_smul]; grind
    have hself : (U.length : Rat) / (U.length : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ hUne0]
    rw [h1, ← rat_div_add_div, hself]; dsimp only [aBar]; rw [Rat.div_def, Rat.div_def]; grind
  have havg_le : sumListRat M U / (U.length : Rat) ≤ qMax * (1 - aBar + aBar * r) := by
    have hsum := sumListRat_mono (l := U) (f := M) (g := fun u => qMax * w u) fun u hu => (rat_div_le_iff (hw_pos u hu)).mp (hmax u hu)
    rw [sumListRat_smul] at hsum; have hdiv := rat_div_le_div_of_pos_right hsum hUpos
    rwa [show qMax * sumListRat w U / (U.length : Rat) = qMax * (sumListRat w U / (U.length : Rat)) by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc], hw_sum] at hdiv
  have hln1 := ln_mono (rat_div_pos (sumListRat_pos hU hMpos) hUpos) havg_le
  have hwBar_pos : 0 < 1 - aBar + aBar * r := by have := rat_mul_nonneg haBar_bd.1 (by grind : 0 ≤ r - 1); grind
  rw [ln_mul hqMax_pos hwBar_pos] at hln1
  have hstep' : ln (1 - aBar + aBar * r) ≤ aBar • ln r + QReal.ofRat (lam ^ 2 / 8) := by
    have := QReal.le_add_of_sub_le (hoeffding_step_exact haBar_bd.1 haBar_bd.2 hr hlam); rwa [QReal.add_comm] at this
  have htot := QReal.le_trans hln1 (QReal.add_le_add (hq_ln uMax huMax) hstep')
  have hμ_eq : μ0 + aBar = sumListRat μ U / (U.length : Rat) := by rw [haBar_eq]; grind
  have hrhs_eq : (μ0 • ln r + B) + (aBar • ln r + QReal.ofRat (lam ^ 2 / 8)) =
      (sumListRat μ U / (U.length : Rat)) • ln r + B + QReal.ofRat (lam ^ 2 / 8) := by rw [← hμ_eq, QReal.add_smul]; ac_rfl
  rwa [hrhs_eq] at htot

private theorem allFinMaps_succ_avg {k m : Nat} (hm : 0 < m) (h : (Fin (k + 1) → Fin m) → Rat) :
    sumListRat h (allFinMaps (k + 1) m) / ((allFinMaps (k + 1) m).length : Rat) =
    sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
      (List.finRange m) / ((List.finRange m).length : Rat) := by
  have hlen : (allFinMaps (k + 1) m).length = m * (allFinMaps k m).length := by
    rw [allFinMaps_length, allFinMaps_length, Nat.pow_succ, Nat.mul_comm]
  have hfm : sumListRat h (allFinMaps (k + 1) m) =
      sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) := by
    change sumListRat h ((allFinMaps k m).flatMap fun g => (List.finRange m).map (snocFin g)) = _
    rw [sumListRat_flatMap, sumListRat_congr (g := fun g => sumListRat (fun u => h (snocFin g u)) (List.finRange m))
        (fun g _ => sumListRat_map (snocFin g) h (List.finRange m)), sumListRat_swap]
  have hkrat : (0 : Rat) < ((allFinMaps k m).length : Rat) := rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos hm)
  have hmrat : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
  rw [hfm, hlen, Rat.natCast_mul, List.length_finRange, ← rat_div_div (by grind) (by grind),
      show sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) / (m : Rat) / ((allFinMaps k m).length : Rat) =
           sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) / ((allFinMaps k m).length : Rat) / (m : Rat) by
             rw [rat_div_div (by grind) (by grind), rat_div_div (by grind) (by grind), Rat.mul_comm]]
  congr 1; rw [Rat.div_def, Rat.mul_comm, ← sumListRat_smul]
  exact sumListRat_congr fun u _ => by rw [Rat.div_def, Rat.mul_comm]

theorem allFinMaps_mgf_bound_support_exact {N m : Nat} (hm : 0 < m) {r lam : Rat}
    (hr : 1 ≤ r) (hlam : ln r ≤ QReal.ofRat lam)
    (f : (Fin N → Fin m) → Nat) (supp : Fin N → Bool)
    (hign : ∀ (g : Fin N → Fin m) (i : Fin N) (v : Fin m), supp i = false → f (updFin g i v) = f g)
    (hdiff : ∀ (g : Fin N → Fin m) (i : Fin N) (v : Fin m), (f g : Rat) - (f (updFin g i v) : Rat) ≤ 1) :
    ln (sumListRat (fun g => r ^ f g) (allFinMaps N m) / ((allFinMaps N m).length : Rat)) ≤
      (sumListRat (fun g => (f g : Rat)) (allFinMaps N m) / ((allFinMaps N m).length : Rat)) • ln r +
      QReal.ofRat ((weight supp : Rat) * (lam ^ 2 / 8)) := by
  induction N with
  | zero =>
    unfold allFinMaps weight; simp only [sumListRat, List.length_cons, List.length_nil, Nat.zero_add, List.finRange_zero,
      List.countP_nil, show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero, Rat.zero_mul]
    rw [show r ^ f Fin.elim0 / (1 : Rat) = r ^ f Fin.elim0 by grind, show (f Fin.elim0 : Rat) / (1 : Rat) = (f Fin.elim0 : Rat) by grind,
        ln_pow (by grind), show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]; exact QReal.le_refl _
  | succ k ih =>
    have hkpos : 0 < (allFinMaps k m).length := by rw [allFinMaps_length]; exact Nat.pow_pos hm
    have hkrat : (0 : Rat) < ((allFinMaps k m).length : Rat) := rat_natCast_pos hkpos
    let supp' : Fin k → Bool := initWord supp
    have hwt : weight supp = weight supp' + (if supp (Fin.last k) then 1 else 0) := by
      have hseq : supp = snocWord supp' (supp (Fin.last k)) := funext fun i => by
        unfold snocWord supp' initWord; by_cases hi : i.val < k
        · simp [hi]
        · have : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega); subst this; simp [Fin.last]
      conv => lhs; rw [hseq]
      exact weight_snoc supp' (supp (Fin.last k))
    have hsnoc_upd : ∀ (g : Fin k → Fin m) (u v : Fin m), snocFin g v = updFin (snocFin g u) (Fin.last k) v := fun g u v => by
      funext j; unfold snocFin updFin Fin.last; by_cases hj : j.val < k
      · simp [hj, Fin.ext_iff, show j.val ≠ k by omega]
      · have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega); rw [hjk]; simp [Fin.last]
    have hsnoc_cast : ∀ (g : Fin k → Fin m) (u : Fin m) (i : Fin k) (v : Fin m),
        snocFin (updFin g i v) u = updFin (snocFin g u) i.castSucc v := fun g u i v => by
      funext j; unfold snocFin updFin; by_cases hj : j.val < k
      · simp only [hj, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc]
      · have hne : j ≠ i.castSucc := fun h => hj (by rw [h]; exact i.isLt); simp [hj, hne]
    have hih_u : ∀ u : Fin m,
        ln (sumListRat (fun g => r ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) ≤
          (sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) • ln r +
          QReal.ofRat ((weight supp' : Rat) * (lam ^ 2 / 8)) := fun u =>
      ih (fun g => f (snocFin g u)) supp'
        (fun g i v hi => by rw [hsnoc_cast]; exact hign (snocFin g u) i.castSucc v hi)
        (fun g i v => by rw [hsnoc_cast]; exact hdiff (snocFin g u) i.castSucc v)
    rw [allFinMaps_succ_avg hm (fun g => r ^ f g), allFinMaps_succ_avg hm (fun g => (f g : Rat))]
    cases hsl : supp (Fin.last k)
    · rw [hwt, hsl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      let u0 : Fin m := ⟨0, hm⟩
      have hconst : ∀ u : Fin m, ∀ g : Fin k → Fin m, f (snocFin g u) = f (snocFin g u0) := fun u g => by
        rw [hsnoc_upd g u0 u]; exact hign (snocFin g u0) (Fin.last k) u hsl
      have hmne : ((List.finRange m).length : Rat) ≠ 0 := by rw [List.length_finRange]; have := rat_natCast_pos hm; grind
      have h1 : sumListRat (fun u => sumListRat (fun g => r ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) (List.finRange m) / ((List.finRange m).length : Rat) =
          sumListRat (fun g => r ^ f (snocFin g u0)) (allFinMaps k m) / ((allFinMaps k m).length : Rat) := by
        rw [sumListRat_congr (g := fun _ => sumListRat (fun g => r ^ f (snocFin g u0)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
            (fun u _ => by congr 1; exact sumListRat_congr fun g _ => by rw [hconst u g]), sumListRat_const, Rat.mul_comm, rat_mul_div_cancel hmne]
      have h2 : sumListRat (fun u => sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) (List.finRange m) / ((List.finRange m).length : Rat) =
          sumListRat (fun g => (f (snocFin g u0) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat) := by
        rw [sumListRat_congr (g := fun _ => sumListRat (fun g => (f (snocFin g u0) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
            (fun u _ => by congr 1; exact sumListRat_congr fun g _ => by rw [hconst u g]), sumListRat_const, Rat.mul_comm, rat_mul_div_cancel hmne]
      rw [h1, h2]; exact hih_u u0
    · rw [hwt, hsl]; simp only [↓reduceIte]
      have hstep := mgf_avg_step_exact (U := List.finRange m) (by rw [List.length_finRange]; exact hm) hr hlam
        (μ := fun u => sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
        (M := fun u => sumListRat (fun g => r ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
        (B := QReal.ofRat ((weight supp' : Rat) * (lam ^ 2 / 8)))
        (fun u _ => rat_div_pos (sumListRat_pos hkpos fun _ _ => rat_pow_pos (by grind) _) hkrat)
        (fun u _ v _ => by
          rw [rat_div_sub_div]; refine (rat_div_le_iff hkrat).mpr ?_
          have hle := sumListRat_mono (l := allFinMaps k m) (f := fun g => (f (snocFin g u) : Rat))
            (g := fun g => (f (snocFin g v) : Rat) + 1) fun g _ => by have := hdiff (snocFin g u) (Fin.last k) v; rw [← hsnoc_upd] at this; grind
          rw [sumListRat_add, sumListRat_const] at hle; grind) (fun u _ => hih_u u)
      refine QReal.le_trans hstep ?_
      rw [QReal.add_assoc, ← QReal.ofRat_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
          show (weight supp' : Rat) * (lam ^ 2 / 8) + lam ^ 2 / 8 = ((weight supp' : Rat) + 1) * (lam ^ 2 / 8) by grind]
      exact QReal.le_refl _

theorem allFinMaps_mcdiarmid_support {N m T : Nat} (hm : 0 < m) {μ s : Rat}
    (hs : 0 ≤ s) (hT : μ + s ≤ (T : Rat))
    (f : (Fin N → Fin m) → Nat) (supp : Fin N → Bool) (hsupp : 0 < weight supp)
    (hμ : sumListRat (fun g => (f g : Rat)) (allFinMaps N m) / ((allFinMaps N m).length : Rat) ≤ μ)
    (hign : ∀ (g : Fin N → Fin m) (i : Fin N) (v : Fin m), supp i = false → f (updFin g i v) = f g)
    (hdiff : ∀ (g : Fin N → Fin m) (i : Fin N) (v : Fin m), (f g : Rat) - (f (updFin g i v) : Rat) ≤ 1)
    (hcnt : 0 < (allFinMaps N m).countP (fun g => decide (T ≤ f g))) :
    ln (((allFinMaps N m).countP (fun g => decide (T ≤ f g)) : Rat) / ((allFinMaps N m).length : Rat)) ≤
      QReal.ofRat (-2 * s ^ 2 / (weight supp : Rat)) := by
  let L := allFinMaps N m
  have hLpos : 0 < L.length := by rw [allFinMaps_length]; exact Nat.pow_pos hm
  have hLrat : (0 : Rat) < (L.length : Rat) := rat_natCast_pos hLpos
  have hp : 0 < (L.countP (fun g => decide (T ≤ f g)) : Rat) / (L.length : Rat) := rat_div_pos (rat_natCast_pos hcnt) hLrat
  refine mcdiarmid_of_mgf hsupp hp hs
    (show sumListRat (fun g => (f g : Rat)) L / (L.length : Rat) + s ≤ (T : Rat) by grind) fun r lam hr hlam => ?_
  have hsum : (L.countP (fun g => decide (T ≤ f g)) : Rat) * r ^ T ≤ sumListRat (fun g => r ^ f g) L := by
    rw [← sumListRat_ind_eq_countP, Rat.mul_comm, ← sumListRat_smul]
    refine sumListRat_mono fun g _ => ?_
    by_cases htg : T ≤ f g
    · simp only [decide_eq_true htg, ↓reduceIte, Rat.mul_one]; exact rat_pow_mono_exp hr htg
    · simp only [decide_eq_false htg, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact rat_pow_nonneg (by grind) (f g)
  have hdiv := rat_div_le_div_of_pos_right hsum hLrat
  rw [show (L.countP (fun g => decide (T ≤ f g)) : Rat) * r ^ T / (L.length : Rat) =
      ((L.countP (fun g => decide (T ≤ f g)) : Rat) / (L.length : Rat)) * r ^ T by rw [Rat.div_def, Rat.div_def]; grind] at hdiv
  exact QReal.le_trans (ln_mono (rat_mul_pos hp (rat_pow_pos (by grind) T)) hdiv)
    (allFinMaps_mgf_bound_support_exact hm hr hlam f supp hign hdiff)

end ReserveLiftLaneConc

end
