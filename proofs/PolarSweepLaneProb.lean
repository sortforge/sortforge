module

public import PolarSweepProdConc

/-!
# `PolarSweepLaneProb`: Support-Masked `allFinMaps` Concentration & Lane Avoidance Count

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides:
1. `allFinMaps_mgf_bound_support`: support-masked `QReal` MGF bound on `allFinMaps N m`.
2. `allFinMaps_count_avoid`: exact count of maps in `allFinMaps N w` avoiding lane `l` on `S`.
-/

@[expose] public section

namespace PolarSweepLaneProb

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords ReserveSweepProb PolarSweepConc PolarSweepProdConc

theorem allFinMaps_mgf_bound_support {N m : Nat} (hm : 0 < m) {δ : Rat} (hδ : 0 < δ)
    (f : (Fin N → Fin m) → Nat) (supp : Fin N → Bool)
    (hign : ∀ (g : Fin N → Fin m) (i : Fin N) (v : Fin m), supp i = false → f (updFin g i v) = f g)
    (hdiff : ∀ (g : Fin N → Fin m) (i : Fin N) (v : Fin m), (f g : Rat) - (f (updFin g i v) : Rat) ≤ 1) :
    ln (sumListRat (fun g => (1 + δ) ^ f g) (allFinMaps N m) / ((allFinMaps N m).length : Rat)) ≤
      (sumListRat (fun g => (f g : Rat)) (allFinMaps N m) / ((allFinMaps N m).length : Rat)) • ln (1 + δ) +
      QReal.ofRat ((weight supp : Rat) * mgfConst δ) := by
  induction N with
  | zero =>
    unfold allFinMaps weight; simp only [sumListRat, List.length_cons, List.length_nil, Nat.zero_add, List.finRange_zero,
      List.countP_nil, show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero, Rat.zero_mul]
    rw [show (1 + δ) ^ f Fin.elim0 / (1 : Rat) = (1 + δ) ^ f Fin.elim0 by grind,
        show (f Fin.elim0 : Rat) / (1 : Rat) = (f Fin.elim0 : Rat) by grind,
        ln_pow (by grind), show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]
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
      rw [hfm, hlen, Rat.natCast_mul, List.length_finRange, ← rat_div_div (by grind) (by grind),
          show sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) / (m : Rat) / ((allFinMaps k m).length : Rat) =
               sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k m)) (List.finRange m) / ((allFinMaps k m).length : Rat) / (m : Rat) by
                 rw [rat_div_div (by grind) (by grind), rat_div_div (by grind) (by grind), Rat.mul_comm]]
      congr 1; rw [Rat.div_def, Rat.mul_comm, ← sumListRat_smul]
      exact sumListRat_congr fun u _ => by rw [Rat.div_def, Rat.mul_comm]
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
        ln (sumListRat (fun g => (1 + δ) ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) ≤
          (sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) • ln (1 + δ) +
          QReal.ofRat ((weight supp' : Rat) * mgfConst δ) := fun u =>
      ih (fun g => f (snocFin g u)) supp'
        (fun g i v hi => by rw [hsnoc_cast]; exact hign (snocFin g u) i.castSucc v hi)
        (fun g i v => by rw [hsnoc_cast]; exact hdiff (snocFin g u) i.castSucc v)
    rw [havg (fun g => (1 + δ) ^ f g), havg (fun g => (f g : Rat))]
    cases hsl : supp (Fin.last k)
    · rw [hwt, hsl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      let u0 : Fin m := ⟨0, hm⟩
      have hconst : ∀ u : Fin m, ∀ g : Fin k → Fin m, f (snocFin g u) = f (snocFin g u0) := fun u g => by
        rw [hsnoc_upd g u0 u]; exact hign (snocFin g u0) (Fin.last k) u hsl
      have h1 : sumListRat (fun u => sumListRat (fun g => (1 + δ) ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) (List.finRange m) / ((List.finRange m).length : Rat) =
          sumListRat (fun g => (1 + δ) ^ f (snocFin g u0)) (allFinMaps k m) / ((allFinMaps k m).length : Rat) := by
        rw [sumListRat_congr (g := fun _ => sumListRat (fun g => (1 + δ) ^ f (snocFin g u0)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
            (fun u _ => by congr 1; exact sumListRat_congr fun g _ => by rw [hconst u g]),
            sumListRat_const, Rat.mul_comm, rat_mul_div_cancel (by rw [List.length_finRange]; grind)]
      have h2 : sumListRat (fun u => sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat)) (List.finRange m) / ((List.finRange m).length : Rat) =
          sumListRat (fun g => (f (snocFin g u0) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat) := by
        rw [sumListRat_congr (g := fun _ => sumListRat (fun g => (f (snocFin g u0) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
            (fun u _ => by congr 1; exact sumListRat_congr fun g _ => by rw [hconst u g]),
            sumListRat_const, Rat.mul_comm, rat_mul_div_cancel (by rw [List.length_finRange]; grind)]
      rw [h1, h2]; exact hih_u u0
    · rw [hwt, hsl]; simp only [↓reduceIte]
      have hstep := mgf_avg_step (U := List.finRange m) (by rw [List.length_finRange]; exact hm) hδ
        (μ := fun u => sumListRat (fun g => (f (snocFin g u) : Rat)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
        (M := fun u => sumListRat (fun g => (1 + δ) ^ f (snocFin g u)) (allFinMaps k m) / ((allFinMaps k m).length : Rat))
        (B := QReal.ofRat ((weight supp' : Rat) * mgfConst δ))
        (fun u _ => rat_div_pos (sumListRat_pos hkpos fun _ _ => rat_pow_pos (by grind) _) hkrat)
        (fun u _ v _ => by
          rw [rat_div_sub_div]; refine (rat_div_le_iff hkrat).mpr ?_
          have hle := sumListRat_mono (l := allFinMaps k m)
            (f := fun g => (f (snocFin g u) : Rat)) (g := fun g => (f (snocFin g v) : Rat) + 1)
            fun g _ => by have := hdiff (snocFin g u) (Fin.last k) v; rw [← hsnoc_upd] at this; grind
          rw [sumListRat_add, sumListRat_const] at hle; grind)
        (fun u _ => hih_u u)
      refine QReal.le_trans hstep ?_
      rw [QReal.add_assoc, ← QReal.ofRat_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
          show (weight supp' : Rat) * mgfConst δ + mgfConst δ = ((weight supp' : Rat) + 1) * mgfConst δ by grind]
      exact QReal.le_refl _

theorem allFinMaps_count_avoid {N w : Nat} (hw : 0 < w) (l : Fin w) :
    ∀ (S : List (Fin N)), S.Nodup →
      sumListRat (fun c => if S.any (fun i => c i == l) then (0 : Rat) else 1) (allFinMaps N w) =
      (((w - 1 : Nat) : Rat) ^ S.length) * ((w : Rat) ^ (N - S.length)) := by
  induction N with
  | zero =>
    intro S _; cases S with
    | nil => simp only [allFinMaps, sumListRat, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, Rat.pow_zero]; grind
    | cons a _ => exact Fin.elim0 a
  | succ k ih =>
    intro S hnd
    have hfm : ∀ h : (Fin (k + 1) → Fin w) → Rat,
        sumListRat h (allFinMaps (k + 1) w) =
        sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k w)) (List.finRange w) := fun h => by
      change sumListRat h ((allFinMaps k w).flatMap fun g => (List.finRange w).map (snocFin g)) = _
      rw [sumListRat_flatMap, sumListRat_congr (g := fun g => sumListRat (fun u => h (snocFin g u)) (List.finRange w))
          (fun g _ => sumListRat_map (snocFin g) h (List.finRange w)), sumListRat_swap]
    rw [hfm]
    let S' : List (Fin k) := (List.finRange k).filter (fun i => S.any (· == i.castSucc))
    have hS'_nd : S'.Nodup := (List.nodup_finRange k).filter _
    have hS'_mem : ∀ i : Fin k, i ∈ S' ↔ i.castSucc ∈ S := fun i => by
      simp only [S', List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, beq_iff_eq]
      exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun h => ⟨i.castSucc, h, rfl⟩⟩
    have hlen_split : S.length = S'.length + (if Fin.last k ∈ S then 1 else 0) := by
      have hmap_nd : (S'.map Fin.castSucc).Nodup := by
        suffices ∀ ls : List (Fin k), ls.Nodup → (ls.map Fin.castSucc).Nodup from this S' hS'_nd
        intro ls; induction ls with | nil => intros; exact List.nodup_nil | cons a as ihl =>
          intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; have : b = a := Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hba); subst this; exact h.1 hb, ihl h.2⟩
      have hsum_eq : (S.erase (Fin.last k)).length = S'.length := by
        have h1 := sumListRat_nodup_eq (hnd.erase (Fin.last k)) hmap_nd (fun x => by
          rw [List.mem_map]; constructor
          · intro hx; have hne : x ≠ Fin.last k := fun e => hnd.not_mem_erase (e ▸ hx)
            have hlt : x.val < k := by have := x.isLt; have : x.val ≠ k := fun e => hne (Fin.ext (by simpa [Fin.last] using e)); omega
            exact ⟨⟨x.val, hlt⟩, (hS'_mem _).mpr (by simpa [Fin.castSucc] using List.mem_of_mem_erase hx), Fin.ext rfl⟩
          · rintro ⟨i, hi, rfl⟩
            have hne : i.castSucc ≠ Fin.last k := fun e => by have := congrArg Fin.val e; simp [Fin.castSucc, Fin.last] at this; omega
            exact (List.mem_erase_of_ne hne).mpr ((hS'_mem i).mp hi)) (fun _ => (1 : Rat))
        rw [sumListRat_const, sumListRat_const, List.length_map, Rat.mul_one, Rat.mul_one] at h1
        exact Rat.natCast_inj.mp h1
      by_cases hlast : Fin.last k ∈ S
      · have hlen_er := List.length_erase_of_mem hlast; have hpos : 0 < S.length := List.length_pos_of_mem hlast
        simp only [hlast, ↓reduceIte]; omega
      · have hne : S.erase (Fin.last k) = S := List.erase_of_not_mem hlast
        rw [hne] at hsum_eq; simp only [hlast, ↓reduceIte, Nat.add_zero]; exact hsum_eq
    have hany : ∀ (g : Fin k → Fin w) (u : Fin w),
        S.any (fun i => snocFin g u i == l) = (S'.any (fun i => g i == l) || (decide (Fin.last k ∈ S) && (u == l))) := fun g u => by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, hgi⟩
        by_cases hlt : i.val < k
        · left; refine ⟨⟨i.val, hlt⟩, (hS'_mem _).mpr (by simpa [Fin.castSucc] using hi), ?_⟩
          simpa [snocFin, hlt] using hgi
        · right; have heq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          subst heq; exact ⟨hi, by simpa [snocFin] using hgi⟩
      · rintro (⟨i, hi, hgi⟩ | ⟨hlS, rfl⟩)
        · exact ⟨i.castSucc, (hS'_mem i).mp hi, by simpa [snocFin, i.isLt] using hgi⟩
        · exact ⟨Fin.last k, hlS, by simp [snocFin]⟩
    by_cases hlast : Fin.last k ∈ S
    · simp only [hlast, ↓reduceIte] at hlen_split
      have hstep : sumListRat (fun u => sumListRat (fun g => if S.any (fun i => snocFin g u i == l) then (0 : Rat) else 1) (allFinMaps k w)) (List.finRange w) =
          (((w - 1 : Nat) : Rat)) * sumListRat (fun g => if S'.any (fun i => g i == l) then (0 : Rat) else 1) (allFinMaps k w) := by
        have hcon := sumListRat_congr (l := List.finRange w)
          (f := fun u => sumListRat (fun g => if S.any (fun i => snocFin g u i == l) then (0 : Rat) else 1) (allFinMaps k w))
          (g := fun u => if u == l then (0 : Rat) else sumListRat (fun g => if S'.any (fun i => g i == l) then (0 : Rat) else 1) (allFinMaps k w))
          fun u _ => by
            by_cases hul : u = l
            · subst hul; simp only [beq_self_eq_true, ↓reduceIte]
              rw [sumListRat_congr (g := fun _ => (0 : Rat)) (fun g _ => by rw [hany g u]; simp [hlast]), sumListRat_const]; grind
            · simp only [beq_eq_false_iff_ne.mpr hul, Bool.false_eq_true, ↓reduceIte]
              exact sumListRat_congr fun g _ => by rw [hany g u]; simp [hlast, beq_eq_false_iff_ne.mpr hul]
        rw [hcon]
        have hfact : sumListRat (fun u => if u == l then (0 : Rat) else sumListRat (fun g => if S'.any (fun i => g i == l) then (0 : Rat) else 1) (allFinMaps k w)) (List.finRange w) =
            sumListRat (fun u => if !(u == l) then (1 : Rat) else 0) (List.finRange w) *
            sumListRat (fun g => if S'.any (fun i => g i == l) then (0 : Rat) else 1) (allFinMaps k w) := by
          rw [Rat.mul_comm, ← sumListRat_smul]; exact sumListRat_congr fun u _ => by cases u == l <;> simp
        rw [hfact, sumListRat_ind_eq_countP]
        have hcnt : (List.finRange w).countP (fun u => !(u == l)) = w - 1 := by
          have h1 : (List.finRange w).countP (fun u => u == l) = 1 := by
            rw [List.countP_eq_length_filter]
            have hnd1 : ([l] : List (Fin w)).Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
            have hlen1 := sumListRat_nodup_eq ((List.nodup_finRange w).filter (fun u => u == l)) hnd1 (fun x => by simp) (fun _ => (1 : Rat))
            rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one] at hlen1
            exact Rat.natCast_inj.mp hlen1
          have hcomp : ∀ ls : List (Fin w), ls.countP (fun u => u == l) + ls.countP (fun u => !(u == l)) = ls.length := fun ls => by
            induction ls with | nil => rfl | cons a as ihc => simp only [List.countP_cons, List.length_cons]; cases a == l <;> simp <;> omega
          have := hcomp (List.finRange w); rw [List.length_finRange, h1] at this; omega
        rw [hcnt]
      rw [hstep, ih S' hS'_nd, hlen_split, show k + 1 - (S'.length + 1) = k - S'.length by omega, Rat.pow_succ]; grind
    · simp only [hlast, ↓reduceIte, Nat.add_zero] at hlen_split
      have hstep : sumListRat (fun u => sumListRat (fun g => if S.any (fun i => snocFin g u i == l) then (0 : Rat) else 1) (allFinMaps k w)) (List.finRange w) =
          (w : Rat) * sumListRat (fun g => if S'.any (fun i => g i == l) then (0 : Rat) else 1) (allFinMaps k w) := by
        rw [sumListRat_congr (g := fun _ => sumListRat (fun g => if S'.any (fun i => g i == l) then (0 : Rat) else 1) (allFinMaps k w))
            (fun u _ => sumListRat_congr fun g _ => by rw [hany g u]; simp [hlast]), sumListRat_const, List.length_finRange]
      rw [hstep, ih S' hS'_nd, hlen_split]
      have hsub : k + 1 - S'.length = (k - S'.length) + 1 := by
        have : S'.length ≤ k := by simpa [S'] using List.length_filter_le (fun i : Fin k => S.any (· == i.castSucc)) (List.finRange k)
        omega
      rw [hsub, Rat.pow_succ]; grind

end PolarSweepLaneProb

end
