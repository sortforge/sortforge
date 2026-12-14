module

public import ReserveLiftGatherComb
public import ReserveLiftPromote
public import ReserveLiftCover

/-! # `ReserveLiftGather`: 210-Round Block Gathering and Promotion -/

@[expose] public section

namespace ReserveLiftGather

open DarbouxLog SubtreeBudget SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveSweepProb
open ReserveLiftCore ReserveLiftWindow ReserveLiftGatherComb ReserveLiftPromote ReserveLiftCover

/-! ### Section 1: Target Schedule, Union Bound & List Helpers -/

private def target (E D' i : Nat) : Nat := max (D' / 128) (8 * E / 2 ^ (2 ^ i))
private theorem le_of_eq_two_pow_mul {E D' b : Nat} (hE : E = 2 ^ b * D') : D' ≤ E :=
  hE ▸ Nat.le_trans (Nat.le_of_eq (Nat.one_mul D').symm) (Nat.mul_le_mul_right D' (Nat.pow_pos (by decide)))
private theorem exp_208_le_210 : (2 ^ 208 - 80) + 10 ≤ 2 ^ 210 := by
  have h1 : 80 ≤ 2 ^ 208 := Nat.le_trans (by decide : 80 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 208))
  have h2 : 2 ^ 208 ≤ 2 ^ 210 := Nat.pow_le_pow_right (by decide) (by decide : 208 ≤ 210)
  generalize 2 ^ 208 = X at h1 h2 ⊢; generalize 2 ^ 210 = Y at h2 ⊢; omega
private theorem target_zero {E D' : Nat} (hDE : D' ≤ E) : target E D' 0 = 4 * E := by
  unfold target; rw [show 2 ^ (2 ^ 0) = 2 by decide, show 8 * E / 2 = 4 * E by omega]; omega
private theorem target_le_four_E {E D' : Nat} (hDE : D' ≤ E) (i : Nat) : target E D' i ≤ 4 * E := by
  have h2 : 2 ≤ 2 ^ (2 ^ i) := by simpa [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_pos (a := 2) (n := i) (by decide))
  have : 8 * E / 2 ^ (2 ^ i) ≤ 4 * E := Nat.le_trans (Nat.div_le_div_left h2 (by decide)) (by omega); unfold target; omega
private theorem target_final {E D' b r : Nat} (hb : b + 10 ≤ 2 ^ r) (hE : E = 2 ^ b * D') : target E D' r = D' / 128 := by
  have hdiv : 8 * E / 2 ^ (2 ^ r) ≤ D' / 128 := Nat.le_trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hb) (Nat.pow_pos (by decide))) (by
    rw [hE, Nat.pow_add, show 2 ^ 10 = 8 * 128 by decide, ← Nat.mul_assoc,
        show 2 ^ b * (8 * 128) = (8 * 2 ^ b) * 128 by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ b) 8],
        Nat.mul_div_mul_left D' 128 (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))]; exact Nat.le_refl _)
  unfold target; exact Nat.max_eq_left hdiv
private theorem target_sq_le {E D' : Nat} (hDE : D' ≤ E) (i : Nat) : target E D' i * target E D' i ≤ 8 * E * (target E D' (i + 1) + 1) := by
  let l := target E D' (i + 1) + 1
  by_cases h : D' / 128 ≥ 8 * E / 2 ^ (2 ^ i)
  · rw [show target E D' i = D' / 128 by unfold target; omega]; exact Nat.mul_le_mul (by omega) (by unfold target; omega)
  · rw [show target E D' i = 8 * E / 2 ^ (2 ^ i) by unfold target; omega]
    let Y := 2 ^ (2 ^ i); have hY2 : 0 < Y * Y := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hYY : Y * Y = 2 ^ (2 ^ (i + 1)) := by dsimp only [Y]; rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
    have hl : 8 * E / (Y * Y) + 1 ≤ l := by dsimp only [l]; rw [hYY]; unfold target; omega
    have h1 : (8 * E / Y) * Y ≤ 8 * E := Nat.div_mul_le_self (8 * E) Y
    have h2 : 8 * E ≤ (8 * E / (Y * Y) + 1) * (Y * Y) := by
      have := Nat.div_add_mod (8 * E) (Y * Y); have := Nat.mod_lt (8 * E) hY2; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (8 * E / (Y * Y)) (Y * Y)]; omega
    exact Nat.le_of_mul_le_mul_right (calc (8 * E / Y * (8 * E / Y)) * (Y * Y) = ((8 * E / Y) * Y) * ((8 * E / Y) * Y) := by grind
      _ ≤ (8 * E) * (8 * E) := Nat.mul_le_mul h1 h1
      _ ≤ (8 * E) * (l * (Y * Y)) := Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.mul_le_mul_right _ hl))
      _ = (8 * E * l) * (Y * Y) := by grind) hY2
private theorem union_bound_lt_two_pow {D' c l : Nat} (hD' : 2 ^ 20 ≤ D') (hc : 0 < c)
    (hl : D' / 128 ≤ l) (hcln : ln (c : Rat) ≤ QReal.ofRat ((D' : Rat) / ((2 ^ 34 : Nat) : Rat))) : 2 * c < 2 ^ l := by
  refine Nat.lt_of_not_ge fun hge => ?_
  have hmono := ln_mono (rat_natCast_pos (Nat.pow_pos (a := 2) (n := l) (by decide))) (Rat.natCast_le_natCast.mpr hge)
  rw [ln_nat_pow 2 (by decide) l, Rat.natCast_mul, ln_mul (by decide) (rat_natCast_pos hc)] at hmono
  have hlo : QReal.ofRat ((l : Rat) * (2 / 3)) ≤ (l : Rat) • ln (2 : Rat) := by rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ (l : Rat)) ln_two_ge_two_thirds
  have hhi : ln (2 : Rat) + ln (c : Rat) ≤ QReal.ofRat (1 + (D' : Rat) / ((2 ^ 34 : Nat) : Rat)) := by rw [QReal.ofRat_add]; exact QReal.add_le_add ln_two_le_one hcln
  have hrat := QReal.ofRat_le_ofRat.mp (QReal.le_trans hlo (QReal.le_trans hmono hhi))
  have hl_ge : (8192 : Rat) ≤ (l : Rat) := Rat.natCast_le_natCast.mpr (show 8192 ≤ l by omega)
  have hD_le : (D' : Rat) ≤ ((128 : Nat) : Rat) * (l : Rat) + ((127 : Nat) : Rat) := by simpa only [Rat.natCast_add, Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (show D' ≤ 128 * l + 127 by omega)
  rw [show ((128 : Nat) : Rat) = 128 from rfl, show ((127 : Nat) : Rat) = 127 from rfl] at hD_le; rw [show ((2 ^ 34 : Nat) : Rat) = 17179869184 by decide] at hrat; grind
private theorem finRange_map_val (n : Nat) : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
private theorem countP_imp_or {α : Type} (l : List α) {p q1 q2 : α → Bool} (h : ∀ x, p x = true → q1 x = true ∨ q2 x = true) : l.countP p ≤ l.countP q1 + l.countP q2 := by
  induction l with | nil => exact Nat.le_refl 0 | cons a as ih => simp only [List.countP_cons]; cases hp : p a with | false => simp; omega | true => exact (h a hp).elim (fun hq => by simp [hq]; omega) (fun hr => by simp [hr]; omega)
private theorem countP_compl {α : Type} (l : List α) (p : α → Bool) : l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with | nil => rfl | cons a as ih => simp only [List.countP_cons, List.length_cons]; cases p a <;> simp <;> omega
private theorem map_sum_le {α : Type} (cs : List α) {f1 f2 : α → Nat} (h : ∀ c ∈ cs, f1 c ≤ f2 c) : (cs.map f1).sum ≤ (cs.map f2).sum := by
  induction cs with | nil => exact Nat.le_refl 0 | cons a as ih => simp only [List.map_cons, List.sum_cons]; have := h a (List.Mem.head _); have := ih fun c hc => h c (List.Mem.tail _ hc); omega

/-! ### Section 2: Single Gathering Round -/

private theorem fact_pos : ∀ n, 0 < fact n | 0 => by decide | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)
private theorem countP_fin_perm {m : Nat} {π : Fin m → Fin m} (hinj : ∀ i j, π i = π j → i = j) (hsurj : ∀ y, ∃ i, π i = y) (p : Fin m → Bool) :
    (List.finRange m).countP (p ∘ π) = (List.finRange m).countP p := by
  let πN : Nat → Nat := fun i => if h : i < m then (π ⟨i, h⟩).val else i; let pN : Nat → Bool := fun i => if h : i < m then p ⟨i, h⟩ else false
  have hperm : IsPerm m πN := ⟨fun i hi => by simp [πN, hi, (π ⟨i, hi⟩).isLt],
    fun i j hi hj hij => by simp only [πN, hi, hj, ↓reduceDIte] at hij; exact congrArg Fin.val (hinj ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hij)),
    fun y hy => by obtain ⟨i, hi⟩ := hsurj ⟨y, hy⟩; exact ⟨i.val, i.isLt, by simp [πN, i.isLt, hi]⟩⟩
  have hL : (List.finRange m).countP (p ∘ π) = (List.range m).countP (fun i => pN (πN i)) := by rw [← finRange_map_val, List.countP_map]; exact List.countP_congr fun j _ => by simp [Function.comp, pN, πN, j.isLt, (π j).isLt]
  have hR : (List.finRange m).countP p = (List.range m).countP pN := by rw [← finRange_map_val, List.countP_map]; exact List.countP_congr fun j _ => by simp [Function.comp, pN, j.isLt]
  rw [hL, hR, countP_perm hperm pN]
private theorem perms_repeat_bad_le' {m g k l : Nat} (hg : 0 < g) (hgm : g ≤ m) (hl : 0 < l) (hkm : k ≤ m) (hcond : 12 * g * k * k ≤ (m - k) * l) (x : Fin m → Bool) (hx : weight x = k) :
    2 ^ l * (perms m).countP (fun π => decide (l ≤ groupRepeats m g (x ∘ π))) ≤ fact m := by
  by_cases hlk : l ≤ k
  · exact perms_repeat_bad_le hg hgm hl hlk hkm hcond x hx
  · have hsum := perms_sum_eq_words x (fun y => if decide (l ≤ groupRepeats m g y) then (1 : Rat) else 0)
    rw [sumListRat_ind_eq_countP, sumListRat_ind_eq_countP, hx] at hsum
    have hz : (wordsOfWeight m k).countP (fun y => decide (l ≤ groupRepeats m g y)) = 0 := List.countP_eq_zero.mpr fun y hy => by
      have : weight y = k := beq_iff_eq.mp (List.mem_filter.mp hy).2; have : groupRepeats m g y ≤ weight y := Nat.sub_le _ _; simp only [decide_eq_true_eq]; omega
    rw [hz, show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero] at hsum; rw [Rat.natCast_inj.mp hsum, Nat.mul_zero]; exact Nat.zero_le _
private theorem exists_good_of_countP_le {α : Type} {xs : List α} {ps : List (α → Bool)} {B : Nat}
    (hB : ps.length < B) (hxs : 0 < xs.length) (h : ∀ p ∈ ps, B * xs.countP p ≤ xs.length) : ∃ x ∈ xs, ∀ p ∈ ps, p x = false := by
  have hunion : ∀ qs : List (α → Bool), xs.countP (fun x => qs.any (· x)) ≤ (qs.map (fun p => xs.countP p)).sum := fun qs => by
    induction qs with | nil => simp | cons q qs ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      have := countP_imp_or xs (p := fun x => q x || qs.any (· x)) (q1 := q) (q2 := fun x => qs.any (· x)) fun x hx => (Bool.or_eq_true _ _).mp hx; omega
  have hmul : ∀ qs : List (α → Bool), (∀ p ∈ qs, B * xs.countP p ≤ xs.length) → B * (qs.map (fun p => xs.countP p)).sum ≤ qs.length * xs.length := fun qs => by
    induction qs with | nil => intro _; simp | cons q qs ih => intro hq; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]; have := hq q (List.Mem.head _); have := ih fun p hp => hq p (List.Mem.tail _ hp); omega
  have hcnt : xs.countP (fun x => ps.any (· x)) < xs.length := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left B (hunion ps)) (hmul ps h)) (Nat.mul_lt_mul_of_pos_right hB hxs))
  have hpos : 0 < xs.countP (fun x => !ps.any (· x)) := by have := countP_compl xs (fun x => ps.any (· x)); omega
  rcases List.countP_pos_iff.mp hpos with ⟨x, hx, hfx⟩
  exact ⟨x, hx, fun p hp => by simp only [Bool.not_eq_true', List.any_eq_false] at hfx; cases hpv : p x with | false => rfl | true => exact absurd hpv (hfx p hp)⟩
private theorem applyCEs_flatMap_disjoint {grp : Nat → List Nat} {cs : List Nat} (hnd : cs.Nodup) (hsort : ∀ c ∈ cs, (grp c).Pairwise (· < ·))
    (hdisj : ∀ c1 ∈ cs, ∀ c2 ∈ cs, c1 ≠ c2 → ∀ w, w ∈ grp c1 → w ∉ grp c2) {c : Nat} (hc : c ∈ cs) (v : Nat → Bool) {w : Nat} (hw : w ∈ grp c) :
    applyCEs (cs.flatMap (fun i => extractGroupNet (grp i))) v w = applyCEs (extractGroupNet (grp c)) v w := by
  have hcongr : ∀ (S : List Nat) (net : List (Nat × Nat)) (u1 u2 : Nat → Bool), (∀ g ∈ net, g.1 ∈ S ∧ g.2 ∈ S) → (∀ x ∈ S, u1 x = u2 x) → ∀ x ∈ S, applyCEs net u1 x = applyCEs net u2 x := fun S net => by
    induction net with | nil => exact fun _ _ _ h => h | cons g rs ih => intro u1 u2 hin h; have hg := hin g (List.Mem.head _); exact ih _ _ (fun x hx => hin x (List.Mem.tail _ hx)) fun x hx => by unfold applyCE; rw [h g.1 hg.1, h g.2 hg.2, h x hx]
  induction cs generalizing v with | nil => cases hc | cons a as ih =>
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, applyCEs_append]
    by_cases hac : a = c
    · subst hac; apply applyCEs_frame; intro g hg; rw [List.mem_flatMap] at hg; rcases hg with ⟨b, hb, hgb⟩; have hvb := extractGroupNet_valid (hsort b (List.Mem.tail _ hb)) g hgb
      exact ⟨fun h => hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) (fun e => hnd.1 (e ▸ hb)) w hw (h ▸ hvb.2.1), fun h => hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) (fun e => hnd.1 (e ▸ hb)) w hw (h ▸ hvb.2.2)⟩
    · have hcas : c ∈ as := by cases hc with | head => exact absurd rfl hac | tail _ h => exact h
      rw [ih hnd.2 (fun i hi => hsort i (List.Mem.tail _ hi)) (fun c1 h1 c2 h2 => hdisj c1 (List.Mem.tail _ h1) c2 (List.Mem.tail _ h2)) hcas _]
      refine hcongr (grp c) _ _ _ (fun g hg => (extractGroupNet_valid (hsort c hc) g hg).2) (fun x hx => applyCEs_frame _ v x fun g hg => ?_) w hw
      have hva := extractGroupNet_valid (hsort a (List.Mem.head _)) g hg
      exact ⟨fun h => hdisj c hc a (List.Mem.head _) (Ne.symm hac) x hx (h ▸ hva.2.1), fun h => hdisj c hc a (List.Mem.head _) (Ne.symm hac) x hx (h ▸ hva.2.2)⟩

private theorem exists_gather_round {W g A l : Nat} (hg2 : 2 ≤ g) (hl : 0 < l) {act : List Nat} (hsort : act.Pairwise (· < ·)) (hbd : ∀ w ∈ act, w < W)
    (hgm : g ≤ act.length) (hAm : A ≤ act.length) (hcond : 12 * g * A * A ≤ (act.length - A) * l) {C1 C0 : List (Nat → Bool)} (hCsz : C1.length + C0.length < 2 ^ l)
    (hC1 : ∀ w ∈ C1, act.countP w ≤ A) (hC0 : ∀ w ∈ C0, act.countP (fun i => !w i) ≤ A) :
    ∃ (roundNet : List (Nat × Nat)) (act' : List Nat),
      (∀ gate ∈ roundNet, gate.1 < gate.2 ∧ gate.2 < W) ∧ roundNet.length ≤ 2 * W ∧ act'.Pairwise (· < ·) ∧ (∀ w ∈ act', w < W) ∧
      act.length - 2 * (W / g) ≤ act'.length ∧ (∀ w ∈ C1, act'.countP (applyCEs roundNet w) < l) ∧ (∀ w ∈ C0, act'.countP (fun i => !applyCEs roundNet w i) < l) := by
  let m := act.length; let q := numGroups m g; let restrict : (Nat → Bool) → Fin m → Bool := fun w j => w (act[j.val])
  have hact_inj : ∀ i j : Fin m, act[i.val] = act[j.val] → i = j := fun i j hij => Fin.ext ((Nat.lt_trichotomy i.val j.val).elim
    (fun h => absurd hij (Nat.ne_of_lt (List.pairwise_iff_getElem.mp hsort _ _ i.isLt j.isLt h)))
    (fun h => h.elim id fun h => absurd hij.symm (Nat.ne_of_lt (List.pairwise_iff_getElem.mp hsort _ _ j.isLt i.isLt h))))
  have hwt_eq : ∀ w : Nat → Bool, weight (restrict w) = act.countP w := fun w => by
    unfold weight; rw [← show (List.finRange m).map (fun j : Fin m => act[j.val]) = act by apply List.ext_getElem <;> simp [m], List.countP_map]; rfl
  let ps : List ((Fin m → Fin m) → Bool) := C1.map (fun w π => decide (l ≤ groupRepeats m g (restrict w ∘ π))) ++ C0.map (fun w π => decide (l ≤ groupRepeats m g (restrict (fun i => !w i) ∘ π)))
  have hbad1 : ∀ f : Nat → Bool, act.countP f ≤ A → 2 ^ l * (perms m).countP (fun π => decide (l ≤ groupRepeats m g (restrict f ∘ π))) ≤ (perms m).length := fun f hf => by
    rw [perms_length]; rw [← hwt_eq f] at hf; exact perms_repeat_bad_le' (by omega) hgm hl (by omega) (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (12 * g) hf) hf) (Nat.le_trans hcond (Nat.mul_le_mul_right l (by omega)))) _ rfl
  obtain ⟨π, hπ_mem, hπ_good⟩ := exists_good_of_countP_le (ps := ps) (by simp only [ps, List.length_append, List.length_map]; exact hCsz) (by rw [perms_length]; exact fact_pos m)
    fun p hp => by simp only [ps, List.mem_append, List.mem_map] at hp; exact hp.elim (fun ⟨w, hw, e⟩ => e ▸ hbad1 w (hC1 w hw)) (fun ⟨w, hw, e⟩ => e ▸ hbad1 _ (hC0 w hw))
  have ⟨hπ_inj, hπ_surj⟩ := perms_bijective hπ_mem; let invπ : Fin m → Fin m := fun k => Classical.choose (hπ_surj k)
  have hinv_r : ∀ k : Fin m, π (invπ k) = k := fun k => Classical.choose_spec (hπ_surj k)
  have hinv_l : ∀ j : Fin m, invπ (π j) = j := fun j => hπ_inj _ _ (hinv_r (π j))
  let grp : Nat → List Nat := fun c => ((List.finRange m).filter (fun k => groupOf m g (invπ k) == c)).map (fun k => act[k.val])
  let midOf : Nat → List Nat := fun c => ((grp c).drop 1).dropLast
  have hgrp_mem : ∀ c w, w ∈ grp c ↔ ∃ k : Fin m, act[k.val] = w ∧ groupOf m g (invπ k) = c := fun c w => by
    simp only [grp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]; exact ⟨fun ⟨k, a, b⟩ => ⟨k, b, a⟩, fun ⟨k, b, a⟩ => ⟨k, a, b⟩⟩
  have hgrp_sort : ∀ c, (grp c).Pairwise (· < ·) := fun c => List.pairwise_map.mpr (((List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h).filter _).imp fun h => List.pairwise_iff_getElem.mp hsort _ _ _ _ h)
  have hgrp_disj : ∀ c1 c2, c1 ≠ c2 → ∀ w, w ∈ grp c1 → w ∉ grp c2 := fun c1 c2 hne w h1 h2 => by
    rcases (hgrp_mem c1 w).mp h1 with ⟨k1, e1, g1⟩; rcases (hgrp_mem c2 w).mp h2 with ⟨k2, e2, g2⟩; rw [hact_inj k1 k2 (e1.trans e2.symm)] at g1; exact hne (g1.symm.trans g2)
  have hgrp_len : ∀ c, c < q → g ≤ (grp c).length := fun c hc => by
    have hcnt : (grp c).length = (List.finRange m).countP (fun j => groupOf m g j == c) := by
      simp only [grp, List.length_map, ← List.countP_eq_length_filter]; rw [← countP_fin_perm hπ_inj hπ_surj (fun k => groupOf m g (invπ k) == c)]; exact List.countP_congr fun j _ => by simp [Function.comp, hinv_l]
    rw [hcnt]; exact (groupSize_bounds (by omega) hc).1
  let roundNet := (List.range q).flatMap (fun c => extractGroupNet (grp c)); let act' := act.filter (fun w => (List.range q).any (fun c => (midOf c).any (· == w)))
  have hflat_nd : ∀ (f : Nat → List Nat), (∀ c < q, (f c).Nodup) → (∀ c < q, ∀ w ∈ f c, w ∈ grp c) → ((List.range q).flatMap f).Nodup := fun f hndf hsub => by
    suffices ∀ cs : List Nat, cs.Nodup → (∀ c ∈ cs, c < q) → (cs.flatMap f).Nodup from this _ List.nodup_range fun _ h => List.mem_range.mp h
    intro cs; induction cs with | nil => intros; exact List.nodup_nil | cons a as ih =>
      intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hndf a (hall a (List.Mem.head _)), ih hnd.2 fun c hc => hall c (List.Mem.tail _ hc), fun x hx y hy hxy => ?_⟩
      subst hxy; rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩; exact hgrp_disj a b (fun h => hnd.1 (h ▸ hb)) x (hsub a (hall a (List.Mem.head _)) x hx) (hsub b (hall b (List.Mem.tail _ hb)) x hxb)
  have hflat_grp_mem : ∀ w, w ∈ (List.range q).flatMap grp ↔ w ∈ act := fun w => by
    rw [List.mem_flatMap]; exact ⟨fun ⟨c, _, hw⟩ => by rcases (hgrp_mem c w).mp hw with ⟨k, rfl, _⟩; exact List.getElem_mem k.isLt,
      fun hw => by rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩; exact ⟨groupOf m g (invπ ⟨i, hi⟩), List.mem_range.mpr (groupOf_lt hgm (by omega) _), (hgrp_mem _ _).mpr ⟨⟨i, hi⟩, rfl, rfl⟩⟩⟩
  have hflat_grp_cnt : ∀ p : Nat → Bool, ((List.range q).map (fun c => (grp c).countP p)).sum = act.countP p := fun p => by
    have h1 := countP_eq_of_nodup_mem (hflat_nd grp (fun c _ => (hgrp_sort c).imp fun h => Nat.ne_of_lt h) (fun _ _ _ h => h)) (hsort.imp fun h => Nat.ne_of_lt h) hflat_grp_mem p; rwa [List.countP_flatMap] at h1
  have hmid_sublist : ∀ c, List.Sublist (midOf c) (grp c) := fun c => List.Sublist.trans (List.dropLast_sublist _) (List.drop_sublist 1 (grp c))
  have hmid_sub : ∀ c w, w ∈ midOf c → w ∈ grp c := fun c _ hw => (hmid_sublist c).mem hw
  have hact'_cnt : ∀ p : Nat → Bool, act'.countP p = ((List.range q).map (fun c => (midOf c).countP p)).sum := fun p => by
    have hact'_nd : act'.Nodup := (hsort.filter _).imp fun h => Nat.ne_of_lt h
    have h1 := countP_eq_of_nodup_mem hact'_nd (hflat_nd midOf (fun c _ => ((hgrp_sort c).imp fun h => Nat.ne_of_lt h).sublist (hmid_sublist c)) (fun c _ => hmid_sub c))
      (fun w => by simp only [act', List.mem_filter, List.any_eq_true, beq_iff_eq, List.mem_flatMap]; exact ⟨fun ⟨_, c, hc, x, hx, hxw⟩ => ⟨c, hc, hxw ▸ hx⟩,
        fun ⟨c, hc, hx⟩ => ⟨(hflat_grp_mem w).mp (List.mem_flatMap.mpr ⟨c, hc, hmid_sub c w hx⟩), c, hc, w, hx, rfl⟩⟩) p; rwa [List.countP_flatMap] at h1
  have hrep_bound : ∀ f : Nat → Bool, ((List.range q).map (fun c => (grp c).countP f - 1)).sum = groupRepeats m g (restrict f ∘ π) := fun f => by
    have hsum_sub : ∀ (cs : List Nat) (h : Nat → Nat), (cs.map (fun c => h c - 1)).sum + cs.countP (fun c => decide (0 < h c)) = (cs.map h).sum := fun cs h => by
      induction cs with | nil => rfl | cons a as ih => simp only [List.map_cons, List.sum_cons, List.countP_cons]; by_cases ha : 0 < h a <;> simp [ha] <;> omega
    have htot := hsum_sub (List.range q) (fun c => (grp c).countP f); rw [hflat_grp_cnt f] at htot
    have hwt : weight (restrict f ∘ π) = act.countP f := by rw [← hwt_eq f]; exact countP_fin_perm hπ_inj hπ_surj (restrict f)
    have hhit : (List.range q).countP (fun c => decide (0 < (grp c).countP f)) = (List.range q).countP (fun c => (List.finRange m).any (fun j => (restrict f ∘ π) j && (groupOf m g j == c))) :=
      List.countP_congr fun c _ => by simp only [decide_eq_true_eq, List.countP_pos_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact ⟨fun ⟨w, hw, hfw⟩ => by rcases (hgrp_mem c w).mp hw with ⟨k, rfl, hgk⟩; exact ⟨invπ k, List.mem_finRange _, by simp [Function.comp, restrict, hinv_r, hfw], hgk⟩, fun ⟨j, _, hfj, hgj⟩ => ⟨act[(π j).val], (hgrp_mem c _).mpr ⟨π j, rfl, by rwa [hinv_l]⟩, hfj⟩⟩
    unfold groupRepeats; rw [hwt, ← hhit]; omega
  have hact_le_W : m ≤ W := by
    have heq : act.length = ((List.range W).filter (fun w => act.any (· == w))).length := by simpa only [← List.countP_eq_length_filter, List.countP_true] using countP_eq_of_nodup_mem (hsort.imp fun h => Nat.ne_of_lt h) (List.nodup_range.filter _) (fun x => by simp only [List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]; exact ⟨fun hx => ⟨hbd x hx, x, hx, rfl⟩, fun ⟨_, y, hy, hyx⟩ => hyx ▸ hy⟩) (fun _ => true)
    change act.length ≤ W; rw [heq]; exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl W)
  have htot_len : ((List.range q).map (fun c => (grp c).length)).sum = m := by simpa [List.countP_true] using hflat_grp_cnt (fun _ => true)
  have hcnt_le : ∀ w, act'.countP (applyCEs roundNet w) ≤ groupRepeats m g (restrict w ∘ π) ∧ act'.countP (fun i => !applyCEs roundNet w i) ≤ groupRepeats m g (restrict (fun i => !w i) ∘ π) := fun w => by
    rw [hact'_cnt, hact'_cnt, ← hrep_bound w, ← hrep_bound (fun i => !w i)]
    exact ⟨map_sum_le _ fun c hc => by rw [List.countP_congr fun x hx => by rw [applyCEs_flatMap_disjoint List.nodup_range (fun i _ => hgrp_sort i) (fun c1 _ c2 _ => hgrp_disj c1 c2) hc w (hmid_sub c x hx)]]; exact (extractGroupNet_reduces_both (hgrp_sort c) w).1,
           map_sum_le _ fun c hc => by rw [List.countP_congr fun x hx => by rw [applyCEs_flatMap_disjoint List.nodup_range (fun i _ => hgrp_sort i) (fun c1 _ c2 _ => hgrp_disj c1 c2) hc w (hmid_sub c x hx)]]; exact (extractGroupNet_reduces_both (hgrp_sort c) w).2⟩
  refine ⟨roundNet, act', fun gate hgate => by rw [List.mem_flatMap] at hgate; rcases hgate with ⟨c, hc, hgc⟩; have hv := extractGroupNet_valid (hgrp_sort c) gate hgc; exact ⟨hv.1, hbd gate.2 ((hflat_grp_mem gate.2).mp (List.mem_flatMap.mpr ⟨c, hc, hv.2.2⟩))⟩,
    ?_, hsort.filter _, fun w hw => hbd w (List.mem_filter.mp hw).1, ?_,
    fun w hw => by have h1 := (hcnt_le w).1; have h2 := hπ_good _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)); simp only [decide_eq_false_iff_not, Nat.not_le] at h2; omega,
    fun w hw => by have h1 := (hcnt_le w).2; have h2 := hπ_good _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)); simp only [decide_eq_false_iff_not, Nat.not_le] at h2; omega⟩
  · have hmul : ∀ cs : List Nat, (cs.map (fun c => 2 * (grp c).length)).sum = 2 * (cs.map (fun c => (grp c).length)).sum := fun cs => by induction cs with | nil => simp | cons a as ih => simp [ih, Nat.mul_add]
    have := map_sum_le (List.range q) (f1 := fun c => (extractGroupNet (grp c)).length) (f2 := fun c => 2 * (grp c).length) fun c _ => extractGroupNet_length (grp c)
    rw [show roundNet.length = ((List.range q).map (fun c => (extractGroupNet (grp c)).length)).sum from List.length_flatMap, hmul, htot_len] at *; omega
  · have h2 : ∀ cs : List Nat, (∀ c ∈ cs, 2 ≤ (grp c).length) → (cs.map (fun c => (midOf c).length)).sum + 2 * cs.length = (cs.map (fun c => (grp c).length)).sum := fun cs => by
      induction cs with | nil => intro _; simp | cons a as ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; have ha := h a (List.Mem.head _)
        have : (midOf a).length = (grp a).length - 2 := by simp only [midOf, List.length_dropLast, List.length_drop]; omega
        have := ih fun c hc => h c (List.Mem.tail _ hc); omega
    have hm_eq := h2 (List.range q) fun c hc => Nat.le_trans hg2 (hgrp_len c (List.mem_range.mp hc))
    have h1 : act'.length = ((List.range q).map (fun c => (midOf c).length)).sum := by simpa [List.countP_true] using hact'_cnt (fun _ => true)
    have hq_le : q ≤ W / g := Nat.div_le_div_right hact_le_W; rw [List.length_range, htot_len] at hm_eq; omega

/-! ### Section 3: 210-Round Gathering + Promotion + Reserve Padding -/

private theorem gather_210_rounds {E D' W : Nat} (hD' : 2 ^ 20 ≤ D') (hDE : D' ≤ E) (hW_eq : W = 1099511627776 * E)
    (C : List (Nat → Bool)) (hCpos : 0 < C.length) (hCln : ln (C.length : Rat) ≤ QReal.ofRat ((D' : Rat) / ((2 ^ 34 : Nat) : Rat))) :
    ∀ r, r ≤ 210 → ∃ (net : List (Nat × Nat)) (act : List Nat),
      (∀ gate ∈ net, gate.1 < gate.2 ∧ gate.2 < W) ∧ net.length ≤ 2 * r * W ∧ act.Pairwise (· < ·) ∧ (∀ w ∈ act, w < W) ∧
      W - 2 * r * (256 * E) ≤ act.length ∧ (∀ w ∈ C, countOnesRange 0 W w ≤ 4 * E → act.countP (applyCEs net w) ≤ target E D' r) ∧
      (∀ w ∈ C, countZerosRange 0 W w ≤ 4 * E → act.countP (fun i => !applyCEs net w i) ≤ target E D' r) := by
  let g := 2 ^ 32; have hg_eq : g = 4294967296 := by decide
  have hWg : W / g = 256 * E := by
    rw [show W = (256 * E) * g by rw [hW_eq, hg_eq, Nat.mul_right_comm 256 E 4294967296, show 256 * 4294967296 = 1099511627776 by decide]]
    exact Nat.mul_div_cancel (256 * E) (Nat.pow_pos (by decide))
  let C1_0 := C.filter (fun w => decide (countOnesRange 0 W w ≤ 4 * E)); let C0_0 := C.filter (fun w => decide (countZerosRange 0 W w ≤ 4 * E))
  intro r; induction r with
  | zero => intro _; exact ⟨[], List.range W, fun _ h => (by cases h), Nat.zero_le _, List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h,
      fun _ h => List.mem_range.mp h, by simp, fun w _ hw => by rw [target_zero hDE, ← countOnesRange_zero_eq_countP]; exact hw,
      fun w _ hw => by rw [target_zero hDE]; rw [countZerosRange_eq_countP] at hw; simpa only [applyCEs, Nat.zero_add] using hw⟩
  | succ r ih =>
    intro hr; obtain ⟨net, act, hnv, hnl, hsort, hbd, hmlo, h1, h0⟩ := ih (by omega)
    have hA_le := target_le_four_E hDE r; have hr_bd : 2 * r * (256 * E) ≤ 420 * (256 * E) := Nat.mul_le_mul_right _ (by omega)
    have hm_half : W / 2 + 4 * E ≤ act.length := by omega
    have hcond : 12 * g * target E D' r * target E D' r ≤ (act.length - target E D' r) * (target E D' (r + 1) + 1) :=
      calc _ = 12 * g * (target E D' r * target E D' r) := Nat.mul_assoc _ _ _
        _ ≤ 12 * g * (8 * E * (target E D' (r + 1) + 1)) := Nat.mul_le_mul_left _ (target_sq_le hDE r)
        _ = (12 * g * (8 * E)) * (target E D' (r + 1) + 1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hCsz : (C1_0.map (applyCEs net)).length + (C0_0.map (applyCEs net)).length < 2 ^ (target E D' (r + 1) + 1) := by
      have h1l : C1_0.length ≤ C.length := List.length_filter_le _ _; have h0l : C0_0.length ≤ C.length := List.length_filter_le _ _
      have := union_bound_lt_two_pow hD' hCpos (show D' / 128 ≤ target E D' (r + 1) + 1 by unfold target; omega) hCln; simp only [List.length_map]; omega
    obtain ⟨rnet, act', hrv, hrl, hsort', hbd', hmlo', hr1, hr0⟩ := exists_gather_round (W := W) (g := g) (by decide) (Nat.succ_pos _) hsort hbd (by omega) (by omega) hcond hCsz
      (fun u hu => by rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩; rcases List.mem_filter.mp hw with ⟨hwC, hw4⟩; exact h1 w hwC (decide_eq_true_eq.mp hw4))
      (fun u hu => by rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩; rcases List.mem_filter.mp hw with ⟨hwC, hw4⟩; exact h0 w hwC (decide_eq_true_eq.mp hw4))
    have hlen_step : 2 * r * W + 2 * W = 2 * (r + 1) * W := by rw [Nat.mul_succ, Nat.add_mul]
    have hwg_step : 2 * r * (256 * E) + 2 * (256 * E) = 2 * (r + 1) * (256 * E) := by rw [Nat.mul_succ, Nat.add_mul]
    rw [hWg] at hmlo'
    exact ⟨net ++ rnet, act', fun gate hg => (List.mem_append.mp hg).elim (hnv gate) (hrv gate), by simp only [List.length_append]; omega, hsort', hbd', by omega,
      fun w hwC hw4 => by rw [applyCEs_append]; exact Nat.lt_succ_iff.mp (hr1 _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hwC, decide_eq_true hw4⟩, rfl⟩)),
      fun w hwC hw4 => by rw [applyCEs_append]; exact Nat.lt_succ_iff.mp (hr0 _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hwC, decide_eq_true hw4⟩, rfl⟩))⟩

/-- **210-Round Block Gathering + Promotion (`reserve_lift.tex`, lines 114–148).** -/
theorem exists_block_gathering
    {E D' : Nat} (hD' : 2 ^ 20 ≤ D') (hE : E = 2 ^ (2 ^ 208 - 80) * D')
    {compNet : List (Nat × Nat)} (hcomp : ∀ g ∈ compNet, g.1 < g.2 ∧ g.2 < (2 ^ 20) * (2 ^ 20) * E)
    (C : List (Nat → Bool)) (hCpos : 0 < C.length)
    (hCln : ln (C.length : Rat) ≤ QReal.ofRat ((D' : Rat) / ((2 ^ 34 : Nat) : Rat)))
    (hCcov : ∀ v : Nat → Bool, ∃ w ∈ C, 2 ^ 38 * deltaDisagree ((2 ^ 20) * (2 ^ 20) * E) (applyCEs compNet v) w ≤ D') :
    let J := 2 ^ 20; let W := J * J * E; let V := J * E
    ∃ (gatherNet : List (Nat × Nat)) (isRes : Nat → Bool) (resPos : Nat → Nat),
      (∀ g ∈ gatherNet, g.1 < g.2 ∧ g.2 < W) ∧ gatherNet.length ≤ 420 * W ∧
      (∀ i, i < V → resPos i < W) ∧ (∀ i j, i < j → j < V → resPos i < resPos j) ∧
      (∀ w, w < W → (isRes w = true ↔ ∃ i, i < V ∧ resPos i = w)) ∧
      (∀ v : Nat → Bool, countOnesRange 0 W v ≤ E → 64 * E * (List.range W).countP (fun i => !isRes i && applyCEs (compNet ++ gatherNet) v i) ≤ D' * countOnesRange 0 W v) ∧
      (∀ v : Nat → Bool, countZerosRange 0 W v ≤ E → 64 * E * (List.range W).countP (fun i => !isRes i && !applyCEs (compNet ++ gatherNet) v i) ≤ D' * countZerosRange 0 W v) := by
  let J := 2 ^ 20; let W := J * J * E; let V := J * E
  have hDE : D' ≤ E := le_of_eq_two_pow_mul hE; have ht210 : target E D' 210 = D' / 128 := target_final exp_208_le_210 hE
  clear hE; have hEpos : 0 < E := by omega
  have hW_eq : W = 1099511627776 * E := by change (2 ^ 20) * (2 ^ 20) * E = _; rw [show (2 ^ 20) * (2 ^ 20) = 1099511627776 by decide]
  have hV_eq : V = 1048576 * E := by change (2 ^ 20) * E = _; rw [show (2 ^ 20 : Nat) = 1048576 by decide]
  obtain ⟨gatherNet, act, hgv, hgl, hsort, hbd, hmlo, hg1, hg0⟩ := gather_210_rounds hD' hDE hW_eq C hCpos hCln 210 (Nat.le_refl 210)
  rw [ht210] at hg1 hg0; let A : Nat → Bool := fun i => act.any (· == i); let F : (Nat → Bool) → (Nat → Bool) := applyCEs (compNet ++ gatherNet)
  have hA_cnt : ∀ p : Nat → Bool, (List.range W).countP (fun i => A i && p i) = act.countP p := fun p => by
    have hflt : ∀ l : List Nat, l.countP (fun i => A i && p i) = (l.filter A).countP p := fun l => by
      induction l with | nil => rfl | cons a as ih => simp only [List.countP_cons, List.filter_cons]; cases A a <;> simp [List.countP_cons, ih]
    rw [hflt]; exact countP_eq_of_nodup_mem (List.nodup_range.filter _) (hsort.imp fun h => Nat.ne_of_lt h) (fun x => by
      simp only [List.mem_filter, List.mem_range, A, List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨_, y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨hbd x hx, x, hx, rfl⟩⟩) p
  have hFmono : ∀ u w, (∀ i, i < W → u i = true → w i = true) → ∀ i, i < W → F u i = true → F w i = true := fun u w hle =>
    applyCEs_monotone (fun gate hg => (List.mem_append.mp hg).elim (fun h => ⟨Nat.lt_trans (hcomp gate h).1 (hcomp gate h).2, (hcomp gate h).2⟩) (fun h => ⟨Nat.lt_trans (hgv gate h).1 (hgv gate h).2, (hgv gate h).2⟩)) hle
  let sgn : Bool → (Nat → Bool) → (Nat → Bool) := fun b u i => if b then u i else !u i
  have hbound : ∀ (b : Bool) (x : Nat → Bool), (List.range W).countP (sgn b x) ≤ 2 * E → (List.range W).countP (fun i => A i && sgn b (F x) i) ≤ D' / 64 := fun b x hx => by
    obtain ⟨w, hwC, hdw⟩ := hCcov x; change 2 ^ 38 * deltaDisagree W (applyCEs compNet x) w ≤ D' at hdw
    have hcu : (List.range W).countP (sgn b (applyCEs compNet x)) = (List.range W).countP (sgn b x) := by
      have hc := countOnesRange_applyCEs_conserved (start := 0) (len := W) (fun gate hg => by have := hcomp gate hg; omega) x
      rw [countOnesRange_zero_eq_countP, countOnesRange_zero_eq_countP] at hc
      cases b with | true => exact hc | false => dsimp only [sgn]; simp only [Bool.false_eq_true, ↓reduceIte]; have := countP_compl (List.range W) (applyCEs compNet x); have := countP_compl (List.range W) x; omega
    have hdelta_sgn : ∀ (u1 u2 : Nat → Bool), (List.range W).countP (fun i => sgn b u1 i && !sgn b u2 i) ≤ deltaDisagree W u1 u2 := fun u1 u2 => by
      unfold deltaDisagree; cases b with | true => exact Nat.le_max_left _ _ | false => simpa only [sgn, Bool.not_not, Bool.false_eq_true, ↓reduceIte] using Nat.le_max_right ((List.range W).countP fun i => u1 i && !u2 i) ((List.range W).countP fun i => !u1 i && u2 i)
    have hw4 : (List.range W).countP (sgn b w) ≤ 4 * E := by
      have h1 := countP_imp_or (List.range W) (p := sgn b w) (q1 := sgn b (applyCEs compNet x)) (q2 := fun i => sgn b w i && !sgn b (applyCEs compNet x) i) fun i hi => by cases sgn b (applyCEs compNet x) i <;> simp [hi]
      have h2 := hdelta_sgn w (applyCEs compNet x); rw [deltaDisagree_symm] at h2; omega
    have hgw : act.countP (sgn b (applyCEs gatherNet w)) ≤ D' / 128 := by cases b with | true => exact hg1 w hwC (by rw [countOnesRange_zero_eq_countP]; exact hw4) | false => exact hg0 w hwC (by rw [countZerosRange_eq_countP]; simpa only [sgn, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hw4)
    have hne := deltaDisagree_applyCEs_le (N := W) (fun gate hg => ⟨Nat.lt_trans (hgv gate hg).1 (hgv gate hg).2, (hgv gate hg).2⟩) (applyCEs compNet x) w
    have hst := countP_imp_or (List.range W) (p := fun i => A i && sgn b (F x) i) (q1 := fun i => A i && sgn b (applyCEs gatherNet w) i) (q2 := fun i => sgn b (F x) i && !sgn b (applyCEs gatherNet w) i) fun i hi => by simp only [Bool.and_eq_true] at hi; cases sgn b (applyCEs gatherNet w) i <;> simp [hi.1, hi.2]
    have hd := hdelta_sgn (applyCEs gatherNet (applyCEs compNet x)) (applyCEs gatherNet w)
    rw [show F x = applyCEs gatherNet (applyCEs compNet x) from applyCEs_append compNet gatherNet x] at hst ⊢; rw [hA_cnt (sgn b (applyCEs gatherNet w))] at hst; omega
  obtain ⟨B1, _, hB1c, hP1⟩ := lemma_promote hEpos F hFmono A fun x hx => hbound true x (by rwa [← countOnesRange_zero_eq_countP])
  obtain ⟨B0, _, hB0c, hP0⟩ := lemma_promote_zeros hEpos F hFmono A fun x hx => hbound false x (by rw [countZerosRange_eq_countP] at hx; simpa only [sgn, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hx)
  let R0 : Nat → Bool := fun i => !A i || B1 i || B0 i
  have hR0_le : (List.range W).countP R0 ≤ V := by
    have h1 := countP_imp_or (List.range W) (p := R0) (q1 := fun i => !A i) (q2 := fun i => B1 i || B0 i) fun i hi => by dsimp only [R0] at hi; cases hA : A i <;> cases hB1 : B1 i <;> cases hB0 : B0 i <;> simp_all
    have h2 := countP_imp_or (List.range W) (p := fun i => B1 i || B0 i) (q1 := B1) (q2 := B0) fun i hi => (Bool.or_eq_true _ _).mp hi
    have hAeq : (List.range W).countP A = act.length := by simpa [Bool.and_true, List.countP_true] using hA_cnt (fun _ => true)
    have hsp := countP_compl (List.range W) A; rw [List.length_range, hAeq] at hsp; omega
  obtain ⟨B, hBw, hBsup⟩ := exists_superset_of_weight (n := W) (t := V) (fun j : Fin W => R0 j.val)
    (by have : weight (fun j : Fin W => R0 j.val) = (List.range W).countP R0 := by unfold weight; rw [← finRange_map_val, List.countP_map]; rfl
        rw [this]; exact hR0_le) (by omega)
  let isRes : Nat → Bool := fun i => if h : i < W then B ⟨i, h⟩ else false
  let resList := (List.range W).filter isRes; let resPos : Nat → Nat := fun i => resList.getD i 0
  have hres_len : resList.length = V := by rw [← List.countP_eq_length_filter, ← hBw]; unfold weight; rw [← finRange_map_val, List.countP_map]; exact List.countP_congr fun j _ => by simp [Function.comp, isRes, j.isLt]
  have hresPos : ∀ (i : Nat) (hi : i < resList.length), resPos i = resList[i] := fun i hi => by simp only [resPos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hres_sort : resList.Pairwise (· < ·) := (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h).filter _
  have hscale : ∀ (k n : Nat), E * k ≤ (D' / 64) * n → 64 * E * k ≤ D' * n := fun k n h => by
    rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 64 h) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by omega))
  have hnotRes : ∀ i, i < W → isRes i = false → A i = true ∧ B1 i = false ∧ B0 i = false := fun i hi hf => by
    have hBf : B ⟨i, hi⟩ = false := by simpa [isRes, hi] using hf
    have hR0f : R0 i = false := by cases hR : R0 i with | false => rfl | true => have := hBsup ⟨i, hi⟩ hR; rw [this] at hBf; cases hBf
    simp only [R0, Bool.or_eq_false_iff, Bool.not_eq_false'] at hR0f; exact ⟨hR0f.1.1, hR0f.1.2, hR0f.2⟩
  refine ⟨gatherNet, isRes, resPos, hgv, by omega,
    fun i hi => by rw [hresPos i (by omega)]; exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1,
    fun i j hij hj => by rw [hresPos i (by omega), hresPos j (by omega)]; exact List.pairwise_iff_getElem.mp hres_sort i j (by omega) (by omega) hij,
    fun w hw => ⟨fun hr => by rcases List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_range.mpr hw, hr⟩) with ⟨i, hi, rfl⟩; have hi' : i < resList.length := hi; exact ⟨i, by omega, hresPos i hi'⟩,
                 fun ⟨i, hi, heq⟩ => by rw [← heq, hresPos i (by omega)]; exact (List.mem_filter.mp (List.getElem_mem _)).2⟩,
    fun v hv => hscale _ _ (Nat.le_trans (Nat.mul_le_mul_left E (countP_mono (List.range W) fun i hi h => by simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢; have ⟨hA, hB1, _⟩ := hnotRes i (List.mem_range.mp hi) h.1; exact ⟨⟨hA, hB1⟩, h.2⟩)) (hP1 v hv)),
    fun v hv => hscale _ _ (Nat.le_trans (Nat.mul_le_mul_left E (countP_mono (List.range W) fun i hi h => by simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢; have ⟨hA, _, hB0⟩ := hnotRes i (List.mem_range.mp hi) h.1; exact ⟨⟨hA, hB0⟩, h.2⟩)) (hP0 v hv))⟩

end ReserveLiftGather

end
