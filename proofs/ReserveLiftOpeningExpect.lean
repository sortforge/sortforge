module

public import ReserveLiftOpeningProb
public import ReserveLiftOpeningNet

/-!
# `ReserveLiftOpeningExpect`: Expectation, Bounded Differences & Binomial Mode Helpers

Pure core Lean 4.35.0.
Provides:
1. `openDev_diff_le_one`: 1-Lipschitz bounded differences of `openDev`.
2. `bernExpect_openDev_eq`: exact Bernoulli(`K/P`) mean `2 * P * binomDev g (K/P)`.
3. `weight_comp_perm`, `binom_mode_prob_lower`, `countP_any_le_sum`.
-/

@[expose] public section

namespace ReserveLiftOpeningExpect

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open PolarSweepConc PolarSweepBern ReserveLiftOpenMean ReserveLiftOpeningProb ReserveLiftOpeningWords

private theorem natAbsDiff_step_le (a b t : Nat) (h : a ≤ b + 1 ∧ b ≤ a + 1) :
    natAbsDiff a t ≤ natAbsDiff b t + 1 := by
  unfold natAbsDiff; split <;> split <;> omega

theorem openDev_diff_le_one {m g K : Nat} (hg : 0 < g) (x : Fin (m * g) → Bool) (i : Fin (m * g)) :
    (openDev m g K x : Rat) - (openDev m g K (flipBit x i) : Rat) ≤ 1 := by
  let b0 := i.val / g
  have hgw_eq : ∀ b, b ≠ b0 → groupWeight m g (flipBit x i) b = groupWeight m g x b := fun b hne => by
    unfold groupWeight; refine List.countP_congr fun r hr => ?_; rw [List.mem_range] at hr
    by_cases hlt : b * g + r < m * g
    · simp only [hlt, ↓reduceDIte, flipBit]
      have hne_i : (⟨b * g + r, hlt⟩ : Fin (m * g)) ≠ i := fun h => hne (by
        have hval := congrArg Fin.val h; dsimp at hval
        have hq : (b * g + r) / g = b := by rw [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt hr, Nat.add_zero]
        dsimp only [b0]; rw [← hval, hq])
      simp [hne_i]
    · simp [hlt]
  have hgw_step : groupWeight m g x b0 ≤ groupWeight m g (flipBit x i) b0 + 1 ∧
      groupWeight m g (flipBit x i) b0 ≤ groupWeight m g x b0 + 1 := by
    have h1 : ∀ (l : List Nat) (p q : Nat → Bool) (r0 : Nat), l.Nodup →
        (∀ r ∈ l, r ≠ r0 → p r = q r) → l.countP p ≤ l.countP q + 1 := fun l p q r0 => by
      induction l with
      | nil => intros; simp
      | cons a as ih =>
        intro hnd hall; rw [List.nodup_cons] at hnd; simp only [List.countP_cons]
        by_cases ha : a = r0
        · subst ha
          have heq : as.countP p = as.countP q :=
            List.countP_congr fun r hr => by rw [hall r (List.Mem.tail _ hr) (fun e => hnd.1 (e ▸ hr))]
          cases p a <;> cases q a <;> simp <;> omega
        · have hpa := hall a (List.Mem.head _) ha
          have hrest := ih hnd.2 (fun r hr => hall r (List.Mem.tail _ hr))
          rw [hpa]; cases q a <;> simp <;> omega
    let r0 := i.val % g
    have hneq : ∀ r ∈ List.range g, r ≠ r0 →
        (if h : b0 * g + r < m * g then x ⟨b0 * g + r, h⟩ else false) =
        (if h : b0 * g + r < m * g then flipBit x i ⟨b0 * g + r, h⟩ else false) := fun r hr hne => by
      by_cases hlt : b0 * g + r < m * g
      · simp only [hlt, ↓reduceDIte, flipBit]
        have hne_i : (⟨b0 * g + r, hlt⟩ : Fin (m * g)) ≠ i := fun h => hne (by
          have hval := congrArg Fin.val h; dsimp at hval
          have hdm := Nat.div_add_mod i.val g; rw [Nat.mul_comm] at hdm; dsimp only [b0, r0] at *; omega)
        simp [hne_i]
      · simp [hlt]
    exact ⟨h1 _ _ _ r0 List.nodup_range hneq, h1 _ _ _ r0 List.nodup_range (fun r hr hne => (hneq r hr hne).symm)⟩
  have hsum_le : openDev m g K x ≤ openDev m g K (flipBit x i) + 1 := by
    unfold openDev
    suffices ∀ l : List Nat, l.Nodup →
        (l.map fun b => natAbsDiff (groupWeight m g x b) (openTarget m K b)).sum ≤
        (l.map fun b => natAbsDiff (groupWeight m g (flipBit x i) b) (openTarget m K b)).sum + 1 from
      this (List.range m) List.nodup_range
    intro l; induction l with
    | nil => intros; simp
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = b0
      · subst ha
        have htail : (as.map fun b => natAbsDiff (groupWeight m g x b) (openTarget m K b)) =
            (as.map fun b => natAbsDiff (groupWeight m g (flipBit x i) b) (openTarget m K b)) :=
          List.map_congr_left fun b hb => by rw [hgw_eq b (fun e => hnd.1 (e ▸ hb))]
        have hhd := natAbsDiff_step_le _ _ (openTarget m K b0) hgw_step
        rw [htail]; omega
      · rw [hgw_eq a ha]; have := ih hnd.2; omega
  have := Rat.natCast_le_natCast.mpr hsum_le
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at this; grind

private theorem bernExpect_groupWeight_abs {m g : Nat} (p : Rat) {b : Nat} (hb : b < m) (t : Nat) :
    bernExpect (m * g) (1 - p) (fun x => (natAbsDiff (groupWeight m g x b) t : Rat)) =
      sumRange (g + 1) (fun k => (choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) * ratAbs ((k : Rat) - (t : Rat))) := by
  have heq_n : m * g = b * g + (g + (m - 1 - b) * g) := by
    have h1 : b + 1 + (m - 1 - b) = m := by omega
    calc m * g = (b + 1 + (m - 1 - b)) * g := by rw [h1]
      _ = b * g + 1 * g + (m - 1 - b) * g := by rw [Nat.add_mul, Nat.add_mul]
      _ = b * g + (g + (m - 1 - b) * g) := by rw [Nat.one_mul, Nat.add_assoc]
  let castW : (Fin (b * g + (g + (m - 1 - b) * g)) → Bool) → (Fin (m * g) → Bool) :=
    fun z i => z ⟨i.val, heq_n ▸ i.isLt⟩
  have hcast_eq : bernExpect (m * g) (1 - p) (fun x => (natAbsDiff (groupWeight m g x b) t : Rat)) =
      bernExpect (b * g + (g + (m - 1 - b) * g)) (1 - p) (fun z => (natAbsDiff (groupWeight m g (castW z) b) t : Rat)) := by
    have hgen : ∀ (n1 n2 : Nat) (h : n1 = n2) (f : (Fin n1 → Bool) → Rat),
        bernExpect n1 (1 - p) f = bernExpect n2 (1 - p) (fun z => f (fun i => z ⟨i.val, h ▸ i.isLt⟩)) := by
      intro n1 n2 h; subst h; intro f; rfl
    exact hgen (m * g) (b * g + (g + (m - 1 - b) * g)) heq_n _
  rw [hcast_eq, bernExpect_split]
  have hmid : ∀ x1 : Fin (b * g) → Bool,
      bernExpect (g + (m - 1 - b) * g) (1 - p) (fun x23 => (natAbsDiff (groupWeight m g (castW (concatWord x1 x23)) b) t : Rat)) =
      bernExpect g (1 - p) (fun y => ratAbs ((weight y : Rat) - (t : Rat))) := fun x1 => by
    rw [bernExpect_split]; refine bernExpect_congr fun y => ?_
    have hconst : ∀ x3 : Fin ((m - 1 - b) * g) → Bool,
        (natAbsDiff (groupWeight m g (castW (concatWord x1 (concatWord y x3))) b) t : Rat) =
        ratAbs ((weight y : Rat) - (t : Rat)) := fun x3 => by
      rw [natAbsDiff_cast]; congr 2; apply congrArg (fun n : Nat => (n : Rat))
      unfold groupWeight weight
      rw [show List.finRange g = (List.range g).pmap (fun r hr => ⟨r, hr⟩) (fun _ hr => List.mem_range.mp hr) by
            apply List.ext_getElem <;> simp]
      suffices ∀ (l : List Nat) (hl : ∀ r ∈ l, r < g),
          l.countP (fun r => if h : b * g + r < m * g then castW (concatWord x1 (concatWord y x3)) ⟨b * g + r, h⟩ else false) =
          (l.pmap (fun r hr => (⟨r, hr⟩ : Fin g)) hl).countP y from this (List.range g) (fun _ h => List.mem_range.mp h)
      intro l; induction l with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro hl; have hr := hl r (List.Mem.head _)
        have hlt : b * g + r < m * g := by
          have h1 : (b + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        simp only [List.pmap, List.countP_cons]
        rw [ih (fun r' hr' => hl r' (List.Mem.tail _ hr'))]
        simp only [hlt, ↓reduceDIte, castW, concatWord, show ¬(b * g + r < b * g) by omega, Nat.add_sub_cancel_left, hr]
    rw [bernExpect_congr hconst, bernExpect_const]
  rw [bernExpect_congr hmid, bernExpect_const, bernExpect_eq_sum_weights]
  refine sumRange_congr (g + 1) _ _ fun k _ => ?_
  have hcon : sumListRat (fun y => ratAbs ((weight y : Rat) - (t : Rat))) (wordsOfWeight g k) =
      (choose g k : Rat) * ratAbs ((k : Rat) - (t : Rat)) := by
    rw [sumListRat_congr (g := fun _ => ratAbs ((k : Rat) - (t : Rat))) fun y hy => by
          unfold wordsOfWeight at hy; rw [List.mem_filter] at hy; rw [beq_iff_eq.mp hy.2],
        sumListRat_const, wordsOfWeight_length]
  rw [hcon, show 1 - (1 - p) = p by grind]; grind

theorem bernExpect_openDev_eq {m g K : Nat} (hm : 0 < m) (hg : 0 < g) :
    let p := (K : Rat) / ((m * g : Nat) : Rat)
    bernExpect (m * g) (1 - p) (fun x => (openDev m g K x : Rat)) =
      2 * ((m * g : Nat) : Rat) * binomDev g p := by
  intro p
  have hmr : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
  have hgr : (0 : Rat) < (g : Rat) := rat_natCast_pos hg
  have hgp : (g : Rat) * p = (K : Rat) / (m : Rat) := by
    dsimp only [p]; rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.mul_comm (m : Rat) (g : Rat),
      show (g : Rat) * ((K : Rat) * ((g : Rat) * (m : Rat))⁻¹) = (K : Rat) * (((g : Rat) * 1) / ((g : Rat) * (m : Rat))) by
        rw [Rat.div_def]; grind,
      rat_mul_div_mul_left (by grind) (by grind), Rat.div_def]; grind
  have hdm := Nat.div_add_mod K m
  have hmod_lt : K % m < m := Nat.mod_lt K hm
  have hfl : ratFloorNat ((g : Rat) * p) = K / m := by
    rw [hgp]; refine ratFloorNat_unique ?_ ?_
    · rw [rat_le_div_iff hmr, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr (by rw [Nat.mul_comm]; omega)
    · have h1 := Rat.natCast_le_natCast.mpr (show K + 1 ≤ (K / m + 1) * m by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
      rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h1
      have h2 := rat_mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m : Rat)⁻¹ by have := rat_inv_pos hmr; grind)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, ← Rat.div_def] at h2
      have hinv := rat_inv_pos hmr; rw [Rat.div_def] at h2 ⊢; grind
  have ha_eq : (g : Rat) * p - ((K / m : Nat) : Rat) = ((K % m : Nat) : Rat) / (m : Rat) := by
    rw [hgp]; have hKeq : (K : Rat) = (m : Rat) * ((K / m : Nat) : Rat) + ((K % m : Nat) : Rat) := by
      have := congrArg (fun n : Nat => (n : Rat)) hdm.symm; rwa [Rat.natCast_add, Rat.natCast_mul] at this
    rw [hKeq, ← rat_div_add_div, Rat.mul_comm (m : Rat), rat_mul_div_cancel (by grind)]; grind
  have h1ma_eq : 1 - ((K % m : Nat) : Rat) / (m : Rat) = ((m - K % m : Nat) : Rat) / (m : Rat) := by
    have h1 : (1 : Rat) = (m : Rat) / (m : Rat) := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    have hsub : ((m - K % m : Nat) : Rat) = (m : Rat) - ((K % m : Nat) : Rat) := by
      have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel (by omega : K % m ≤ m))
      rw [Rat.natCast_add] at this; grind
    calc 1 - ((K % m : Nat) : Rat) / (m : Rat) = (m : Rat) / (m : Rat) - ((K % m : Nat) : Rat) / (m : Rat) := by rw [← h1]
      _ = ((m - K % m : Nat) : Rat) / (m : Rat) := by rw [rat_div_sub_div, hsub]
  have hsum_lin : ∀ l : List Nat,
      bernExpect (m * g) (1 - p) (fun x => ((l.map fun b => natAbsDiff (groupWeight m g x b) (openTarget m K b)).sum : Rat)) =
      sumListRat (fun b => bernExpect (m * g) (1 - p) (fun x => (natAbsDiff (groupWeight m g x b) (openTarget m K b) : Rat))) l := fun l => by
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, sumListRat, show ((0 : Nat) : Rat) = 0 from rfl]; exact bernExpect_const _ _ 0
    | cons a as ih => simp only [List.map_cons, List.sum_cons, sumListRat, Rat.natCast_add]; rw [bernExpect_add, ih]
  unfold openDev; rw [hsum_lin]
  let S0 := sumRange (g + 1) (fun k => (choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) * ratAbs ((k : Rat) - ((K / m : Nat) : Rat)))
  let S1 := sumRange (g + 1) (fun k => (choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) * ratAbs ((k : Rat) - ((K / m + 1 : Nat) : Rat)))
  rw [ReserveLiftCore.range_split_eq (N := m) (z := m - K % m) (by omega), sumListRat_append, sumListRat_map]
  have hL : sumListRat (fun b => bernExpect (m * g) (1 - p) (fun x => (natAbsDiff (groupWeight m g x b) (openTarget m K b) : Rat))) (List.range (m - K % m)) =
      ((m - K % m : Nat) : Rat) * S0 := by
    rw [sumListRat_congr (g := fun _ => S0) fun b hb => by
          rw [List.mem_range] at hb; simp only [openTarget, hb, ↓reduceIte]
          exact bernExpect_groupWeight_abs p (by omega) (K / m), sumListRat_const, List.length_range]
  have hR : sumListRat (fun i => bernExpect (m * g) (1 - p) (fun x => (natAbsDiff (groupWeight m g x (m - K % m + i)) (openTarget m K (m - K % m + i)) : Rat))) (List.range (m - (m - K % m))) =
      ((K % m : Nat) : Rat) * S1 := by
    rw [sumListRat_congr (g := fun _ => S1) fun i hi => by
          rw [List.mem_range] at hi; simp only [openTarget, show ¬(m - K % m + i < m - K % m) by omega, ↓reduceIte]
          exact bernExpect_groupWeight_abs p (by omega) (K / m + 1), sumListRat_const, List.length_range, show m - (m - K % m) = K % m by omega]
  rw [hL, hR]; unfold binomDev; dsimp only; rw [hfl, ha_eq, h1ma_eq]
  have hcomb : ((m - K % m : Nat) : Rat) * S0 + ((K % m : Nat) : Rat) * S1 =
      (m : Rat) * sumRange (g + 1) (fun k => (choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) *
        ((((m - K % m : Nat) : Rat) / (m : Rat)) * ratAbs ((k : Rat) - ((K / m : Nat) : Rat)) +
          (((K % m : Nat) : Rat) / (m : Rat)) * ratAbs ((k : Rat) - ((K / m + 1 : Nat) : Rat)))) := by
    dsimp only [S0, S1]; rw [← sumRange_smul, ← sumRange_smul, ← sumRange_smul, ← sumRange_add]
    refine sumRange_congr (g + 1) _ _ fun k _ => ?_
    have hmul : (m : Rat) * (((m - K % m : Nat) : Rat) / (m : Rat)) = ((m - K % m : Nat) : Rat) := by rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
    have hmul2 : (m : Rat) * (((K % m : Nat) : Rat) / (m : Rat)) = ((K % m : Nat) : Rat) := by rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
    rw [show (m : Rat) * ((choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) *
          ((((m - K % m : Nat) : Rat) / (m : Rat)) * ratAbs ((k : Rat) - ((K / m : Nat) : Rat)) +
            (((K % m : Nat) : Rat) / (m : Rat)) * ratAbs ((k : Rat) - ((K / m + 1 : Nat) : Rat)))) =
        (choose g k : Rat) * p ^ k * (1 - p) ^ (g - k) *
          ((m : Rat) * (((m - K % m : Nat) : Rat) / (m : Rat)) * ratAbs ((k : Rat) - ((K / m : Nat) : Rat)) +
            (m : Rat) * (((K % m : Nat) : Rat) / (m : Rat)) * ratAbs ((k : Rat) - ((K / m + 1 : Nat) : Rat))) by grind, hmul, hmul2]; grind
  rw [hcomb, Rat.natCast_mul m g, Rat.natCast_mul 2 g, show ((2 : Nat) : Rat) = 2 from rfl]
  have hcancel : 2 * ((m : Rat) * (g : Rat)) * (1 / (2 * (g : Rat))) = (m : Rat) := by
    rw [Rat.div_def, Rat.one_mul,
        show 2 * ((m : Rat) * (g : Rat)) * (2 * (g : Rat))⁻¹ = (m : Rat) * ((2 * (g : Rat)) * (2 * (g : Rat))⁻¹) by grind,
        Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
  rw [← Rat.mul_assoc, hcancel]

theorem weight_comp_perm {P : Nat} (x : Fin P → Bool) {π : Fin P → Fin P} (hπ : π ∈ perms P) :
    weight (x ∘ π) = weight x := by
  have ⟨hinj, hsurj⟩ := perms_bijective hπ
  have hnd : ((List.finRange P).map π).Nodup := by
    suffices ∀ l : List (Fin P), l.Nodup → (l.map π).Nodup from this _ (List.nodup_finRange P)
    intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ih =>
      intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; exact h.1 (hinj b a hba ▸ hb), ih h.2⟩
  have h1 := PolarSweepProdConc.sumListRat_nodup_eq hnd (List.nodup_finRange P)
    (fun y => by rw [List.mem_map]; exact ⟨fun _ => List.mem_finRange y, fun _ => let ⟨i, hi⟩ := hsurj y; ⟨i, List.mem_finRange i, hi⟩⟩)
    (fun y => if x y then (1 : Rat) else 0)
  rw [sumListRat_map, sumListRat_ind_eq_countP, sumListRat_ind_eq_countP] at h1
  exact Rat.natCast_inj.mp h1

theorem sumRange_term_le_self {N j : Nat} (f : Nat → Rat) (hf : ∀ i, i < N → 0 ≤ f i) (hj : j < N) :
    f j ≤ sumRange N f := by
  induction N with
  | zero => omega
  | succ m ih =>
    rw [sumRange]; by_cases hjm : j = m
    · subst hjm; have h0 := sumRange_mono j (fun _ => (0 : Rat)) f (fun i hi => hf i (by omega))
      rw [sumRange_const] at h0; grind
    · have := ih (fun i hi => hf i (by omega)) (by omega); have := hf m (by omega); grind

theorem binom_mode_prob_lower {P K : Nat} (hP : 0 < P) (hK : K ≤ P) :
    let p := (K : Rat) / (P : Rat)
    1 ≤ ((P + 1 : Nat) : Rat) * ((choose P K : Rat) * (p ^ K * (1 - p) ^ (P - K))) := by
  intro p
  have hPr : (0 : Rat) < (P : Rat) := rat_natCast_pos hP
  have hPpow : (0 : Rat) < (P : Rat) ^ P := rat_pow_pos hPr P
  have h1mp : 1 - p = ((P - K : Nat) : Rat) / (P : Rat) := by
    have h1 : (1 : Rat) = (P : Rat) / (P : Rat) := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    have hsub : ((P - K : Nat) : Rat) = (P : Rat) - (K : Rat) := by
      have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hK); rw [Rat.natCast_add] at this; grind
    dsimp only [p]
    calc 1 - (K : Rat) / (P : Rat) = (P : Rat) / (P : Rat) - (K : Rat) / (P : Rat) := by rw [← h1]
      _ = ((P - K : Nat) : Rat) / (P : Rat) := by rw [rat_div_sub_div, hsub]
  have hinv_mul : ∀ a b : Rat, a ≠ 0 → b ≠ 0 → (a * b)⁻¹ = a⁻¹ * b⁻¹ := fun a b ha hb => by
    have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
      rw [show (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by grind, Rat.mul_inv_cancel _ ha, Rat.mul_inv_cancel _ hb, Rat.mul_one]
    have hab : a * b ≠ 0 := by intro h; have := congrArg (a⁻¹ * ·) h; rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ ha, Rat.one_mul, Rat.mul_zero] at this; exact hb this
    have h2 := congrArg (· * (a * b)⁻¹) h1
    rw [Rat.mul_comm (a * b), Rat.mul_assoc, Rat.mul_inv_cancel _ hab, Rat.mul_one, Rat.one_mul] at h2; exact h2.symm
  have hdiv_pow : ∀ (a : Rat) (n : Nat), (a / (P : Rat)) ^ n = a ^ n / (P : Rat) ^ n := fun a n => by
    induction n with
    | zero => simp [Rat.pow_zero]; rw [Rat.div_def, Rat.mul_inv_cancel _ (by decide)]
    | succ t ih =>
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.div_def, Rat.div_def, Rat.div_def,
          hinv_mul ((P : Rat) ^ t) (P : Rat) (by have := rat_pow_pos hPr t; grind) (by grind)]; grind
  have hpK : p ^ K * (1 - p) ^ (P - K) = ((K : Rat) ^ K * ((P - K : Nat) : Rat) ^ (P - K)) / (P : Rat) ^ P := by
    rw [h1mp]; dsimp only [p]; rw [hdiv_pow, hdiv_pow]
    have hPsplit : (P : Rat) ^ P = (P : Rat) ^ K * (P : Rat) ^ (P - K) := by
      have hsum : K + (P - K) = P := Nat.add_sub_of_le hK
      rw [← rat_pow_add (P : Rat) K (P - K), hsum]
    rw [hPsplit, Rat.div_def, Rat.div_def, Rat.div_def,
        hinv_mul ((P : Rat) ^ K) ((P : Rat) ^ (P - K)) (by have := rat_pow_pos hPr K; grind) (by have := rat_pow_pos hPr (P - K); grind)]; grind
  rw [hpK, show ((P + 1 : Nat) : Rat) * ((choose P K : Rat) * (((K : Rat) ^ K * ((P - K : Nat) : Rat) ^ (P - K)) / (P : Rat) ^ P)) =
      (((P + 1 : Nat) : Rat) * ((choose P K : Rat) * ((K : Rat) ^ K * ((P - K : Nat) : Rat) ^ (P - K)))) / (P : Rat) ^ P by
        rw [Rat.div_def, Rat.div_def]; grind]
  exact (rat_le_div_iff hPpow).mpr (by rw [Rat.one_mul]; exact binom_mode_lower hK)

theorem countP_any_le_sum {α β : Type} (xs : List α) (ls : List β) (pred : α → β → Bool) :
    (xs.countP (fun x => ls.any (pred x)) : Rat) ≤ sumListRat (fun b => (xs.countP (fun x => pred x b) : Rat)) ls := by
  induction ls with
  | nil => simp [sumListRat]
  | cons b bs ih =>
    simp only [sumListRat]
    have hcp : ∀ (ys : List α) (p1 p2 : α → Bool), ys.countP (fun x => p1 x || p2 x) ≤ ys.countP p1 + ys.countP p2 := fun ys p1 p2 => by
      induction ys with | nil => simp | cons a as iha => simp only [List.countP_cons]; cases p1 a <;> cases p2 a <;> simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] <;> omega
    have h1 := Rat.natCast_le_natCast.mpr (hcp xs (fun x => pred x b) (fun x => bs.any (pred x)))
    rw [Rat.natCast_add] at h1; grind

end ReserveLiftOpeningExpect

end
