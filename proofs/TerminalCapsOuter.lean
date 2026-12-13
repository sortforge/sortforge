module

/-
  TerminalCapsOuter.lean — Exact filter/count lemmas for `binaryNet` and `promotedF4_16`,
  and generic `combine2_sorts` / `combine4_sorts` rectangular Young-merger compositions.
-/

public import BinaryMerge
public import CornerLiftCore
public import GridSort
public import NetAlgebra
public import PeriodicMerge
public import PGateDisjoint
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsOuterHelper
public import TerminalCapsRect4
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsOuter

open BinaryMerge CornerLift GridSort NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsAlgebra TerminalCapsCert TerminalCapsRect YoungCornerSort

/-! ### 1. Exact Filter & Count Lemmas for `binaryNet` and `instantiate 4 _ promotedF4_16` -/

theorem count_eq_count_filter_of_true (p : Nat × Nat → Bool) (g : Nat × Nat) (hp : p g = true) :
    ∀ l : List (Nat × Nat), l.count g = (l.filter p).count g := by
  intro l; induction l with
  | nil => rfl
  | cons hd rest ih =>
    simp only [List.count_cons, List.filter_cons]
    by_cases heq : hd = g
    · subst heq; simp only [hp, ↓reduceIte, List.count_cons, beq_self_eq_true, ih]
    · cases hph : p hd
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, heq, Nat.add_zero, ih]
      · simp only [↓reduceIte, List.count_cons, beq_iff_eq, heq, Nat.add_zero, ih]

private theorem range_filter_lt (n m : Nat) (hm : m ≤ n) :
    (List.range n).filter (fun i => decide (i < m)) = List.range m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hmk : m ≤ k
    · rw [ih hmk]; simp [show ¬ (k < m) by omega]
    · have hmk' : m = k + 1 := by omega
      subst hmk'; rw [List.range_succ]
      have hall : (List.range k).filter (fun i => decide (i < k + 1)) = List.range k := by
        rw [List.filter_eq_self]; intro i hi; exact decide_eq_true (by have := List.mem_range.mp hi; omega)
      rw [hall]; simp

private theorem range_filter_ge_map (n off len : Nat) (h : off + len = n) (f : Nat → α) :
    ((List.range n).filter (fun i => decide (off ≤ i))).map f = (List.range len).map (fun j => f (off + j)) := by
  induction len generalizing n with
  | zero =>
    have h0 : off = n := by omega
    subst h0
    have hnil : (List.range off).filter (fun i => decide (off ≤ i)) = [] := by
      rw [List.filter_eq_nil_iff]; intro i hi; have := List.mem_range.mp hi; simp; omega
    rw [hnil]; rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [List.range_succ, List.filter_append, List.map_append, ih m (by omega), List.range_succ, List.map_append]
      simp only [List.filter_cons, List.filter_nil, show off ≤ m by omega, decide_true, ↓reduceIte,
        List.map_cons, List.map_nil, show off + k = m by omega]

private theorem list_flatMap_congr {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro h; simp only [List.flatMap_cons]
    rw [h a (List.mem_cons.mpr (Or.inl rfl)), ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

theorem binaryNet_filter_dropHigh (R h : Nat) (hR : h ≤ R) :
    ∀ p, (binaryNet R p).filter (fun g => decide (g.2 < 2 * h)) = binaryNet h p := by
  have hstep : ∀ gap, (binaryStep R gap).filter (fun g => decide (g.2 < 2 * h)) = binaryStep h gap := fun gap => by
    unfold binaryStep; rw [List.filter_map]
    have hpred : ((fun g : Nat × Nat => decide (g.2 < 2 * h)) ∘ (fun i => (2 * i + 1, 2 * (i + gap)))) = (fun i => decide (i < h - gap)) := by
      funext i; simp only [Function.comp_apply]; exact decide_eq_decide.mpr (by omega)
    rw [hpred, range_filter_lt (R - gap) (h - gap) (by omega)]
  intro p; induction p with
  | zero => rfl
  | succ m ih => unfold binaryNet; rw [List.filter_append, hstep, ih]

theorem reflect_binaryNet_filter_dropHigh (R h : Nat) (hR : h ≤ R) :
    ∀ p, (reflectNet (2 * R) (binaryNet R p)).filter (fun g => decide (g.2 < 2 * h)) = reflectNet (2 * h) (binaryNet h p) := by
  have hstep : ∀ gap, reflectNet (2 * R) ((binaryStep R gap).filter (fun g => decide (2 * R - 2 * h ≤ g.1))) =
      reflectNet (2 * h) (binaryStep h gap) := fun gap => by
    unfold binaryStep reflectNet; rw [List.filter_map, List.map_map, List.map_map]
    have hpred : ((fun g : Nat × Nat => decide (2 * R - 2 * h ≤ g.1)) ∘ (fun i => (2 * i + 1, 2 * (i + gap)))) = (fun i => decide (R - h ≤ i)) := by
      funext i; simp only [Function.comp_apply]; exact decide_eq_decide.mpr (by omega)
    rw [hpred]
    by_cases hgap : gap ≤ h
    · rw [range_filter_ge_map (R - gap) (R - h) (h - gap) (by omega)]
      refine List.map_congr_left fun j hj => ?_; have := List.mem_range.mp hj; simp only [Function.comp_apply]; ext <;> omega
    · have h0 : h - gap = 0 := by omega
      have hnil : (List.range (R - gap)).filter (fun i => decide (R - h ≤ i)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i hi; have := List.mem_range.mp hi; simp; omega
      rw [h0, hnil]; rfl
  intro p; rw [filter_reflectNet_dropHigh (2 * R) (2 * h) _ (binaryNet_valid R p)]
  induction p with
  | zero => rfl
  | succ m ih =>
    unfold binaryNet; rw [List.filter_append]
    have hmap : ∀ N (a b : List (Nat × Nat)), reflectNet N (a ++ b) = reflectNet N a ++ reflectNet N b := fun _ _ _ => List.map_append
    rw [hmap, hmap, hstep, ih]

theorem fourNet_filter_dropHigh (R h : Nat) (hR : h ≤ R) :
    (instantiate 4 R promotedF4_16).filter (fun g => decide (g.2 < 4 * h)) = instantiate 4 h promotedF4_16 := by
  unfold instantiate; rw [List.filter_flatMap]
  refine list_flatMap_congr _ _ promotedF4_16 fun gt hgt => ?_
  have hwf := promotedF4Pow4_wf 2 gt hgt
  rw [instantiateOne_eq_map 4 R (by omega) gt, instantiateOne_eq_map 4 h (by omega) gt, List.filter_map]
  have hpred : ((fun g : Nat × Nat => decide (g.2 < 4 * h)) ∘ (fun k => (gt.u + k * 4, gt.u + k * 4 + gt.s))) = (fun k => decide (k < h - gt.delta 4)) := by
    funext k; simp only [Function.comp_apply]; unfold PGate.delta; unfold PGate.WellFormed at hwf; exact decide_eq_decide.mpr (by omega)
  rw [hpred, range_filter_lt (R - gt.delta 4) (h - gt.delta 4) (by omega)]

theorem reflect_fourNet_filter_dropHigh (R h : Nat) (hR : h ≤ R) :
    (reflectNet (4 * R) (instantiate 4 R promotedF4_16)).filter (fun g => decide (g.2 < 4 * h)) =
      reflectNet (4 * h) (instantiate 4 h promotedF4_16) := by
  rw [filter_reflectNet_dropHigh (4 * R) (4 * h) _ (instantiate_valid_gates 4 R promotedF4_16 (promotedF4Pow4_wf 2))]
  unfold instantiate reflectNet; rw [List.filter_flatMap, List.map_flatMap, List.map_flatMap]
  refine list_flatMap_congr _ _ promotedF4_16 fun gt hgt => ?_
  have hwf := promotedF4Pow4_wf 2 gt hgt
  rw [instantiateOne_eq_map 4 R (by omega) gt, instantiateOne_eq_map 4 h (by omega) gt, List.filter_map, List.map_map, List.map_map]
  have hpred : ((fun g : Nat × Nat => decide (4 * R - 4 * h ≤ g.1)) ∘ (fun k => (gt.u + k * 4, gt.u + k * 4 + gt.s))) = (fun k => decide (R - h ≤ k)) := by
    funext k; simp only [Function.comp_apply]; unfold PGate.WellFormed at hwf; exact decide_eq_decide.mpr (by omega)
  rw [hpred]
  by_cases hd : gt.delta 4 ≤ h
  · rw [range_filter_ge_map (R - gt.delta 4) (R - h) (h - gt.delta 4) (by omega)]
    refine List.map_congr_left fun j hj => ?_; have := List.mem_range.mp hj; unfold PGate.delta at hd hj; unfold PGate.WellFormed at hwf
    simp only [Function.comp_apply]; ext <;> omega
  · have h0 : h - gt.delta 4 = 0 := by omega
    have hnil : (List.range (R - gt.delta 4)).filter (fun k => decide (R - h ≤ k)) = [] := by
      rw [List.filter_eq_nil_iff]; intro k hk; have := List.mem_range.mp hk; simp; omega
    rw [h0, hnil]; rfl

/-! ### 2. Shared Sub-Grid & Count-Telescoping Helpers for `combine2` / `combine4` -/

private theorem rectCell_mul (m k i j r : Nat) (hk : 0 < k) (hm : 0 < m) (hr : r < m) :
    m * rectCell k i j + r = rectCell (m * k) (m * i + r) j := by
  unfold rectCell
  have hdm := Nat.div_add_mod i k; have hlt := Nat.mod_lt i hk
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  have hmr : m * (i % k) + r < m * k := by
    have : m * (i % k + 1) ≤ m * k := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_succ] at this; omega
  have h1 : m * i + r = (m * (i % k) + r) + (m * k) * (i / k) := by
    calc m * i + r = m * (k * (i / k) + i % k) + r := by rw [hdm]
      _ = m * (k * (i / k)) + m * (i % k) + r := by rw [Nat.mul_add]
      _ = (m * (i % k) + r) + (m * k) * (i / k) := by rw [Nat.mul_assoc]; omega
  rw [h1, Nat.add_mul_div_left _ _ hmk, Nat.div_eq_of_lt hmr, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmr]
  rw [Nat.mul_add, Nat.mul_assoc]; omega

private theorem subgrid_isYoung (m k r : Nat) (hk : 0 < k) (hm : 0 < m) (hr : r < m)
    (v : Nat → Bool) (hv : IsYoung (16 * (m * k)) 16 (rectCell (m * k)) v) :
    IsYoung (16 * k) 16 (rectCell k) (fun a => v (m * a + r)) :=
  ⟨fun i j1 j2 hi h12 h2 h => by
    dsimp only at h ⊢; rw [rectCell_mul m k i j1 r hk hm hr] at h; rw [rectCell_mul m k i j2 r hk hm hr]
    have hlt : m * i + r < 16 * (m * k) := by
      have : m * (i + 1) ≤ m * (16 * k) := Nat.mul_le_mul_left m (by omega)
      rw [Nat.mul_succ, show m * (16 * k) = 16 * (m * k) by rw [Nat.mul_left_comm]] at this; omega
    exact hv.1 _ j1 j2 hlt h12 h2 h,
   fun i1 i2 j h12 h2 hj h => by
    dsimp only at h ⊢; rw [rectCell_mul m k i1 j r hk hm hr] at h; rw [rectCell_mul m k i2 j r hk hm hr]
    have hle : m * i1 + r ≤ m * i2 + r := Nat.add_le_add_right (Nat.mul_le_mul_left m h12) r
    have hlt : m * i2 + r < 16 * (m * k) := by
      have : m * (i2 + 1) ≤ m * (16 * k) := Nat.mul_le_mul_left m (by omega)
      rw [Nat.mul_succ, show m * (16 * k) = 16 * (m * k) by rw [Nat.mul_left_comm]] at this; omega
    exact hv.2 _ _ j hle hlt hj h⟩

private theorem countZeros_strided_sum (m k r : Nat) (v : Nat → Bool) :
    countZeros (256 * k) (fun a => v (m * a + r)) =
      sumRange (fun j => countZeros 256 (fun a => v (m * k * a + (m * j + r)))) k := by
  have hrec : ∀ n, countZeros (n * k) (fun a => v (m * a + r)) =
      sumRange (fun j => countZeros n (fun a => v (m * k * a + (m * j + r)))) k := by
    intro n; induction n with
    | zero => simp only [Nat.zero_mul, countZeros, countZeros1D, sumRange]; rw [sumRange_const, Nat.mul_zero]
    | succ p ihp =>
      rw [Nat.succ_mul]
      have hadd : ∀ d, countZeros (p * k + d) (fun a => v (m * a + r)) =
          countZeros (p * k) (fun a => v (m * a + r)) + sumRange (fun j => if v (m * (p * k + j) + r) = false then 1 else 0) d := by
        intro d; induction d with
        | zero => simp [sumRange]
        | succ q ihq => rw [← Nat.add_assoc]; unfold countZeros countZeros1D at ihq ⊢; simp only [sumRange]; dsimp only at ihq ⊢; omega
      rw [hadd k, ihp, ← sumRange_add]
      exact sumRange_congr fun j _ => by
        unfold countZeros countZeros1D; simp only [sumRange]
        rw [show m * (p * k + j) + r = m * k * p + (m * j + r) by
          rw [Nat.mul_add, Nat.mul_comm p k, Nat.mul_assoc, Nat.add_assoc]]
  exact hrec 256

private theorem telescope_sumRange (m k : Nat) (hk : 0 < k) (hm : 0 < m)
    (z : Nat → Nat) (hmono : ∀ r1 r2, r1 ≤ r2 → r2 < m * k → z r2 ≤ z r1)
    (hgap : z 0 ≤ z (m * k - 1) + 16) :
    sumRange (fun j => z (m * j)) k ≤ sumRange (fun j => z (m * j + (m - 1))) k + 16 := by
  have htel : ∀ n, n ≤ k → 1 ≤ n →
      sumRange (fun j => z (m * j)) n + z (m * (n - 1) + (m - 1)) ≤
      sumRange (fun j => z (m * j + (m - 1))) n + z 0 := by
    intro n; induction n with
    | zero => intro _ h; omega
    | succ p ihp =>
      intro hpk _; cases p with
      | zero => simp only [sumRange, Nat.zero_add, Nat.sub_self, Nat.mul_zero]; omega
      | succ q =>
        have h1 := ihp (by omega) (by omega)
        have hlt : m * (q + 1) < m * k := Nat.mul_lt_mul_of_pos_left (by omega) hm
        have hle : m * q + (m - 1) ≤ m * (q + 1) := by rw [Nat.mul_succ]; omega
        have h2 := hmono (m * q + (m - 1)) (m * (q + 1)) hle hlt
        simp only [sumRange, show q + 1 + 1 - 1 = q + 1 by omega, show q + 1 - 1 = q by omega] at h1 ⊢; omega
  have ht := htel k (Nat.le_refl k) hk
  have hend : m * (k - 1) + (m - 1) = m * k - 1 := by
    have : m * (k - 1) + m = m * k := by rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
    omega
  rw [hend] at ht; omega

/-! ### 3. Base Composition `combine2_sorts` & `combine4_sorts` -/

theorem combine2_sorts (k : Nat) (hk : 0 < k) (sub : List (Nat × Nat))
    (hsub : IsYoungMerger (16 * k) 16 (rectCell k) sub) :
    IsYoungMerger (16 * (2 * k)) 16 (rectCell (2 * k))
      (relabelNet (fun a => 2 * a) sub ++ relabelNet (fun a => 2 * a + 1) sub ++ binaryNet (256 * k) 4) := by
  have hsub_wf : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < 256 * k := fun g hg => by have := hsub.1 g hg; rw [show 16 * k * 16 = 256 * k by omega] at this; exact this
  have hmc_eq : relabelNet (fun a => 2 * a) sub ++ relabelNet (fun a => 2 * a + 1) sub = mapCopies 2 (fun r a => 2 * a + r) sub := by
    unfold mapCopies; simp [List.range_succ]
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩; have := hsub_wf e he; dsimp only; omega
      · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩; have := hsub_wf e he; dsimp only; omega
    · have := binaryNet_valid (256 * k) 4 g h3; omega
  · rw [show 16 * (2 * k) * 16 = 2 * (256 * k) by omega, YoungCornerSort.applyCEs_append, hmc_eq]
    have hp := young_rect_class_props (2 * k) (by omega) v hv
    have hmc := (applyCEs_mapCopies 2 (256 * k) (fun r a => 2 * a + r) (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      sub (fun g hg => ⟨Nat.lt_trans (hsub_wf g hg).1 (hsub_wf g hg).2, (hsub_wf g hg).2⟩) v).1
    have hafter : ∀ w, w < 2 * (256 * k) → YoungCornerSort.applyCEs (mapCopies 2 (fun r a => 2 * a + r) sub) v w =
        ProfileInit 2 (fun r => if r = 0 then countZeros (256 * k) (fun a => v (2 * a)) else countZeros (256 * k) (fun a => v (2 * a + 1))) w := fun w hw => by
      have h1 := hmc (w % 2) (w / 2) (by omega) (by omega); rw [show 2 * (w / 2) + w % 2 = w by omega] at h1; rw [h1]
      have hs := hsub.2 _ (subgrid_isYoung 2 k (w % 2) hk (by omega) (by omega) v hv); rw [show 16 * k * 16 = 256 * k by omega] at hs
      rw [isSorted_iff_decide_countZeros (256 * k) _ hs (w / 2) (by omega),
          countZeros_applyCEs (256 * k) sub (fun g hg => ⟨Nat.lt_trans (hsub_wf g hg).1 (hsub_wf g hg).2, (hsub_wf g hg).2⟩)]
      unfold ProfileInit; by_cases h0 : w % 2 = 0
      · simp [h0]
      · have h1' : w % 2 = 1 := by omega
        simp [h1']
    have hz_ge : countZeros (256 * k) (fun a => v (2 * a + 1)) ≤ countZeros (256 * k) (fun a => v (2 * a)) := by
      have h0 := countZeros_strided_sum 2 k 0 v; simp only [Nat.add_zero] at h0
      rw [h0, countZeros_strided_sum 2 k 1 v]
      exact sumRange_mono _ _ k fun m hm => hp.2.2.2.1 (2 * m) (2 * m + 1) (by omega) (by omega)
    have hz_sk : countZeros (256 * k) (fun a => v (2 * a)) ≤ countZeros (256 * k) (fun a => v (2 * a + 1)) + 16 := by
      have h0 := countZeros_strided_sum 2 k 0 v; simp only [Nat.add_zero] at h0
      rw [h0, countZeros_strided_sum 2 k 1 v]
      exact telescope_sumRange 2 k hk (by omega) (fun r => countZeros 256 (fun a => v (2 * k * a + r))) hp.2.2.2.1 hp.2.2.2.2.2.1
    have hcongr := YoungCornerSort.applyCEs_congr (2 * (256 * k)) (binaryNet (256 * k) 4) _ _
      (fun g hg => ⟨Nat.lt_trans (binaryNet_valid (256 * k) 4 g hg).1 (binaryNet_valid (256 * k) 4 g hg).2, (binaryNet_valid (256 * k) 4 g hg).2⟩) hafter
    have hb := binaryNet_sorts (256 * k) 4 _ _ (countZeros_le (256 * k) _) hz_ge hz_sk
    intro i j hij hj hi; rw [hcongr i (by omega), hb i (by omega)] at hi; rw [hcongr j hj, hb j hj]
    simp only [decide_eq_true_eq] at hi ⊢; omega

theorem combine4_sorts (k : Nat) (hk : 0 < k) (sub : List (Nat × Nat))
    (hsub : IsYoungMerger (16 * k) 16 (rectCell k) sub) :
    IsYoungMerger (16 * (4 * k)) 16 (rectCell (4 * k))
      (relabelNet (fun a => 4 * a) sub ++
       (relabelNet (fun a => 4 * a + 1) sub ++ relabelNet (fun a => 4 * a + 2) sub ++ relabelNet (fun a => 4 * a + 3) sub) ++
       instantiate 4 (256 * k) promotedF4_16) := by
  have hsub_wf : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < 256 * k := fun g hg => by have := hsub.1 g hg; rw [show 16 * k * 16 = 256 * k by omega] at this; exact this
  have hmc_eq : relabelNet (fun a => 4 * a) sub ++
      (relabelNet (fun a => 4 * a + 1) sub ++ relabelNet (fun a => 4 * a + 2) sub ++ relabelNet (fun a => 4 * a + 3) sub) =
      mapCopies 4 (fun r a => 4 * a + r) sub := by unfold mapCopies; simp [List.range_succ, List.append_assoc]
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · rcases List.mem_append.mp hg with h12 | h3
    · rw [hmc_eq] at h12; unfold mapCopies relabelNet at h12
      rcases List.mem_flatMap.mp h12 with ⟨r, hr, hm⟩; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have := List.mem_range.mp hr; have := hsub_wf e he; dsimp only; omega
    · have := instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2) g h3; omega
  · rw [show 16 * (4 * k) * 16 = 4 * (256 * k) by omega, YoungCornerSort.applyCEs_append, hmc_eq]
    have hp := young_rect_class_props (4 * k) (by omega) v hv
    have hmc := (applyCEs_mapCopies 4 (256 * k) (fun r a => 4 * a + r) (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      sub (fun g hg => ⟨Nat.lt_trans (hsub_wf g hg).1 (hsub_wf g hg).2, (hsub_wf g hg).2⟩) v).1
    have hafter : ∀ w, w < 4 * (256 * k) → YoungCornerSort.applyCEs (mapCopies 4 (fun r a => 4 * a + r) sub) v w =
        ProfileInit 4 (fun r => countZeros (256 * k) (fun a => v (4 * a + r))) w := fun w hw => by
      have h1 := hmc (w % 4) (w / 4) (by omega) (by omega); rw [show 4 * (w / 4) + w % 4 = w by omega] at h1; rw [h1]
      have hs := hsub.2 _ (subgrid_isYoung 4 k (w % 4) hk (by omega) (by omega) v hv); rw [show 16 * k * 16 = 256 * k by omega] at hs
      rw [isSorted_iff_decide_countZeros (256 * k) _ hs (w / 4) (by omega),
          countZeros_applyCEs (256 * k) sub (fun g hg => ⟨Nat.lt_trans (hsub_wf g hg).1 (hsub_wf g hg).2, (hsub_wf g hg).2⟩)]; rfl
    have hmp : IsMonotoneProfile 4 16 (256 * k) (fun r => countZeros (256 * k) (fun a => v (4 * a + r))) := by
      refine ⟨fun r1 r2 h12 h2 => ?_, fun _ => countZeros_le (256 * k) _, fun _ => ?_⟩
      · dsimp only; rw [countZeros_strided_sum 4 k r1 v, countZeros_strided_sum 4 k r2 v]
        exact sumRange_mono _ _ k fun m hm => hp.2.2.2.1 (4 * m + r1) (4 * m + r2) (by omega) (by omega)
      · dsimp only; simp only [show 4 - 1 = 3 by decide]
        rw [countZeros_strided_sum 4 k 0 v, countZeros_strided_sum 4 k 3 v]
        simpa using telescope_sumRange 4 k hk (by omega) (fun r => countZeros 256 (fun a => v (4 * k * a + r))) hp.2.2.2.1 hp.2.2.2.2.2.1
    have hcl_wf : ∀ g ∈ instantiate 4 (256 * k) promotedF4_16, g.1 < 4 * (256 * k) ∧ g.2 < 4 * (256 * k) := fun g hg => by
      have := instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2) g hg; omega
    have hcongr := YoungCornerSort.applyCEs_congr (4 * (256 * k)) (instantiate 4 (256 * k) promotedF4_16) _ _ hcl_wf hafter
    have hval := (promotedF4Pow4_valid 2 (256 * k) _ hmp).2
    have hpm : ∀ (net : List (Nat × Nat)) (u : Nat → Bool) (w : Nat),
        YoungCornerSort.applyCEs net u w = PeriodicMerge.applyCEs net u w := by
      intro net; induction net with | nil => intro _ _; rfl | cons g rest ih => intro u w; simp only [YoungCornerSort.applyCEs, PeriodicMerge.applyCEs]; rw [ih]; rfl
    intro i j hij hj hi; rw [hcongr i (by omega), hpm] at hi; rw [hcongr j hj, hpm]
    change applyPNet 4 (256 * k) (promotedF4Pow4 2) _ i = true at hi; change applyPNet 4 (256 * k) (promotedF4Pow4 2) _ j = true
    rw [hval i (by omega)] at hi; rw [hval j (by omega)]; simp only [decide_eq_true_eq] at hi ⊢; omega

end TerminalCapsOuter
