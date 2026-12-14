module

public import PolarSweepGatherRound

/-! # `PolarSweepGather`: `m + 2` Gathering Rounds & Reserve Padding (`paper/polar_sweep.tex`, Lemma 3) -/

@[expose] public section

namespace PolarSweepGather

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveSweepProb
open ReserveLiftCore ReserveLiftWindow ReserveLiftGatherComb
open PolarSweepConc PolarSweepProdConc PolarSweepChoices PolarSweepWordsConc

/-! ### Section 4: `m + 2` Gathering Rounds & Reserve Padding (`exists_polar_gathering`) -/

private def ptarget (E D i : Nat) : Nat := max (D / 8) (2 * E / 2 ^ (2 ^ i))

private theorem polar_margin_bound {E D T0 nF aCur aNext : Nat} (hD_pos : 1 ≤ D) (hD8 : 8 * (D / 8) = D) (hDE2 : 2 * D ≤ E)
    (hnF : 0 < nF) (hFln : ln (nF : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat)) (hmargin : 3072 * (16 * T0 + 3) * E ≤ 11 * D * D) (haC : aCur ≤ E) (haN : D / 8 ≤ aNext) :
    let δ : Rat := (D : Rat) / (8 * (E : Rat))
    0 < δ ∧ ln (4 * (nF : Rat)) + QReal.ofRat (-(aNext : Rat) / 2 * (δ - δ ^ 2 / 2) + (aCur : Rat) * mgfConst δ) ≤ QReal.ofRat (-1) := by
  have hEpos : 1 ≤ E := by omega
  let δ : Rat := (D : Rat) / (8 * (E : Rat)); have hE_p : (0 : Rat) < (E : Rat) := rat_natCast_pos hEpos
  have hδ_pos : 0 < δ := rat_div_pos (rat_natCast_pos hD_pos) (by grind)
  have hδ_le : δ ≤ 1 / 4 := (rat_div_le_iff (by grind)).mpr (by have := Rat.natCast_le_natCast.mpr hDE2; rw [Rat.natCast_mul] at this; grind)
  refine ⟨hδ_pos, ?_⟩
  have hln4 : ln (4 * (nF : Rat)) ≤ QReal.ofRat (2 + ((16 * T0 : Nat) : Rat)) := by
    rw [ln_mul (by grind) (rat_natCast_pos hnF), show (4 : Rat) = 2 * 2 by grind, ln_mul (by grind) (by grind)]
    have := QReal.add_le_add (QReal.add_le_add ln_two_le_one ln_two_le_one) hFln; rwa [← QReal.ofRat_add, ← QReal.ofRat_add, show (1 : Rat) + 1 = 2 by grind] at this
  refine QReal.le_trans (QReal.add_le_add hln4 (QReal.le_refl _)) ?_; rw [← QReal.ofRat_add]; refine QReal.ofRat_le_ofRat.mpr ?_
  have haN_r : (D : Rat) / 8 ≤ (aNext : Rat) := by have := Rat.natCast_le_natCast.mpr haN; have h2 := congrArg (fun n : Nat => (n : Rat)) hD8; rw [Rat.natCast_mul] at h2; grind
  have hd1 : (7 / 8 : Rat) * δ ≤ δ - δ ^ 2 / 2 := by have := rat_mul_le_l hδ_le (by grind : 0 ≤ δ); grind
  have hd2 : mgfConst δ ≤ (5 / 24 : Rat) * δ ^ 2 := by unfold mgfConst; have := rat_mul_le_l hδ_le (rat_pow_nonneg (by grind : 0 ≤ δ) 2); grind
  have hterm1 : (D : Rat) / 16 * ((7 / 8 : Rat) * δ) ≤ (aNext : Rat) / 2 * (δ - δ ^ 2 / 2) :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_right (by grind : (D : Rat) / 16 ≤ (aNext : Rat) / 2) (by grind : 0 ≤ (7 / 8 : Rat) * δ)) (rat_mul_le_l hd1 (by have := rat_natCast_nonneg aNext; grind))
  have hterm2 : (aCur : Rat) * mgfConst δ ≤ (E : Rat) * ((5 / 24 : Rat) * δ ^ 2) :=
    Rat.le_trans (rat_mul_le_l hd2 (rat_natCast_nonneg aCur)) (rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr haC) (by have := rat_pow_nonneg (by grind : 0 ≤ δ) 2; grind))
  have hδE : δ * (E : Rat) = (D : Rat) / 8 := by dsimp only [δ]; rw [Rat.div_def]; grind
  have hsub1 : (E : Rat) * ((5 / 24 : Rat) * δ ^ 2) = (5 / 1536 : Rat) * ((D : Rat) * (D : Rat) / (E : Rat)) := by
    have hsq : δ ^ 2 = δ * δ := by grind
    rw [hsq, show (E : Rat) * ((5 / 24 : Rat) * (δ * δ)) = (5 / 24 : Rat) * (δ * (E : Rat)) * δ by grind, hδE]; dsimp only [δ]; rw [Rat.div_def, Rat.div_def]; grind
  have hsub2 : (D : Rat) / 16 * ((7 / 8 : Rat) * δ) = (7 / 1024 : Rat) * ((D : Rat) * (D : Rat) / (E : Rat)) := by dsimp only [δ]; rw [Rat.div_def, Rat.div_def]; grind
  have hmg : 3072 * (16 * (T0 : Rat) + 3) * (E : Rat) ≤ 11 * (D : Rat) * (D : Rat) := by have := Rat.natCast_le_natCast.mpr hmargin; simp only [Rat.natCast_mul, Rat.natCast_add] at this; exact this
  have hmg_div := rat_div_le_div_of_pos_right hmg (show (0 : Rat) < 3072 * (E : Rat) by grind)
  rw [show 3072 * (16 * (T0 : Rat) + 3) * (E : Rat) / (3072 * (E : Rat)) = 16 * (T0 : Rat) + 3 by rw [show 3072 * (16 * (T0 : Rat) + 3) * (E : Rat) = (3072 * (E : Rat)) * (16 * (T0 : Rat) + 3) by grind, Rat.div_def, Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul],
      show 11 * (D : Rat) * (D : Rat) / (3072 * (E : Rat)) = (11 / 3072 : Rat) * ((D : Rat) * (D : Rat) / (E : Rat)) by rw [Rat.div_def, Rat.div_def]; grind] at hmg_div
  have hT0r : ((16 * T0 : Nat) : Rat) = 16 * (T0 : Rat) := by rw [Rat.natCast_mul]; rfl
  grind

private theorem polar_pad_block {W V : Nat} (hVW : V ≤ W) {act : List Nat} (hsort : act.Pairwise (· < ·)) (hbd : ∀ w ∈ act, w < W) (hlen : W - V ≤ act.length) :
    ∃ (rp : Nat → Nat) (ir : Nat → Bool), (∀ i, i < V → rp i < W) ∧ (∀ i j, i < j → j < V → rp i < rp j) ∧
      (∀ w, w < W → (ir w = true ↔ ∃ i, i < V ∧ rp i = w)) ∧ (∀ w, w < W → ir w = false → w ∈ act) := by
  let A : Nat → Bool := fun w => act.any (· == w); have hfm : (List.finRange W).map Fin.val = List.range W := by apply List.ext_getElem <;> simp
  have hA_cnt : (List.range W).countP A = act.length := by
    rw [List.countP_eq_length_filter]; simpa only [← List.countP_eq_length_filter, List.countP_true] using countP_eq_of_nodup_mem (List.nodup_range.filter _) (hsort.imp fun h => Nat.ne_of_lt h)
      (fun x => by simp only [List.mem_filter, List.mem_range, A, List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨_, y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨hbd x hx, x, hx, rfl⟩⟩) (fun _ => true)
  have hnotA : weight (fun j : Fin W => !A j.val) ≤ V := by
    have hw : weight (fun j : Fin W => !A j.val) = (List.range W).countP (fun w => !A w) := by unfold weight; rw [← hfm, List.countP_map]; rfl
    have hsp := countP_compl (List.range W) A; rw [List.length_range, hA_cnt] at hsp; omega
  obtain ⟨Bres, hBw, hBsup⟩ := exists_superset_of_weight (n := W) (t := V) (fun j : Fin W => !A j.val) hnotA hVW
  let ir : Nat → Bool := fun w => if h : w < W then Bres ⟨w, h⟩ else false; let resL := (List.range W).filter ir; let rp : Nat → Nat := fun i => resL.getD i 0
  have hrl : resL.length = V := by rw [← List.countP_eq_length_filter, ← hBw]; unfold weight; rw [← hfm, List.countP_map]; exact List.countP_congr fun j _ => by simp [Function.comp, ir, j.isLt]
  have hrp : ∀ (i : Nat) (hi : i < resL.length), rp i = resL[i] := fun i hi => by simp only [rp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hsr : resL.Pairwise (· < ·) := (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h).filter _
  exact ⟨rp, ir, fun i hi => by rw [hrp i (by omega)]; exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1,
    fun i j hij hj => by rw [hrp i (by omega), hrp j (by omega)]; exact List.pairwise_iff_getElem.mp hsr i j (by omega) (by omega) hij,
    fun w hw => ⟨fun hr => by rcases List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_range.mpr hw, hr⟩) with ⟨i, hi, rfl⟩; have hi' : i < resL.length := hi; exact ⟨i, by omega, hrp i hi'⟩,
                 fun ⟨i, hi, heq⟩ => by rw [← heq, hrp i (by omega)]; exact (List.mem_filter.mp (List.getElem_mem _)).2⟩,
    fun w hw hir => by have hBf : Bres ⟨w, hw⟩ = false := by simpa [ir, hw] using hir
                       have hAt : A w = true := by cases hAw : A w with | true => rfl | false => have := hBsup ⟨w, hw⟩ (by simp [hAw]); rw [this] at hBf; cases hBf
                       rcases List.any_eq_true.mp hAt with ⟨y, hy, hyw⟩; exact beq_iff_eq.mp hyw ▸ hy⟩

theorem exists_polar_gathering
    {m b g J E D W V B T0 : Nat}
    (hm : m = 64) (hb : b = 2 ^ m) (hg : g = 2 ^ m) (hJ : J = 2 ^ 32)
    (hT0 : 1 ≤ T0) (hD_pos : 1 ≤ D) (hD8 : 8 * (D / 8) = D) (hE_eq : E = 2 ^ b * D)
    (hW : W = 4096 * g * E) (hV : V = W / J) (hB : 1 ≤ B)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hFln : ln (F.length : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat))
    (hFerr : ∀ x ∈ F, cutError (B * W) x ≤ E)
    (hmargin : 3072 * (16 * T0 + 3) * E ≤ 11 * D * D) :
    ∃ (gatherNet : List (Nat × Nat)) (resPos : Nat → Nat → Nat) (isRes : Nat → Nat → Bool),
      (∀ gate ∈ gatherNet, gate.1 < gate.2 ∧ gate.2 < B * W) ∧
      gatherNet.length ≤ 2 * (m + 2) * (B * W) ∧
      (∀ c, c < B → (∀ i, i < V → resPos c i < W) ∧
        (∀ i j, i < j → j < V → resPos c i < resPos c j) ∧
        (∀ w, w < W → (isRes c w = true ↔ ∃ i, i < V ∧ resPos c i = w))) ∧
      (∀ x ∈ F, ∀ i, i ≤ B → i * W ≤ countZerosRange 0 (B * W) x →
        ((List.range i).map fun c => (List.range W).countP fun w => !isRes c w && applyCEs gatherNet x (c * W + w)).sum ≤ D / 8) ∧
      (∀ x ∈ F, ∀ i, i ≤ B → countZerosRange 0 (B * W) x ≤ (B - i) * W →
        ((List.range i).map fun j => (List.range W).countP fun w => !isRes (B - 1 - j) w && !applyCEs gatherNet x ((B - 1 - j) * W + w)).sum ≤ D / 8) := by
  have _ := hT0; have _ := hB
  have hD8_pos : 1 ≤ D / 8 := by omega
  have hb4 : 4 ≤ b := hb ▸ hm ▸ Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 64))
  have hg_big : 264 ≤ g := hg ▸ hm ▸ Nat.le_trans (by decide : 264 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide : 9 ≤ 64))
  have hJ_big : 132 ≤ J := hJ ▸ Nat.le_trans (by decide : 132 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 32))
  have hDE2 : 2 * D ≤ E := hE_eq ▸ Nat.mul_le_mul_right D (by simpa [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b))
  have hEpos : 1 ≤ E := by omega
  have hWg : W / g = 4096 * E := by rw [show W = (4096 * E) * g by rw [hW]; grind]; exact Nat.mul_div_cancel _ (by omega)
  have hV_eq : V = J * (4096 * E) := by have hgJJ : g = J * J := by rw [hg, hJ, hm, show (64 : Nat) = 32 + 32 by decide, Nat.pow_add]
                                        rw [hV, show W = (J * (4096 * E)) * J by rw [hW, hgJJ]; grind]; exact Nat.mul_div_cancel _ (by omega)
  have hWpos : 0 < W := by rw [hW]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hEpos
  have hpt0 : ptarget E D 0 = E := by unfold ptarget; rw [show 2 ^ (2 ^ 0) = 2 by decide]; omega
  have hpt_le : ∀ i, ptarget E D i ≤ E := fun i => by
    have h2 : 2 ≤ 2 ^ (2 ^ i) := by simpa [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_pos (a := 2) (n := i) (by decide))
    have : 2 * E / 2 ^ (2 ^ i) ≤ E := Nat.le_trans (Nat.div_le_div_left h2 (by decide)) (by omega); unfold ptarget; omega
  have hpt_sq : ∀ i, ptarget E D i * ptarget E D i ≤ 4 * E * ptarget E D (i + 1) := fun i => by
    by_cases h : D / 8 ≥ 2 * E / 2 ^ (2 ^ i); · rw [show ptarget E D i = D / 8 by unfold ptarget; omega]; exact Nat.mul_le_mul (by omega) (by unfold ptarget; omega)
    · rw [show ptarget E D i = 2 * E / 2 ^ (2 ^ i) by unfold ptarget; omega]; let Y := 2 ^ (2 ^ i); have hY2 : 0 < Y * Y := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hYY : Y * Y = 2 ^ (2 ^ (i + 1)) := by dsimp only [Y]; rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
      have hl : 2 * E / (Y * Y) + 1 ≤ 2 * ptarget E D (i + 1) := by rw [hYY]; unfold ptarget; omega
      have h2 : 2 * E ≤ (2 * E / (Y * Y) + 1) * (Y * Y) := by have := Nat.div_add_mod (2 * E) (Y * Y); have := Nat.mod_lt (2 * E) hY2; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * E / (Y * Y)) (Y * Y)]; omega
      exact Nat.le_of_mul_le_mul_right (calc (2 * E / Y * (2 * E / Y)) * (Y * Y) = ((2 * E / Y) * Y) * ((2 * E / Y) * Y) := by grind
        _ ≤ (2 * E) * (2 * E) := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ ≤ (2 * E) * ((2 * ptarget E D (i + 1)) * (Y * Y)) := Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.mul_le_mul_right _ hl))
        _ = (4 * E * ptarget E D (i + 1)) * (Y * Y) := by grind) hY2
  have hpt_fin : ptarget E D (m + 2) = D / 8 := by
    have h4b : b + 4 ≤ 2 ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ, ← hb]; omega
    unfold ptarget; exact Nat.max_eq_left (Nat.le_trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h4b) (Nat.pow_pos (by decide))) (by
      rw [hE_eq, Nat.pow_add, show 2 ^ 4 = 2 * 8 by decide, ← Nat.mul_assoc, show 2 ^ b * (2 * 8) = (2 * 2 ^ b) * 8 by grind, Nat.mul_div_mul_left D 8 (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))]; exact Nat.le_refl _))
  have hrounds : ∀ r, r ≤ m + 2 → ∃ (net : List (Nat × Nat)) (acts : Nat → List Nat),
      (∀ gate ∈ net, gate.1 < gate.2 ∧ gate.2 < B * W) ∧ net.length ≤ 2 * r * (B * W) ∧
      (∀ c < B, (acts c).Pairwise (· < ·) ∧ (∀ w ∈ acts c, w < W) ∧ W - 2 * r * (4096 * E) ≤ (acts c).length) ∧
      (∀ x ∈ F, ((List.range B).map fun c => if (c + 1) * W ≤ countZerosRange 0 (B * W) x then (acts c).countP (fun w => applyCEs net x (c * W + w)) else 0).sum ≤ ptarget E D r) ∧
      (∀ x ∈ F, ((List.range B).map fun c => if countZerosRange 0 (B * W) x ≤ c * W then (acts c).countP (fun w => !applyCEs net x (c * W + w)) else 0).sum ≤ ptarget E D r) := by
    intro r; induction r with
    | zero =>
      intro _; refine ⟨[], fun _ => List.range W, fun _ h => (by cases h), Nat.zero_le _, fun c _ => ⟨List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h, fun _ h => List.mem_range.mp h, by simp⟩, fun x hx => ?_, fun x hx => ?_⟩
      · rw [hpt0]; let z := countZerosRange 0 (B * W) x
        have h1 : ∀ k, ((List.range k).map fun c => if (c + 1) * W ≤ z then countOnesRange (c * W) W x else 0).sum ≤ countOnesRange 0 (min (k * W) z) x := fun k => by
          induction k with | zero => simp [countOnesRange, sumFin] | succ t ih =>
            rw [List.range_succ, List.map_append, List.sum_append]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            by_cases ht : (t + 1) * W ≤ z
            · have hsp := countOnesRange_split 0 (t * W) W x; rw [Nat.zero_add, show t * W + W = (t + 1) * W by rw [Nat.add_mul, Nat.one_mul]] at hsp
              rw [Nat.min_eq_left ht]; rw [Nat.min_eq_left (by rw [Nat.add_mul, Nat.one_mul] at ht; omega)] at ih; simp only [ht, ↓reduceIte]; omega
            · have hle : min (t * W) z ≤ min ((t + 1) * W) z := by rw [Nat.add_mul, Nat.one_mul]; omega
              have hsp := countOnesRange_split 0 (min (t * W) z) (min ((t + 1) * W) z - min (t * W) z) x; rw [Nat.add_sub_of_le hle] at hsp; simp only [ht, ↓reduceIte]; omega
        exact Nat.le_trans (Nat.le_of_eq (by congr 1; exact List.map_congr_left fun c _ => by simp only [applyCEs, ← countOnesRange_eq_countP]; rfl)) (Nat.le_trans (h1 B) (by rw [Nat.min_eq_right (countZerosRange_le 0 (B * W) x)]; exact hFerr x hx))
      · rw [hpt0]; let z := countZerosRange 0 (B * W) x
        have h1 : ∀ k, ((List.range k).map fun c => if z ≤ c * W then countZerosRange (c * W) W x else 0).sum ≤ countZerosRange z (max z (k * W) - z) x := fun k => by
          induction k with | zero => simp [countZerosRange, sumFin] | succ t ih =>
            rw [List.range_succ, List.map_append, List.sum_append]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            by_cases ht : z ≤ t * W
            · have hsp := countZerosRange_split z (t * W - z) W x; rw [Nat.add_sub_of_le ht, show t * W - z + W = (t + 1) * W - z by rw [Nat.add_mul, Nat.one_mul]; omega] at hsp
              rw [Nat.max_eq_right (by rw [Nat.add_mul, Nat.one_mul]; omega)]; rw [Nat.max_eq_right ht] at ih; simp only [ht, ↓reduceIte]; omega
            · have hle : max z (t * W) - z ≤ max z ((t + 1) * W) - z := by rw [Nat.add_mul, Nat.one_mul]; omega
              have hsp := countZerosRange_split z (max z (t * W) - z) (max z ((t + 1) * W) - z - (max z (t * W) - z)) x; rw [Nat.add_sub_of_le hle] at hsp; simp only [ht, ↓reduceIte]; omega
        exact Nat.le_trans (Nat.le_of_eq (by congr 1; exact List.map_congr_left fun c _ => by simp only [applyCEs, ← countZerosRange_eq_countP]; rfl)) (Nat.le_trans (h1 B) (by rw [Nat.max_eq_right (countZerosRange_le 0 (B * W) x), ← cutError_eq_suffix_zeros]; exact hFerr x hx))
    | succ r ih =>
      intro hr; obtain ⟨net, acts, hnv, hnl, ha_spec, h1, h0⟩ := ih (by omega)
      have hz_cons : ∀ x, countZerosRange 0 (B * W) (applyCEs net x) = countZerosRange 0 (B * W) x := fun x => by
        have h1' := countOnesRange_applyCEs_conserved (start := 0) (len := B * W) (fun gate hg' => by have := hnv gate hg'; omega) x
        have h2' := countOnesRange_add_zeros 0 (B * W) (applyCEs net x); have h3' := countOnesRange_add_zeros 0 (B * W) x; omega
      have h2r : 2 * r * (4096 * E) * 2 ≤ W := calc _ = (4 * r) * (4096 * E) := by grind
        _ ≤ g * (4096 * E) := Nat.mul_le_mul_right _ (by omega)
        _ = W := by rw [hW]; grind
      have hmean : 8 * g * ptarget E D r * ptarget E D r ≤ W * ptarget E D (r + 1) :=
        calc _ = 8 * g * (ptarget E D r * ptarget E D r) := Nat.mul_assoc _ _ _
          _ ≤ 8 * g * (4 * E * ptarget E D (r + 1)) := Nat.mul_le_mul_left _ (hpt_sq r)
          _ = (32 * g * E) * ptarget E D (r + 1) := by grind
          _ ≤ W * ptarget E D (r + 1) := Nat.mul_le_mul_right _ (by rw [hW]; exact Nat.mul_le_mul_right E (Nat.mul_le_mul_right g (by decide : 32 ≤ 4096)))
      have h2gW : 2 * g ≤ W := by rw [hW]; exact Nat.le_trans (by omega : 2 * g ≤ 4096 * g) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hEpos))
      have ⟨hδ_pos, hrm⟩ := polar_margin_bound (aNext := ptarget E D (r + 1)) hD_pos hD8 hDE2 hFpos hFln hmargin (hpt_le r) (by unfold ptarget; omega)
      obtain ⟨rnet, acts', hrv, hrl, ha', hr1, hr0⟩ := exists_polar_gather_round (B := B) (W := W) (g := g) (aCur := ptarget E D r) (aNext := ptarget E D (r + 1))
        (by omega) hWpos (by unfold ptarget; omega) acts (fun c hc => (ha_spec c hc).1) (fun c hc => (ha_spec c hc).2.1) (fun c hc => by have := (ha_spec c hc).2.2; omega) (fun c hc => by have := (ha_spec c hc).2.2; omega) hmean (F.map (applyCEs net)) (by simp [hFpos])
        (fun u hu => by rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩; rw [hz_cons]; exact h1 x hx) (fun u hu => by rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩; rw [hz_cons]; exact h0 x hx) hδ_pos (by simpa only [List.length_map] using hrm)
      refine ⟨net ++ rnet, acts', fun gate hg' => (List.mem_append.mp hg').elim (hnv gate) (hrv gate), by simp only [List.length_append, show 2 * (r + 1) * (B * W) = 2 * r * (B * W) + 2 * (B * W) by grind]; omega,
        fun c hc => ⟨(ha' c hc).1, (ha' c hc).2.1, by have h1' := (ha_spec c hc).2.2; have h2' := (ha' c hc).2.2; rw [hWg] at h2'; rw [show 2 * (r + 1) * (4096 * E) = 2 * r * (4096 * E) + 2 * (4096 * E) by grind]; omega⟩,
        fun x hx => by have := hr1 _ (List.mem_map.mpr ⟨x, hx, rfl⟩); rw [hz_cons] at this; simpa only [applyCEs_append] using Nat.le_of_lt this,
        fun x hx => by have := hr0 _ (List.mem_map.mpr ⟨x, hx, rfl⟩); rw [hz_cons] at this; simpa only [applyCEs_append] using Nat.le_of_lt this⟩
  obtain ⟨gatherNet, acts, hgv, hgl, ha_spec, hg1, hg0⟩ := hrounds (m + 2) (Nat.le_refl _); rw [hpt_fin] at hg1 hg0
  have h132 : 2 * (m + 2) * (4096 * E) ≤ V := by rw [hV_eq]; exact Nat.mul_le_mul_right _ (by omega)
  have hpad : ∀ c, c < B → ∃ (rp : Nat → Nat) (ir : Nat → Bool), (∀ i, i < V → rp i < W) ∧ (∀ i j, i < j → j < V → rp i < rp j) ∧ (∀ w, w < W → (ir w = true ↔ ∃ i, i < V ∧ rp i = w)) ∧ (∀ w, w < W → ir w = false → w ∈ acts c) :=
    fun c hc => polar_pad_block (hV ▸ Nat.div_le_self W J) (ha_spec c hc).1 (ha_spec c hc).2.1 (by have := (ha_spec c hc).2.2; omega)
  let resPos : Nat → Nat → Nat := fun c => if h : c < B then Classical.choose (hpad c h) else fun _ => 0; let isRes : Nat → Nat → Bool := fun c => if h : c < B then Classical.choose (Classical.choose_spec (hpad c h)) else fun _ => false
  have hpspec : ∀ c (hc : c < B), (∀ i, i < V → resPos c i < W) ∧ (∀ i j, i < j → j < V → resPos c i < resPos c j) ∧ (∀ w, w < W → (isRes c w = true ↔ ∃ i, i < V ∧ resPos c i = w)) ∧ (∀ w, w < W → isRes c w = false → w ∈ acts c) := fun c hc => by simp only [resPos, isRes, hc, ↓reduceDIte]; exact Classical.choose_spec (Classical.choose_spec (hpad c hc))
  have hcnt_act : ∀ c (hc : c < B) (p : Nat → Bool), (List.range W).countP (fun w => !isRes c w && p w) ≤ (acts c).countP p := fun c hc p => by
    have hflt : ∀ (q : Nat → Bool) (l : List Nat), l.countP (fun w => q w && p w) = (l.filter q).countP p := fun q l => by induction l with | nil => rfl | cons a as ih => simp only [List.countP_cons, List.filter_cons]; cases q a <;> simp [List.countP_cons, ih]
    have h1 := countP_eq_of_nodup_mem (List.nodup_range.filter (fun w => (acts c).any (· == w))) ((ha_spec c hc).1.imp fun h => Nat.ne_of_lt h) (fun x => by simp only [List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨_, y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨(ha_spec c hc).2.1 x hx, x, hx, rfl⟩⟩) p
    rw [← h1, ← hflt]; exact countP_mono (List.range W) fun w hw h => by simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]; exact ⟨⟨w, (hpspec c hc).2.2.2 w (List.mem_range.mp hw) h.1, rfl⟩, h.2⟩
  refine ⟨gatherNet, resPos, isRes, hgv, hgl, fun c hc => ⟨(hpspec c hc).1, (hpspec c hc).2.1, (hpspec c hc).2.2.1⟩, fun x hx i hi hiW => ?_, fun x hx i hi hiW => ?_⟩
  · have hsub : ∀ f : Nat → Nat, ((List.range i).map f).sum ≤ ((List.range B).map fun c => if c < i then f c else 0).sum := fun f => by
      rw [range_split_eq hi, List.map_append, List.sum_append, show ((List.range i).map fun c => if c < i then f c else 0) = (List.range i).map f from List.map_congr_left fun c hc => by simp [List.mem_range.mp hc]]; omega
    exact Nat.le_trans (hsub _) (Nat.le_trans (map_sum_le _ fun c hc => by
      by_cases hci : c < i
      · simp only [hci, Nat.le_trans (Nat.mul_le_mul_right W hci) hiW, ↓reduceIte]; exact hcnt_act c (List.mem_range.mp hc) _
      · simp [hci]) (hg1 x hx))
  · have hrev : ∀ f : Nat → Nat, ((List.range i).map fun j => f (B - 1 - j)).sum = ((List.range B).map fun c => if B - i ≤ c then f c else 0).sum := fun f => by
      rw [range_split_eq (show B - i ≤ B by omega), List.map_append, List.sum_append, List.map_map]
      have hL : ((List.range (B - i)).map fun c => if B - i ≤ c then f c else 0).sum = 0 := by
        suffices ∀ l : List Nat, (∀ c ∈ l, ¬(B - i ≤ c)) → (l.map fun c => if B - i ≤ c then f c else 0).sum = 0 from this _ fun c hc => by have := List.mem_range.mp hc; omega
        intro l; induction l with | nil => intros; rfl | cons a as ih => intro h; simp only [List.map_cons, List.sum_cons, h a (List.Mem.head _), ↓reduceIte, ih fun c hc => h c (List.Mem.tail _ hc), Nat.add_zero]
      have hR : ((List.range (B - (B - i))).map ((fun c => if B - i ≤ c then f c else 0) ∘ fun j => B - i + j)).sum = ((List.range i).map fun j => f (B - i + j)).sum := by rw [show B - (B - i) = i by omega]; congr 1; exact List.map_congr_left fun j _ => by simp [Function.comp]
      rw [hL, hR, Nat.zero_add, ← List.sum_reverse, ← List.map_reverse]; congr 1; apply List.ext_getElem <;> simp; intro j hj; congr 1; omega
    rw [hrev (fun c => (List.range W).countP fun w => !isRes c w && !applyCEs gatherNet x (c * W + w))]
    exact Nat.le_trans (map_sum_le _ fun c hc => by
      by_cases hci : B - i ≤ c
      · simp only [hci, Nat.le_trans hiW (Nat.mul_le_mul_right W hci), ↓reduceIte]; exact hcnt_act c (List.mem_range.mp hc) _
      · simp [hci]) (hg0 x hx)

end PolarSweepGather

end
