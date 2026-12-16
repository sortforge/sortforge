module

public import ReserveLiftLaneStep

/-!
# `ReserveLiftLaneTable`: Validated Lane Table Path Union Bound & Network Extraction

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Re-exports `LaneRowValid`, `LaneTableValid`, `laneChainBadProb`, and proves:
- `lane_table_chain_bad_le`: Path Union Bound over `d` validated rows for ANY `P ≥ 1`, ANY `σ > 0`
- `exists_lane_chain_net`: deterministic comparator network extraction (`≤ 2 * d * P` gates)
-/

@[expose] public section

namespace ReserveLiftLaneTable

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly
open ReserveLiftLaneRestrict ReserveLiftLaneComb ReserveLiftLaneEGFBase ReserveLiftLaneEGF
open ReserveLiftLaneScale ReserveLiftLaneStep

/-! ### Pigeonhole Step Decomposition -/

private theorem pigeonhole_lane_step {P m H T max_b1 w : Nat} (_hm : 0 < m)
    {σ : Rat} (hσ : 0 < σ) {row : Array Nat} {rest : List (Nat × Array Nat)}
    (hw : 0 < w) (hrest : LaneChainValid m H T max_b1 rest)
    (u : Nat → Bool) (hpos : 0 < laneChainBadProb P σ T ((w, row) :: rest) u) :
    let oldRow := topRow m T rest
    let W := ceilRat (σ * (w : Rat))
    let L := allFinMaps P W
    let idx := fun c : Fin P → Fin W => stateIdx m σ oldRow (cutError P (applyCEs (laneRoundNet P W c) u))
    ∃ l, l ≤ m ∧ 0 < L.countP (fun c => idx c == l) ∧
      ∃ cStar : Fin P → Fin W, idx cStar = l ∧
        0 < laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W cStar) u) ∧
        ln (laneChainBadProb P σ T ((w, row) :: rest) u) ≤
          ln ((m + 1 : Nat) : Rat) +
          ln ((L.countP (fun c => idx c == l) : Rat) / (L.length : Rat)) +
          ln (laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W cStar) u)) := by
  intro oldRow W L idx
  have hW1 : 1 ≤ W := (ceilRat_spec (rat_mul_pos hσ (rat_natCast_pos hw))).1
  have hLpos : (0 : Rat) < (L.length : Rat) := rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos (by omega))
  let f : (Fin P → Fin W) → Rat := fun c => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W c) u)
  have hrest_w : ∀ p ∈ rest, 0 < p.1 := by
    clear hpos f idx
    induction rest with | nil => intro _ h; cases h | cons q qs ihq =>
      intro p hp; cases hp with | head => exact hrest.1.2.2.1 | tail _ h => exact ihq hrest.2.2 p h
  have hf_nn : ∀ c, 0 ≤ f c := fun c => laneChainBadProb_nonneg P hσ T rest _ hrest_w
  let g : Nat → Rat := fun l => sumListRat (fun c => if idx c == l then f c else 0) L
  have hpart : sumListRat f L = sumRange (m + 1) g := by
    dsimp only [g]; rw [← sumRange_sumListRat_swap]
    exact sumListRat_congr fun c _ => (sumRange_indicator_rat (m + 1) (idx c) (Nat.lt_succ_of_le (stateIdx_le m σ oldRow _)) (f c)).symm
  have hsum_pos : 0 < sumRange (m + 1) g := by
    rw [← hpart]; have h1 : 0 < sumListRat f L / (L.length : Rat) := hpos
    have := Rat.mul_lt_mul_of_pos_right h1 hLpos; rwa [rat_div_mul_cancel (by grind), Rat.zero_mul] at this
  have hg_nn : ∀ l, l < m + 1 → 0 ≤ g l := fun l _ => by
    dsimp only [g]
    conv => lhs; rw [← show sumListRat (fun _ => (0 : Rat)) L = 0 by rw [sumListRat_const]; grind]
    refine sumListRat_mono fun c _ => ?_
    split
    · exact hf_nn c
    · exact Rat.le_refl
  obtain ⟨l, hl_lt, hgl_pos, hsum_le⟩ := exists_max_sumRange (m + 1) g hg_nn hsum_pos
  let L_l := L.filter (fun c => idx c == l)
  have hgl_eq : g l = sumListRat f L_l := sumListRat_filter_eq L (fun c => idx c == l) f
  have hLl_ne : L_l ≠ [] := fun h => by rw [h, sumListRat] at hgl_eq; grind
  obtain ⟨cStar, hcStar_mem, hcStar_max⟩ := exists_max_rat_on_list L_l f hLl_ne
  have hLl_len : L_l.length = L.countP (fun c => idx c == l) := (List.countP_eq_length_filter).symm
  have hcnt_pos : 0 < L.countP (fun c => idx c == l) := by
    rw [← hLl_len]; cases hLl : L_l with | nil => exact absurd hLl hLl_ne | cons _ _ => simp
  have hgl_le : g l ≤ (L.countP (fun c => idx c == l) : Rat) * f cStar := by
    rw [hgl_eq, ← hLl_len, ← sumListRat_const (f cStar) L_l]; exact sumListRat_mono hcStar_max
  have hfStar_pos : 0 < f cStar := by
    by_cases h0 : 0 < f cStar
    · exact h0
    · exfalso; have := rat_mul_le_mul_of_nonneg_right (show f cStar ≤ 0 by grind) (rat_natCast_nonneg (L.countP (fun c => idx c == l)))
      rw [Rat.mul_comm] at hgl_le; grind
  have hS_le : laneChainBadProb P σ T ((w, row) :: rest) u ≤
      ((m + 1 : Nat) : Rat) * ((L.countP (fun c => idx c == l) : Rat) / (L.length : Rat)) * f cStar := by
    change sumListRat f L / (L.length : Rat) ≤ _; rw [hpart]
    have h1 := Rat.le_trans hsum_le (Rat.mul_le_mul_of_nonneg_left hgl_le (rat_natCast_nonneg (m + 1)))
    have h2 := rat_div_le_div_of_pos_right h1 hLpos
    rwa [show ((m + 1 : Nat) : Rat) * ((L.countP (fun c => idx c == l) : Rat) * f cStar) / (L.length : Rat) =
      ((m + 1 : Nat) : Rat) * ((L.countP (fun c => idx c == l) : Rat) / (L.length : Rat)) * f cStar by
        rw [Rat.div_def, Rat.div_def]; grind] at h2
  have hln_S := ln_mono hpos hS_le
  have hmp1_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos m)
  have hfrac_pos : (0 : Rat) < (L.countP (fun c => idx c == l) : Rat) / (L.length : Rat) := rat_div_pos (rat_natCast_pos hcnt_pos) hLpos
  rw [ln_mul (rat_mul_pos hmp1_pos hfrac_pos) hfStar_pos, ln_mul hmp1_pos hfrac_pos] at hln_S
  exact ⟨l, Nat.lt_succ_iff.mp hl_lt, hcnt_pos, cStar, beq_iff_eq.mp (List.mem_filter.mp hcStar_mem).2, hfStar_pos, hln_S⟩

/-! ### Path Union Bound over `d` Validated Rows -/

private theorem lane_chain_bad_ind {P m H T max_b1 : Nat} (hP : 1 ≤ P) (hm : 0 < m) (hT : 0 < T)
    {σ : Rat} (hσ : 0 < σ) (hscale : 1 ≤ 8 * σ * (max_b1 : Rat)) :
    ∀ (execRows : List (Nat × Array Nat)),
      LaneChainValid m H T max_b1 execRows →
      ∀ (u : Nat → Bool), 0 < laneChainBadProb P σ T execRows u →
        let i := stateIdx m σ (topRow m T execRows) (cutError P u)
        ln (laneChainBadProb P σ T execRows u) ≤
          -QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) +
            (execRows.length : Rat) • (ln ((((m : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24)
  | [], _, u, hpos => by
    unfold laneChainBadProb at hpos ⊢
    have hge : σ * (T : Rat) ≤ (cutError P u : Rat) := by
      by_cases h : σ * (T : Rat) ≤ (cutError P u : Rat)
      · exact h
      · simp [h] at hpos
    simp only [hge, ↓reduceIte, ln_one]
    have hi0 : stateIdx m σ (topRow m T []) (cutError P u) = 0 := stateIdx_eq_zero_of_ge m T σ (cutError P u) hge
    rw [hi0, Nat.zero_mul, List.length_nil, show ((0 : Nat) : Rat) = 0 from rfl,
      Rat.mul_zero, show (0 : Rat) / (m : Rat) = 0 by rw [Rat.div_def]; grind,
      QReal.zero_smul, QReal.add_zero, ← QReal.ofRat_neg, show -(0 : Rat) = 0 from rfl]
    exact QReal.le_refl 0
  | (w, row) :: rest, hval, u, hpos => by
    obtain ⟨hrow, hb1, hrest⟩ := hval
    obtain ⟨l, hl, hcnt_pos, cStar, hidxStar, hfStar_pos, hln_S⟩ :=
      pigeonhole_lane_step hm hσ hrow.2.2.1 hrest u hpos
    let W := ceilRat (σ * (w : Rat))
    let i := stateIdx m σ row (cutError P u)
    let C := ln ((((m : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24
    have hih := lane_chain_bad_ind hP hm hT hσ hscale rest hrest (applyCEs (laneRoundNet P W cStar) u) hfStar_pos
    dsimp only at hidxStar; rw [hidxStar] at hih
    have hstep := lane_step_idx_bound hP hm hσ hrow hb1 hscale (topRow_pos hT rest hrest) u hl hcnt_pos
    have hln_prod : ln ((m + 1 : Nat) : Rat) + ln (8 * σ * (max_b1 : Rat)) = ln ((((m : Rat) + 1) * 8 * σ * (max_b1 : Rat))) := by
      rw [← ln_mul (rat_natCast_pos (Nat.succ_pos m)) (by grind : 0 < 8 * σ * (max_b1 : Rat))]
      congr 1
      have hcast : ((m.succ : Nat) : Rat) = (m : Rat) + 1 := by rw [show m.succ = m + 1 from rfl, Rat.natCast_add]; rfl
      rw [hcast]; grind
    have hcomb1 := QReal.add_le_add (QReal.add_le_add (QReal.le_refl (ln ((m + 1 : Nat) : Rat))) hstep) hih
    have hcomb2 := QReal.add_le_add hln_S (QReal.le_refl (QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat))))
    have hcomb3 := QReal.le_trans (by
      have heq : ln ((m + 1 : Nat) : Rat) + ln (((allFinMaps P W).countP (fun c => stateIdx m σ (topRow m T rest) (cutError P (applyCEs (laneRoundNet P W c) u)) == l) : Rat) / ((allFinMaps P W).length : Rat)) +
          ln (laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W cStar) u)) + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) =
          ln ((m + 1 : Nat) : Rat) + (ln (((allFinMaps P W).countP (fun c => stateIdx m σ (topRow m T rest) (cutError P (applyCEs (laneRoundNet P W c) u)) == l) : Rat) / ((allFinMaps P W).length : Rat)) +
          QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat))) + ln (laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W cStar) u)) := by ac_rfl
      rwa [heq] at hcomb2) hcomb1
    have hsub := QReal.add_le_add hcomb3 (QReal.le_refl (-QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat))))
    rw [QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero] at hsub
    refine QReal.le_trans hsub ?_
    have hlen_cast : ((((w, row) :: rest).length : Nat) : Rat) = (rest.length : Rat) + 1 := by
      simp only [List.length_cons, Rat.natCast_add]; rfl
    rw [hlen_cast, QReal.add_smul, QReal.one_smul]
    have hl_cancel : QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + -QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) = 0 :=
      QReal.add_neg_cancel _
    have hrhs_eq : ln ((m + 1 : Nat) : Rat) +
        (QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + ln (8 * σ * (max_b1 : Rat)) + QReal.ofRat 24) +
        (-QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + (rest.length : Rat) • C) +
        -QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) =
        -QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) + ((rest.length : Rat) • C + C) := by
      have hre : ln ((m + 1 : Nat) : Rat) +
          (QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + ln (8 * σ * (max_b1 : Rat)) + QReal.ofRat 24) +
          (-QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + (rest.length : Rat) • C) +
          -QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) =
          -QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) +
          ((rest.length : Rat) • C + ((ln ((m + 1 : Nat) : Rat) + ln (8 * σ * (max_b1 : Rat))) + QReal.ofRat 24)) +
          (QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + -QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat))) := by ac_rfl
      rw [hre, hl_cancel, QReal.add_zero, hln_prod]
    rw [hrhs_eq]; exact QReal.le_refl _

theorem lane_table_chain_bad_le {P m H T max_b1 : Nat} (hP : 1 ≤ P) (hm : 0 < m) (hT : 0 < T)
    {σ : Rat} (hσ : 0 < σ) (rows : List (Nat × Array Nat))
    (hvalid : LaneTableValid m H T max_b1 rows)
    (u : Nat → Bool)
    (hstart : (cutError P u : Rat) < σ * ((topRow m T rows.reverse)[m - 1]! : Rat))
    (hbad : 0 < laneChainBadProb P σ T rows.reverse u) :
    ln (laneChainBadProb P σ T rows.reverse u) ≤
      -QReal.ofRat (σ * (H : Rat)) +
        (rows.length : Rat) • (ln ((((m : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24) := by
  have hchain := laneTableValid_to_chainValid rows hvalid
  have hx_pos : 1 ≤ cutError P u := by
    cases hx : cutError P u with
    | zero => exfalso; have := laneChainBadProb_zero_of_cutError_zero P hσ hT rows.reverse u hx; grind
    | succ _ => omega
  have hscale : 1 ≤ 8 * σ * (max_b1 : Rat) := by
    cases hr : rows.reverse with
    | nil =>
      rw [hr] at hstart hbad; unfold laneChainBadProb at hbad
      have hget : (topRow m T [])[m - 1]! = T := by
        simp only [topRow, getElem!_pos (Array.replicate m T) (m - 1) (by rw [Array.size_replicate]; omega), Array.getElem_replicate]
      rw [hget] at hstart; simp only [show ¬(σ * (T : Rat) ≤ (cutError P u : Rat)) by grind, ↓reduceIte] at hbad; grind
    | cons p rest =>
      rw [hr] at hchain hstart
      have hle1 : p.2[m - 1]! ≤ p.2[0]! := row_le_head hchain.1.2.2.2.1 (m - 1) (by omega)
      have hle2 : p.2[m - 1]! ≤ max_b1 := Nat.le_trans hle1 hchain.2.1
      have h1_le_x : (1 : Rat) ≤ (cutError P u : Rat) := Rat.natCast_le_natCast.mpr hx_pos
      have hAd_le : σ * (p.2[m - 1]! : Rat) ≤ σ * (max_b1 : Rat) :=
        Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hle2) (by grind)
      dsimp only [topRow] at hstart; grind
  have hbound := lane_chain_bad_ind hP hm hT hσ hscale rows.reverse hchain u hbad
  have hi_m : stateIdx m σ (topRow m T rows.reverse) (cutError P u) = m :=
    stateIdx_eq_m_of_lt hm σ (topRow m T rows.reverse) (cutError P u) hstart
  rw [hi_m, List.length_reverse] at hbound
  have hmH : σ * ((m * H : Nat) : Rat) / (m : Rat) = σ * (H : Rat) := by
    rw [Rat.natCast_mul, show σ * ((m : Rat) * (H : Rat)) = (σ * (H : Rat)) * (m : Rat) by grind,
        rat_mul_div_cancel (by have := rat_natCast_pos hm; grind)]
  dsimp only at hbound
  rwa [hmH] at hbound

/-! ### Deterministic Network Extraction from `laneChainBadProb` -/

theorem exists_lane_chain_net {P T : Nat} {σ : Rat} (hσ : 0 < σ) :
    ∀ (execRows : List (Nat × Array Nat)) (F : List (Nat → Bool)),
      (∀ p ∈ execRows, 0 < p.1) →
      sumListRat (fun u => laneChainBadProb P σ T execRows u) F < 1 →
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < P) ∧
        net.length ≤ 2 * execRows.length * P ∧
        ∀ u ∈ F, (cutError P (applyCEs net u) : Rat) < σ * (T : Rat)
  | [], F, _, hlt => by
    refine ⟨[], fun _ h => (by cases h), Nat.zero_le _, fun u hu => ?_⟩
    by_cases h : (cutError P u : Rat) < σ * (T : Rat)
    · simpa [applyCEs] using h
    · exfalso
      have hge1 : (1 : Rat) ≤ sumListRat (fun v => laneChainBadProb P σ T [] v) F := by
        have hmem : ∀ (l : List (Nat → Bool)), u ∈ l →
            (∀ v ∈ l, (0 : Rat) ≤ laneChainBadProb P σ T [] v) →
            laneChainBadProb P σ T [] u ≤ sumListRat (fun v => laneChainBadProb P σ T [] v) l := fun l => by
          induction l with | nil => intro h'; cases h' | cons a as ihl =>
            intro hu' ha; simp only [sumListRat]
            cases hu' with
            | head =>
              have : 0 ≤ sumListRat (fun v => laneChainBadProb P σ T [] v) as := by
                rw [← show sumListRat (fun _ => (0 : Rat)) as = 0 by rw [sumListRat_const]; grind]
                exact sumListRat_mono fun v hv => ha v (List.Mem.tail _ hv)
              grind
            | tail _ h' => have := ihl h' fun v hv => ha v (List.Mem.tail _ hv); have := ha a (List.Mem.head _); grind
        have h1 := hmem F hu fun v _ => laneChainBadProb_nonneg P hσ T [] v (fun _ h' => by cases h')
        unfold laneChainBadProb at h1; simp only [show σ * (T : Rat) ≤ (cutError P u : Rat) by grind, ↓reduceIte] at h1; exact h1
      grind
  | (w, row) :: rest, F, hw, hlt => by
    let W := ceilRat (σ * (w : Rat))
    let L := allFinMaps P W
    have hW1 : 1 ≤ W := (ceilRat_spec (rat_mul_pos hσ (rat_natCast_pos (hw (w, row) (List.Mem.head _))))).1
    have hLpos : (0 : Rat) < (L.length : Rat) := rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos (by omega))
    have hsum_eq : sumListRat (fun c => sumListRat (fun u => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W c) u)) F) L < (L.length : Rat) := by
      rw [sumListRat_swap]
      have hdiv : sumListRat (fun u => sumListRat (fun c => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W c) u)) L) F / (L.length : Rat) =
          sumListRat (fun u => laneChainBadProb P σ T ((w, row) :: rest) u) F := by
        rw [Rat.div_def, Rat.mul_comm, ← sumListRat_smul]
        exact sumListRat_congr fun u _ => by rw [Rat.mul_comm, ← Rat.div_def]; rfl
      have hmul := Rat.mul_lt_mul_of_pos_right (hdiv ▸ hlt) hLpos
      rwa [rat_div_mul_cancel (by grind), Rat.one_mul] at hmul
    have hLne : L ≠ [] := fun h => by rw [h, List.length_nil] at hLpos; simp at hLpos
    obtain ⟨cBest, _, hcBest_min⟩ := exists_max_rat_on_list L (fun c => -sumListRat (fun u => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W c) u)) F) hLne
    have hcBest_lt : sumListRat (fun u => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W cBest) u)) F < 1 := by
      by_cases h1 : sumListRat (fun u => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W cBest) u)) F < 1
      · exact h1
      · exfalso
        have hall : (L.length : Rat) ≤ sumListRat (fun c => sumListRat (fun u => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W c) u)) F) L := by
          rw [← Rat.mul_one (L.length : Rat), ← sumListRat_const (1 : Rat) L]
          exact sumListRat_mono fun c hc => by have := hcBest_min c hc; grind
        grind
    obtain ⟨restNet, hrv, hrl, hro⟩ := exists_lane_chain_net hσ rest (F.map fun u => applyCEs (laneRoundNet P W cBest) u)
      (fun p hp => hw p (List.Mem.tail _ hp)) (by rwa [sumListRat_map])
    refine ⟨laneRoundNet P W cBest ++ restNet,
      fun g hg => (List.mem_append.mp hg).elim (laneRoundNet_valid P W cBest g) (hrv g), ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      have h1 := laneRoundNet_length P W cBest
      have h2 : 2 * (rest.length + 1) * P = 2 * P + 2 * rest.length * P := by rw [Nat.mul_add, Nat.add_mul]; omega
      omega
    · intro u hu; rw [applyCEs_append]; exact hro _ (List.mem_map.mpr ⟨u, hu, rfl⟩)

abbrev LaneRowValid := ReserveLiftLaneStep.LaneRowValid
abbrev LaneTableValid := ReserveLiftLaneStep.LaneTableValid
abbrev LaneChainValid := ReserveLiftLaneStep.LaneChainValid
abbrev topRow := ReserveLiftLaneStep.topRow
abbrev laneChainBadProb := ReserveLiftLaneStep.laneChainBadProb

end ReserveLiftLaneTable

end
