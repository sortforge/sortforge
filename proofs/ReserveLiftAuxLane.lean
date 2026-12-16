module

public import ReserveLiftAuxLaneProb
public import ReserveLiftOpeningExpect

/-!
# `ReserveLiftAuxLane`: Multi-Round Auxiliary Lane Chain Concentration (`< 1/4`)

Pure core Lean 4.35.0. Iterates `ReserveLiftAuxLaneProb.auxLane_single_bad_le` across `q`
auxiliary lane rounds by conditioning on the current word:
1. `auxBound`, `auxWidths`, `auxLaneChoices` (valid standard networks of length `≤ 2 * q * P`).
2. `auxLanes_word_bad_le_alpha`: conditioning induction giving `badFrac ≤ q * α`.
3. `auxLanes_family_bad_ln_le`: log-probability union bound over any finite family `F`.
4. `auxLanes_chain_bad_le`: `< 1/4` failure fraction over all sorted-`2^i`-run states when
   `0.00031 * B_min > P * I + ln (4 * max 1 q)`.
-/

@[expose] public section

namespace ReserveLiftAuxLane

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow ReserveLiftOpenMean
open PolarSweepConc PolarSweepProdConc PolarSweepLaneRound
open ReserveLiftHoeffding ReserveLiftOpeningProb ReserveLiftOpeningWords ReserveLiftOpeningExpect
open ReserveLiftAuxLaneProb

/-! ### Section 1: Multi-Round Auxiliary Lane Choices & Structural Bounds -/

def auxBound (B0 : Rat) (t : Nat) : Rat :=
  B0 * (613 / 1000 : Rat) ^ t

def auxWidths (B0 : Rat) : Nat → List Nat
  | 0 => []
  | q + 1 => ratCeilNat (4 * B0 / 5) :: auxWidths ((613 / 1000 : Rat) * B0) q

def auxLaneChoices (P : Nat) : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | w :: ws => (allFinMaps P w).flatMap fun c =>
      (auxLaneChoices P ws).map fun net => laneRoundNet P w c ++ net

theorem auxWidths_length (B0 : Rat) (q : Nat) : (auxWidths B0 q).length = q := by
  induction q generalizing B0 with
  | zero => rfl
  | succ k ih => simp [auxWidths, ih]

theorem auxBound_succ (B0 : Rat) (t : Nat) :
    auxBound ((613 / 1000 : Rat) * B0) t = auxBound B0 (t + 1) := by
  unfold auxBound; rw [Rat.pow_succ]; grind

theorem auxBound_antitone {B0 : Rat} (hB0 : 0 ≤ B0) {a b : Nat} (hab : a ≤ b) :
    auxBound B0 b ≤ auxBound B0 a := by
  have hstep : ∀ k : Nat, auxBound B0 (k + 1) ≤ auxBound B0 k := fun k => by
    unfold auxBound; rw [Rat.pow_succ]
    have hnn : 0 ≤ B0 * (613 / 1000 : Rat) ^ k := rat_mul_nonneg hB0 (rat_pow_nonneg (by grind) k)
    have hmul := Rat.mul_le_mul_of_nonneg_left (show (613 / 1000 : Rat) ≤ 1 by grind) hnn; grind
  suffices ∀ d, auxBound B0 (a + d) ≤ auxBound B0 a by have := this (b - a); rwa [Nat.add_sub_of_le hab] at this
  intro d; induction d with
  | zero => exact Rat.le_refl
  | succ t ih => exact Rat.le_trans (hstep (a + t)) ih

theorem auxLaneChoices_length_cons (P w : Nat) (ws : List Nat) :
    (auxLaneChoices P (w :: ws)).length = (allFinMaps P w).length * (auxLaneChoices P ws).length := by
  change ((allFinMaps P w).flatMap fun c => (auxLaneChoices P ws).map fun net => laneRoundNet P w c ++ net).length = _
  rw [List.length_flatMap]
  have hmap : ((allFinMaps P w).map fun c => ((auxLaneChoices P ws).map fun net => laneRoundNet P w c ++ net).length) =
      List.replicate (allFinMaps P w).length (auxLaneChoices P ws).length := by
    apply List.ext_getElem <;> simp
  have hrep : ∀ a b : Nat, (List.replicate a b).sum = a * b := fun a b => by
    induction a with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega
  rw [hmap, hrep]

theorem auxLaneChoices_length_pos {P : Nat} {ws : List Nat} (hws : ∀ w ∈ ws, 0 < w) :
    0 < (auxLaneChoices P ws).length := by
  induction ws with
  | nil => simp [auxLaneChoices]
  | cons w rest ih =>
    rw [auxLaneChoices_length_cons]
    exact Nat.mul_pos (by rw [allFinMaps_length]; exact Nat.pow_pos (hws w (List.Mem.head _)))
      (ih (fun w' hw' => hws w' (List.Mem.tail _ hw')))

theorem auxWidths_pos {B0 B_min : Rat} {q : Nat} (hmin : 10000 ≤ B_min)
    (hge : ∀ t, t < q → B_min ≤ auxBound B0 t) :
    ∀ w ∈ auxWidths B0 q, 0 < w := by
  induction q generalizing B0 with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro w hw; unfold auxWidths at hw; cases hw with
    | head =>
      have hB0 : 10000 ≤ B0 := by have := hge 0 (Nat.succ_pos k); unfold auxBound at this; rw [Rat.pow_zero] at this; grind
      have := auxWidth_ge2 hB0; omega
    | tail _ hmem =>
      exact ih (fun t ht => by rw [auxBound_succ]; exact hge (t + 1) (by omega)) w hmem

theorem auxLaneChoices_valid {P : Nat} {ws : List Nat} {net : List (Nat × Nat)}
    (hnet : net ∈ auxLaneChoices P ws) :
    (∀ e ∈ net, e.1 < e.2 ∧ e.2 < P) ∧ net.length ≤ 2 * ws.length * P := by
  induction ws generalizing net with
  | nil =>
    simp only [auxLaneChoices, List.mem_singleton] at hnet; subst hnet
    exact ⟨fun _ h => by simp at h, by simp⟩
  | cons w rest ih =>
    unfold auxLaneChoices at hnet; rw [List.mem_flatMap] at hnet
    rcases hnet with ⟨c, _, hmap⟩; rw [List.mem_map] at hmap; rcases hmap with ⟨net', hnet', rfl⟩
    have ⟨hval', hlen'⟩ := ih hnet'
    refine ⟨fun e he => ?_, ?_⟩
    · rw [List.mem_append] at he; rcases he with h1 | h2
      · exact laneRoundNet_valid P w c e h1
      · exact hval' e h2
    · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have := laneRoundNet_length P w c; omega

/-! ### Section 2: Conditioning Induction Across `q` Auxiliary Rounds -/

theorem auxLanes_word_bad_le_alpha {P q : Nat} {B0 B_min α : Rat}
    (hmin : 10000 ≤ B_min) (hge : ∀ t, t < q → B_min ≤ auxBound B0 t)
    (hα : 0 < α) (hα_ln : QReal.ofRat (-((31 / 100000 : Rat) * B_min)) ≤ ln α)
    (v : Nat → Bool) (hv : (cutError P v : Rat) < B0) :
    let choices := auxLaneChoices P (auxWidths B0 q)
    (choices.countP (fun net => decide (auxBound B0 q ≤ (cutError P (applyCEs net v) : Rat))) : Rat) /
      (choices.length : Rat) ≤ (q : Rat) * α := by
  induction q generalizing B0 v with
  | zero =>
    intro choices
    have hch : choices = [[]] := rfl
    have hnot : ¬(auxBound B0 0 ≤ (cutError P v : Rat)) := by unfold auxBound; rw [Rat.pow_zero]; grind
    rw [hch]; simp only [List.countP_cons, List.countP_nil, List.length_cons, List.length_nil]
    change ((0 + if decide (auxBound B0 0 ≤ (cutError P v : Rat)) then 1 else 0 : Nat) : Rat) / ((1 : Nat) : Rat) ≤ ((0 : Nat) : Rat) * α
    rw [decide_eq_false hnot]; simp; grind
  | succ k ih =>
    intro choices
    have hB0_ge : B_min ≤ B0 := by have := hge 0 (Nat.succ_pos k); unfold auxBound at this; rw [Rat.pow_zero] at this; grind
    have hB0 : 10000 ≤ B0 := by grind
    let w := ratCeilNat (4 * B0 / 5)
    have hw_pos : 0 < w := by have := auxWidth_ge2 hB0; omega
    let B1 := (613 / 1000 : Rat) * B0
    have hge1 : ∀ t, t < k → B_min ≤ auxBound B1 t := fun t ht => by dsimp only [B1]; rw [auxBound_succ]; exact hge (t + 1) (by omega)
    let restCh := auxLaneChoices P (auxWidths B1 k)
    have hrest_pos : 0 < restCh.length := auxLaneChoices_length_pos (auxWidths_pos hmin hge1)
    have hrest_r : (0 : Rat) < (restCh.length : Rat) := rat_natCast_pos hrest_pos
    have hfm_pos : 0 < (allFinMaps P w).length := by rw [allFinMaps_length]; exact Nat.pow_pos hw_pos
    have hfm_r : (0 : Rat) < ((allFinMaps P w).length : Rat) := rat_natCast_pos hfm_pos
    have hlen_eq : choices.length = (allFinMaps P w).length * restCh.length := auxLaneChoices_length_cons P w (auxWidths B1 k)
    have hch_r : (0 : Rat) < (choices.length : Rat) := by rw [hlen_eq, Rat.natCast_mul]; exact rat_mul_pos hfm_r hrest_r
    have hcnt_split : (choices.countP (fun net => decide (auxBound B0 (k + 1) ≤ (cutError P (applyCEs net v) : Rat))) : Rat) =
        sumListRat (fun c => (restCh.countP (fun net => decide (auxBound B1 k ≤ (cutError P (applyCEs net (applyCEs (laneRoundNet P w c) v)) : Rat))) : Rat))
          (allFinMaps P w) := by
      rw [← sumListRat_ind_eq_countP]
      change sumListRat _ ((allFinMaps P w).flatMap fun c => restCh.map fun net => laneRoundNet P w c ++ net) = _
      rw [sumListRat_flatMap]
      refine sumListRat_congr fun c _ => ?_
      rw [sumListRat_map, ← sumListRat_ind_eq_countP]
      refine sumListRat_congr fun net _ => ?_
      rw [applyCEs_append, ← auxBound_succ]
    have hper_c : ∀ c ∈ allFinMaps P w,
        (restCh.countP (fun net => decide (auxBound B1 k ≤ (cutError P (applyCEs net (applyCEs (laneRoundNet P w c) v)) : Rat))) : Rat) ≤
        ((if decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) then (1 : Rat) else 0) + (k : Rat) * α) * (restCh.length : Rat) := fun c _ => by
      by_cases hbad1 : B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)
      · simp only [decide_eq_true hbad1, ↓reduceIte]
        have hle1 : (restCh.countP (fun net => decide (auxBound B1 k ≤ (cutError P (applyCEs net (applyCEs (laneRoundNet P w c) v)) : Rat))) : Rat) ≤ (restCh.length : Rat) :=
          Rat.natCast_le_natCast.mpr List.countP_le_length
        have hka : 0 ≤ (k : Rat) * α := rat_mul_nonneg (rat_natCast_nonneg k) (by grind)
        have := rat_mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ 1 + (k : Rat) * α by grind) (by grind : 0 ≤ (restCh.length : Rat)); grind
      · simp only [decide_eq_false hbad1, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
        have hih := ih hge1 (applyCEs (laneRoundNet P w c) v) (by grind)
        exact (rat_div_le_iff hrest_r).mp hih
    have hstep1 : ((allFinMaps P w).countP (fun c => decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat))) : Rat) /
        ((allFinMaps P w).length : Rat) ≤ α := by
      by_cases h0 : (allFinMaps P w).countP (fun c => decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat))) = 0
      · rw [h0, show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / ((allFinMaps P w).length : Rat) = 0 by rw [Rat.div_def]; grind]; grind
      · have hpos1 : 0 < (allFinMaps P w).countP (fun c => decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat))) := Nat.pos_of_ne_zero h0
        have hln1 := auxLane_single_bad_le hB0 v hv hpos1
        have hln2 : QReal.ofRat (-((31 / 100000 : Rat) * B0)) ≤ ln α :=
          QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind)) hα_ln
        exact le_of_ln_le (rat_div_pos (rat_natCast_pos hpos1) hfm_r) hα (QReal.le_trans hln1 hln2)
    rw [hcnt_split, rat_div_le_iff hch_r, hlen_eq, Rat.natCast_mul]
    have hsum_le := sumListRat_mono hper_c
    have hrhs : sumListRat (fun c => ((if decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) then (1 : Rat) else 0) + (k : Rat) * α) * (restCh.length : Rat)) (allFinMaps P w) =
        (((allFinMaps P w).countP (fun c => decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat))) : Rat) +
          ((allFinMaps P w).length : Rat) * ((k : Rat) * α)) * (restCh.length : Rat) := by
      have hmul_r : sumListRat (fun c => ((if decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) then (1 : Rat) else 0) + (k : Rat) * α) * (restCh.length : Rat)) (allFinMaps P w) =
          (restCh.length : Rat) * sumListRat (fun c => (if decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) then (1 : Rat) else 0) + (k : Rat) * α) (allFinMaps P w) := by
        rw [← sumListRat_smul]; exact sumListRat_congr fun _ _ => by grind
      rw [hmul_r, sumListRat_add, sumListRat_ind_eq_countP, sumListRat_const]; grind
    rw [hrhs] at hsum_le
    have h1 := (rat_div_le_iff hfm_r).mp hstep1
    have h2 : ((allFinMaps P w).countP (fun c => decide (B1 ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat))) : Rat) +
        ((allFinMaps P w).length : Rat) * ((k : Rat) * α) ≤ (((k + 1 : Nat) : Rat) * α) * ((allFinMaps P w).length : Rat) := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
    have h3 := rat_mul_le_mul_of_nonneg_right h2 (by grind : 0 ≤ (restCh.length : Rat))
    refine Rat.le_trans hsum_le ?_; grind

/-! ### Section 3: Family Union Bound & Chain Concentration Theorem (`< 1/4`) -/

theorem auxLanes_family_bad_ln_le {P q : Nat} (hq : 0 < q) {B0 B_min : Rat}
    (hmin : 10000 ≤ B_min) (hge : ∀ t, t < q → B_min ≤ auxBound B0 t)
    (F : List (Nat → Bool)) (hF : ∀ v ∈ F, (cutError P v : Rat) < B0) :
    let choices := auxLaneChoices P (auxWidths B0 q)
    let badAll := choices.countP fun net => F.any fun v => decide (auxBound B0 q ≤ (cutError P (applyCEs net v) : Rat))
    0 < badAll →
    ln ((badAll : Rat) / (choices.length : Rat)) ≤
      ln (F.length : Rat) + ln (q : Rat) - QReal.ofRat ((31 / 100000 : Rat) * B_min) := by
  intro choices badAll hbad
  have hch_pos : 0 < choices.length := auxLaneChoices_length_pos (auxWidths_pos hmin hge)
  have hch_r : (0 : Rat) < (choices.length : Rat) := rat_natCast_pos hch_pos
  have hF_pos : 0 < F.length := by
    cases F with
    | nil => dsimp only [badAll] at hbad; simp only [List.any_nil, List.countP_false, Function.const] at hbad; omega
    | cons _ _ => exact Nat.succ_pos _
  have hF_r : (0 : Rat) < (F.length : Rat) := rat_natCast_pos hF_pos
  have hq_r : (0 : Rat) < (q : Rat) := rat_natCast_pos hq
  have hfrac_pos : 0 < (badAll : Rat) / (choices.length : Rat) := rat_div_pos (rat_natCast_pos hbad) hch_r
  refine ReserveLiftAnalytic.qreal_le_of_forall_pos fun ε hε => ?_
  obtain ⟨α, hα, hα_lo, hα_hi⟩ := exists_rat_ln_between (C := (31 / 100000 : Rat) * B_min) (by grind) hε
  have hunion : (badAll : Rat) / (choices.length : Rat) ≤ (F.length : Rat) * ((q : Rat) * α) := by
    have hstep := countP_any_le_sum choices F (fun net v => decide (auxBound B0 q ≤ (cutError P (applyCEs net v) : Rat)))
    refine Rat.le_trans (rat_div_le_div_of_pos_right hstep hch_r) ?_
    rw [rat_div_le_iff hch_r, Rat.mul_assoc, ← sumListRat_const (((q : Rat) * α) * (choices.length : Rat)) F]
    refine sumListRat_mono fun v hv => (rat_div_le_iff hch_r).mp (auxLanes_word_bad_le_alpha hmin hge hα hα_lo v (hF v hv))
  have hln := ln_mono hfrac_pos hunion
  rw [ln_mul hF_r (rat_mul_pos hq_r hα), ln_mul hq_r hα] at hln
  refine QReal.le_trans hln ?_
  have hadd := QReal.add_le_add (QReal.le_refl (ln (F.length : Rat) + ln (q : Rat))) hα_hi
  rw [QReal.add_assoc, QReal.ofRat_add, QReal.ofRat_neg] at hadd
  have hrew : ln (F.length : Rat) + ln (q : Rat) + (-QReal.ofRat ((31 / 100000 : Rat) * B_min) + QReal.ofRat ε) =
      ln (F.length : Rat) + ln (q : Rat) - QReal.ofRat ((31 / 100000 : Rat) * B_min) + QReal.ofRat ε := by
    rw [QReal.sub_eq_add_neg]; ac_rfl
  rwa [hrew] at hadd

private theorem isSortedRuns_of_mem_sortedRunWords {numRuns rLen : Nat} {w : Fin (numRuns * rLen) → Bool}
    (hw : w ∈ sortedRunWords numRuns rLen) :
    isSortedRuns numRuns rLen (fun k => if h : k < numRuns * rLen then w ⟨k, h⟩ else false) := by
  induction numRuns with
  | zero => intro b hb; omega
  | succ r ihr =>
    unfold sortedRunWords at hw; rw [List.mem_flatMap] at hw
    rcases hw with ⟨pref, hpref, hmap⟩; rw [List.mem_map] at hmap; rcases hmap with ⟨z, _, rfl⟩
    intro b hb x y hxy hy hx
    by_cases hbr : b < r
    · have hlt1 : b * rLen + x < r * rLen := by have h1 : (b + 1) * rLen ≤ r * rLen := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hlt2 : b * rLen + y < r * rLen := by have h1 : (b + 1) * rLen ≤ r * rLen := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hlt1' : b * rLen + x < (r + 1) * rLen := by rw [Nat.succ_mul]; omega
      have hlt2' : b * rLen + y < (r + 1) * rLen := by rw [Nat.succ_mul]; omega
      simp only [hlt1', hlt2', hlt1, hlt2, ↓reduceDIte] at hx ⊢
      simpa [hlt2] using ihr hpref b hbr x y hxy hy (by simpa [hlt1] using hx)
    · have hbeq : b = r := by omega
      subst hbeq
      have hlt1' : b * rLen + x < (b + 1) * rLen := by rw [Nat.succ_mul]; omega
      have hlt2' : b * rLen + y < (b + 1) * rLen := by rw [Nat.succ_mul]; omega
      simp only [hlt1', hlt2', show ¬(b * rLen + x < b * rLen) by omega, show ¬(b * rLen + y < b * rLen) by omega,
        Nat.add_sub_cancel_left, ↓reduceDIte, decide_eq_true_eq] at hx ⊢; omega

theorem auxLanes_chain_bad_le {numRuns i q : Nat} {B0 B_min : Rat}
    (hmin : 10000 ≤ B_min) (hge : ∀ t, t < q → B_min ≤ auxBound B0 t)
    (prep : (Nat → Bool) → (Nat → Bool))
    (hprep_loc : ∀ v : Nat → Bool, prep (fun k => if k < numRuns * 2 ^ i then v k else false) = prep v)
    (hprep_err : ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v → (cutError (numRuns * 2 ^ i) (prep v) : Rat) < B0)
    (hcond : ¬ (QReal.ofRat ((31 / 100000 : Rat) * B_min) ≤
      ((numRuns * 2 ^ i : Nat) : Rat) • runEntropy i + ln ((4 * max 1 q : Nat) : Rat))) :
    let P := numRuns * 2 ^ i
    let choices := auxLaneChoices P (auxWidths B0 q)
    let badAny : List (Nat × Nat) → Bool := fun net =>
      (sortedRunWords numRuns (2 ^ i)).any fun w =>
        decide (auxBound B0 q ≤ (cutError P (applyCEs net (prep (fun k => if h : k < P then w ⟨k, h⟩ else false))) : Rat))
    (∀ net ∈ choices, (∀ e ∈ net, e.1 < e.2 ∧ e.2 < P) ∧ net.length ≤ 2 * q * P) ∧
    (choices.countP badAny : Rat) / (choices.length : Rat) < 1 / 4 ∧
    ∀ net : List (Nat × Nat), badAny net = false →
      ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v →
        (cutError P (applyCEs net (prep v)) : Rat) < auxBound B0 q := by
  intro P choices badAny
  refine ⟨fun net hnet => by have ⟨h1, h2⟩ := auxLaneChoices_valid hnet; rw [auxWidths_length] at h2; exact ⟨h1, h2⟩, ?_, ?_⟩
  · by_cases hq0 : q = 0
    · subst hq0
      have h0 : choices.countP badAny = 0 := by
        change ([[]] : List (List (Nat × Nat))).countP badAny = 0
        simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
        have hfalse : badAny [] = false := by
          cases hb : badAny []
          · rfl
          · exfalso; rcases List.any_eq_true.mp hb with ⟨w, hw, hdec⟩
            have hce := hprep_err _ (isSortedRuns_of_mem_sortedRunWords hw); have hge0 := decide_eq_true_eq.mp hdec
            simp only [applyCEs, auxBound, Rat.pow_zero, Rat.mul_one] at hge0; grind
        simp [hfalse]
      rw [h0, show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / (choices.length : Rat) = 0 by rw [Rat.div_def]; grind]; grind
    · have hq : 0 < q := Nat.pos_of_ne_zero hq0
      by_cases h0 : choices.countP badAny = 0
      · rw [h0, show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / (choices.length : Rat) = 0 by rw [Rat.div_def]; grind]; grind
      · have hbad_pos : 0 < choices.countP badAny := Nat.pos_of_ne_zero h0
        let F : List (Nat → Bool) := (sortedRunWords numRuns (2 ^ i)).map fun w => prep (fun k => if h : k < P then w ⟨k, h⟩ else false)
        have hF_err : ∀ u ∈ F, (cutError P u : Rat) < B0 := fun u hu => by
          rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩; exact hprep_err _ (isSortedRuns_of_mem_sortedRunWords hw)
        have hbad_eq : choices.countP badAny = choices.countP fun net => F.any fun u => decide (auxBound B0 q ≤ (cutError P (applyCEs net u) : Rat)) := by
          refine List.countP_congr fun net _ => ?_; dsimp only [badAny, F]; rw [List.any_map]; rfl
        have hln := auxLanes_family_bad_ln_le hq hmin hge F hF_err (by rwa [← hbad_eq])
        rw [← hbad_eq, show F.length = (sortedRunWords numRuns (2 ^ i)).length by simp [F], ln_sortedRunWords_length] at hln
        by_cases hlt : (choices.countP badAny : Rat) / (choices.length : Rat) < 1 / 4
        · exact hlt
        · exfalso; apply hcond
          have hq1 := QReal.le_trans (ln_mono (by grind : (0 : Rat) < 1 / 4) (by grind)) hln
          have hln4q : ln ((4 * max 1 q : Nat) : Rat) = ln (4 : Rat) + ln (q : Rat) := by
            rw [Nat.max_eq_right hq, Rat.natCast_mul, show ((4 : Nat) : Rat) = 4 from rfl]; exact ln_mul (by decide) (rat_natCast_pos hq)
          have hln_q : ln (1 / 4 : Rat) = -ln (4 : Rat) := by
            rw [ln_div (by decide) (by decide), ln_one, QReal.sub_eq_add_neg, QReal.zero_add]
          rw [hln_q] at hq1; rw [hln4q]
          have hadd := QReal.add_le_add hq1 (QReal.le_refl (ln (4 : Rat) + QReal.ofRat ((31 / 100000 : Rat) * B_min)))
          have hl : -ln (4 : Rat) + (ln (4 : Rat) + QReal.ofRat ((31 / 100000 : Rat) * B_min)) = QReal.ofRat ((31 / 100000 : Rat) * B_min) := by
            rw [← QReal.add_assoc, QReal.neg_add_cancel, QReal.zero_add]
          have hr : ((P : Rat) • runEntropy i + ln (q : Rat) - QReal.ofRat ((31 / 100000 : Rat) * B_min)) +
              (ln (4 : Rat) + QReal.ofRat ((31 / 100000 : Rat) * B_min)) =
              (P : Rat) • runEntropy i + (ln (4 : Rat) + ln (q : Rat)) := by
            rw [QReal.sub_eq_add_neg]
            have : ((P : Rat) • runEntropy i + ln (q : Rat) + -QReal.ofRat ((31 / 100000 : Rat) * B_min)) +
                (ln (4 : Rat) + QReal.ofRat ((31 / 100000 : Rat) * B_min)) =
                ((P : Rat) • runEntropy i + (ln (4 : Rat) + ln (q : Rat))) +
                (-QReal.ofRat ((31 / 100000 : Rat) * B_min) + QReal.ofRat ((31 / 100000 : Rat) * B_min)) := by ac_rfl
            rw [this, QReal.neg_add_cancel, QReal.add_zero]
          rwa [hl, hr] at hadd
  · intro net hgood v hv
    have hmem := mem_sortedRunWords_of_isSortedRuns hv
    have hnot : decide (auxBound B0 q ≤ (cutError P (applyCEs net (prep (fun k => if k < P then v k else false))) : Rat)) = false := by
      cases hb : decide (auxBound B0 q ≤ (cutError P (applyCEs net (prep (fun k => if k < P then v k else false))) : Rat))
      · rfl
      · exfalso; have htrue : badAny net = true := List.any_eq_true.mpr ⟨fun j => v j.val, hmem, by simpa using hb⟩
        rw [htrue] at hgood; cases hgood
    rw [hprep_loc v] at hnot
    have hge' : ¬(auxBound B0 q ≤ (cutError P (applyCEs net (prep v)) : Rat)) := fun hc => by rw [decide_eq_true hc] at hnot; cases hnot
    grind

end ReserveLiftAuxLane

end
