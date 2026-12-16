module

public import ReserveLiftLaneScale

/-!
# `ReserveLiftLaneStep`: Validated Row Predicate, State Index, and Single-Step Transition Bound

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- `LaneRowValid`, `topRow`, `LaneChainValid`, `LaneTableValid`, `laneTableValid_to_chainValid`
- `stateIdx` classification and its boundary lemmas
- `laneChainBadProb` and nonnegativity / zero-error lemmas
- Pigeonhole maximum helpers and `lane_step_idx_bound`
-/

@[expose] public section

namespace ReserveLiftLaneStep

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly
open ReserveLiftLaneRestrict ReserveLiftLaneComb ReserveLiftLaneEGFBase ReserveLiftLaneEGF
open ReserveLiftLaneScale

/-! ### Row and Table Validity -/

def LaneRowValid (m H : Nat) (oldRow : Array Nat) (w : Nat) (row : Array Nat) : Prop :=
  oldRow.size = m ∧ row.size = m ∧ 0 < w ∧
  (∀ k, k + 1 < m → row[k + 1]! ≤ row[k]!) ∧
  (∀ k, k < m → 0 < row[k]!) ∧
  row[0]! < 6 * w ∧
  (∀ i j, 1 ≤ i → i ≤ m → j < i → oldRow[j]! < row[i - 1]! →
    ∃ a v e_hi : Rat, 0 < a ∧ a ≤ 2 ∧ 0 < v ∧ v < 1 ∧
      QReal.ofRat (a * (row[i - 1]! : Rat) / (w : Rat)) ≤ ln e_hi ∧
      QReal.ofRat ((((i - j) * H : Nat) : Rat) / (m : Rat)) ≤
        PhiRat (w : Rat) (row[i - 1]! : Rat) (oldRow[j]! : Rat) a v e_hi)

def topRow (m T : Nat) : List (Nat × Array Nat) → Array Nat
  | [] => Array.replicate m T
  | (_, row) :: _ => row

def LaneChainValid (m H T max_b1 : Nat) : List (Nat × Array Nat) → Prop
  | [] => True
  | (w, row) :: rest =>
    LaneRowValid m H (topRow m T rest) w row ∧ row[0]! ≤ max_b1 ∧ LaneChainValid m H T max_b1 rest

def LaneTableValidAux (m H max_b1 : Nat) : Array Nat → List (Nat × Array Nat) → Prop
  | _, [] => True
  | oldRow, (w, row) :: rest =>
    LaneRowValid m H oldRow w row ∧ row[0]! ≤ max_b1 ∧ LaneTableValidAux m H max_b1 row rest

def LaneTableValid (m H T max_b1 : Nat) (rows : List (Nat × Array Nat)) : Prop :=
  LaneTableValidAux m H max_b1 (Array.replicate m T) rows

theorem laneTableValid_to_chainValid {m H T max_b1 : Nat} (rows : List (Nat × Array Nat))
    (hv : LaneTableValid m H T max_b1 rows) : LaneChainValid m H T max_b1 rows.reverse := by
  suffices ∀ (acc : List (Nat × Array Nat)) (rem : List (Nat × Array Nat)),
      LaneChainValid m H T max_b1 acc →
      LaneTableValidAux m H max_b1 (topRow m T acc) rem →
      LaneChainValid m H T max_b1 (rem.reverse ++ acc) by
    simpa [List.append_nil] using this [] rows trivial hv
  intro acc rem; induction rem generalizing acc with
  | nil => intro h _; simpa using h
  | cons p rs ih =>
    intro hacc hrem; rcases p with ⟨w, row⟩; obtain ⟨hrow, hb1, hrs⟩ := hrem
    have := ih ((w, row) :: acc) ⟨hrow, hb1, hacc⟩ hrs
    simpa [List.reverse_cons, List.append_assoc] using this

theorem row_le_head {m : Nat} {row : Array Nat}
    (hdec : ∀ k, k + 1 < m → row[k + 1]! ≤ row[k]!) : ∀ k, k < m → row[k]! ≤ row[0]! := by
  intro k; induction k with
  | zero => intro _; exact Nat.le_refl _
  | succ j ih => intro hj; exact Nat.le_trans (hdec j hj) (ih (by omega))

theorem topRow_pos {m H T max_b1 : Nat} (hT : 0 < T) :
    ∀ (execRows : List (Nat × Array Nat)), LaneChainValid m H T max_b1 execRows →
      ∀ k, k < m → 0 < (topRow m T execRows)[k]!
  | [], _, k, hk => by
    simp only [topRow, getElem!_pos (Array.replicate m T) k (by rw [Array.size_replicate]; exact hk),
      Array.getElem_replicate]; exact hT
  | (_, _) :: _, hval, k, hk => hval.1.2.2.2.2.1 k hk

/-! ### State Index Classification and Chain Bad Probability -/

def stateIdxAux (σ : Rat) (row : Array Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (x : Rat) < σ * (row[k]! : Rat) then k + 1 else stateIdxAux σ row x k

def stateIdx (m : Nat) (σ : Rat) (row : Array Nat) (x : Nat) : Nat :=
  stateIdxAux σ row x m

theorem stateIdx_le (m : Nat) (σ : Rat) (row : Array Nat) (x : Nat) :
    stateIdx m σ row x ≤ m := by
  unfold stateIdx; induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih => unfold stateIdxAux; split <;> omega

theorem stateIdx_pos_lt (m : Nat) (σ : Rat) (row : Array Nat) (x : Nat)
    (hpos : 1 ≤ stateIdx m σ row x) :
    (x : Rat) < σ * (row[stateIdx m σ row x - 1]! : Rat) := by
  unfold stateIdx at hpos ⊢; induction m with
  | zero => simp [stateIdxAux] at hpos
  | succ k ih =>
    unfold stateIdxAux at hpos ⊢
    by_cases hlt : (x : Rat) < σ * (row[k]! : Rat)
    · simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
    · simp only [hlt, ↓reduceIte] at hpos ⊢; exact ih hpos

theorem stateIdx_lt_ge (m : Nat) (σ : Rat) (row : Array Nat) (x : Nat)
    (hlt : stateIdx m σ row x < m) :
    σ * (row[stateIdx m σ row x]! : Rat) ≤ (x : Rat) := by
  unfold stateIdx at hlt ⊢; induction m with
  | zero => omega
  | succ k ih =>
    unfold stateIdxAux at hlt ⊢
    by_cases h : (x : Rat) < σ * (row[k]! : Rat)
    · simp only [h, ↓reduceIte] at hlt; omega
    · simp only [h, ↓reduceIte] at hlt ⊢
      by_cases heq : stateIdxAux σ row x k = k
      · rw [heq]; grind
      · have hle := stateIdx_le k σ row x; unfold stateIdx at hle; exact ih (by omega)

theorem stateIdx_eq_m_of_lt {m : Nat} (hm : 0 < m) (σ : Rat) (row : Array Nat) (x : Nat)
    (hlt : (x : Rat) < σ * (row[m - 1]! : Rat)) : stateIdx m σ row x = m := by
  cases m with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel] at hlt; simp only [stateIdx, stateIdxAux, hlt, ↓reduceIte]

theorem stateIdx_eq_zero_of_ge (m T : Nat) (σ : Rat) (x : Nat)
    (hge : σ * (T : Rat) ≤ (x : Rat)) : stateIdx m σ (Array.replicate m T) x = 0 := by
  suffices ∀ k, k ≤ m → stateIdxAux σ (Array.replicate m T) x k = 0 from this m (Nat.le_refl m)
  intro k; induction k with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj; unfold stateIdxAux
    have hget : (Array.replicate m T)[j]! = T := by
      rw [getElem!_pos (Array.replicate m T) j (by rw [Array.size_replicate]; omega), Array.getElem_replicate]
    rw [hget]; simp only [show ¬((x : Rat) < σ * (T : Rat)) by grind, ↓reduceIte]; exact ih (by omega)

def laneChainBadProb (P : Nat) (σ : Rat) (T : Nat) : List (Nat × Array Nat) → (Nat → Bool) → Rat
  | [], u => if σ * (T : Rat) ≤ (cutError P u : Rat) then 1 else 0
  | (w, _) :: rest, u =>
    let W := ceilRat (σ * (w : Rat))
    sumListRat (fun c => laneChainBadProb P σ T rest (applyCEs (laneRoundNet P W c) u)) (allFinMaps P W) /
      ((allFinMaps P W).length : Rat)

theorem laneChainBadProb_nonneg (P : Nat) {σ : Rat} (hσ : 0 < σ) (T : Nat) :
    ∀ (execRows : List (Nat × Array Nat)) (u : Nat → Bool),
      (∀ p ∈ execRows, 0 < p.1) → 0 ≤ laneChainBadProb P σ T execRows u
  | [], u, _ => by unfold laneChainBadProb; split <;> grind
  | (w, _) :: rest, u, hw => by
    unfold laneChainBadProb
    have hW1 : 1 ≤ ceilRat (σ * (w : Rat)) := (ceilRat_spec (rat_mul_pos hσ (rat_natCast_pos (hw (w, _) (List.Mem.head _))))).1
    have hLpos : (0 : Rat) < ((allFinMaps P (ceilRat (σ * (w : Rat)))).length : Rat) :=
      rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos (by omega))
    refine rat_div_nonneg ?_ hLpos
    rw [← show sumListRat (fun _ => (0 : Rat)) (allFinMaps P (ceilRat (σ * (w : Rat)))) = 0 by rw [sumListRat_const]; grind]
    exact sumListRat_mono fun c _ => laneChainBadProb_nonneg P hσ T rest _ fun p hp => hw p (List.Mem.tail _ hp)

theorem laneChainBadProb_zero_of_cutError_zero (P : Nat) {σ : Rat} (hσ : 0 < σ) {T : Nat} (hT : 0 < T) :
    ∀ (execRows : List (Nat × Array Nat)) (u : Nat → Bool),
      cutError P u = 0 → laneChainBadProb P σ T execRows u = 0
  | [], u, hu => by
    unfold laneChainBadProb; rw [hu]
    have : (0 : Rat) < σ * (T : Rat) := rat_mul_pos hσ (rat_natCast_pos hT)
    simp only [show ((0 : Nat) : Rat) = 0 from rfl, show ¬(σ * (T : Rat) ≤ 0) by grind, ↓reduceIte]
  | (w, _) :: rest, u, hu => by
    unfold laneChainBadProb; dsimp only
    have hcon : ∀ c : Fin P → Fin (ceilRat (σ * (w : Rat))),
        laneChainBadProb P σ T rest (applyCEs (laneRoundNet P (ceilRat (σ * (w : Rat))) c) u) = 0 := fun c => by
      have hle := cutError_applyCEs_le (laneRoundNet_valid P (ceilRat (σ * (w : Rat))) c) u
      exact laneChainBadProb_zero_of_cutError_zero P hσ hT rest _ (by omega)
    rw [sumListRat_congr (g := fun _ => (0 : Rat)) fun c _ => hcon c, sumListRat_const, Rat.mul_zero, Rat.div_def, Rat.zero_mul]

/-! ### Pigeonhole Maximum and Single-Step Transition Bound -/

theorem exists_max_sumRange (n : Nat) (g : Nat → Rat) (hnn : ∀ k, k < n → 0 ≤ g k)
    (hpos : 0 < sumRange n g) : ∃ l, l < n ∧ 0 < g l ∧ sumRange n g ≤ (n : Rat) * g l := by
  have hex : ∀ m : Nat, 0 < m → (∀ k, k < m → 0 ≤ g k) → ∃ l, l < m ∧ ∀ k, k < m → g k ≤ g l := fun m => by
    induction m with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr
      by_cases hr0 : r = 0
      · subst hr0; exact ⟨0, by omega, fun k hk => by rw [show k = 0 by omega]; exact Rat.le_refl⟩
      · obtain ⟨l, hl, hmax⟩ := ih (by omega) fun k hk => hr k (by omega)
        by_cases hgl : g r ≤ g l
        · refine ⟨l, by omega, fun k hk => ?_⟩
          by_cases hkr : k = r
          · subst hkr; exact hgl
          · exact hmax k (by omega)
        · refine ⟨r, by omega, fun k hk => ?_⟩
          by_cases hkr : k = r
          · subst hkr; exact Rat.le_refl
          · have := hmax k (by omega); grind
  have hn : 0 < n := by cases n with | zero => simp [sumRange] at hpos | succ _ => omega
  obtain ⟨l, hl, hmax⟩ := hex n hn hnn
  have hle : sumRange n g ≤ (n : Rat) * g l := by
    rw [← sumRange_const n (g l)]; exact sumRange_mono n g _ hmax
  refine ⟨l, hl, ?_, hle⟩
  have : (0 : Rat) < (n : Rat) := rat_natCast_pos hn
  by_cases hgl : 0 < g l; · exact hgl
  · exfalso; have := rat_mul_le_mul_of_nonneg_right (show g l ≤ 0 by grind) (by grind : 0 ≤ (n : Rat))
    rw [Rat.mul_comm] at hle; grind

theorem exists_max_rat_on_list {α : Type} (l : List α) (f : α → Rat) (hl : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.Mem.head _, fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact Rat.le_refl⟩
    | cons b bs =>
      obtain ⟨x, hx, hmax⟩ := ih (List.cons_ne_nil b bs)
      by_cases hax : f a ≤ f x
      · exact ⟨x, List.Mem.tail _ hx, fun y hy => by cases hy with | head => exact hax | tail _ h => exact hmax y h⟩
      · exact ⟨a, List.Mem.head _, fun y hy => by cases hy with | head => exact Rat.le_refl | tail _ h => have := hmax y h; grind⟩

theorem sumListRat_filter_eq {α : Type} (L : List α) (p : α → Bool) (f : α → Rat) :
    sumListRat (fun c => if p c then f c else 0) L = sumListRat f (L.filter p) := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [sumListRat, List.filter_cons]; cases p a <;> simp [sumListRat, ih, Rat.zero_add]

theorem sumRange_indicator_rat (n : Nat) (idx : Nat) (hidx : idx < n) (v : Rat) :
    sumRange n (fun l => if idx == l then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sumRange]
    by_cases h : idx = k
    · subst h
      have h0 : sumRange idx (fun l => if idx == l then v else 0) = 0 := by
        rw [sumRange_congr idx _ (fun _ => (0 : Rat)) fun l hl => by simp [show idx ≠ l by omega], sumRange_const]; grind
      rw [h0]; simp [Rat.zero_add]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
      exact ih (by omega)

private theorem lane_step_drop_rearr {m H i l : Nat} (hli : l < i) (σ : Rat) (A B : QReal)
    (h : A ≤ B - QReal.ofRat (σ * ((((i - l) * H : Nat) : Rat) / (m : Rat))) + QReal.ofRat 24) :
    A + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) ≤
      QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + B + QReal.ofRat 24 := by
  have hsub_eq : σ * ((((i - l) * H : Nat) : Rat) / (m : Rat)) =
      σ * ((i * H : Nat) : Rat) / (m : Rat) - σ * ((l * H : Nat) : Rat) / (m : Rat) := by
    have hnat : (i - l) * H + l * H = i * H := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hrat := congrArg (fun k : Nat => (k : Rat)) hnat; rw [Rat.natCast_add] at hrat
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [hsub_eq, QReal.ofRat_sub] at h
  have hadd := QReal.add_le_add h (QReal.le_refl (QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat))))
  have hrhs_eq : B - (QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) - QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat))) +
      QReal.ofRat 24 + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) =
      QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + B + QReal.ofRat 24 := by
    simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]
    have hc : -QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) = 0 :=
      QReal.neg_add_cancel _
    have hre : B + (-QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) + QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat))) +
        QReal.ofRat 24 + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) =
        (QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) + B + QReal.ofRat 24) +
        (-QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat))) := by ac_rfl
    rw [hre, hc, QReal.add_zero]
  rwa [hrhs_eq] at hadd

theorem lane_step_idx_bound {P m H w max_b1 : Nat} (hP : 1 ≤ P) (hm : 0 < m)
    {oldRow row : Array Nat} {σ : Rat} (hσ : 0 < σ)
    (hrow : LaneRowValid m H oldRow w row) (hb1 : row[0]! ≤ max_b1)
    (hscale : 1 ≤ 8 * σ * (max_b1 : Rat))
    (hold_pos : ∀ k, k < m → 0 < oldRow[k]!)
    (u : Nat → Bool) {l : Nat} (hl : l ≤ m)
    (hcnt : 0 < (allFinMaps P (ceilRat (σ * (w : Rat)))).countP
      (fun c => stateIdx m σ oldRow (cutError P (applyCEs (laneRoundNet P (ceilRat (σ * (w : Rat))) c) u)) == l)) :
    let i := stateIdx m σ row (cutError P u)
    let W := ceilRat (σ * (w : Rat))
    let cnt := (allFinMaps P W).countP (fun c => stateIdx m σ oldRow (cutError P (applyCEs (laneRoundNet P W c) u)) == l)
    ln ((cnt : Rat) / ((allFinMaps P W).length : Rat)) + QReal.ofRat (σ * ((i * H : Nat) : Rat) / (m : Rat)) ≤
      QReal.ofRat (σ * ((l * H : Nat) : Rat) / (m : Rat)) +
        ln (8 * σ * (max_b1 : Rat)) + QReal.ofRat 24 := by
  intro i W cnt
  have hW_spec := ceilRat_spec (rat_mul_pos hσ (rat_natCast_pos hrow.2.2.1))
  have hLlen : ((allFinMaps P W).length : Rat) = (W : Rat) ^ P := by rw [allFinMaps_length, Rat.natCast_pow]
  have hLpos : (0 : Rat) < ((allFinMaps P W).length : Rat) :=
    rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos (by omega))
  by_cases hli : i ≤ l
  · have hcnt_le : (cnt : Rat) / ((allFinMaps P W).length : Rat) ≤ 1 := by
      rw [rat_div_le_iff hLpos, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr List.countP_le_length
    have hln_le0 : ln ((cnt : Rat) / ((allFinMaps P W).length : Rat)) ≤ 0 := by
      have := ln_mono (rat_div_pos (rat_natCast_pos hcnt) hLpos) hcnt_le; rwa [ln_one] at this
    have hln8_nn : 0 ≤ ln (8 * σ * (max_b1 : Rat)) := by
      have := ln_mono (by decide : (0 : Rat) < 1) hscale; rwa [ln_one] at this
    have hil_le : σ * ((i * H : Nat) : Rat) / (m : Rat) ≤ σ * ((l * H : Nat) : Rat) / (m : Rat) :=
      rat_div_le_div_of_pos_right (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right H hli)) (by grind))
        (rat_natCast_pos hm)
    have h1 := QReal.add_le_add hln_le0 (QReal.ofRat_le_ofRat.mpr hil_le); rw [QReal.zero_add] at h1
    have h2 := QReal.add_le_add h1 hln8_nn; rw [QReal.add_zero] at h2
    have h3 := QReal.add_le_add h2 (QReal.ofRat_le_ofRat.mpr (by decide : (0 : Rat) ≤ 24))
    rwa [show QReal.ofRat 0 = 0 from rfl, QReal.add_zero] at h3
  · have hi_ge1 : 1 ≤ i := by omega
    have hi_le : i ≤ m := stateIdx_le m σ row (cutError P u)
    have hlt_u : (cutError P u : Rat) < σ * (row[i - 1]! : Rat) := stateIdx_pos_lt m σ row (cutError P u) hi_ge1
    have hcnt_le_bad : cnt ≤ laneBadMaps P W u (σ * (oldRow[l]! : Rat)) :=
      countP_mono (allFinMaps P W) fun c _ hc => by
        have heq : stateIdx m σ oldRow (cutError P (applyCEs (laneRoundNet P W c) u)) = l := beq_iff_eq.mp hc
        have hge := stateIdx_lt_ge m σ oldRow (cutError P (applyCEs (laneRoundNet P W c) u)) (by omega)
        rw [heq] at hge; exact decide_eq_true hge
    have hbad_pos : 0 < laneBadMaps P W u (σ * (oldRow[l]! : Rat)) := Nat.lt_of_lt_of_le hcnt hcnt_le_bad
    obtain ⟨c0, _, hc0_bad⟩ := List.countP_pos_iff.mp hbad_pos
    have hc0_ge : σ * (oldRow[l]! : Rat) ≤ (cutError P (applyCEs (laneRoundNet P W c0) u) : Rat) := decide_eq_true_eq.mp hc0_bad
    have hc0_le : (cutError P (applyCEs (laneRoundNet P W c0) u) : Rat) ≤ (cutError P u : Rat) :=
      Rat.natCast_le_natCast.mpr (cutError_applyCEs_le (laneRoundNet_valid P W c0) u)
    have hold_lt : oldRow[l]! < row[i - 1]! := by
      have h1 : σ * (oldRow[l]! : Rat) < σ * (row[i - 1]! : Rat) := by grind
      have h2 := Rat.mul_lt_mul_of_pos_left h1 (rat_inv_pos hσ)
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul] at h2
      exact Rat.natCast_lt_natCast.mp h2
    have hx_pos : 1 ≤ cutError P u := by
      have hpos : (0 : Rat) < (cutError P u : Rat) := by have := rat_mul_pos hσ (rat_natCast_pos (hold_pos l (by omega))); grind
      cases hx : cutError P u with | zero => rw [hx] at hpos; simp at hpos | succ _ => omega
    obtain ⟨a, v, e_hi, ha0, ha2, hv0, hv1, he_hi, hphi⟩ := hrow.2.2.2.2.2.2 i l hi_ge1 hi_le (by omega) hold_lt
    have hbi_le_b1 : row[i - 1]! ≤ row[0]! := row_le_head hrow.2.2.2.1 (i - 1) (by omega)
    have hbi_pos : (0 : Rat) < (row[i - 1]! : Rat) := rat_natCast_pos (hrow.2.2.2.2.1 (i - 1) (by omega))
    have hbi_bw : (row[i - 1]! : Rat) ≤ 6 * (w : Rat) := by
      have := Rat.natCast_le_natCast.mpr (show row[i - 1]! ≤ 6 * w by have := hrow.2.2.2.2.2.1; omega)
      rwa [Rat.natCast_mul] at this
    have hseg := lane_pair_scaled_egf_bound hP hrow.2.2.1 hσ u hx_pos hlt_u hbi_pos hbi_bw ha0 ha2 hv0 hv1 he_hi hbad_pos
    have hcnt_ln : ln ((cnt : Rat) / ((allFinMaps P W).length : Rat)) ≤
        ln ((laneBadMaps P W u (σ * (oldRow[l]! : Rat)) : Rat) / (W : Rat) ^ P) := by
      rw [hLlen]; exact ln_mono (rat_div_pos (rat_natCast_pos hcnt) (by rwa [← hLlen]))
        (rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr hcnt_le_bad) (by rwa [← hLlen]))
    have h8_le : ln (8 * σ * (row[i - 1]! : Rat)) ≤ ln (8 * σ * (max_b1 : Rat)) :=
      ln_mono (rat_mul_pos (by grind) hbi_pos)
        (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_trans hbi_le_b1 hb1)) (by grind))
    have hphi_s := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ σ) hphi
    rw [← qreal_ofRat_mul] at hphi_s
    exact lane_step_drop_rearr (by omega) σ _ _
      (QReal.le_trans hcnt_ln (QReal.le_trans hseg (QReal.add_le_add (qreal_sub_le_sub h8_le hphi_s) (QReal.le_refl _))))

end ReserveLiftLaneStep

end
