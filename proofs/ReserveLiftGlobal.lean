module

public import ReserveLiftBaseSort
public import ReserveLiftFinish
public import ReserveLiftOpening
public import ReserveLiftOpeningNet
public import ReserveLiftAuxLane
public import ReserveLiftLaneTable

/-!
# `ReserveLiftGlobal`: Global Reserve-Lift Sorting Network Assembly

Pure core Lean 4.35.0 (zero Mathlib, kernel-checked, standard axioms only).
Wires Tracks 1–3 (`ReserveLiftBaseSort`, `ReserveLiftFinish`, `ReserveLiftOpening`,
`ReserveLiftOpeningNet`, `ReserveLiftAuxLane`, `ReserveLiftLaneTable`) into two headline theorems:
1. `exists_global_sort_padded`: full padded sorting network on `P = m * g = numRuns * 2 ^ i` wires.
2. `exists_global_sort_of_le`: general `N ≤ m * g` sorting network via high-sentinel pruning (`pruneNet`).
-/

@[expose] public section

namespace ReserveLiftGlobal

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweepProb
open ReserveLiftCore ReserveLiftWindow ReserveLiftOpenMean ReserveLiftOpenMeanCert
open ReserveLiftOpeningWords ReserveLiftOpeningNet ReserveLiftOpening
open ReserveLiftAuxLane ReserveLiftLaneTable
open ReserveLiftBaseSort ReserveLiftFinish

/-! ### Section 1: Combinatorial, Permutation, and Run-Sort Helpers -/

private theorem exists_false_of_countP_lt_quarter {α : Type} (L : List α) (p : α → Bool)
    (hlen : 0 < L.length) (hfrac : (L.countP p : Rat) / (L.length : Rat) < 1 / 4) :
    ∃ x ∈ L, p x = false := by
  have hlt : L.countP p < L.length := by
    by_cases h : L.countP p < L.length
    · exact h
    · exfalso
      have hLpos : (0 : Rat) < (L.length : Rat) := rat_natCast_pos hlen
      have hge : (L.length : Rat) ≤ (L.countP p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      have h1 : (1 : Rat) ≤ (L.countP p : Rat) / (L.length : Rat) := by
        have := rat_div_le_div_of_pos_right hge hLpos
        rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)] at this; exact this
      grind
  clear hlen hfrac
  induction L with
  | nil => simp at hlt
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons] at hlt
    cases hpa : p a
    · exact ⟨a, List.Mem.head _, hpa⟩
    · simp only [hpa, ↓reduceIte] at hlt
      obtain ⟨x, hx, hpx⟩ := ih (by omega)
      exact ⟨x, List.Mem.tail _ hx, hpx⟩

private theorem exists_perm_inv {P : Nat} {ψ : Nat → Nat} (hψ : IsPerm P ψ) :
    ∃ φ : Nat → Nat, IsPerm P φ ∧ (∀ j, j < P → φ (ψ j) = j) ∧ (∀ y, y < P → ψ (φ y) = y) := by
  let φ : Nat → Nat := fun y => if h : y < P then Classical.choose (hψ.2.2 y h) else y
  have hspec : ∀ y (hy : y < P), φ y < P ∧ ψ (φ y) = y := fun y hy => by
    simp only [φ, hy, ↓reduceDIte]; exact Classical.choose_spec (hψ.2.2 y hy)
  have hleft : ∀ j, j < P → φ (ψ j) = j := fun j hj =>
    hψ.2.1 _ _ (hspec (ψ j) (hψ.1 j hj)).1 hj (hspec (ψ j) (hψ.1 j hj)).2
  refine ⟨φ, ⟨fun y hy => (hspec y hy).1, fun x y hx hy hxy => ?_, fun j hj => ⟨ψ j, hψ.1 j hj, hleft j hj⟩⟩,
    hleft, fun y hy => (hspec y hy).2⟩
  rw [← (hspec x hx).2, ← (hspec y hy).2, hxy]

private theorem groupSortNet_runs_sorted {numRuns rLen : Nat} {rNet : List (Nat × Nat)}
    (hrNet : IsSortingNet rLen rNet) :
    (∀ e ∈ groupSortNet numRuns rLen rNet, e.1 < e.2 ∧ e.2 < numRuns * rLen) ∧
    (groupSortNet numRuns rLen rNet).length = numRuns * rNet.length ∧
    ∀ w : Nat → Bool, isSortedRuns numRuns rLen (applyCEs (groupSortNet numRuns rLen rNet) w) := by
  refine ⟨fun e he => ?_, groupSortNet_length numRuns rLen rNet, fun w b hb x y hxy hy hx => ?_⟩
  · unfold groupSortNet at he; rw [List.mem_flatMap] at he
    rcases he with ⟨b, hb, he'⟩; rw [List.mem_map] at he'; rcases he' with ⟨e0, he0, rfl⟩
    rw [List.mem_range] at hb; have hv := hrNet.1 e0 he0
    have h1 : (b + 1) * rLen ≤ numRuns * rLen := Nat.mul_le_mul_right rLen (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; exact ⟨by omega, by omega⟩
  · dsimp only at hx ⊢
    rw [applyCEs_groupSortNet hrNet.1 hrNet.2 w hb hy]
    rw [applyCEs_groupSortNet hrNet.1 hrNet.2 w hb (by omega)] at hx
    exact decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp hx) hxy)

private theorem chainValid_w_pos {m H T max_b1 : Nat} :
    ∀ (execRows : List (Nat × Array Nat)), LaneChainValid m H T max_b1 execRows →
      ∀ p ∈ execRows, 0 < p.1
  | [], _, _, hp => by cases hp
  | (_, _) :: rest, hval, p, hp => by
    cases hp with
    | head => exact hval.1.2.2.1
    | tail _ h => exact chainValid_w_pos rest hval.2.2 p h

/-! ### Section 2: Stage Extraction & Network Composition Helpers -/

private theorem exists_good_aux_net {numRuns i m g q : Nat} {B0 B_min : Rat}
    (hP_eq : m * g = numRuns * 2 ^ i) (π : Fin (m * g) → Fin (m * g))
    (hopen_w : ∀ w ∈ sortedRunWords numRuns (2 ^ i),
      (cutError (m * g) (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat) < B0)
    (hopen_sr : ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v →
      (cutError (m * g) (openingApply m g π v) : Rat) < B0)
    (haux_ok : q = 0 ∨ (10000 ≤ B_min ∧ (∀ t, t < q → B_min ≤ auxBound B0 t) ∧
      ¬ (QReal.ofRat ((31 / 100000 : Rat) * B_min) ≤
        ((m * g : Nat) : Rat) • runEntropy i + ln ((4 * max 1 q : Nat) : Rat)))) :
    ∃ auxNet : List (Nat × Nat),
      (∀ e ∈ auxNet, e.1 < e.2 ∧ e.2 < m * g) ∧
      auxNet.length ≤ 2 * q * (m * g) ∧
      ∀ w ∈ sortedRunWords numRuns (2 ^ i),
        (cutError (m * g) (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))) : Rat) <
          auxBound B0 q := by
  rcases haux_ok with rfl | ⟨hmin, hge, hcond⟩
  · refine ⟨[], fun _ h => (by cases h), Nat.zero_le _, fun w hw => ?_⟩
    simpa [applyCEs, auxBound, Rat.pow_zero] using hopen_w w hw
  · have hprep_loc : ∀ v : Nat → Bool,
        openingApply m g π (fun k => if k < numRuns * 2 ^ i then v k else false) = openingApply m g π v := fun v => by
      unfold openingApply; congr 1; funext j
      simp [show (π j).val < numRuns * 2 ^ i by have := (π j).isLt; omega]
    have hprep_err : ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v →
        (cutError (numRuns * 2 ^ i) (openingApply m g π v) : Rat) < B0 := fun v hv => by
      rw [← hP_eq]; exact hopen_sr v hv
    rw [hP_eq] at hcond
    have ⟨hch_val, hch_frac, _⟩ := auxLanes_chain_bad_le hmin hge (openingApply m g π) hprep_loc hprep_err hcond
    have hch_pos : 0 < (auxLaneChoices (numRuns * 2 ^ i) (auxWidths B0 q)).length :=
      auxLaneChoices_length_pos (auxWidths_pos hmin hge)
    obtain ⟨auxNet, hmem, hgood⟩ := exists_false_of_countP_lt_quarter _ _ hch_pos hch_frac
    have ⟨hval, hlen⟩ := hch_val auxNet hmem
    refine ⟨auxNet, by simpa [hP_eq] using hval, by simpa [hP_eq] using hlen, fun w hw => ?_⟩
    have hnot : decide (auxBound B0 q ≤ (cutError (numRuns * 2 ^ i)
        (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))) : Rat)) = false := by
      cases hb : decide (auxBound B0 q ≤ (cutError (numRuns * 2 ^ i)
          (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))) : Rat))
      · rfl
      · exfalso
        have ht : ((sortedRunWords numRuns (2 ^ i)).any fun w' =>
            decide (auxBound B0 q ≤ (cutError (numRuns * 2 ^ i)
              (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w' ⟨k, h⟩ else false))) : Rat))) = true :=
          List.any_eq_true.mpr ⟨w, hw, hb⟩
        rw [ht] at hgood; cases hgood
    have hlt : ¬ (auxBound B0 q ≤ (cutError (numRuns * 2 ^ i)
        (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))) : Rat)) :=
      fun hc => by rw [decide_eq_true hc] at hnot; cases hnot
    have hce_eq : cutError (m * g) (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))) =
        cutError (numRuns * 2 ^ i) (applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))) :=
      congrArg (fun n => cutError n _) hP_eq
    rw [hce_eq]; grind

private theorem lane_table_sum_lt_one {numRuns i m g m_tbl H T max_b1 : Nat}
    (hP1 : 1 ≤ m * g) (hP_eq : m * g = numRuns * 2 ^ i) (hm_tbl : 0 < m_tbl) (hT : 0 < T)
    {σ : Rat} (hσ : 0 < σ) (rows : List (Nat × Array Nat))
    (hvalid : LaneTableValid m_tbl H T max_b1 rows)
    (htbl_cond : ¬ (QReal.ofRat (σ * (H : Rat)) - ((m * g : Nat) : Rat) • runEntropy i ≤
      (rows.length : Rat) • (ln ((((m_tbl : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24)))
    (F : List (Nat → Bool)) (hF_len : F.length = (sortedRunWords numRuns (2 ^ i)).length)
    (hF_err : ∀ u ∈ F, (cutError (m * g) u : Rat) < σ * ((topRow m_tbl T rows.reverse)[m_tbl - 1]! : Rat)) :
    sumListRat (fun u => laneChainBadProb (m * g) σ T rows.reverse u) F < 1 := by
  by_cases hlt : sumListRat (fun u => laneChainBadProb (m * g) σ T rows.reverse u) F < 1
  · exact hlt
  · exfalso; apply htbl_cond
    have hF_pos : 0 < F.length := by rw [hF_len, sortedRunWords_length]; exact Nat.pow_pos (Nat.succ_pos _)
    have hF_ne : F ≠ [] := fun h => by rw [h, List.length_nil] at hF_pos; omega
    have hF_r : (0 : Rat) < (F.length : Rat) := rat_natCast_pos hF_pos
    obtain ⟨uStar, huStar_mem, huStar_max⟩ := ReserveLiftLaneStep.exists_max_rat_on_list F (fun u => laneChainBadProb (m * g) σ T rows.reverse u) hF_ne
    have hsum_le : sumListRat (fun u => laneChainBadProb (m * g) σ T rows.reverse u) F ≤
        (F.length : Rat) * laneChainBadProb (m * g) σ T rows.reverse uStar := by
      rw [← sumListRat_const (laneChainBadProb (m * g) σ T rows.reverse uStar) F]; exact sumListRat_mono huStar_max
    have h1_le : (1 : Rat) ≤ (F.length : Rat) * laneChainBadProb (m * g) σ T rows.reverse uStar := by grind
    have hbad_pos : 0 < laneChainBadProb (m * g) σ T rows.reverse uStar := by
      by_cases hp : 0 < laneChainBadProb (m * g) σ T rows.reverse uStar
      · exact hp
      · exfalso
        have := Rat.mul_le_mul_of_nonneg_left (show laneChainBadProb (m * g) σ T rows.reverse uStar ≤ 0 by grind) (by grind : (0 : Rat) ≤ (F.length : Rat))
        grind
    have hln1 := ln_mono (by decide : (0 : Rat) < 1) h1_le
    rw [ln_one, ln_mul hF_r hbad_pos, hF_len, ln_sortedRunWords_length, ← hP_eq] at hln1
    have hln2 := lane_table_chain_bad_le hP1 hm_tbl hT hσ rows hvalid uStar (hF_err uStar huStar_mem) hbad_pos
    have h0_le := QReal.le_trans hln1 (QReal.add_le_add (QReal.le_refl _) hln2)
    have hadd := QReal.add_le_add h0_le (QReal.le_refl (QReal.ofRat (σ * (H : Rat)) - ((m * g : Nat) : Rat) • runEntropy i))
    rw [QReal.zero_add] at hadd
    refine QReal.le_trans hadd ?_
    let E := ((m * g : Nat) : Rat) • runEntropy i
    let A := QReal.ofRat (σ * (H : Rat))
    let R := (rows.length : Rat) • (ln ((((m_tbl : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24)
    change (E + (-A + R)) + (A - E) ≤ R
    rw [QReal.sub_eq_add_neg]
    have hre : (E + (-A + R)) + (A + -E) = R + (E + -E) + (-A + A) := by ac_rfl
    rw [hre, QReal.add_neg_cancel, QReal.neg_add_cancel, QReal.add_zero, QReal.add_zero]
    exact QReal.le_refl R

private theorem compose_full_sorting_net {numRuns i m g : Nat}
    (hm : 0 < m) (hg : 0 < g) (hP_eq : m * g = numRuns * 2 ^ i)
    {rNet sg postNet : List (Nat × Nat)}
    (hrNet : IsSortingNet (2 ^ i) rNet) (hsg : IsSortingNet g sg)
    {π : Fin (m * g) → Fin (m * g)} (hπ : π ∈ perms (m * g))
    (hpost_val : ∀ e ∈ postNet, e.1 < e.2 ∧ e.2 < m * g)
    (hpost_sort : ∀ u0 : Nat → Bool, isSortedRuns numRuns (2 ^ i) u0 →
      IsSorted (m * g) (applyCEs postNet (openingApply m g π u0))) :
    ∃ net : List (Nat × Nat), IsSortingNet (m * g) net ∧
      net.length = numRuns * rNet.length + m * sg.length + postNet.length := by
  let P := m * g
  let runNet := groupSortNet numRuns (2 ^ i) rNet
  have ⟨hrun_val, hrun_len, hrun_sr⟩ := groupSortNet_runs_sorted (numRuns := numRuns) hrNet
  have ⟨hψ, hdir_len, hdir_val, hdir_eq⟩ := opening_compose_post hm hg hsg.1 hsg.2 hπ postNet
    (fun e he => by have := hpost_val e he; exact ⟨by omega, this.2, by omega⟩)
  let πNat : Nat → Nat := fun k => if h : k < P then (π ⟨k, h⟩).val else k
  let ψ : Nat → Nat := fun idx => πNat (transpInv m g idx)
  let dirNet := openingDirNet m g sg π ++ permNet ψ postNet
  let fullDir := runNet ++ dirNet
  have hfull_val : ∀ e ∈ fullDir, e.1 < P ∧ e.2 < P ∧ e.1 ≠ e.2 := fun e he => by
    rw [List.mem_append] at he; rcases he with h1 | h2
    · have := hrun_val e h1; omega
    · exact hdir_val e h2
  obtain ⟨φ, hφ, hφψ, _⟩ := exists_perm_inv hψ
  let sortedDir := permNet φ fullDir
  have hsd_val : ∀ e ∈ sortedDir, e.1 < P ∧ e.2 < P ∧ e.1 ≠ e.2 := fun e he => by
    unfold sortedDir permNet at he; rw [List.mem_map] at he; rcases he with ⟨e0, he0, rfl⟩
    have hv := hfull_val e0 he0
    exact ⟨hφ.1 _ hv.1, hφ.1 _ hv.2.1, fun h => hv.2.2 (hφ.2.1 _ _ hv.1 hv.2.1 h)⟩
  have hsd_err : ∀ v : Nat → Bool, cutError P (applyCEs sortedDir v) ≤ 0 := fun v => by
    rw [Nat.le_zero, cutError_zero_iff_sorted]
    intro a b hab hb ha
    have hstep : ∀ j, j < P → applyCEs sortedDir v j =
        applyCEs postNet (openingApply m g π (applyCEs runNet (fun k => v (φ k)))) j := fun j hj => by
      dsimp only [sortedDir]
      conv => lhs; rw [← hφψ j hj]
      rw [applyCEs_permNet hφ (fun e he => ⟨(hfull_val e he).1, (hfull_val e he).2.1⟩) v (ψ j) (hψ.1 j hj)]
      dsimp only [fullDir]; rw [applyCEs_append]
      exact hdir_eq (applyCEs runNet (fun k => v (φ k))) j hj
    rw [hstep b hb]; rw [hstep a (by omega)] at ha
    exact hpost_sort _ (hrun_sr (fun k => v (φ k))) a b hab hb ha
  have ⟨hstd_len, hstd_val, hstd_err⟩ := opening_compose_std hsd_val hsd_err
  refine ⟨(routeIndexLabels sortedDir).1, ⟨hstd_val, fun v => (cutError_zero_iff_sorted P _).mp (by have := hstd_err v; omega)⟩, ?_⟩
  rw [hstd_len, permNet_length, List.length_append, hrun_len, hdir_len]; omega

/-! ### Section 3: Global Reserve-Lift Headline Theorems -/

theorem exists_global_sort_padded {numRuns i m g C_i C_g q m_tbl H T max_b1 C_fin : Nat}
    (hm : 0 < m) (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64) (hP_eq : m * g = numRuns * 2 ^ i)
    (hm_tbl : 0 < m_tbl) (hT : 0 < T)
    (hrun : ∃ rNet, IsSortingNet (2 ^ i) rNet ∧ rNet.length ≤ C_i)
    (hsg : ∃ sg, IsSortingNet g sg ∧ sg.length ≤ C_g)
    (rows : List (Nat × Array Nat)) (hvalid : LaneTableValid m_tbl H T max_b1 rows)
    {σ δ B0 B_min : Rat} (hσ : 0 < σ) (hδ : 0 < δ) (hB0 : ((m * g : Nat) : Rat) * (muBound g + δ) ≤ B0)
    (haux_ok : q = 0 ∨ (10000 ≤ B_min ∧ (∀ t, t < q → B_min ≤ auxBound B0 t) ∧
      ¬ (QReal.ofRat ((31 / 100000 : Rat) * B_min) ≤
        ((m * g : Nat) : Rat) • runEntropy i + ln ((4 * max 1 q : Nat) : Rat))))
    (haux_to_tbl : auxBound B0 q ≤ σ * ((topRow m_tbl T rows.reverse)[m_tbl - 1]! : Rat))
    (hopen_cond : ¬ (QReal.ofRat (8 * ((m * g : Nat) : Rat) * δ ^ 2) - ((m * g : Nat) : Rat) • runEntropy i ≤
      ln ((4 * (m * g + 1) : Nat) : Rat)))
    (htbl_cond : ¬ (QReal.ofRat (σ * (H : Rat)) - ((m * g : Nat) : Rat) • runEntropy i ≤
      (rows.length : Rat) • (ln ((((m_tbl : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24)))
    (hfin : ∃ finNet, (∀ e ∈ finNet, e.1 < e.2 ∧ e.2 < m * g) ∧ finNet.length ≤ C_fin ∧
      ∀ u, (cutError (m * g) u : Rat) < σ * (T : Rat) → IsSorted (m * g) (applyCEs finNet u)) :
    ∃ net : List (Nat × Nat), IsSortingNet (m * g) net ∧
      net.length ≤ numRuns * C_i + m * C_g + 2 * (q + rows.length) * (m * g) + C_fin := by
  have hgpos : 0 < g := by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
  have hP1 : 1 ≤ m * g := Nat.mul_pos hm hgpos
  obtain ⟨rNet, hrNet, hrNet_len⟩ := hrun
  obtain ⟨sg, hsg_sort, hsg_len⟩ := hsg
  obtain ⟨finNet, hfin_val, hfin_len, hfin_sort⟩ := hfin
  have ⟨_, hopen_frac, hopen_sr0⟩ := opening_bad_frac_lt_quarter_cert hm hg hP_eq hsg_len hδ hopen_cond
  have hperms_pos : 0 < (perms (m * g)).length := by rw [perms_length]; exact fact_pos (m * g)
  obtain ⟨π, hπ_mem, hπ_good⟩ := exists_false_of_countP_lt_quarter _ _ hperms_pos hopen_frac
  have hopen_w : ∀ w ∈ sortedRunWords numRuns (2 ^ i),
      (cutError (m * g) (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat) < B0 := fun w hw => by
    have hnot : decide (((m * g : Nat) : Rat) * (muBound g + δ) ≤ (cutError (m * g) (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat)) = false := by
      cases hb : decide (((m * g : Nat) : Rat) * (muBound g + δ) ≤ (cutError (m * g) (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat))
      · rfl
      · exfalso
        have ht : ((sortedRunWords numRuns (2 ^ i)).any fun w' =>
            decide (((m * g : Nat) : Rat) * (muBound g + δ) ≤ (cutError (m * g)
              (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w' ⟨k, h⟩ else false)) : Rat))) = true :=
          List.any_eq_true.mpr ⟨w, hw, hb⟩
        rw [ht] at hπ_good; cases hπ_good
    have hge : ¬ (((m * g : Nat) : Rat) * (muBound g + δ) ≤ (cutError (m * g) (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat)) :=
      fun hc => by rw [decide_eq_true hc] at hnot; cases hnot
    grind
  have hopen_sr : ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v →
      (cutError (m * g) (openingApply m g π v) : Rat) < B0 := fun v hv => by
    have := hopen_sr0 π hπ_good v hv; grind
  obtain ⟨auxNet, haux_val, haux_len, haux_w⟩ := exists_good_aux_net hP_eq π hopen_w hopen_sr haux_ok
  let F : List (Nat → Bool) := (sortedRunWords numRuns (2 ^ i)).map fun w =>
    applyCEs auxNet (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false))
  have hsum_lt := lane_table_sum_lt_one hP1 hP_eq hm_tbl hT hσ rows hvalid htbl_cond F (List.length_map _) fun u hu => by
    rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩; have := haux_w w hw; grind
  have hw_pos := chainValid_w_pos rows.reverse (ReserveLiftLaneStep.laneTableValid_to_chainValid rows hvalid)
  obtain ⟨tableNet, htbl_val, htbl_len, htbl_err⟩ := exists_lane_chain_net hσ rows.reverse F hw_pos hsum_lt
  let postNet := auxNet ++ tableNet ++ finNet
  have hpost_val : ∀ e ∈ postNet, e.1 < e.2 ∧ e.2 < m * g := fun e he => by
    rw [List.mem_append, List.mem_append] at he
    exact he.elim (fun h12 => h12.elim (haux_val e) (htbl_val e)) (hfin_val e)
  have hpost_sort : ∀ u0 : Nat → Bool, isSortedRuns numRuns (2 ^ i) u0 →
      IsSorted (m * g) (applyCEs postNet (openingApply m g π u0)) := fun u0 hu0 => by
    dsimp only [postNet]; rw [applyCEs_append, applyCEs_append]
    have hmem_F : applyCEs auxNet (openingApply m g π u0) ∈ F := by
      refine List.mem_map.mpr ⟨fun k => u0 k.val, mem_sortedRunWords_of_isSortedRuns hu0, ?_⟩
      congr 1; unfold openingApply; congr 1; funext j
      simp [show (π j).val < numRuns * 2 ^ i by have := (π j).isLt; omega]
    exact hfin_sort _ (htbl_err _ hmem_F)
  obtain ⟨net, hnet_sort, hnet_len⟩ := compose_full_sorting_net hm hgpos hP_eq hrNet hsg_sort hπ_mem hpost_val hpost_sort
  refine ⟨net, hnet_sort, ?_⟩
  rw [hnet_len]; dsimp only [postNet]; rw [List.length_append, List.length_append]
  rw [List.length_reverse] at htbl_len
  have hmul1 : numRuns * rNet.length ≤ numRuns * C_i := Nat.mul_le_mul_left numRuns hrNet_len
  have hmul2 : m * sg.length ≤ m * C_g := Nat.mul_le_mul_left m hsg_len
  have hmul3 : 2 * q * (m * g) + 2 * rows.length * (m * g) = 2 * (q + rows.length) * (m * g) := by
    rw [Nat.mul_add, Nat.add_mul]
  omega

theorem exists_global_sort_of_le {numRuns i m g C_i C_g q m_tbl H T max_b1 C_fin : Nat}
    (hm : 0 < m) (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64) (hP_eq : m * g = numRuns * 2 ^ i)
    (hm_tbl : 0 < m_tbl) (hT : 0 < T)
    (hrun : ∃ rNet, IsSortingNet (2 ^ i) rNet ∧ rNet.length ≤ C_i)
    (hsg : ∃ sg, IsSortingNet g sg ∧ sg.length ≤ C_g)
    (rows : List (Nat × Array Nat)) (hvalid : LaneTableValid m_tbl H T max_b1 rows)
    {σ δ B0 B_min : Rat} (hσ : 0 < σ) (hδ : 0 < δ) (hB0 : ((m * g : Nat) : Rat) * (muBound g + δ) ≤ B0)
    (haux_ok : q = 0 ∨ (10000 ≤ B_min ∧ (∀ t, t < q → B_min ≤ auxBound B0 t) ∧
      ¬ (QReal.ofRat ((31 / 100000 : Rat) * B_min) ≤
        ((m * g : Nat) : Rat) • runEntropy i + ln ((4 * max 1 q : Nat) : Rat))))
    (haux_to_tbl : auxBound B0 q ≤ σ * ((topRow m_tbl T rows.reverse)[m_tbl - 1]! : Rat))
    (hopen_cond : ¬ (QReal.ofRat (8 * ((m * g : Nat) : Rat) * δ ^ 2) - ((m * g : Nat) : Rat) • runEntropy i ≤
      ln ((4 * (m * g + 1) : Nat) : Rat)))
    (htbl_cond : ¬ (QReal.ofRat (σ * (H : Rat)) - ((m * g : Nat) : Rat) • runEntropy i ≤
      (rows.length : Rat) • (ln ((((m_tbl : Rat) + 1) * 8 * σ * (max_b1 : Rat))) + QReal.ofRat 24)))
    (hfin : ∃ finNet, (∀ e ∈ finNet, e.1 < e.2 ∧ e.2 < m * g) ∧ finNet.length ≤ C_fin ∧
      ∀ u, (cutError (m * g) u : Rat) < σ * (T : Rat) → IsSorted (m * g) (applyCEs finNet u))
    {N : Nat} (hN : 1 ≤ N) (hNP : N ≤ m * g) :
    ∃ net : List (Nat × Nat), IsSortingNet N net ∧
      net.length ≤ numRuns * C_i + m * C_g + 2 * (q + rows.length) * (m * g) + C_fin := by
  let _ := hN
  obtain ⟨netP, hsortP, hlenP⟩ :=
    exists_global_sort_padded hm hg hP_eq hm_tbl hT hrun hsg rows hvalid hσ hδ hB0 haux_ok haux_to_tbl hopen_cond htbl_cond hfin
  refine ⟨pruneNet N netP, ⟨pruneNet_valid (fun e he => (hsortP.1 e he).1), fun v => ?_⟩,
    Nat.le_trans (pruneNet_length_le N netP) hlenP⟩
  exact (cutError_zero_iff_sorted N _).mp (by
    rw [cutError_pruneNet_eq hNP hsortP.1 v, (cutError_zero_iff_sorted (m * g) _).mpr (hsortP.2 _)])

end ReserveLiftGlobal

end
