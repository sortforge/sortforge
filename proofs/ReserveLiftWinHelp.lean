module

public import ReserveLiftSweepStage

/-!
# `ReserveLiftWinHelp`: Window-Cover Delta Bound & Disjoint Junction-Window Sweep

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
1. `findResPos` & `winCover_delta_le`: combines non-reserve and recompressed-reserve `Δ`-covers
   on a `J * W` window via `combineCovers`.
2. `juncSweepNet`, `juncSweepNet_length`, `juncSweepNet_valid`, and `applyCEs_juncSweepNet`:
   disjoint `8 * W` junction windows centered at internal first-window boundaries.
-/

@[expose] public section

namespace ReserveLiftWinHelp

open SubtreeBudget SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftResMap ReserveLiftSweepStage

/-! ### Section 1: Reserve Inverse Map & Window Cover Delta Bound -/

def findResPos (resPos : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if resPos k == x then k else findResPos resPos x k

theorem findResPos_spec {V : Nat} {resPos : Nat → Nat}
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j) :
    ∀ n, n ≤ V → ∀ j, j < n → findResPos resPos (resPos j) n = j := by
  intro n; induction n with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro hk j hj; unfold findResPos
    by_cases hjk : j = k
    · subst hjk; simp
    · have hlt : j < k := by omega
      have hne : resPos k ≠ resPos j := Nat.ne_of_gt (hmono j k hlt (by omega))
      simp [hne, ih (by omega) j hlt]

private theorem countP_win_res_eq_map {W V : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat} (hV : 0 < V)
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    (p : Nat → Bool) :
    ∀ b : Nat, (List.range (b * W)).countP (fun i => isRes (i % W) && p i) =
      (List.range (b * V)).countP (fun idx => p (globalResIdx W V resPos idx)) := by
  intro b; induction b with
  | zero => simp
  | succ m ih =>
    have hspW : List.range ((m + 1) * W) = List.range (m * W) ++ (List.range W).map (m * W + ·) := by
      rw [Nat.add_mul, Nat.one_mul]
      simpa [Nat.add_sub_cancel_left] using range_split_eq (N := m * W + W) (z := m * W) (by omega)
    have hspV : List.range ((m + 1) * V) = List.range (m * V) ++ (List.range V).map (m * V + ·) := by
      rw [Nat.add_mul, Nat.one_mul]
      simpa [Nat.add_sub_cancel_left] using range_split_eq (N := m * V + V) (z := m * V) (by omega)
    rw [hspW, hspV, List.countP_append, List.countP_append, ih]
    congr 1; rw [List.countP_map, List.countP_map]
    have hL : (List.range W).countP ((fun i => isRes (i % W) && p i) ∘ (m * W + ·)) =
        (List.range W).countP (fun i => isRes i && p (m * W + i)) :=
      List.countP_congr fun i hi => by
        have hiW := List.mem_range.mp hi
        simp only [Function.comp_apply, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hiW]
    have hR : (List.range V).countP ((fun idx => p (globalResIdx W V resPos idx)) ∘ (m * V + ·)) =
        (List.range V).countP (fun j => p (m * W + resPos j)) :=
      List.countP_congr fun j hj => by
        simp only [Function.comp_apply, globalResIdx_block hV m j (List.mem_range.mp hj)]
    rw [hL, hR]; exact countP_res_eq_map hmono hlt hiff (fun i => p (m * W + i))

theorem winCover_delta_le {J W V rad1 rad2 : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hV : 0 < V) (hW : 0 < W)
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    {u4 v2 w1 w2_res : Nat → Bool}
    (hnr : ∀ i, i < J * W → isRes (i % W) = false → u4 i = v2 i)
    (hd1 : deltaDisagree (J * W) v2 w1 ≤ rad1)
    (hd2 : deltaDisagree (J * V) (fun idx => u4 (globalResIdx W V resPos idx)) w2_res ≤ rad2) :
    let liftRes := fun i => w2_res ((i / W) * V + findResPos resPos (i % W) V)
    deltaDisagree (J * W) u4 (fun i => if isRes (i % W) then liftRes i else w1 i) ≤ rad1 + rad2 := by
  let liftRes : Nat → Bool := fun i => w2_res ((i / W) * V + findResPos resPos (i % W) V)
  have hcomb := combineCovers_delta (n := J * W) (fun i => isRes (i % W)) u4 w1 liftRes
  have hnr1 : (List.range (J * W)).countP (fun i => !isRes (i % W) && u4 i && !w1 i) ≤ rad1 := by
    have h1 : (List.range (J * W)).countP (fun i => !isRes (i % W) && u4 i && !w1 i) ≤
        (List.range (J * W)).countP (fun i => v2 i && !w1 i) :=
      countP_mono (List.range (J * W)) fun i hi h => by
        have hi' := List.mem_range.mp hi
        cases hri : isRes (i % W)
        · simp [hri] at h; rw [← hnr i hi' hri]; simp [h]
        · simp [hri] at h
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _) hd1)
  have hnr2 : (List.range (J * W)).countP (fun i => !isRes (i % W) && !u4 i && w1 i) ≤ rad1 := by
    have h1 : (List.range (J * W)).countP (fun i => !isRes (i % W) && !u4 i && w1 i) ≤
        (List.range (J * W)).countP (fun i => !v2 i && w1 i) :=
      countP_mono (List.range (J * W)) fun i hi h => by
        have hi' := List.mem_range.mp hi
        cases hri : isRes (i % W)
        · simp [hri] at h; rw [← hnr i hi' hri]; simp [h]
        · simp [hri] at h
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) hd1)
  have hlift : ∀ idx, idx < J * V → liftRes (globalResIdx W V resPos idx) = w2_res idx := fun idx _ => by
    dsimp only [liftRes, globalResIdx]
    have hrm := hlt (idx % V) (Nat.mod_lt idx hV)
    have hdiv : ((idx / V) * W + resPos (idx % V)) / W = idx / V := by
      rw [Nat.mul_comm (idx / V) W, Nat.mul_add_div hW, Nat.div_eq_of_lt hrm, Nat.add_zero]
    have hmod : ((idx / V) * W + resPos (idx % V)) % W = resPos (idx % V) := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrm]
    rw [hdiv, hmod, findResPos_spec hmono V (Nat.le_refl V) (idx % V) (Nat.mod_lt idx hV)]
    rw [Nat.mul_comm (idx / V) V, Nat.div_add_mod]
  have hr1 : (List.range (J * W)).countP (fun i => isRes (i % W) && u4 i && !liftRes i) ≤ rad2 := by
    have heq : (List.range (J * W)).countP (fun i => isRes (i % W) && u4 i && !liftRes i) =
        (List.range (J * W)).countP (fun i => isRes (i % W) && (u4 i && !liftRes i)) :=
      List.countP_congr fun i _ => by simp [Bool.and_assoc]
    rw [heq, countP_win_res_eq_map hV hmono hlt hiff _ J]
    have hcon : (List.range (J * V)).countP (fun idx => u4 (globalResIdx W V resPos idx) && !liftRes (globalResIdx W V resPos idx)) =
        (List.range (J * V)).countP (fun idx => u4 (globalResIdx W V resPos idx) && !w2_res idx) :=
      List.countP_congr fun idx hidx => by rw [hlift idx (List.mem_range.mp hidx)]
    rw [hcon]; exact Nat.le_trans (Nat.le_max_left _ _) hd2
  have hr2 : (List.range (J * W)).countP (fun i => isRes (i % W) && !u4 i && liftRes i) ≤ rad2 := by
    have heq : (List.range (J * W)).countP (fun i => isRes (i % W) && !u4 i && liftRes i) =
        (List.range (J * W)).countP (fun i => isRes (i % W) && (!u4 i && liftRes i)) :=
      List.countP_congr fun i _ => by simp [Bool.and_assoc]
    rw [heq, countP_win_res_eq_map hV hmono hlt hiff _ J]
    have hcon : (List.range (J * V)).countP (fun idx => !u4 (globalResIdx W V resPos idx) && liftRes (globalResIdx W V resPos idx)) =
        (List.range (J * V)).countP (fun idx => !u4 (globalResIdx W V resPos idx) && w2_res idx) :=
      List.countP_congr fun idx hidx => by rw [hlift idx (List.mem_range.mp hidx)]
    rw [hcon]; exact Nat.le_trans (Nat.le_max_right _ _) hd2
  have hm1 : max ((List.range (J * W)).countP fun i => !isRes (i % W) && u4 i && !w1 i)
      ((List.range (J * W)).countP fun i => !isRes (i % W) && !u4 i && w1 i) ≤ rad1 := Nat.max_le.mpr ⟨hnr1, hnr2⟩
  have hm2 : max ((List.range (J * W)).countP fun i => isRes (i % W) && u4 i && !liftRes i)
      ((List.range (J * W)).countP fun i => isRes (i % W) && !u4 i && liftRes i) ≤ rad2 := Nat.max_le.mpr ⟨hr1, hr2⟩
  exact Nat.le_trans hcomb (Nat.add_le_add hm1 hm2)

/-! ### Section 2: First-Window Local Error Bound -/

theorem first_window_local_error {numWin J V qW qV r rad T w : Nat}
    (hV : 0 < V) (hJ : 1 ≤ J) (hw_lt : w < numWin)
    (hqWr : qW * r = J * V) (hqVr : qV * r = V) (hrad_win : (J * qW + J * qV) * rad ≤ T)
    {comp gatherBlock winNet : List (Nat × Nat)} {C : List (Nat → Bool)}
    {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < r)
    (hC_cov : ∀ v : Nat → Bool, ∃ x ∈ C, deltaDisagree r (applyCEs comp v) x ≤ rad)
    (hgb_val : ∀ g ∈ gatherBlock, g.1 < g.2 ∧ g.2 < J * V)
    (hpos_mono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hpos_lt : ∀ i, i < V → resPos i < J * V)
    (hpos_iff : ∀ i, i < J * V → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    (hwn_val : ∀ g ∈ winNet, g.1 < g.2 ∧ g.2 < J * (J * V))
    (hwn_ok : ∀ x ∈ combineCovers (fun i => isRes (i % (J * V)))
      ((prodCover r C (J * qW)).map (applyCEs (tileNet (J * V) gatherBlock J)))
      ((prodCover r C (J * qV)).map fun w2 i => w2 ((i / (J * V)) * V + findResPos resPos (i % (J * V)) V)),
      cutError (J * (J * V)) (applyCEs winNet x) ≤ T)
    (v0 v4 u_res : Nat → Bool)
    (hnr : ∀ idx, idx < numWin * (J * (J * V)) → isRes (idx % (J * V)) = false →
      v4 idx = applyCEs (tileNet (J * V) gatherBlock (numWin * J)) (applyCEs (tileNet r comp (numWin * J * qW)) v0) idx)
    (hres : ∀ j i, j < numWin * J → i < V →
      v4 (j * (J * V) + resPos i) = applyCEs (tileNet r comp qV) (fun t => u_res (j * V + t)) i) :
    cutError (J * (J * V)) (fun i => applyCEs (tileNet (J * (J * V)) winNet numWin) v4 (w * (J * (J * V)) + i)) ≤ 2 * T := by
  let W := J * V; let winLen := J * W; let L := w * winLen
  have hrpos : 0 < r := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.mul_zero] at hqVr; omega
    · exact Nat.pos_of_ne_zero hr0
  have hW : 0 < W := Nat.mul_pos hJ hV
  have hqW_W : qW * r = W := hqWr
  have hqWin_r : (J * qW) * r = winLen := by rw [Nat.mul_assoc, hqWr]
  have hqJV_r : (J * qV) * r = J * V := by rw [Nat.mul_assoc, hqVr]
  have hUM : (w + 1) * winLen ≤ numWin * winLen := Nat.mul_le_mul_right winLen (by omega)
  have hLadd : (w + 1) * winLen = L + winLen := by rw [Nat.add_mul, Nat.one_mul]
  let gatherWin := tileNet W gatherBlock J
  let liftResFn : (Nat → Bool) → (Nat → Bool) := fun w2 i => w2 ((i / W) * V + findResPos resPos (i % W) V)
  have hv5_eq : ∀ i, i < winLen → applyCEs (tileNet winLen winNet numWin) v4 (L + i) =
      applyCEs winNet (fun t => v4 (L + t)) i :=
    fun i hi => applyCEs_tileNet winLen winNet hwn_val numWin v4 w i hw_lt hi
  have hce_eq : cutError winLen (fun i => applyCEs (tileNet winLen winNet numWin) v4 (L + i)) =
      cutError winLen (applyCEs winNet (fun t => v4 (L + t))) := by
    have hz' : countZerosRange 0 winLen (fun i => applyCEs (tileNet winLen winNet numWin) v4 (L + i)) =
        countZerosRange 0 winLen (applyCEs winNet (fun t => v4 (L + t))) :=
      countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact hv5_eq i hi
    unfold cutError; rw [hz']
    have hzle' := countZerosRange_le 0 winLen (applyCEs winNet (fun t => v4 (L + t)))
    exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hv5_eq i (by omega)
  change cutError winLen (fun i => applyCEs (tileNet winLen winNet numWin) v4 (L + i)) ≤ 2 * T
  rw [hce_eq]
  let v1_w := applyCEs (tileNet r comp (J * qW)) (fun t => v0 (L + t))
  obtain ⟨w1_raw, hw1_raw, hd1_raw⟩ := prodCover_covers hcomp_val hC_cov (J * qW) (fun t => v0 (L + t))
  rw [hqWin_r] at hd1_raw
  have hd1 : deltaDisagree winLen (applyCEs gatherWin v1_w) (applyCEs gatherWin w1_raw) ≤ (J * qW) * rad :=
    Nat.le_trans (deltaDisagree_applyCEs_le (N := winLen) (fun g hg => by
      have := tileNet_valid hgb_val J g hg; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩) v1_w w1_raw) hd1_raw
  have hnr_w : ∀ i, i < winLen → isRes (i % W) = false → v4 (L + i) = applyCEs gatherWin v1_w i := by
    intro i hi hri
    have hLmul : L = (w * J) * W := by simp only [L, winLen, Nat.mul_assoc]
    have hmod : (L + i) % W = i % W := by rw [hLmul, Nat.mul_add_mod_self_right]
    rw [hnr (L + i) (by change L + i < numWin * winLen; omega) (by rw [hmod]; exact hri)]
    let b := i / W; let s := i % W
    have hbJ : b < J := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have hsW : s < W := Nat.mod_lt i hW
    have hi_eq : i = b * W + s := by rw [Nat.mul_comm b W, Nat.div_add_mod]
    have hLi : L + i = (w * J + b) * W + s := by rw [hLmul, hi_eq, Nat.add_mul]; omega
    rw [hLi, applyCEs_tileNet W gatherBlock hgb_val (numWin * J) _ (w * J + b) s
      (by have := Nat.mul_le_mul_right J (show w + 1 ≤ numWin by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega) hsW,
      hi_eq, applyCEs_tileNet W gatherBlock hgb_val J v1_w b s hbJ hsW]
    have hcongr : ∀ (gs : List (Nat × Nat)) (a1 a2 : Nat → Bool),
        (∀ g ∈ gs, g.1 < W ∧ g.2 < W) → (∀ t, t < W → a1 t = a2 t) →
        ∀ t, t < W → applyCEs gs a1 t = applyCEs gs a2 t := by
      intro gs; induction gs with
      | nil => intro _ _ _ h; exact h
      | cons g' rs ihr =>
        intro a1 a2 hr h; have hg' := hr g' (List.Mem.head _)
        exact ihr _ _ (fun x hx => hr x (List.Mem.tail _ hx)) fun t ht => by
          unfold applyCE; rw [h g'.1 hg'.1, h g'.2 hg'.2, h t ht]
    refine hcongr gatherBlock _ _ (fun g hg => by have := hgb_val g hg; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩) (fun t ht => ?_) s hsW
    let c := t / r; let d := t % r
    have hc : c < qW := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hqW_W]; exact ht)
    have hd : d < r := Nat.mod_lt t hrpos
    have ht_eq : t = c * r + d := by rw [Nat.mul_comm c r, Nat.div_add_mod]
    have hidx1 : (w * J + b) * W + t = ((w * J + b) * qW + c) * r + d := by
      rw [ht_eq, ← hqW_W, Nat.add_mul ((w * J + b) * qW) c r, Nat.mul_assoc (w * J + b) qW r]; omega
    have hidx2 : b * W + t = (b * qW + c) * r + d := by
      rw [ht_eq, ← hqW_W, Nat.add_mul (b * qW) c r, Nat.mul_assoc b qW r]; omega
    have hbd1 : (w * J + b) * qW + c < numWin * J * qW := by
      have h1 : w * J + b + 1 ≤ numWin * J := by
        have := Nat.mul_le_mul_right J (show w + 1 ≤ numWin by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h2 := Nat.mul_le_mul_right qW h1; rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hbd2 : b * qW + c < J * qW := by
      have h2 := Nat.mul_le_mul_right qW (show b + 1 ≤ J by omega); rw [Nat.add_mul, Nat.one_mul] at h2; omega
    rw [hidx1, applyCEs_tileNet r comp hcomp_val (numWin * J * qW) v0 _ d hbd1 hd]
    dsimp only [v1_w]
    rw [hidx2, applyCEs_tileNet r comp hcomp_val (J * qW) (fun u => v0 (L + u)) _ d hbd2 hd]
    congr 1; funext u
    have hL' : L = w * J * qW * r := by rw [hLmul, ← hqW_W]; simp only [Nat.mul_assoc]
    have heq_u : ((w * J + b) * qW + c) * r + u = L + ((b * qW + c) * r + u) := by
      rw [hL', Nat.add_mul (w * J) b qW, Nat.add_mul (w * J * qW + b * qW) c r,
          Nat.add_mul (w * J * qW) (b * qW) r, Nat.add_mul (b * qW) c r]; omega
    rw [heq_u]
  obtain ⟨w2_raw, hw2_raw, hd2_raw⟩ := prodCover_covers hcomp_val hC_cov (J * qV) (fun idx => u_res (w * J * V + idx))
  rw [hqJV_r] at hd2_raw
  have hres_eq : ∀ idx, idx < J * V →
      v4 (L + globalResIdx W V resPos idx) = applyCEs (tileNet r comp (J * qV)) (fun t => u_res (w * J * V + t)) idx := by
    intro idx hidx
    let b := idx / V; let s := idx % V
    have hbJ : b < J := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    have hsV : s < V := Nat.mod_lt idx hV
    have hidx_eq : idx = b * V + s := by rw [Nat.mul_comm b V, Nat.div_add_mod]
    have h1 : L + globalResIdx W V resPos idx = (w * J + b) * W + resPos s := by
      rw [hidx_eq, globalResIdx_block hV b s hsV, show L = (w * J) * W by simp only [L, winLen, Nat.mul_assoc], Nat.add_mul]; omega
    rw [h1, hres (w * J + b) s
      (by have := Nat.mul_le_mul_right J (show w + 1 ≤ numWin by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega) hsV]
    let c := s / r; let d := s % r
    have hc : c < qV := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hqVr]; exact hsV)
    have hd : d < r := Nat.mod_lt s hrpos
    have hs_eq : s = c * r + d := by rw [Nat.mul_comm c r, Nat.div_add_mod]
    have hidx2 : idx = (b * qV + c) * r + d := by
      rw [hidx_eq, hs_eq, ← hqVr, Nat.add_mul (b * qV) c r, Nat.mul_assoc b qV r]; omega
    have hbd2 : b * qV + c < J * qV := by
      have h2 := Nat.mul_le_mul_right qV (show b + 1 ≤ J by omega); rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hrhs_eq : (w * J + b) * V + (c * r + d) = (w * J + b) * V + s := by rw [hs_eq]
    rw [hs_eq, applyCEs_tileNet r comp hcomp_val qV _ c d hc hd,
        hidx2, applyCEs_tileNet r comp hcomp_val (J * qV) _ (b * qV + c) d hbd2 hd]
    congr 1; funext u
    have heq_u : (w * J + b) * V + (c * r + u) = w * J * V + ((b * qV + c) * r + u) := by
      rw [Nat.add_mul (w * J) b V, Nat.add_mul (b * qV) c r, Nat.mul_assoc b qV r, hqVr]; omega
    rw [heq_u]
  have hd2 : deltaDisagree (J * V) (fun idx => v4 (L + globalResIdx W V resPos idx)) w2_raw ≤ (J * qV) * rad := by
    have hcon : deltaDisagree (J * V) (fun idx => v4 (L + globalResIdx W V resPos idx)) w2_raw =
        deltaDisagree (J * V) (applyCEs (tileNet r comp (J * qV)) (fun t => u_res (w * J * V + t))) w2_raw := by
      unfold deltaDisagree; congr 1
      · exact List.countP_congr fun idx hidx => by dsimp only; rw [hres_eq idx (List.mem_range.mp hidx)]
      · exact List.countP_congr fun idx hidx => by dsimp only; rw [hres_eq idx (List.mem_range.mp hidx)]
    rw [hcon]; exact hd2_raw
  let x : Nat → Bool := fun i => if isRes (i % W) then liftResFn w2_raw i else applyCEs gatherWin w1_raw i
  have hx_mem : x ∈ combineCovers (fun i => isRes (i % W))
      ((prodCover r C (J * qW)).map (applyCEs gatherWin))
      ((prodCover r C (J * qV)).map liftResFn) := by
    unfold combineCovers; rw [List.mem_flatMap]
    exact ⟨applyCEs gatherWin w1_raw, List.mem_map.mpr ⟨w1_raw, hw1_raw, rfl⟩,
      List.mem_map.mpr ⟨liftResFn w2_raw, List.mem_map.mpr ⟨w2_raw, hw2_raw, rfl⟩, rfl⟩⟩
  have hdx : deltaDisagree winLen (fun t => v4 (L + t)) x ≤ (J * qW + J * qV) * rad := by
    rw [Nat.add_mul]; exact winCover_delta_le hV hW hpos_mono hpos_lt hpos_iff hnr_w hd1 hd2
  have hdiff := cutError_diff_le_deltaDisagree winLen (applyCEs winNet (fun t => v4 (L + t))) (applyCEs winNet x)
  have hne := deltaDisagree_applyCEs_le (N := winLen) (fun g hg => by have := hwn_val g hg; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩) (fun t => v4 (L + t)) x
  have hxok : cutError winLen (applyCEs winNet x) ≤ T := hwn_ok x hx_mem
  omega

end ReserveLiftWinHelp

end
