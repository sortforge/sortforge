module

public import ReserveLiftGather
public import ReserveLiftRate
public import ReserveLiftWindowStage

/-!
# `ReserveLiftPeriod`: Single-Period Contraction (Stages 1–6)

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Assembles a single `b = 2^208 - 80` contraction period on `M = numWin * J^3 * E` wires
(`E = 2^e ≥ r = 2^K ≥ 2^(2^208 + 18)`):
- Stage 1a: initial tiling of the dyadic compressor `comp`
- Stage 1b–3: 210-round block gathering + two-sided `16^(-t)` reserve sweep + reserve recompression
- Stage 4–6: disjoint `J*W` first windows + disjoint `8*W` junction windows → `cutError M ≤ 2^(e - b)`
-/

@[expose] public section

namespace ReserveLiftPeriod

open DarbouxLog SubtreeBudget SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftResMap ReserveLiftSweepStage
open ReserveLiftWinHelp ReserveLiftWindowStage ReserveLiftGather ReserveLiftRate

private theorem tileNet_block_equiv {r qW B : Nat} {comp : List (Nat × Nat)}
    (hcomp : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < r) (hr : 0 < r)
    (v0 : Nat → Bool) (j i : Nat) (hj : j < B) (hi : i < qW * r) :
    applyCEs (tileNet r comp (B * qW)) v0 (j * (qW * r) + i) =
      applyCEs (tileNet r comp qW) (fun t => v0 (j * (qW * r) + t)) i := by
  let c := i / r; let d := i % r
  have hc : c < qW := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hd : d < r := Nat.mod_lt i hr
  have hi_eq : i = c * r + d := by rw [Nat.mul_comm c r, Nat.div_add_mod]
  have h1 : j * (qW * r) + i = (j * qW + c) * r + d := by
    rw [hi_eq, Nat.add_mul (j * qW) c r, Nat.mul_assoc j qW r]; omega
  have hbd : j * qW + c < B * qW := by
    have h := Nat.mul_le_mul_right qW (show j + 1 ≤ B by omega)
    rw [Nat.add_mul, Nat.one_mul] at h; omega
  rw [h1, applyCEs_tileNet r comp hcomp (B * qW) v0 (j * qW + c) d hbd hd,
      hi_eq, applyCEs_tileNet r comp hcomp qW (fun t => v0 (j * (qW * r) + t)) c d hc hd]
  congr 1; funext u
  have : (j * qW + c) * r + u = j * (qW * r) + (c * r + u) := by
    rw [Nat.add_mul (j * qW) c r, Nat.mul_assoc j qW r]; omega
  rw [this]

private theorem applyCEs_congr_range {W : Nat} {gs : List (Nat × Nat)}
    (hgs : ∀ g ∈ gs, g.1 < W ∧ g.2 < W) {u1 u2 : Nat → Bool}
    (heq : ∀ t, t < W → u1 t = u2 t) : ∀ t, t < W → applyCEs gs u1 t = applyCEs gs u2 t := by
  induction gs generalizing u1 u2 with
  | nil => exact heq
  | cons g rs ih =>
    have hg := hgs g (List.Mem.head _)
    exact ih (fun x hx => hgs x (List.Mem.tail _ hx)) fun t ht => by
      unfold applyCE; rw [heq g.1 hg.1, heq g.2 hg.2, heq t ht]

private theorem block_gathering_b0 {b E D' : Nat} (hb : b = 2 ^ 208 - 80)
    (hD' : 2 ^ 20 ≤ D') (hE : E = 2 ^ b * D')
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
  subst hb; exact exists_block_gathering hD' hE hcomp C hCpos hCln hCcov

theorem exists_period_contraction (hpf : HasPrescribedFamilyContractor)
    {K P_num P_den : Nat} (hK : R0 + 18 ≤ K)
    {comp : List (Nat × Nat)} {C : List (Nat → Bool)}
    (hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < 2 ^ K)
    (hcomp_len : P_den * comp.length ≤ P_num * 2 ^ K)
    (hC_pos : 0 < C.length)
    (hC_ln : ln (C.length : Rat) ≤ QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)))
    (hC_cov : ∀ v : Nat → Bool, ∃ w ∈ C, 2 ^ (R0 + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K) :
    ∀ (e numWin : Nat), K ≤ e → 1 ≤ numWin →
      let E := 2 ^ e
      let M := numWin * (J0 * J0 * J0 * E)
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < M) ∧
        periodRateDen P_den * net.length ≤ periodRateNum P_num P_den * M ∧
        ∀ v : Nat → Bool, cutError M v ≤ E → cutError M (applyCEs net v) ≤ 2 ^ (e - b0) := by
  intro e numWin hKe hnum
  dsimp only
  let r := 2 ^ K; let E := 2 ^ e; let D' := 2 ^ (e - b0); let T := 2 ^ (e - b0 - 6)
  let V := J0 * E; let W := J0 * V; let winLen := J0 * W; let M := numWin * winLen
  have hR0 := R0_ge_const
  have hb0_eq : b0 + 80 = R0 := by have := R0_ge_const; unfold b0; omega
  have hbe : b0 + 98 ≤ e := by omega
  have hr_pos : 0 < r := Nat.pow_pos (by decide)
  have hE_pos : 0 < E := Nat.pow_pos (by decide)
  have hV_eq : V = 2 ^ (20 + e) := by dsimp only [V, J0, E]; rw [← Nat.pow_add]
  have hV_pos : 0 < V := Nat.mul_pos (by decide : 0 < J0) hE_pos
  have hW_pos : 0 < W := Nat.mul_pos (by decide : 0 < J0) hV_pos
  have hW_J2 : W = (2 ^ 20) * (2 ^ 20) * E := by
    dsimp only [W, V, J0]; rw [Nat.mul_assoc]
  have hM_eq : numWin * (J0 * J0 * J0 * E) = M := by
    dsimp only [M, winLen, W, V]; simp only [Nat.mul_assoc]
  have hM_B : (numWin * J0) * W = M := by dsimp only [M, winLen]; rw [Nat.mul_assoc]
  let qW := 2 ^ (e + 40 - K); let qV := 2 ^ (e + 20 - K); let rad := 2 ^ (K - (R0 + 18))
  have hqWr : qW * r = W := by
    dsimp only [qW, r, W, V, J0, E]; rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hqVr : qV * r = V := by
    dsimp only [qV, r, V, J0, E]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hrad_eq : 2 ^ (R0 + 18) * rad = r := by
    dsimp only [rad, r]; rw [← Nat.pow_add, Nat.add_sub_of_le hK]
  have hC_rad : ∀ v : Nat → Bool, ∃ w ∈ C, deltaDisagree r (applyCEs comp v) w ≤ rad := fun v => by
    obtain ⟨w, hw, hd⟩ := hC_cov v
    exact ⟨w, hw, Nat.le_of_mul_le_mul_left (by rwa [hrad_eq]) (Nat.pow_pos (by decide))⟩
  have hD'_20 : 2 ^ 20 ≤ D' := Nat.pow_le_pow_right (by decide) (by omega)
  have hb0_le_e : b0 ≤ e := by omega
  have hE_D' : E = 2 ^ b0 * D' := by
    dsimp only [E, D']; rw [← Nat.pow_add, Nat.add_sub_of_le hb0_le_e]
  have h64T : 64 * T = D' := by
    dsimp only [T, D']; rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  have hT_pos : 1 ≤ T := Nat.pow_pos (by decide)
  -- Stage 1: Block Gathering on a single W-block
  let compW := tileNet r comp qW
  have hcompW_val : ∀ g ∈ compW, g.1 < g.2 ∧ g.2 < (2 ^ 20) * (2 ^ 20) * E := fun g hg => by
    have := tileNet_valid hcomp_val qW g hg; rw [hqWr, hW_J2] at this; exact this
  let C_W := prodCover r C qW
  have hCW_pos : 0 < C_W.length := by rw [prodCover_length]; exact Nat.pow_pos hC_pos
  have hCW_ln : ln (C_W.length : Rat) ≤ QReal.ofRat ((D' : Rat) / ((2 ^ 34 : Nat) : Rat)) := by
    rw [prodCover_length]
    refine ln_pow_div_from_unit hC_pos hC_ln ?_
    rw [hqWr, hW_J2, hE_D']
    have hpow : 2 ^ 20 * 2 ^ 20 * 2 ^ b0 * 2 ^ 34 ≤ 2 ^ (R0 + 14) := by
      simp only [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 20) * (2 ^ 20) * (2 ^ b0 * D') * 2 ^ 34
        = D' * (2 ^ 20 * 2 ^ 20 * 2 ^ b0 * 2 ^ 34) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ D' * 2 ^ (R0 + 14) := Nat.mul_le_mul_left D' hpow
  have hCW_cov : ∀ v : Nat → Bool, ∃ w ∈ C_W, 2 ^ 38 * deltaDisagree ((2 ^ 20) * (2 ^ 20) * E) (applyCEs compW v) w ≤ D' := fun v => by
    obtain ⟨w, hw, hd⟩ := prodCover_covers hcomp_val hC_rad qW v
    rw [hqWr, hW_J2] at hd
    refine ⟨w, hw, ?_⟩
    have hpow : 2 ^ 38 * 2 ^ 20 * 2 ^ 20 * 2 ^ b0 ≤ 2 ^ (R0 + 18) := by
      simp only [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ (R0 + 18) * (2 ^ 38 * deltaDisagree ((2 ^ 20) * (2 ^ 20) * E) (applyCEs compW v) w) ≤ 2 ^ (R0 + 18) * D' := by
      calc 2 ^ (R0 + 18) * (2 ^ 38 * deltaDisagree _ _ w)
          ≤ 2 ^ (R0 + 18) * (2 ^ 38 * (qW * rad)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
        _ = 2 ^ 38 * (qW * (2 ^ (R0 + 18) * rad)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 ^ 38 * W := by rw [hrad_eq, hqWr]
        _ = D' * (2 ^ 38 * 2 ^ 20 * 2 ^ 20 * 2 ^ b0) := by
            rw [hW_J2, hE_D']; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ D' * 2 ^ (R0 + 18) := Nat.mul_le_mul_left D' hpow
        _ = 2 ^ (R0 + 18) * D' := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  obtain ⟨gatherBlock, isRes, resPos, hgb_val, hgb_len, hpos_lt, hpos_mono, hpos_iff, hgon, hgz⟩ :=
    block_gathering_b0 (b := b0) rfl hD'_20 hE_D' hcompW_val C_W hCW_pos hCW_ln hCW_cov
  rw [← hW_J2] at hgb_val hgb_len hpos_lt hpos_iff hgon hgz
  -- Stages 1b–3: Gathering + Two-Sided Reserve Sweep + Reserve Recompression
  let compV := tileNet r comp qV
  have hcompV_val : ∀ g ∈ compV, g.1 < g.2 ∧ g.2 < 2 ^ (20 + e) := fun g hg => by
    have := tileNet_valid hcomp_val qV g hg; rw [hqVr, hV_eq] at this; exact this
  have hB_pos : 1 ≤ numWin * J0 := Nat.mul_pos hnum (by decide)
  have h5E : 5 * E ≤ 2 ^ (20 + e) := by
    rw [← hV_eq]; dsimp only [V, J0]; exact Nat.mul_le_mul_right E (by decide)
  have h16t : 64 * E ≤ 16 ^ tSweep0 * D' := tSweep0_pow16 (by omega)
  obtain ⟨stage1b_3, hs13_val, hs13_len, hs13_ok⟩ :=
    exists_sweep_and_recomp_stage (k := 20 + e) (B_tot := numWin * J0) (J := J0) (E := E) (D' := D') (t_sweep := tSweep0)
      hB_pos (by decide) hE_pos h5E h16t
      (by rwa [← hV_eq]) (by rwa [← hV_eq]) (by rwa [← hV_eq]) (by rwa [← hV_eq]) hcompV_val
  -- Stages 4–6: First Windows + Junction Windows
  have hwin_le : J0 * (J0 * V) ≤ 2 ^ R0 * T := winLen_le_two_pow_R0_mul_T hbe
  have hJW_sum : (J0 * qW + J0 * qV) * r ≤ T * 2 ^ (R0 - 13) := by
    rw [Nat.add_mul, Nat.mul_assoc J0 qW r, hqWr, Nat.mul_assoc J0 qV r, hqVr]
    have hJV_le : J0 * V ≤ J0 * W := Nat.mul_le_mul_left J0 (Nat.le_mul_of_pos_left V (by decide))
    have hpow : 2 * (2 ^ 20 * 2 ^ 20 * 2 ^ 20 * 2 ^ b0 * 2 ^ 6) = 2 ^ (R0 - 13) := by
      simp only [← Nat.pow_add]; rw [Nat.mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
    have hJW_pow : 2 * (J0 * W) = T * 2 ^ (R0 - 13) := by
      dsimp only [W, V, J0]; rw [hE_D', ← h64T, ← hpow, show (64 : Nat) = 2 ^ 6 by decide]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have h8T_pow : 8 * T * 2 ^ (R0 + 14) = T * 2 ^ (R0 + 17) := by
    have hpow : 2 ^ 3 * 2 ^ (R0 + 14) = 2 ^ (R0 + 17) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← hpow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hln_win : ln ((C.length ^ (J0 * qW + J0 * qV) : Nat) : Rat) ≤ QReal.ofRat ((8 * T : Nat) : Rat) := by
    refine ln_pow_from_unit hC_pos hC_ln ?_
    rw [h8T_pow]
    exact Nat.le_trans hJW_sum (Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by decide) (by omega)))
  have h8_le : 8 * qW ≤ J0 * qW + J0 * qV := by
    have := Nat.mul_le_mul_right qW (by decide : 8 ≤ J0); omega
  have hln_junc : ln ((C.length ^ (8 * qW) : Nat) : Rat) ≤ QReal.ofRat ((8 * T : Nat) : Rat) := by
    refine ln_pow_from_unit hC_pos hC_ln ?_
    rw [h8T_pow]
    exact Nat.le_trans (Nat.mul_le_mul_right r h8_le)
      (Nat.le_trans hJW_sum (Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by decide) (by omega))))
  have hrad_win : (J0 * qW + J0 * qV) * rad ≤ T := by
    have hmul : 2 ^ (R0 + 18) * ((J0 * qW + J0 * qV) * rad) ≤ 2 ^ (R0 + 18) * T := by
      rw [Nat.mul_left_comm, hrad_eq, Nat.mul_comm (2 ^ (R0 + 18)) T]
      exact Nat.le_trans hJW_sum (Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by decide) (by omega)))
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hrad_junc : (8 * qW) * rad ≤ T := Nat.le_trans (Nat.mul_le_mul_right rad h8_le) hrad_win
  obtain ⟨stage4, stage5, hs4_val, hs5_val, hs4_len, jcLen, hs5_len, hjc_len, hs45_ok⟩ :=
    exists_window_and_junction_stages hpf (R := R0) (numWin := numWin) (J := J0) (V := V) (qW := qW) (qV := qV)
      (r := r) (rad := rad) (D' := D') (T := T)
      (Nat.le_refl R0) hnum (by decide) hV_pos hT_pos hqWr hqVr hwin_le (by omega)
      hcomp_val hC_pos hC_rad hln_win hln_junc hrad_win hrad_junc hgb_val hpos_mono hpos_lt hpos_iff
  -- Assemble all stages: Stage 1a ++ Stage 1b–3 ++ Stage 4 ++ Stage 5
  let stage1a := tileNet r comp (numWin * J0 * qW)
  have hs1a_val : ∀ g ∈ stage1a, g.1 < g.2 ∧ g.2 < M := fun g hg => by
    have := tileNet_valid hcomp_val (numWin * J0 * qW) g hg
    rwa [Nat.mul_assoc (numWin * J0) qW r, hqWr, hM_B] at this
  have hs13_val' : ∀ g ∈ stage1b_3, g.1 < g.2 ∧ g.2 < M := fun g hg => by
    have := hs13_val g hg; rwa [← hV_eq, hM_B] at this
  refine ⟨stage1a ++ stage1b_3 ++ (stage4 ++ stage5), ?_, ?_, ?_⟩
  · intro g hg; rw [hM_eq]; rw [List.mem_append, List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact hs1a_val g h
    · exact hs13_val' g h
    · rw [List.mem_append] at h; rcases h with h' | h'
      · exact hs4_val g h'
      · exact hs5_val g h'
  · rw [hM_eq, List.length_append, List.length_append, List.length_append]
    have hlen_le : stage1a.length + stage1b_3.length + (stage4.length + stage5.length) ≤
        numWin * J0 * qW * comp.length +
        (numWin * J0 * gatherBlock.length + (2 + 264 * tSweep0) * (numWin * J0) * V + numWin * J0 * qV * comp.length) +
        (stage4.length + (numWin - 1) * (8 * qW * comp.length + jcLen)) := by
      have h1a : stage1a.length = numWin * J0 * qW * comp.length := tileNet_length r comp _
      have h13 : stage1b_3.length ≤ numWin * J0 * gatherBlock.length + (2 + 264 * tSweep0) * (numWin * J0) * V + numWin * J0 * (qV * comp.length) := by
        have h := hs13_len; rw [← hV_eq, tileNet_length] at h; exact h
      rw [h1a, hs5_len, Nat.mul_assoc (numWin * J0) qV comp.length]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hlen_le)
      (period_cost_bound hcomp_len hgb_len hqWr hqVr hs4_len hjc_len)
  · intro v0 hce0; rw [hM_eq] at hce0 ⊢
    rw [applyCEs_append, applyCEs_append]
    let v1 := applyCEs stage1a v0
    let v4 := applyCEs stage1b_3 v1
    have hce1 : cutError M v1 ≤ E := Nat.le_trans (cutError_applyCEs_le hs1a_val v0) hce0
    have hblk_eq : ∀ j, j < numWin * J0 → ∀ i, i < W → v1 (j * W + i) = applyCEs compW (fun t => v0 (j * W + t)) i :=
      fun j hj i hi => by
        dsimp only [v1, stage1a, compW]; rw [← hqWr] at hi ⊢
        exact tileNet_block_equiv hcomp_val hr_pos v0 j i hj hi
    have hblk_ones : ∀ j, j < numWin * J0 → countOnesRange 0 W (fun i => v1 (j * W + i)) = countOnesRange 0 W (fun t => v0 (j * W + t)) :=
      fun j hj => by
        have h1 : countOnesRange 0 W (fun i => v1 (j * W + i)) = countOnesRange 0 W (applyCEs compW (fun t => v0 (j * W + t))) :=
          countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hblk_eq j hj i hi
        rw [h1, countOnesRange_applyCEs_conserved (fun g hg => by have := hcompW_val g hg; rw [← hW_J2] at this; omega)]
    have hblk_zeros : ∀ j, j < numWin * J0 → countZerosRange 0 W (fun i => v1 (j * W + i)) = countZerosRange 0 W (fun t => v0 (j * W + t)) :=
      fun j hj => by
        have ho := hblk_ones j hj
        have ha1 := countOnesRange_add_zeros 0 W (fun i => v1 (j * W + i))
        have ha0 := countOnesRange_add_zeros 0 W (fun t => v0 (j * W + t)); omega
    have hgb_eq : ∀ j, j < numWin * J0 → ∀ i, i < W →
        applyCEs gatherBlock (fun t => v1 (j * W + t)) i = applyCEs (compW ++ gatherBlock) (fun t => v0 (j * W + t)) i :=
      fun j hj i hi => by
        rw [applyCEs_append]
        exact applyCEs_congr_range (fun g hg => by have := hgb_val g hg; omega) (hblk_eq j hj) i hi
    have ⟨hnr, hres, hext⟩ := hs13_ok v1
    have hgon' : ∀ j, j < numWin * J0 → countOnesRange 0 W (fun i => v1 (j * W + i)) ≤ E →
        64 * E * (List.range W).countP (fun i => !isRes i && applyCEs gatherBlock (fun t => v1 (j * W + t)) i) ≤
          D' * countOnesRange 0 W (fun i => v1 (j * W + i)) := fun j hj hle => by
      rw [hblk_ones j hj] at hle ⊢
      have hcp : (List.range W).countP (fun i => !isRes i && applyCEs gatherBlock (fun t => v1 (j * W + t)) i) =
          (List.range W).countP (fun i => !isRes i && applyCEs (compW ++ gatherBlock) (fun t => v0 (j * W + t)) i) :=
        List.countP_congr fun i hi => by rw [hgb_eq j hj i (List.mem_range.mp hi)]
      rw [hcp]; exact hgon (fun t => v0 (j * W + t)) hle
    have hgz' : ∀ j, j < numWin * J0 → countZerosRange 0 W (fun i => v1 (j * W + i)) ≤ E →
        64 * E * (List.range W).countP (fun i => !isRes i && !applyCEs gatherBlock (fun t => v1 (j * W + t)) i) ≤
          D' * countZerosRange 0 W (fun i => v1 (j * W + i)) := fun j hj hle => by
      rw [hblk_zeros j hj] at hle ⊢
      have hcp : (List.range W).countP (fun i => !isRes i && !applyCEs gatherBlock (fun t => v1 (j * W + t)) i) =
          (List.range W).countP (fun i => !isRes i && !applyCEs (compW ++ gatherBlock) (fun t => v0 (j * W + t)) i) :=
        List.countP_congr fun i hi => by rw [hgb_eq j hj i (List.mem_range.mp hi)]
      rw [hcp]; exact hgz (fun t => v0 (j * W + t)) hle
    have ⟨hleft, hright⟩ := hext (by rw [← hV_eq, hM_B]; exact hce1) (by rw [← hV_eq]; exact hgon') (by rw [← hV_eq]; exact hgz')
    have hz_cons : countZerosRange 0 M v4 = countZerosRange 0 M v1 := by
      have hc : countOnesRange 0 M v4 = countOnesRange 0 M v1 :=
        countOnesRange_applyCEs_conserved (start := 0) (len := M) (fun g hg => by have := hs13_val' g hg; omega) v1
      have ha1 := countOnesRange_add_zeros 0 M v1; have ha4 := countOnesRange_add_zeros 0 M v4; omega
    have hfin : cutError M (applyCEs (stage4 ++ stage5) v4) ≤ D' := by
      refine hs45_ok v0 v4 ?_ ?_ ?_ ?_
      · intro idx hidx hnr_i; rw [← hV_eq] at hnr; exact hnr idx (by rw [hM_B]; exact hidx) hnr_i
      · rcases hres with ⟨u_res, hu⟩; exact ⟨u_res, fun j i hj hi => by rw [← hV_eq] at hu; exact hu j i hj hi⟩
      · intro j hj hWle; rw [hz_cons] at hWle; rw [← hV_eq, hM_B] at hleft; exact hleft j hj hWle
      · intro j hj hzW; rw [hz_cons] at hzW; rw [← hV_eq, hM_B] at hright; exact hright j hj hzW
    simpa only [applyCEs_append, v4, v1] using hfin

end ReserveLiftPeriod

end
