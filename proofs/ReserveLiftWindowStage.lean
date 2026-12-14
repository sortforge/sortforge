module

public import ReserveLiftWinHelp

/-!
# `ReserveLiftWindowStage`: Stages 4–6 (First Windows, Junction Windows & Global Cut Error)

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Given `HasPrescribedFamilyContractor` and the Stage 1–3 postconditions on `M = numWin * (J * W)`
wires (`W = J * V`, `8 * W ≤ J * W`), constructs Stage 4 (`numWin` disjoint first windows of
length `J * W`) and Stage 5 (`numWin - 1` disjoint internal junction windows of length `8 * W`),
and proves global `cutError M ≤ D'` via `global_cutError_of_window` and `cutError_applyCEs_le`.
-/

@[expose] public section

namespace ReserveLiftWindowStage

open DarbouxLog SubtreeBudget SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftResMap ReserveLiftSweepStage
open ReserveLiftWinHelp

private theorem mul_max_le {k a b c : Nat} (ha : k * a ≤ c) (hb : k * b ≤ c) : k * max a b ≤ c := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left (by omega)]; exact ha

def juncSweepNet (winLen W : Nat) (juncBlock : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => juncSweepNet winLen W juncBlock m ++ shiftNet ((m + 1) * winLen - 4 * W) juncBlock

theorem juncSweepNet_length (winLen W : Nat) (juncBlock : List (Nat × Nat)) (m : Nat) :
    (juncSweepNet winLen W juncBlock m).length = m * juncBlock.length := by
  induction m with
  | zero => simp [juncSweepNet]
  | succ k ih => simp only [juncSweepNet, List.length_append, shiftNet_length, ih, Nat.succ_mul]

theorem juncSweepNet_valid {winLen W : Nat} (h8W : 8 * W ≤ winLen)
    {juncBlock : List (Nat × Nat)} (hjb : ∀ g ∈ juncBlock, g.1 < g.2 ∧ g.2 < 8 * W) :
    ∀ m, ∀ g ∈ juncSweepNet winLen W juncBlock m, g.1 < g.2 ∧ g.2 < (m + 1) * winLen
  | 0, _, hg => by cases hg
  | m + 1, g, hg => by
    rw [juncSweepNet, List.mem_append] at hg; rcases hg with h | h
    · have := juncSweepNet_valid h8W hjb m g h
      have hle : (m + 1) * winLen ≤ (m + 1 + 1) * winLen := Nat.mul_le_mul_right winLen (by omega)
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hle⟩
    · rw [shiftNet, List.mem_map] at h; rcases h with ⟨g', hg', rfl⟩
      have := hjb g' hg'
      have h1 : 4 * W ≤ (m + 1) * winLen := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left winLen (by omega : 0 < m + 1))
      have h2 : (m + 1 + 1) * winLen = (m + 1) * winLen + winLen := by rw [Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega⟩

theorem applyCEs_juncSweepNet {winLen W : Nat} (h8W : 8 * W ≤ winLen)
    {juncBlock : List (Nat × Nat)} (hjb : ∀ g ∈ juncBlock, g.1 < g.2 ∧ g.2 < 8 * W) :
    ∀ m (v : Nat → Bool) (w i : Nat), w < m → i < 8 * W →
      applyCEs (juncSweepNet winLen W juncBlock m) v ((w + 1) * winLen - 4 * W + i) =
        applyCEs juncBlock (fun t => v ((w + 1) * winLen - 4 * W + t)) i := by
  intro m; induction m with
  | zero => intro _ _ _ hw; omega
  | succ k ih =>
    intro v w i hw hi
    rw [juncSweepNet, applyCEs_append]
    by_cases hwk : w < k
    · have hfr : applyCEs (shiftNet ((k + 1) * winLen - 4 * W) juncBlock)
          (applyCEs (juncSweepNet winLen W juncBlock k) v) ((w + 1) * winLen - 4 * W + i) =
          applyCEs (juncSweepNet winLen W juncBlock k) v ((w + 1) * winLen - 4 * W + i) := by
        apply applyCEs_frame; intro g hg; rw [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', _, rfl⟩
        have hle : (w + 2) * winLen ≤ (k + 1) * winLen := Nat.mul_le_mul_right winLen (by omega)
        have hw1 : 4 * W ≤ (w + 1) * winLen := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left winLen (by omega : 0 < w + 1))
        have hw2 : (w + 2) * winLen = (w + 1) * winLen + winLen := by
          rw [show w + 2 = (w + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        exact ⟨by omega, by omega⟩
      rw [hfr]; exact ih v w i hwk hi
    · have hweq : w = k := by omega
      subst hweq; rw [applyCEs_shiftNet]
      have hcongr : ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
          (∀ g ∈ gs, g.1 < 8 * W ∧ g.2 < 8 * W) → (∀ u, u < 8 * W → u1 u = u2 u) →
          ∀ u, u < 8 * W → applyCEs gs u1 u = applyCEs gs u2 u := by
        intro gs; induction gs with
        | nil => intro _ _ _ h; exact h
        | cons g' rs ihr =>
          intro u1 u2 hr h; have hg' := hr g' (List.Mem.head _)
          exact ihr _ _ (fun x hx => hr x (List.Mem.tail _ hx)) fun u hu => by
            unfold applyCE; rw [h g'.1 hg'.1, h g'.2 hg'.2, h u hu]
      refine hcongr juncBlock _ _ (fun g hg => by have := hjb g hg; omega) (fun u _ => ?_) i hi
      exact applyCEs_frame (juncSweepNet winLen W juncBlock w) v ((w + 1) * winLen - 4 * W + u) fun g hg => by
        have hprev := juncSweepNet_valid h8W hjb w g hg
        have hdisj : ∀ (t : Nat) (g' : Nat × Nat), g' ∈ juncSweepNet winLen W juncBlock t →
            g'.2 < t * winLen + 4 * W := by
          intro t; induction t with
          | zero => intro _ h'; cases h'
          | succ s ihs =>
            intro g' hg'; rw [juncSweepNet, List.mem_append] at hg'; rcases hg' with h' | h'
            · have := ihs g' h'; have hadd : (s + 1) * winLen = s * winLen + winLen := by rw [Nat.add_mul, Nat.one_mul]
              omega
            · rw [shiftNet, List.mem_map] at h'; rcases h' with ⟨g0, hg0, rfl⟩
              have := hjb g0 hg0
              have h1 : 4 * W ≤ (s + 1) * winLen := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left winLen (by omega : 0 < s + 1))
              omega
        have hbd := hdisj w g hg
        have hadd : (w + 1) * winLen = w * winLen + winLen := by rw [Nat.add_mul, Nat.one_mul]
        exact ⟨by omega, by omega⟩

theorem exists_window_and_junction_stages (hpf : HasPrescribedFamilyContractor)
    {R numWin J V qW qV r rad D' T : Nat}
    (hR : 2 ^ 208 ≤ R) (hnum : 1 ≤ numWin) (hJ : 8 ≤ J) (hV : 0 < V) (hT : 1 ≤ T)
    (hqWr : qW * r = J * V) (hqVr : qV * r = V)
    (hwin_le : J * (J * V) ≤ 2 ^ R * T) (hDT : 64 * T ≤ D')
    {comp : List (Nat × Nat)} {C : List (Nat → Bool)}
    (hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < r) (hC_pos : 0 < C.length)
    (hC_cov : ∀ v : Nat → Bool, ∃ w ∈ C, deltaDisagree r (applyCEs comp v) w ≤ rad)
    (hln_win : ln ((C.length ^ (J * qW + J * qV) : Nat) : Rat) ≤ QReal.ofRat ((8 * T : Nat) : Rat))
    (hln_junc : ln ((C.length ^ (8 * qW) : Nat) : Rat) ≤ QReal.ofRat ((8 * T : Nat) : Rat))
    (hrad_win : (J * qW + J * qV) * rad ≤ T) (hrad_junc : (8 * qW) * rad ≤ T)
    {gatherBlock : List (Nat × Nat)} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hgb_val : ∀ g ∈ gatherBlock, g.1 < g.2 ∧ g.2 < J * V)
    (hpos_mono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hpos_lt : ∀ i, i < V → resPos i < J * V)
    (hpos_iff : ∀ i, i < J * V → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i)) :
    let W := J * V; let winLen := J * W; let M := numWin * winLen
    ∃ (stage4 stage5 : List (Nat × Nat)),
      (∀ g ∈ stage4, g.1 < g.2 ∧ g.2 < M) ∧
      (∀ g ∈ stage5, g.1 < g.2 ∧ g.2 < M) ∧
      100000 * stage4.length ≤ 179435 * R * M ∧
      ∃ juncContLen : Nat,
        stage5.length = (numWin - 1) * (8 * qW * comp.length + juncContLen) ∧
        100000 * juncContLen ≤ 179435 * R * (8 * W) ∧
      ∀ (v0 v4 : Nat → Bool),
        let z := countZerosRange 0 M v4
        (∀ idx, idx < M → isRes (idx % W) = false →
          v4 idx = applyCEs (tileNet W gatherBlock (numWin * J)) (applyCEs (tileNet r comp (numWin * J * qW)) v0) idx) →
        (∃ u_res : Nat → Bool, ∀ j i, j < numWin * J → i < V →
          v4 (j * W + resPos i) = applyCEs (tileNet r comp qV) (fun t => u_res (j * V + t)) i) →
        (∀ j, j ≤ numWin * J → (j + 1) * W ≤ z → 32 * countOnesRange 0 (j * W) v4 ≤ D') →
        (∀ j, j ≤ numWin * J → z + W ≤ j * W → 32 * countZerosRange (j * W) ((numWin * J - j) * W) v4 ≤ D') →
        cutError M (applyCEs (stage4 ++ stage5) v4) ≤ D' := by
  let W := J * V; let winLen := J * W; let M := numWin * winLen
  have hW : 0 < W := Nat.mul_pos (by omega) hV
  have hwin_pos : 1 ≤ winLen := Nat.mul_pos (by omega) hW
  have h8W : 8 * W ≤ winLen := Nat.mul_le_mul_right W hJ
  have hq8_r : (8 * qW) * r = 8 * W := by rw [Nat.mul_assoc, hqWr]
  let gatherWin := tileNet W gatherBlock J
  let liftResFn : (Nat → Bool) → (Nat → Bool) := fun w2 i => w2 ((i / W) * V + findResPos resPos (i % W) V)
  let winCover := combineCovers (fun i => isRes (i % W))
    ((prodCover r C (J * qW)).map (applyCEs gatherWin)) ((prodCover r C (J * qV)).map liftResFn)
  have hwinCover_len : winCover.length = C.length ^ (J * qW + J * qV) := by
    simp only [winCover, combineCovers_length, List.length_map, prodCover_length, ← Nat.pow_add]
  obtain ⟨winNet, hwn_val, hwn_len, hwn_ok⟩ := hpf R winLen T hR hwin_pos hT hwin_le winCover
    (by rw [hwinCover_len]; exact Nat.pow_pos hC_pos) (by rwa [hwinCover_len])
    (fun x _ => Nat.le_trans (cutError_le winLen x) hwin_le)
  let juncCover := prodCover r C (8 * qW)
  have hjuncCover_len : juncCover.length = C.length ^ (8 * qW) := prodCover_length r C (8 * qW)
  obtain ⟨juncCont, hjc_val, hjc_len, hjc_ok⟩ := hpf R (8 * W) T hR (by omega) hT (Nat.le_trans h8W hwin_le) juncCover
    (by rw [hjuncCover_len]; exact Nat.pow_pos hC_pos) (by rwa [hjuncCover_len])
    (fun x _ => Nat.le_trans (cutError_le (8 * W) x) (Nat.le_trans h8W hwin_le))
  let juncComp := tileNet r comp (8 * qW); let juncBlock := juncComp ++ juncCont
  have hjb_val : ∀ g ∈ juncBlock, g.1 < g.2 ∧ g.2 < 8 * W := fun g hg => by
    rw [List.mem_append] at hg; rcases hg with h | h
    · have := tileNet_valid hcomp_val (8 * qW) g h; rwa [hq8_r] at this
    · exact hjc_val g h
  let stage4 := tileNet winLen winNet numWin; let stage5 := juncSweepNet winLen W juncBlock (numWin - 1)
  have hs4_val : ∀ g ∈ stage4, g.1 < g.2 ∧ g.2 < M := tileNet_valid hwn_val numWin
  have hs5_val : ∀ g ∈ stage5, g.1 < g.2 ∧ g.2 < M := fun g hg => by
    have := juncSweepNet_valid h8W hjb_val (numWin - 1) g hg; rwa [Nat.sub_add_cancel hnum] at this
  refine ⟨stage4, stage5, hs4_val, hs5_val, ?_, juncCont.length, ?_, hjc_len, ?_⟩
  · rw [tileNet_length]
    calc 100000 * (numWin * winNet.length) = numWin * (100000 * winNet.length) := by rw [Nat.mul_left_comm]
      _ ≤ numWin * (179435 * R * winLen) := Nat.mul_le_mul_left numWin hwn_len
      _ = 179435 * R * M := by simp only [M, Nat.mul_left_comm, Nat.mul_assoc]
  · simp only [stage5, juncSweepNet_length, juncBlock, List.length_append, juncComp, tileNet_length]
  · intro v0 v4; dsimp only; intro hnr hres_ex hleft hright
    rcases hres_ex with ⟨u_res, hres⟩
    let z := countZerosRange 0 M v4; let v5 := applyCEs stage4 v4; let v6 := applyCEs stage5 v5
    rw [applyCEs_append]; change cutError M v6 ≤ D'
    have hz_le : z ≤ M := countZerosRange_le 0 M v4
    by_cases hzM : z = M
    · have hc5 : countOnesRange 0 M v5 = countOnesRange 0 M v4 :=
        countOnesRange_applyCEs_conserved (start := 0) (len := M) (fun g hg => by have := hs4_val g hg; omega) v4
      have hc6 : countOnesRange 0 M v6 = countOnesRange 0 M v5 :=
        countOnesRange_applyCEs_conserved (start := 0) (len := M) (fun g hg => by have := hs5_val g hg; omega) v5
      have ha4 := countOnesRange_add_zeros 0 M v4; have ha5 := countOnesRange_add_zeros 0 M v5; have ha6 := countOnesRange_add_zeros 0 M v6
      have hz4 : countZerosRange 0 M v4 = M := hzM
      unfold cutError; rw [show countZerosRange 0 M v6 = M by omega]; omega
    · let w := z / winLen
      have hw_lt : w < numWin := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hw_lo : w * winLen ≤ z := by rw [Nat.mul_comm]; exact Nat.mul_div_le z winLen
      have hw_hi : z < (w + 1) * winLen := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm w winLen]
        have h1 : winLen * (z / winLen) + z % winLen = z := Nat.div_add_mod z winLen
        have h2 : z % winLen < winLen := Nat.mod_lt z (by omega : 0 < winLen)
        change z < winLen * (z / winLen) + winLen; omega
      have hjunc_err : ∀ k, k < numWin - 1 →
          cutError (8 * W) (fun i => v6 ((k + 1) * winLen - 4 * W + i)) ≤ 2 * T := by
        intro k hk
        let u_in : Nat → Bool := fun t => v5 ((k + 1) * winLen - 4 * W + t)
        have heq : ∀ i, i < 8 * W → v6 ((k + 1) * winLen - 4 * W + i) = applyCEs juncBlock u_in i :=
          fun i hi => applyCEs_juncSweepNet h8W hjb_val (numWin - 1) v5 k i hk hi
        have hce_eq : cutError (8 * W) (fun i => v6 ((k + 1) * winLen - 4 * W + i)) =
            cutError (8 * W) (applyCEs juncCont (applyCEs juncComp u_in)) := by
          have hz' : countZerosRange 0 (8 * W) (fun i => v6 ((k + 1) * winLen - 4 * W + i)) =
              countZerosRange 0 (8 * W) (applyCEs juncCont (applyCEs juncComp u_in)) :=
            countZerosRange_congr fun i hi => by rw [Nat.zero_add, heq i hi, applyCEs_append]
          unfold cutError; rw [hz']
          have hzle' := countZerosRange_le 0 (8 * W) (applyCEs juncCont (applyCEs juncComp u_in))
          exact countOnesRange_congr fun i hi => by rw [Nat.zero_add, heq i (by omega), applyCEs_append]
        rw [hce_eq]
        obtain ⟨x, hx, hdx⟩ := prodCover_covers hcomp_val hC_cov (8 * qW) u_in; rw [hq8_r] at hdx
        have hdx' : deltaDisagree (8 * W) (applyCEs juncComp u_in) x ≤ (8 * qW) * rad := hdx
        have hdiff := cutError_diff_le_deltaDisagree (8 * W) (applyCEs juncCont (applyCEs juncComp u_in)) (applyCEs juncCont x)
        have hne := deltaDisagree_applyCEs_le (N := 8 * W) (fun g hg => by have := hjc_val g hg; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩) (applyCEs juncComp u_in) x
        have hxok := hjc_ok x hx; omega
      have hs5_pre : ∀ L, countOnesRange 0 L v6 ≤ countOnesRange 0 L v4 := fun L =>
        Nat.le_trans (countOnesRange_applyCEs_prefix_le (fun g hg => (hs5_val g hg).1) v5)
          (countOnesRange_applyCEs_prefix_le (fun g hg => (hs4_val g hg).1) v4)
      have hs5_suf : ∀ U, U ≤ M → countZerosRange U (M - U) v6 ≤ countZerosRange U (M - U) v4 := fun U hU => by
        have h1 := countZerosRange_applyCEs_suffix_le (N := M) (c := M - U) (Nat.sub_le M U) hs5_val v5
        have h2 := countZerosRange_applyCEs_suffix_le (N := M) (c := M - U) (Nat.sub_le M U) hs4_val v4
        rw [Nat.sub_sub_self hU] at h1 h2; exact Nat.le_trans h1 h2
      have hjunc_close : ∀ k, k < numWin - 1 →
          ((k + 1) * J - 4 + 1) * W ≤ z → z + W ≤ ((k + 1) * J + 4) * W → cutError M v6 ≤ D' := by
        intro k hk hLw hUw
        let L := (k + 1) * winLen - 4 * W; let U := (k + 1) * winLen + 4 * W
        have hL_eq : L = ((k + 1) * J - 4) * W := by rw [Nat.sub_mul, Nat.mul_assoc]
        have hU_eq : U = ((k + 1) * J + 4) * W := by rw [Nat.add_mul, Nat.mul_assoc]
        have h4J : 4 ≤ (k + 1) * J := Nat.le_trans (by omega) (Nat.mul_le_mul_left (k + 1) hJ)
        have hUM : U ≤ M := by
          have : (k + 2) * winLen ≤ M := Nat.mul_le_mul_right winLen (by omega)
          have hadd : (k + 2) * winLen = (k + 1) * winLen + winLen := by
            rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
        have hL_bd : 32 * countOnesRange 0 L v6 ≤ D' := by
          have hp := hs5_pre L; rw [hL_eq] at hp ⊢
          have h1 : 32 * countOnesRange 0 (((k + 1) * J - 4) * W) v4 ≤ D' :=
            hleft ((k + 1) * J - 4) (by have := Nat.mul_le_mul_right J (show k + 1 ≤ numWin by omega); omega) hLw
          omega
        have hU_bd : 32 * countZerosRange U (M - U) v6 ≤ D' := by
          have hs := hs5_suf U hUM
          rw [hU_eq, show M - ((k + 1) * J + 4) * W = (numWin * J - ((k + 1) * J + 4)) * W by
            rw [Nat.sub_mul, Nat.mul_assoc]] at hs ⊢
          have h1 : 32 * countZerosRange (((k + 1) * J + 4) * W) ((numWin * J - ((k + 1) * J + 4)) * W) v4 ≤ D' :=
            hright ((k + 1) * J + 4) (by have := Nat.mul_le_mul_right J (show k + 2 ≤ numWin by omega); rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at this; omega) hUw
          omega
        have h4w : 4 * W ≤ (k + 1) * winLen := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left winLen (by omega : 0 < k + 1))
        have hgw := global_cutError_of_window (M := M) (L := L) (U := U) (by omega) hUM v6
        have hloc : cutError (8 * W) (fun i => v6 (L + i)) ≤ 2 * T := hjunc_err k hk
        rw [show U - L = 8 * W by omega] at hgw
        have hmax := mul_max_le hL_bd hU_bd; omega
      by_cases hnearL : 1 ≤ w ∧ z < w * winLen + W
      · refine hjunc_close (w - 1) (by omega) ?_ ?_
        · rw [Nat.sub_add_cancel hnearL.1]
          have h1 : (w * J - 4 + 1) * W ≤ (w * J) * W := Nat.mul_le_mul_right W (by have := Nat.mul_le_mul_left w hJ; omega)
          have h2 : (w * J) * W = w * winLen := Nat.mul_assoc w J W
          omega
        · rw [Nat.sub_add_cancel hnearL.1, Nat.add_mul, show (w * J) * W = w * winLen from Nat.mul_assoc w J W]; omega
      · by_cases hnearR : w + 1 < numWin ∧ (w + 1) * winLen < z + W
        · refine hjunc_close w (by omega) ?_ ?_
          · have h1 : ((w + 1) * J - 4 + 1) * W + 3 * W = (w + 1) * winLen := by
              have h4 : 4 ≤ (w + 1) * J := Nat.le_trans (Nat.le_trans (by decide : 4 ≤ 8) (Nat.le_mul_of_pos_left 8 (Nat.succ_pos w))) (Nat.mul_le_mul_left (w + 1) hJ)
              rw [← Nat.add_mul, show (w + 1) * J - 4 + 1 + 3 = (w + 1) * J by omega, Nat.mul_assoc]
            omega
          · rw [Nat.add_mul, show ((w + 1) * J) * W = (w + 1) * winLen from Nat.mul_assoc (w + 1) J W]
            change z + W ≤ (w + 1) * winLen + 4 * W; omega
        · have hmono5 : cutError M v6 ≤ cutError M v5 := cutError_applyCEs_le hs5_val v5
          let L := w * winLen; let U := (w + 1) * winLen
          have hUM : U ≤ M := Nat.mul_le_mul_right winLen (by omega)
          have hUL : U = L + winLen := by dsimp only [U, L]; rw [Nat.add_mul, Nat.one_mul]
          have hL_bd : 32 * countOnesRange 0 L v5 ≤ D' := by
            have hs4 : countOnesRange 0 L v5 ≤ countOnesRange 0 L v4 :=
              countOnesRange_applyCEs_prefix_le (c := L) (fun g hg => (hs4_val g hg).1) v4
            by_cases hw0 : w = 0
            · rw [show L = 0 by simp [L, hw0]]; simp [countOnesRange, sumFin]
            · have hw_ge1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
              have hLw : (w * J + 1) * W ≤ z := by
                rw [Nat.add_mul, Nat.one_mul, show (w * J) * W = w * winLen from Nat.mul_assoc w J W]
                by_cases hlt : z < w * winLen + W
                · exact absurd ⟨hw_ge1, hlt⟩ hnearL
                · omega
              have h1 := hleft (w * J) (Nat.mul_le_mul_right J (by omega)) hLw
              rw [Nat.mul_assoc] at h1; change 32 * countOnesRange 0 L v4 ≤ D' at h1; omega
          have hU_bd : 32 * countZerosRange U (M - U) v5 ≤ D' := by
            have hs4 : countZerosRange U (M - U) v5 ≤ countZerosRange U (M - U) v4 := by
              have h := countZerosRange_applyCEs_suffix_le (N := M) (c := M - U) (Nat.sub_le M U) hs4_val v4
              rwa [Nat.sub_sub_self hUM] at h
            by_cases hwn : w + 1 = numWin
            · rw [show U = M by simp [U, M, hwn], Nat.sub_self]; simp [countZerosRange, sumFin]
            · have hUw : z + W ≤ ((w + 1) * J) * W := by
                rw [show ((w + 1) * J) * W = (w + 1) * winLen from Nat.mul_assoc (w + 1) J W]
                by_cases hlt : (w + 1) * winLen < z + W
                · exact absurd ⟨by omega, hlt⟩ hnearR
                · omega
              have h1 := hright ((w + 1) * J) (Nat.mul_le_mul_right J (by omega)) hUw
              have hsub : (numWin * J - (w + 1) * J) * W = M - U := by
                rw [Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
              rw [Nat.mul_assoc, hsub] at h1
              change 32 * countZerosRange U (M - U) v4 ≤ D' at h1; omega
          have hwin_loc : cutError winLen (fun i => v5 (L + i)) ≤ 2 * T :=
            first_window_local_error hV (by omega) hw_lt hqWr hqVr hrad_win
              hcomp_val hC_cov hgb_val hpos_mono hpos_lt hpos_iff hwn_val hwn_ok v0 v4 u_res hnr hres
          have hgw := global_cutError_of_window (M := M) (L := L) (U := U) (by omega) hUM v5
          rw [show U - L = winLen by omega] at hgw
          have hmax := mul_max_le hL_bd hU_bd; omega

end ReserveLiftWindowStage

end
