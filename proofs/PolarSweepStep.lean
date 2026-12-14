module

public import PolarSweepCert
public import PolarSweepStepHelp
public import PolarSweepGather
public import PolarSweepResSweep

/-!
# `PolarSweepStep`: Multi-Block Contraction Step (`paper/polar_sweep.tex` Lemma 3)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Combines Stage A (`PolarSweepGather.exists_polar_gathering`), Stage B
(`PolarSweepResSweep.exists_polar_reserve_transport`), and Stage C (two disjoint passes of
`PolarSweepStepHelp.local_window_at` on `J0 * W` and `8 * W` windows plus
`ReserveLiftWindow.global_cutError_of_window`) to prove Lemma 3 (`exists_polar_step`).
-/

@[expose] public section

namespace PolarSweepStep

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepCert PolarSweepLocal PolarSweepStepHelp PolarSweepGather PolarSweepResSweep

/-- **Lemma 3 (`paper/polar_sweep.tex`):** On `N = B_win * (J0 * W)` wires (`B_win ≥ 1`,
    `E = 2^e * 2^kT` with `e ≥ d0`, `D = E / 2^b0`), there exists a standard comparator network
    of length `≤ stepPrice * N` reducing `cutError N` from `≤ E` to `≤ D` on `F`. -/
theorem exists_polar_step {e kT B_win : Nat} (he : d0 ≤ e) (hBwin : 1 ≤ B_win)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hFln : ln (F.length : Rat) ≤ QReal.ofRat ((16 * 2 ^ kT : Nat) : Rat))
    (hFerr : ∀ x ∈ F, cutError (B_win * (J0 * (4096 * g0 * (2 ^ e * 2 ^ kT)))) x ≤ 2 ^ e * 2 ^ kT) :
    let E := 2 ^ e * 2 ^ kT; let D := 2 ^ (e - b0) * 2 ^ kT
    let W := 4096 * g0 * E; let N := B_win * (J0 * W)
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
      (net.length : Rat) ≤ stepPrice * (N : Rat) ∧
      ∀ x ∈ F, cutError N (applyCEs net x) ≤ D := by
  let T0 := 2 ^ kT; let E := 2 ^ e * T0; let D := 2 ^ (e - b0) * T0
  let W := 4096 * g0 * E; let B := B_win * J0; let N := B_win * (J0 * W)
  let kV := 44 + e + kT; let V := 2 ^ kV
  have hJ0_ge8 : 8 ≤ J0 := by rw [J0_val]; omega
  have hJ0_pos : 0 < J0 := by omega
  have hT0_pos : 1 ≤ T0 := Nat.pow_pos (by decide)
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.pow_pos (by decide)) hT0_pos
  have hE_eq : E = 2 ^ b0 * D := by
    calc E = 2 ^ (b0 + (e - b0)) * T0 := by
          dsimp only [E]; rw [show b0 + (e - b0) = e by have := step_exp_bounds; omega]
      _ = 2 ^ b0 * D := by dsimp only [D]; rw [Nat.pow_add, Nat.mul_assoc]
  have hD8 : 8 * (D / 8) = D := by
    have hex : 3 ≤ e - b0 := by have := step_exp_bounds; omega
    have hpow : 2 ^ (e - b0) = 8 * 2 ^ (e - b0 - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (e - b0 - 3) = e - b0 by omega]
    dsimp only [D]; rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hW_pos : 0 < W := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.mul_pos (Nat.pow_pos (by decide)) hT0_pos)
  have hB_pos : 1 ≤ B := Nat.mul_pos hBwin hJ0_pos
  have hN_eq : N = B * W := (Nat.mul_assoc B_win J0 W).symm
  have hJV_eq_W : J0 * V = W := by
    dsimp only [W, E, T0, V, kV]; unfold J0 g0
    rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hV_eq : V = W / J0 := by rw [← hJV_eq_W, Nat.mul_div_cancel_left V hJ0_pos]
  have hV5 : 5 * E ≤ 2 ^ kV := by
    have hpow : 2 ^ kV = 2 ^ 44 * E := by
      dsimp only [kV, E, T0]; rw [Nat.add_assoc, Nat.pow_add, Nat.pow_add]
    rw [hpow]; exact Nat.mul_le_mul_right E (by decide : 5 ≤ 2 ^ 44)
  have ht : E ≤ 16 ^ t0 * (D / 8) := by
    calc E = 2 ^ b0 * (8 * (D / 8)) := by rw [hE_eq, hD8]
      _ = (2 ^ b0 * 2 ^ 3) * (D / 8) := by rw [← Nat.mul_assoc, show (8 : Nat) = 2 ^ 3 by decide]
      _ = 2 ^ (b0 + 3) * (D / 8) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (4 * t0) * (D / 8) := Nat.mul_le_mul_right (D / 8) (Nat.pow_le_pow_right (by decide) four_t0_ge)
      _ = 16 ^ t0 * (D / 8) := by rw [Nat.pow_mul, show (2 ^ 4 : Nat) = 16 by decide]
  have hmargin : 3072 * (16 * T0 + 3) * E ≤ 11 * D * D := by
    have h1 : 3072 * (16 * T0 + 3) ≤ 2 ^ 16 * T0 := by omega
    have hex : 16 + e ≤ (e - b0) + (e - b0) := by have := step_exp_bounds; omega
    calc 3072 * (16 * T0 + 3) * E ≤ (2 ^ 16 * T0) * E := Nat.mul_le_mul_right E h1
      _ = 2 ^ (16 + e) * (T0 * T0) := by dsimp only [E]; rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2 ^ ((e - b0) + (e - b0)) * (T0 * T0) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)
      _ = D * D := by dsimp only [D]; rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 11 * (D * D) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 11 * D * D := (Nat.mul_assoc 11 D D).symm
  -- Stage A: Block gathering
  obtain ⟨gatherNet, resPos, isRes, hg_val, hg_len, hres, hg1, hg0⟩ :=
    exists_polar_gathering (m := m0) (b := b0) (g := g0) (J := J0) (T0 := T0) (E := E) (D := D)
      (W := W) (V := V) (B := B) rfl rfl rfl rfl hT0_pos hD_pos hD8 hE_eq rfl hV_eq hB_pos
      F hFpos hFln (fun x hx => by rw [← hN_eq]; exact hFerr x hx) hmargin
  -- Stage B: Two-sided reserve transport
  obtain ⟨sweepNet, hs_val, hs_len, hs_ok⟩ :=
    exists_polar_reserve_transport (B := B) (W := W) (k := kV) (t := t0) (E := E) (D := D)
      hB_pos hW_pos hV5 ht resPos isRes hres
  have hgs_val : ∀ g ∈ gatherNet ++ sweepNet, g.1 < g.2 ∧ g.2 < N := fun g hg => by
    rw [hN_eq]; exact (List.mem_append.mp hg).elim (hg_val g) (hs_val g)
  have hstageB : ∀ x ∈ F,
      let v := applyCEs (gatherNet ++ sweepNet) x
      let z := countZerosRange 0 N x
      (∀ i, i + 1 ≤ B → (i + 1) * W ≤ z → countOnesRange 0 (i * W) v ≤ D / 8 + D / 8) ∧
      (∀ i, i + 1 ≤ B → z ≤ (B - (i + 1)) * W → countZerosRange ((B - i) * W) (i * W) v ≤ D / 8 + D / 8) := fun x hx => by
    have hz_g : countZerosRange 0 (B * W) (applyCEs gatherNet x) = countZerosRange 0 (B * W) x :=
      countZeros_conserved hg_val x
    have herr_g : cutError (B * W) (applyCEs gatherNet x) ≤ E :=
      Nat.le_trans (cutError_applyCEs_le hg_val x) (by rw [← hN_eq]; exact hFerr x hx)
    have hsw := hs_ok (applyCEs gatherNet x) herr_g
      (fun i hi hle => hg1 x hx i hi (by rwa [← hz_g]))
      (fun i hi hle => hg0 x hx i hi (by rwa [← hz_g]))
    simpa only [applyCEs_append, hN_eq, hz_g] using hsw
  -- Stage C Pass 1: Disjoint windows of length J0 * W
  let F1 := F.map (applyCEs (gatherNet ++ sweepNet))
  have hF1_pos : 0 < F1.length := by simp [F1, hFpos]
  have hF1_ln : ln (F1.length : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat) := by simpa [F1, T0] using hFln
  have hdvd_E : 2 ^ d0 ∣ E := Nat.dvd_trans (Nat.pow_dvd_pow 2 he) (Nat.dvd_mul_right _ T0)
  have hdvd_W : 2 ^ d0 ∣ W := Nat.dvd_trans hdvd_E (Nat.dvd_mul_left E _)
  let wins1 := (List.range B_win).map fun j => (j * (J0 * W), J0 * W)
  have hJW_eq_AE : J0 * W = A0 * E := by dsimp only [W, A0]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hJW_ge_E : E ≤ J0 * W := by rw [hJW_eq_AE]; exact Nat.le_mul_of_pos_left E (by rw [A0_val]; omega)
  obtain ⟨pass1Net, hp1_val, _, hp1_len, hp1_ok⟩ := exists_disjoint_windows_pass (M := N) (C := treePrice) wins1
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      dsimp only [N]; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)
    (pairwise_range_windows _ fun i j hij _ => by
      dsimp only; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hij)
    F1 (D / 8)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
      obtain ⟨wnet, hwv, hwl, hwo⟩ := local_window_at (e := e) (kT := kT) (n := J0 * W) he
        (Nat.mul_pos hJ0_pos hW_pos) (Nat.dvd_trans hdvd_W (Nat.dvd_mul_left W J0))
        (Nat.le_of_eq hJW_eq_AE) hJW_ge_E
        (F1.map fun y i => y (j * (J0 * W) + i)) (by simp [hF1_pos]) (by simpa [List.length_map, T0] using hF1_ln)
      exact ⟨wnet, hwv, hwl, fun y hy => hwo _ (List.mem_map.mpr ⟨y, hy, rfl⟩)⟩)
  -- Stage C Pass 2: Disjoint junction windows of length 8 * W
  let F2 := F1.map (applyCEs pass1Net)
  have hF2_pos : 0 < F2.length := by simp [F2, hF1_pos]
  have hF2_ln : ln (F2.length : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat) := by simpa [F2, F1, T0] using hFln
  let wins2 := (List.range (B_win - 1)).map fun j => ((j + 1) * (J0 * W) - 4 * W, 8 * W)
  have h8W_le_AE : 8 * W ≤ A0 * E := by rw [← hJW_eq_AE]; exact Nat.mul_le_mul_right W hJ0_ge8
  have h8W_ge_E : E ≤ 8 * W := by
    have hpos : 0 < 8 * (4096 * g0) := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    calc E ≤ 8 * (4096 * g0) * E := Nat.le_mul_of_pos_left E hpos
      _ = 8 * W := by dsimp only [W]; exact Nat.mul_assoc 8 (4096 * g0) E
  obtain ⟨pass2Net, hp2_val, _, hp2_len, hp2_ok⟩ := exists_disjoint_windows_pass (M := N) (C := treePrice) wins2
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have h1 : 4 * W ≤ (j + 1) * (J0 * W) :=
        Nat.le_trans (Nat.mul_le_mul_right W (by omega : 4 ≤ J0)) (Nat.le_mul_of_pos_left _ (by omega))
      have h2 : (j + 1) * (J0 * W) + 4 * W ≤ (j + 2) * (J0 * W) := by
        rw [Nat.succ_mul (j + 1)]; exact Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega : 4 ≤ J0)) _
      have h3 : (j + 2) * (J0 * W) ≤ B_win * (J0 * W) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [N]; omega)
    (pairwise_range_windows _ fun i j hij _ => by
      have h1 : 4 * W ≤ (i + 1) * (J0 * W) :=
        Nat.le_trans (Nat.mul_le_mul_right W (by omega : 4 ≤ J0)) (Nat.le_mul_of_pos_left _ (by omega))
      have h2 : (i + 1) * (J0 * W) + 8 * W ≤ (j + 1) * (J0 * W) := by
        have : (i + 1) * (J0 * W) + J0 * W ≤ (j + 1) * (J0 * W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have : 8 * W ≤ J0 * W := Nat.mul_le_mul_right W hJ0_ge8; omega
      dsimp only; omega)
    F2 (D / 8)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
      obtain ⟨wnet, hwv, hwl, hwo⟩ := local_window_at (e := e) (kT := kT) (n := 8 * W) he
        (Nat.mul_pos (by decide) hW_pos) (Nat.dvd_trans hdvd_W (Nat.dvd_mul_left W 8))
        h8W_le_AE h8W_ge_E
        (F2.map fun y i => y (((j + 1) * (J0 * W) - 4 * W) + i)) (by simp [hF2_pos]) (by simpa [List.length_map, T0] using hF2_ln)
      exact ⟨wnet, hwv, hwl, fun y hy => hwo _ (List.mem_map.mpr ⟨y, hy, rfl⟩)⟩)
  -- Assemble full network
  let net := gatherNet ++ sweepNet ++ pass1Net ++ pass2Net
  have hnet_val : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N := fun g hg => by
    dsimp only [net] at hg
    rcases List.mem_append.mp hg with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · exact hgs_val g h12
      · exact hp1_val g h3
    · exact hp2_val g h4
  have hnet_len : (net.length : Rat) ≤ stepPrice * (N : Rat) := by
    have hJ0_rat : (0 : Rat) < (J0 : Rat) := rat_natCast_pos hJ0_pos
    have h1 : (gatherNet.length : Rat) ≤ 2 * ((m0 + 2 : Nat) : Rat) * (N : Rat) := by
      have h := Rat.natCast_le_natCast.mpr (by rw [← hN_eq] at hg_len; exact hg_len)
      simp only [Rat.natCast_mul] at h; exact h
    have h2 : (sweepNet.length : Rat) ≤ ((2 + 264 * t0 : Nat) : Rat) / (J0 : Rat) * (N : Rat) := by
      have hnat : J0 * sweepNet.length ≤ (2 + 264 * t0) * N := by
        calc J0 * sweepNet.length ≤ J0 * ((2 + 264 * t0) * B * V) := Nat.mul_le_mul_left J0 hs_len
          _ = (2 + 264 * t0) * (B * (J0 * V)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (2 + 264 * t0) * N := by rw [hJV_eq_W, ← hN_eq]
      have h := Rat.natCast_le_natCast.mpr hnat; simp only [Rat.natCast_mul] at h
      have hdiv := (rat_le_div_iff hJ0_rat).mpr (by rw [Rat.mul_comm]; exact h)
      suffices ∀ a b c d : Rat, 0 < d → a ≤ (b * c) / d → a ≤ (b / d) * c from
        this (sweepNet.length : Rat) ((2 + 264 * t0 : Nat) : Rat) (N : Rat) (J0 : Rat) hJ0_rat hdiv
      intro a b c d hd hab; grind
    have h3 : (pass1Net.length : Rat) ≤ treePrice * (N : Rat) := by
      have hsum : (wins1.map Prod.snd).sum = N := by
        dsimp only [wins1]; rw [List.map_map]; exact list_sum_map_const B_win (J0 * W)
      rwa [hsum] at hp1_len
    have h4 : (pass2Net.length : Rat) ≤ (8 / (J0 : Rat)) * treePrice * (N : Rat) := by
      have hsum : (wins2.map Prod.snd).sum = (B_win - 1) * (8 * W) := by
        dsimp only [wins2]; rw [List.map_map]; exact list_sum_map_const (B_win - 1) (8 * W)
      rw [hsum] at hp2_len
      have hnat : J0 * ((B_win - 1) * (8 * W)) ≤ 8 * N := by
        calc J0 * ((B_win - 1) * (8 * W)) = 8 * ((B_win - 1) * (J0 * W)) := by
              simp only [Nat.mul_left_comm]
          _ ≤ 8 * (B_win * (J0 * W)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have hrat := Rat.natCast_le_natCast.mpr hnat
      rw [Rat.natCast_mul J0 _, Rat.natCast_mul 8 N] at hrat
      have hle_s : (((B_win - 1) * (8 * W) : Nat) : Rat) ≤ (8 / (J0 : Rat)) * (N : Rat) := by
        have hdiv := (rat_le_div_iff hJ0_rat).mpr (by rw [Rat.mul_comm]; exact hrat)
        suffices ∀ a c d : Rat, 0 < d → a ≤ 8 * c / d → a ≤ 8 / d * c from this _ (N : Rat) (J0 : Rat) hJ0_rat hdiv
        intro a c d hd ha; grind
      have hmul := rat_mul_le_mul_of_nonneg_right hle_s treePrice_nonneg
      rw [Rat.mul_comm _ treePrice, Rat.mul_comm _ treePrice] at hmul
      refine Rat.le_trans (Rat.le_trans hp2_len hmul) ?_
      suffices ∀ a b c : Rat, b * (a * c) ≤ a * b * c from this (8 / (J0 : Rat)) treePrice (N : Rat)
      intro a b c; grind
    dsimp only [net]; simp only [List.length_append, Rat.natCast_add]; unfold stepPrice
    suffices ∀ l1 l2 l3 l4 a b c n : Rat,
        l1 ≤ a * n → l2 ≤ b * n → l3 ≤ c * n → l4 ≤ (8 / (J0 : Rat)) * c * n →
        l1 + l2 + l3 + l4 ≤ (a + b + (1 + 8 / (J0 : Rat)) * c) * n from
      this (gatherNet.length : Rat) (sweepNet.length : Rat) (pass1Net.length : Rat) (pass2Net.length : Rat)
        (2 * ((m0 + 2 : Nat) : Rat)) (((2 + 264 * t0 : Nat) : Rat) / (J0 : Rat)) treePrice (N : Rat) h1 h2 h3 h4
    intro l1 l2 l3 l4 a b c n h1' h2' h3' h4'; grind
  -- Window coverage for every x ∈ F
  refine ⟨net, hnet_val, hnet_len, fun x hx => ?_⟩
  let v := applyCEs (gatherNet ++ sweepNet) x
  let v1 := applyCEs pass1Net v
  let v2 := applyCEs pass2Net v1
  have hv2_eq : applyCEs net x = v2 := by dsimp only [net, v2, v1, v]; rw [applyCEs_append, applyCEs_append]
  rw [hv2_eq]
  have ⟨hpreB, hsufB⟩ := hstageB x hx
  let z := countZerosRange 0 N x
  have hz_le : z ≤ N := countZerosRange_le 0 N x
  let q := min (B_win - 1) (z / (J0 * W))
  have hq_le1 : q ≤ B_win - 1 := Nat.min_le_left _ _
  have hq_lt : q < B_win := by omega
  by_cases hcase1 : (q = 0 ∨ q * (J0 * W) + W ≤ z) ∧ (q + 1 = B_win ∨ z + W ≤ (q + 1) * (J0 * W))
  · -- Pass 1 window q covers z
    have hw_mem : (q * (J0 * W), J0 * W) ∈ wins1 := List.mem_map.mpr ⟨q, List.mem_range.mpr hq_lt, rfl⟩
    have hloc := hp1_ok _ hw_mem v (List.mem_map.mpr ⟨x, hx, rfl⟩); dsimp only at hloc
    have hL_le : q * (J0 * W) ≤ (q + 1) * (J0 * W) := Nat.mul_le_mul_right _ (by omega)
    have hU_le : (q + 1) * (J0 * W) ≤ N := Nat.mul_le_mul_right _ (by omega)
    have hpre : countOnesRange 0 (q * (J0 * W)) v1 ≤ D / 8 + D / 8 := by
      rcases hcase1.1 with hq0 | hqge
      · rw [hq0, Nat.zero_mul]; simp [countOnesRange, sumFin]
      · have hqB : q * J0 + 1 ≤ B := by
          have : (q + 1) * J0 ≤ B_win * J0 := Nat.mul_le_mul_right J0 (by omega)
          rw [Nat.succ_mul] at this; dsimp only [B]; omega
        have hle_v := hpreB (q * J0) hqB (by rw [Nat.succ_mul, Nat.mul_assoc]; exact hqge)
        rw [Nat.mul_assoc] at hle_v
        exact Nat.le_trans (countOnesRange_applyCEs_prefix_le (fun g hg => (hp1_val g hg).1) v) hle_v
    have hsuf : countZerosRange ((q + 1) * (J0 * W)) (N - (q + 1) * (J0 * W)) v1 ≤ D / 8 + D / 8 := by
      by_cases hqend : q + 1 = B_win
      · rw [hqend, show N - B_win * (J0 * W) = 0 by dsimp only [N]; omega]; simp [countZerosRange, sumFin]
      · have hqle : z + W ≤ (q + 1) * (J0 * W) := hcase1.2.resolve_left hqend
        have hq1_lt : q + 1 < B_win := Nat.lt_of_le_of_ne hq_lt hqend
        let i := (B_win - (q + 1)) * J0
        have hiB : i + 1 ≤ B := by
          have h1 : B_win - (q + 1) + 1 ≤ B_win :=
            ((fun r b (h : r + 1 < b) => by omega) : ∀ r b, r + 1 < b → b - (r + 1) + 1 ≤ b) q B_win hq1_lt
          have h2 : (B_win - (q + 1)) * J0 + J0 ≤ B_win * J0 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right J0 h1
          dsimp only [i, B]; omega
        have hBi : (B - i) * W = (q + 1) * (J0 * W) := by
          have : B - i = (q + 1) * J0 := by dsimp only [B, i]; rw [← Nat.sub_mul, Nat.sub_sub_self (Nat.le_of_lt hq1_lt)]
          rw [this, Nat.mul_assoc]
        have hiW : i * W = N - (q + 1) * (J0 * W) := by
          dsimp only [N, i]; rw [Nat.mul_assoc, ← Nat.sub_mul]
        have hcut : z ≤ (B - (i + 1)) * W := by
          have : (B - (i + 1)) * W + W = (q + 1) * (J0 * W) := by
            rw [← hBi, show B - i = B - (i + 1) + 1 by omega, Nat.succ_mul]
          omega
        have hle_v := hsufB i hiB hcut; rw [hBi, hiW] at hle_v
        exact Nat.le_trans (countZerosRange_applyCEs_suffix_le hU_le hp1_val v) hle_v
    have hglob := global_cutError_of_window (M := N) hL_le hU_le v1
    rw [show (q + 1) * (J0 * W) - q * (J0 * W) = J0 * W by rw [Nat.succ_mul]; omega] at hglob
    change cutError N v1 ≤ _ + cutError (J0 * W) (fun i => applyCEs pass1Net v (q * (J0 * W) + i)) at hglob
    have hv1_le : cutError N v1 ≤ D := by omega
    exact Nat.le_trans (cutError_applyCEs_le hp2_val v1) hv1_le
  · -- Pass 2 junction window covers z
    have hJW_pos : 0 < J0 * W := Nat.mul_pos hJ0_pos hW_pos
    have hex_j : ∃ j, 1 ≤ j ∧ j < B_win ∧ j * (J0 * W) ≤ z + W ∧ z ≤ j * (J0 * W) + W := by
      by_cases h1 : q = 0 ∨ q * (J0 * W) + W ≤ z
      · have h2 : ¬(q + 1 = B_win ∨ z + W ≤ (q + 1) * (J0 * W)) := fun h => hcase1 ⟨h1, h⟩
        have hq_ne : q + 1 ≠ B_win := fun h => h2 (Or.inl h)
        have hzw_gt : ¬(z + W ≤ (q + 1) * (J0 * W)) := fun h => h2 (Or.inr h)
        have hq_lt1 : q < B_win - 1 := Nat.lt_of_le_of_ne hq_le1 fun heq => hq_ne (by omega)
        have hq_eq : q = z / (J0 * W) := by
          by_cases hle : B_win - 1 ≤ z / (J0 * W)
          · exfalso; have : q = B_win - 1 := Nat.min_eq_left hle; omega
          · exact Nat.min_eq_right (Nat.le_of_not_le hle)
        have hz_lt : z < (q + 1) * (J0 * W) := by
          have hdm := Nat.div_add_mod z (J0 * W); have hmod := Nat.mod_lt z hJW_pos
          rw [← hq_eq, Nat.mul_comm (J0 * W) q] at hdm; rw [Nat.succ_mul]; omega
        exact ⟨q + 1, Nat.succ_pos q, Nat.lt_of_le_of_ne hq_lt hq_ne, by omega, by omega⟩
      · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => h1 (Or.inl h0)
        have hz_ge : q * (J0 * W) ≤ z := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self z (J0 * W))
        have hz_lt : z < q * (J0 * W) + W := Nat.lt_of_not_ge fun hge => h1 (Or.inr hge)
        exact ⟨q, hq_pos, hq_lt, by omega, by omega⟩
    obtain ⟨j, hj1, hjB, hj_lo, hj_hi⟩ := hex_j
    let L := j * (J0 * W) - 4 * W; let U := L + 8 * W
    have h4W_le : 4 * W ≤ j * (J0 * W) :=
      Nat.le_trans (Nat.mul_le_mul_right W (by omega : 4 ≤ J0)) (Nat.le_mul_of_pos_left _ hj1)
    have hU_le : U ≤ N := by
      have h1 : j * (J0 * W) + 4 * W ≤ (j + 1) * (J0 * W) := by
        rw [Nat.succ_mul j]; exact Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega : 4 ≤ J0)) _
      have h2 : (j + 1) * (J0 * W) ≤ N := Nat.mul_le_mul_right _ hjB
      dsimp only [U, L]; omega
    have hw_mem : (L, 8 * W) ∈ wins2 :=
      List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by simp [L, show j - 1 + 1 = j by omega]⟩
    have hloc := hp2_ok _ hw_mem v1 (List.mem_map.mpr ⟨v, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩); dsimp only at hloc
    have hp12_val : ∀ g ∈ pass1Net ++ pass2Net, g.1 < g.2 ∧ g.2 < N := fun g hg =>
      (List.mem_append.mp hg).elim (hp1_val g) (hp2_val g)
    have hv2_p12 : v2 = applyCEs (pass1Net ++ pass2Net) v := by dsimp only [v2, v1]; rw [applyCEs_append]
    have hpre : countOnesRange 0 L v2 ≤ D / 8 + D / 8 := by
      let i := j * J0 - 4
      have h4_le_jJ : 4 ≤ j * J0 := Nat.le_trans (by omega : 4 ≤ J0) (Nat.le_mul_of_pos_left J0 hj1)
      have hiB : i + 1 ≤ B := by
        have : j * J0 ≤ B_win * J0 := Nat.mul_le_mul_right J0 (by omega); dsimp only [i, B]; omega
      have hcut : (i + 1) * W ≤ z := by
        have : (i + 1) * W + 3 * W = j * (J0 * W) := by dsimp only [i]; rw [Nat.succ_mul, Nat.sub_mul, Nat.mul_assoc]; omega
        omega
      have hle_v := hpreB i hiB hcut; rw [show i * W = L by dsimp only [i, L]; rw [Nat.sub_mul, Nat.mul_assoc]] at hle_v
      rw [hv2_p12]; exact Nat.le_trans (countOnesRange_applyCEs_prefix_le (fun g hg => (hp12_val g hg).1) v) hle_v
    have hsuf : countZerosRange U (N - U) v2 ≤ D / 8 + D / 8 := by
      let i := B - (j * J0 + 4)
      have hjJ4_le_B : j * J0 + 4 ≤ B := by
        have : j * J0 + J0 ≤ B_win * J0 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right J0 hjB
        dsimp only [B]; omega
      have hiB : i + 1 ≤ B := by
        have : 4 ≤ j * J0 := Nat.le_trans (by omega : 4 ≤ J0) (Nat.le_mul_of_pos_left J0 hj1); dsimp only [i]; omega
      have hBi : (B - i) * W = U := by
        rw [show B - i = j * J0 + 4 by dsimp only [i]; omega, Nat.add_mul, Nat.mul_assoc]; dsimp only [U, L]; omega
      have hiW : i * W = N - U := by
        have : (B - i) * W + i * W = N := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), hN_eq]
        omega
      have hcut : z ≤ (B - (i + 1)) * W := by
        rw [show B - (i + 1) = j * J0 + 3 by dsimp only [i]; omega, Nat.add_mul, Nat.mul_assoc]; omega
      have hle_v := hsufB i hiB hcut; rw [hBi, hiW] at hle_v
      rw [hv2_p12]; exact Nat.le_trans (countZerosRange_applyCEs_suffix_le hU_le hp12_val v) hle_v
    have hglob := global_cutError_of_window (M := N) (L := L) (U := U) (by dsimp only [U]; omega) hU_le v2
    rw [show U - L = 8 * W by dsimp only [U]; omega] at hglob
    change cutError N v2 ≤ _ + cutError (8 * W) (fun i => applyCEs pass2Net v1 (L + i)) at hglob
    change cutError N v2 ≤ D; omega

end PolarSweepStep

end
