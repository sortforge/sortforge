module

public import ReserveLiftCover
public import PolarSweepCert
public import PolarSweepEnd
public import PolarSweepStep

/-!
# `PolarSweep`: Unconditional Prescribed-Family Contractor (`paper/polar_sweep.tex` Theorem 1)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Combines:
- Lemma 3 (`PolarSweepStep.exists_polar_step`) with high-sentinel padding/pruning (`ReserveLiftWindow.pruneNet`)
  for the large-allowance phase (`e ≥ d0`, decreasing `e` by `b0 = 2^64` per step),
- Lemma 4 (`PolarSweepEnd.exists_small_allowance_halver`) for the small-allowance phase (`e < d0`),
- Exact `m = 64` rate certificate (`PolarSweepCert.total_rate_le`)

to prove `PolarSweep.hasPrescribedFamilyContractor : ReserveLiftCover.HasPrescribedFamilyContractor`
unconditionally (`cost ≤ 1.794350 * R * n` for all `R ≥ 2^208`).
-/

@[expose] public section

namespace PolarSweep

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow ReserveLiftCover
open PolarSweepConc PolarSweepCert PolarSweepEnd PolarSweepStep

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

private theorem stepPrice_nonneg : (0 : Rat) ≤ stepPrice := by
  unfold stepPrice treePrice gammaLo ln2Lo m0; rw [h0_val, J0_val, t0_val]; grind

private theorem exists_pow2_sandwich : ∀ T : Nat, 1 ≤ T → ∃ k : Nat, 2 ^ k ≤ T ∧ T < 2 * 2 ^ k := by
  intro T
  refine Nat.strongRecOn T fun T ih hT => ?_
  by_cases h1 : T = 1
  · exact ⟨0, by omega, by omega⟩
  · have hhalf : 1 ≤ T / 2 := by omega
    have hlt : T / 2 < T := by omega
    obtain ⟨k, hk1, hk2⟩ := ih (T / 2) hlt hhalf
    exact ⟨k + 1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩

private theorem exists_exp_init {n T0 : Nat} (hT0 : T0 < n) :
    ∀ m : Nat, n ≤ 2 ^ m * T0 → ∃ e : Nat, e ≤ m ∧ 1 ≤ e ∧ n ≤ 2 ^ e * T0 ∧ 2 ^ (e - 1) * T0 < n := by
  intro m; induction m with
  | zero => intro h; simp only [Nat.pow_zero, Nat.one_mul] at h; omega
  | succ k ih =>
    intro hle
    by_cases hk : n ≤ 2 ^ k * T0
    · obtain ⟨e, he1, he2, he3, he4⟩ := ih hk
      exact ⟨e, by omega, he2, he3, he4⟩
    · exact ⟨k + 1, Nat.le_refl _, by omega, hle, by simpa only [Nat.add_sub_cancel] using Nat.lt_of_not_ge hk⟩

private theorem exists_small_phase :
    ∀ (e kT n : Nat) (_hn : 1 ≤ n) (F : List (Nat → Bool)) (_hFpos : 0 < F.length)
      (_hFln : ln (F.length : Rat) ≤ QReal.ofRat ((16 * 2 ^ kT : Nat) : Rat))
      (_hFerr : ∀ x ∈ F, cutError n x ≤ 2 ^ e * 2 ^ kT),
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) ∧
        net.length ≤ e * 2 ^ 15 * n ∧
        ∀ x ∈ F, cutError n (applyCEs net x) ≤ 2 ^ kT := by
  intro e; induction e with
  | zero =>
    intro kT n _ F _ _ hFerr
    exact ⟨[], fun _ h => (by cases h), by simp, fun x hx => by simpa [applyCEs] using hFerr x hx⟩
  | succ k ih =>
    intro kT n hn F hFpos hFln hFerr
    have hT0_pos : 1 ≤ 2 ^ kT := Nat.pow_pos (by decide)
    have hw_ge : 2 ^ kT ≤ 2 ^ k * 2 ^ kT := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hFerr2 : ∀ x ∈ F, cutError n x ≤ 2 * (2 ^ k * 2 ^ kT) := fun x hx => by
      have := hFerr x hx; rwa [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at this
    obtain ⟨snet, hsv, hsl, hso⟩ := exists_small_allowance_halver (N := n) (T0 := 2 ^ kT) (w := 2 ^ k * 2 ^ kT)
      hn hT0_pos hw_ge F hFpos hFln hFerr2
    obtain ⟨rnet, hrv, hrl, hro⟩ := ih kT n hn (F.map (applyCEs snet)) (by simp [hFpos])
      (by simpa [List.length_map] using hFln)
      (fun y hy => by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hso x hx)
    refine ⟨snet ++ rnet, fun g hg => (List.mem_append.mp hg).elim (hsv g) (hrv g), ?_, fun x hx => by
      rw [applyCEs_append]; exact hro _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
    simp only [List.length_append]
    have hmul : (k + 1) * 2 ^ 15 * n = 2 ^ 15 * n + k * 2 ^ 15 * n := by
      rw [Nat.succ_mul, Nat.add_mul]; omega
    omega

private theorem exists_padded_polar_step {e kT n : Nat} (he : d0 ≤ e) (hn : 1 ≤ n)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hFln : ln (F.length : Rat) ≤ QReal.ofRat ((16 * 2 ^ kT : Nat) : Rat))
    (hFerr : ∀ x ∈ F, cutError n x ≤ 2 ^ e * 2 ^ kT) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) ∧
      (net.length : Rat) ≤ stepPrice * ((n : Rat) + (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat)) ∧
      ∀ x ∈ F, cutError n (applyCEs net x) ≤ 2 ^ (e - b0) * 2 ^ kT := by
  let E := 2 ^ e * 2 ^ kT; let W := 4096 * g0 * E; let winLen := J0 * W
  have hE_pos : 0 < E := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hwin_eq : winLen = A0 * E := by dsimp only [winLen, W, A0]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hwin_pos : 0 < winLen := by rw [hwin_eq]; exact Nat.mul_pos (by rw [A0_val]; omega) hE_pos
  let B_win := (n + winLen - 1) / winLen
  have hBwin : 1 ≤ B_win := by
    have : 1 * winLen ≤ n + winLen - 1 := by omega
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_div_cancel 1 hwin_pos).symm) (Nat.div_le_div_right this)
  let N_pad := B_win * winLen
  have hn_le_pad : n ≤ N_pad := by
    have hdm := Nat.div_add_mod (n + winLen - 1) winLen
    have hmod := Nat.mod_lt (n + winLen - 1) hwin_pos
    rw [Nat.mul_comm] at hdm; dsimp only [N_pad, B_win]; omega
  have hpad_le : N_pad ≤ n + winLen := by
    have hle := Nat.div_mul_le_self (n + winLen - 1) winLen
    dsimp only [N_pad, B_win]; omega
  let padWord : (Nat → Bool) → (Nat → Bool) := fun x w => if w < n then x w else true
  let F_pad := F.map padWord
  have hFpad_err : ∀ y ∈ F_pad, cutError N_pad y ≤ E := fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [cutError_pad_high hn_le_pad x]; exact hFerr x hx
  obtain ⟨padNet, hpad_val, hpad_len, hpad_ok⟩ := exists_polar_step (e := e) (kT := kT) (B_win := B_win)
    he hBwin F_pad (by simp [F_pad, hFpos]) (by simpa [F_pad, List.length_map] using hFln) hFpad_err
  let net := pruneNet n padNet
  refine ⟨net, pruneNet_valid fun g hg => (hpad_val g hg).1, ?_, fun x hx => ?_⟩
  · have hlen_le : (net.length : Rat) ≤ (padNet.length : Rat) := Rat.natCast_le_natCast.mpr (pruneNet_length_le n padNet)
    have hN_rat : (N_pad : Rat) ≤ (n : Rat) + (A0 : Rat) * (E : Rat) := by
      have h := Rat.natCast_le_natCast.mpr (by rw [hwin_eq] at hpad_le; exact hpad_le)
      rwa [Rat.natCast_add, Rat.natCast_mul A0 E] at h
    have hmul := rat_mul_le_mul_of_nonneg_right hN_rat stepPrice_nonneg
    rw [Rat.mul_comm _ stepPrice, Rat.mul_comm _ stepPrice] at hmul
    exact Rat.le_trans hlen_le (Rat.le_trans hpad_len hmul)
  · rw [cutError_pruneNet_eq hn_le_pad hpad_val x]
    exact hpad_ok (padWord x) (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem exists_large_phase (q : Nat) :
    ∀ (e kT n : Nat), e < d0 + q * b0 → 1 ≤ n →
      ∀ F : List (Nat → Bool), 0 < F.length →
        ln (F.length : Rat) ≤ QReal.ofRat ((16 * 2 ^ kT : Nat) : Rat) →
        (∀ x ∈ F, cutError n x ≤ 2 ^ e * 2 ^ kT) →
        ∃ (e_rem steps : Nat) (net : List (Nat × Nat)),
          e_rem < d0 ∧
          e_rem + steps * b0 = e ∧
          (∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) ∧
          (net.length : Rat) ≤ stepPrice * ((steps : Rat) * (n : Rat) + 2 * (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat)) ∧
          ∀ x ∈ F, cutError n (applyCEs net x) ≤ 2 ^ e_rem * 2 ^ kT := by
  induction q with
  | zero =>
    intro e kT n he hn F _ _ hFerr
    refine ⟨e, 0, [], by omega, by omega, fun _ h => (by cases h), ?_, fun x hx => by simpa [applyCEs] using hFerr x hx⟩
    have hnn : (0 : Rat) ≤ (0 : Rat) * (n : Rat) + 2 * (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat) := by
      have hAE := rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le A0)) (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ e * 2 ^ kT)))
      suffices ∀ a eR : Rat, 0 ≤ a * eR → 0 ≤ 0 * (n : Rat) + 2 * a * eR from this (A0 : Rat) ((2 ^ e * 2 ^ kT : Nat) : Rat) hAE
      intro a eR hx; grind
    simpa using rat_mul_nonneg stepPrice_nonneg hnn
  | succ m ih =>
    intro e kT n he hn F hFpos hFln hFerr
    by_cases hlt : e < d0
    · refine ⟨e, 0, [], hlt, by omega, fun _ h => (by cases h), ?_, fun x hx => by simpa [applyCEs] using hFerr x hx⟩
      have hnn : (0 : Rat) ≤ (0 : Rat) * (n : Rat) + 2 * (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat) := by
        have hAE := rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le A0)) (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ e * 2 ^ kT)))
        suffices ∀ a eR : Rat, 0 ≤ a * eR → 0 ≤ 0 * (n : Rat) + 2 * a * eR from this (A0 : Rat) ((2 ^ e * 2 ^ kT : Nat) : Rat) hAE
        intro a eR hx; grind
      simpa using rat_mul_nonneg stepPrice_nonneg hnn
    · have hge : d0 ≤ e := Nat.le_of_not_lt hlt
      have hb_le_e : b0 ≤ e := by have := step_exp_bounds; omega
      have he' : e - b0 < d0 + m * b0 := by rw [Nat.succ_mul] at he; omega
      obtain ⟨snet, hsv, hsl, hso⟩ := exists_padded_polar_step hge hn F hFpos hFln hFerr
      obtain ⟨e_rem, steps, rnet, hrem_lt, hrem_eq, hrv, hrl, hro⟩ := ih (e - b0) kT n he' hn
        (F.map (applyCEs snet)) (by simp [hFpos]) (by simpa [List.length_map] using hFln)
        (fun y hy => by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hso x hx)
      refine ⟨e_rem, steps + 1, snet ++ rnet, hrem_lt, by rw [Nat.succ_mul]; omega,
        fun g hg => (List.mem_append.mp hg).elim (hsv g) (hrv g), ?_,
        fun x hx => by rw [applyCEs_append]; exact hro _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
      have h2D_le_E : 2 * (2 ^ (e - b0) * 2 ^ kT) ≤ 2 ^ e * 2 ^ kT := by
        have h1 : 1 ≤ b0 := by rw [b0_val]; omega
        calc 2 * (2 ^ (e - b0) * 2 ^ kT) = (2 ^ 1 * 2 ^ (e - b0)) * 2 ^ kT := by rw [Nat.pow_one, Nat.mul_assoc]
          _ = 2 ^ (1 + (e - b0)) * 2 ^ kT := by rw [← Nat.pow_add]
          _ ≤ 2 ^ e * 2 ^ kT := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h2Dr : 2 * ((2 ^ (e - b0) * 2 ^ kT : Nat) : Rat) ≤ ((2 ^ e * 2 ^ kT : Nat) : Rat) := by
        have h := Rat.natCast_le_natCast.mpr h2D_le_E; rwa [Rat.natCast_mul] at h
      have hA_nn : (0 : Rat) ≤ (A0 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le A0)
      have hA_mul : (A0 : Rat) * (2 * ((2 ^ (e - b0) * 2 ^ kT : Nat) : Rat)) ≤ (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat) := by
        rw [Rat.mul_comm (A0 : Rat), Rat.mul_comm (A0 : Rat)]; exact rat_mul_le_mul_of_nonneg_right h2Dr hA_nn
      have hsum_in : ((n : Rat) + (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat)) +
          ((steps : Rat) * (n : Rat) + 2 * (A0 : Rat) * ((2 ^ (e - b0) * 2 ^ kT : Nat) : Rat)) ≤
          ((steps + 1 : Nat) : Rat) * (n : Rat) + 2 * (A0 : Rat) * ((2 ^ e * 2 ^ kT : Nat) : Rat) := by
        rw [Rat.natCast_add]
        suffices ∀ nR a eR dR sR : Rat, a * (2 * dR) ≤ a * eR → (nR + a * eR) + (sR * nR + 2 * a * dR) ≤ (sR + 1) * nR + 2 * a * eR from
          this (n : Rat) (A0 : Rat) ((2 ^ e * 2 ^ kT : Nat) : Rat) ((2 ^ (e - b0) * 2 ^ kT : Nat) : Rat) (steps : Rat) hA_mul
        intro nR a eR dR sR h; grind
      have hmul_sp := rat_mul_le_mul_of_nonneg_right hsum_in stepPrice_nonneg
      rw [Rat.mul_comm _ stepPrice, Rat.mul_comm _ stepPrice] at hmul_sp
      rw [List.length_append, Rat.natCast_add]
      have hadd := rat_add_le_add hsl hrl
      refine Rat.le_trans hadd (Rat.le_trans ?_ hmul_sp)
      suffices ∀ p x y : Rat, p * x + p * y ≤ p * (x + y) from this stepPrice _ _
      intro p x y; grind

/-- **Main Theorem (`paper/polar_sweep.tex`, Theorem 1):** Unconditional prescribed-family
    contractor with rate `≤ 1.794350 * R * n` for all `R ≥ 2^208`. -/
theorem hasPrescribedFamilyContractor : HasPrescribedFamilyContractor := by
  intro R n T hR hn hT hn_le F hFpos hFln _
  by_cases hnT : n ≤ T
  · exact ⟨[], fun _ h => (by cases h), by simp, fun x _ => Nat.le_trans (cutError_le n x) hnT⟩
  · have hTn : T < n := Nat.lt_of_not_ge hnT
    obtain ⟨kT, hT0_le, hT_lt⟩ := exists_pow2_sandwich T hT
    let T0 := 2 ^ kT
    have hT0_lt_n : T0 < n := Nat.lt_of_le_of_lt hT0_le hTn
    have hn_le_R1 : n ≤ 2 ^ (R + 1) * T0 := by
      calc n ≤ 2 ^ R * T := hn_le
        _ ≤ 2 ^ R * (2 * T0) := Nat.mul_le_mul_left _ (Nat.le_of_lt hT_lt)
        _ = 2 ^ (R + 1) * T0 := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 T0, ← Nat.mul_assoc]
    obtain ⟨e0, he0_le, he0_pos, hn_le_e0, hprev_lt⟩ := exists_exp_init hT0_lt_n (R + 1) hn_le_R1
    have hE0_le_2n : 2 ^ e0 * T0 ≤ 2 * n := by
      have : 2 ^ e0 = 2 * 2 ^ (e0 - 1) := by
        calc 2 ^ e0 = 2 ^ ((e0 - 1) + 1) := by rw [Nat.sub_add_cancel he0_pos]
          _ = 2 * 2 ^ (e0 - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_assoc]; omega
    have hFln16 : ln (F.length : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat) :=
      QReal.le_trans hFln (QReal.ofRat_le_ofRat.mpr (Rat.natCast_le_natCast.mpr (by omega)))
    have hFerr0 : ∀ x ∈ F, cutError n x ≤ 2 ^ e0 * T0 := fun x _ => Nat.le_trans (cutError_le n x) hn_le_e0
    have hq_bound : e0 < d0 + (e0 + 1) * b0 := by
      have hb1 : 1 ≤ b0 := by rw [b0_val]; omega
      have : e0 + 1 ≤ (e0 + 1) * b0 := Nat.le_mul_of_pos_right _ hb1
      omega
    obtain ⟨e_rem, steps, net1, hrem_lt, hrem_eq, h1v, h1l, h1o⟩ :=
      exists_large_phase (e0 + 1) e0 kT n hq_bound hn F hFpos hFln16 hFerr0
    obtain ⟨net2, h2v, h2l, h2o⟩ := exists_small_phase e_rem kT n hn (F.map (applyCEs net1))
      (by simp [hFpos]) (by simpa [List.length_map, T0] using hFln16)
      (fun y hy => by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact h1o x hx)
    refine ⟨net1 ++ net2, fun g hg => (List.mem_append.mp hg).elim (h1v g) (h2v g), ?_, fun x hx => ?_⟩
    · have hb_pos : (0 : Rat) < (b0 : Rat) := rat_natCast_pos (by rw [b0_val]; omega)
      have hn_nn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
      have hsteps_le : steps * b0 ≤ R + 1 := by omega
      have hsteps_rat : (steps : Rat) * (b0 : Rat) ≤ ((R + 1 : Nat) : Rat) := by
        have := Rat.natCast_le_natCast.mpr hsteps_le; rwa [Rat.natCast_mul] at this
      have h1a : stepPrice * ((steps : Rat) * (n : Rat)) ≤ (179434975 / 100000000 : Rat) * ((R + 1 : Nat) : Rat) * (n : Rat) := by
        have hsb : stepPrice * (steps : Rat) = (stepPrice / (b0 : Rat)) * ((steps : Rat) * (b0 : Rat)) := by
          suffices ∀ p s b : Rat, 0 < b → p * s = (p / b) * (s * b) from this stepPrice (steps : Rat) (b0 : Rat) hb_pos
          intro p s b hb; grind
        have hstep_div := Rat.le_of_lt stepPrice_div_b_lt
        have hsb_nn : (0 : Rat) ≤ (steps : Rat) * (b0 : Rat) := rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le steps)) (Rat.le_of_lt hb_pos)
        have h1 := rat_mul_le_mul_of_nonneg_right hstep_div hsb_nn
        have h2 : (179434975 / 100000000 : Rat) * ((steps : Rat) * (b0 : Rat)) ≤ (179434975 / 100000000 : Rat) * ((R + 1 : Nat) : Rat) := by
          rw [Rat.mul_comm _ ((steps : Rat) * _), Rat.mul_comm _ ((R + 1 : Nat) : Rat)]
          exact rat_mul_le_mul_of_nonneg_right hsteps_rat (by grind)
        have h3 := rat_mul_le_mul_of_nonneg_right (Rat.le_trans h1 h2) hn_nn
        rw [← hsb] at h3; rw [← Rat.mul_assoc]; exact h3
      have h1b : stepPrice * (2 * (A0 : Rat) * ((2 ^ e0 * T0 : Nat) : Rat)) ≤ ((2 ^ 111 * b0 : Nat) : Rat) * (n : Rat) := by
        have hE_rat : ((2 ^ e0 * T0 : Nat) : Rat) ≤ 2 * (n : Rat) := by
          have := Rat.natCast_le_natCast.mpr hE0_le_2n; rwa [Rat.natCast_mul 2 n] at this
        have hcoeff_nn : (0 : Rat) ≤ 2 * (A0 : Rat) * stepPrice :=
          rat_mul_nonneg (rat_mul_nonneg (by grind) (Rat.natCast_le_natCast.mpr (Nat.zero_le A0))) stepPrice_nonneg
        have h1 := rat_mul_le_mul_of_nonneg_right hE_rat hcoeff_nn
        have h2 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt four_A_stepPrice_lt) hn_nn
        refine Rat.le_trans ?_ (Rat.le_trans h1 (Rat.le_trans ?_ h2))
        · suffices ∀ p a e : Rat, p * (2 * a * e) ≤ e * (2 * a * p) from this stepPrice (A0 : Rat) ((2 ^ e0 * T0 : Nat) : Rat)
          intro p a e; grind
        · suffices ∀ nR a p : Rat, 2 * nR * (2 * a * p) ≤ 4 * a * p * nR from this (n : Rat) (A0 : Rat) stepPrice
          intro nR a p; grind
      have h2_rat : (net2.length : Rat) ≤ ((2 ^ 15 * d0 : Nat) : Rat) * (n : Rat) := by
        have hnat : net2.length ≤ (2 ^ 15 * d0) * n := by
          calc net2.length ≤ e_rem * 2 ^ 15 * n := h2l
            _ ≤ d0 * 2 ^ 15 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (Nat.le_of_lt hrem_lt))
            _ = (2 ^ 15 * d0) * n := by rw [Nat.mul_comm d0 (2 ^ 15)]
        have h := Rat.natCast_le_natCast.mpr hnat; rwa [Rat.natCast_mul] at h
      have htot_rat : ((net1 ++ net2).length : Rat) ≤ (179435 / 100000 : Rat) * (R : Rat) * (n : Rat) := by
        have h1_split : (net1.length : Rat) ≤ (179434975 / 100000000 : Rat) * ((R + 1 : Nat) : Rat) * (n : Rat) + ((2 ^ 111 * b0 : Nat) : Rat) * (n : Rat) := by
          have hadd := rat_add_le_add h1a h1b
          refine Rat.le_trans h1l (Rat.le_trans ?_ hadd)
          suffices ∀ p x y : Rat, p * (x + y) ≤ p * x + p * y from this stepPrice _ _
          intro p x y; grind
        have hrate := rat_mul_le_mul_of_nonneg_right (total_rate_le hR) hn_nn
        simp only [List.length_append, Rat.natCast_add]
        have h12 := rat_add_le_add h1_split h2_rat
        refine Rat.le_trans h12 (Rat.le_trans ?_ hrate)
        suffices ∀ a b c nR : Rat, a * nR + c * nR + b * nR ≤ (a + b + c) * nR from
          this ((179434975 / 100000000 : Rat) * ((R + 1 : Nat) : Rat)) ((2 ^ 15 * d0 : Nat) : Rat) ((2 ^ 111 * b0 : Nat) : Rat) (n : Rat)
        intro a b c nR; grind
      have hclear : ((100000 * (net1 ++ net2).length : Nat) : Rat) ≤ ((179435 * R * n : Nat) : Rat) := by
        simp only [Rat.natCast_mul]
        suffices ∀ l r nR : Rat, l ≤ (179435 / 100000 : Rat) * r * nR → (100000 : Rat) * l ≤ 179435 * r * nR from
          this ((net1 ++ net2).length : Rat) (R : Rat) (n : Rat) htot_rat
        intro l r nR h; grind
      exact Rat.natCast_le_natCast.mp hclear
    · rw [applyCEs_append]
      exact Nat.le_trans (h2o _ (List.mem_map.mpr ⟨x, hx, rfl⟩)) hT0_le

#print axioms hasPrescribedFamilyContractor

end PolarSweep

end
