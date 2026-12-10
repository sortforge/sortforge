module

public import SubQuadraticSortWrap

/-!
# SubQuadraticSortCHWrap: Soundness of `CHmix5` `Core` & 5-Stage Unconditional Pure-`Nat` Wrap

Pure core Lean 4.35.0 (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`,
standard axioms only):
1. `CHCoreSpec` + `exists_ch_core`: exact all-`2^e` asymmetric `AttRec_2(s1, s2)` core on
   `(nA, nA / invb)` wires with zero-slack recursive cost bound, box contraction (`coDx`), and
   non-box 1-step fallback (`ca1 + ca2p`).
2. `CHStageSpec` + `exists_ch_stage`: one stage of `CHmix5_stageStep` (`Peel_A` + optional `H` +
   deterministic `starPeelNet` on `B` + `Core`), simultaneously proving both box contraction
   (`P + muSC (SC - P) coDx`) and the exact `CHmix5_stageStep` global bound!
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SubQuadraticSortCHWrap

open HalverCore AlgebraicHalvers SubQuadraticSortCert SubQuadraticSortBase SubQuadraticSortWrap

/-! ### Section 1: `CHmix5` Asymmetric `AttRec_2` Core -/

private theorem countOnesRange_applyCEs_shift (off len : Nat) (net : List (Nat × Nat)) (v : Nat → Bool) :
    countOnesRange 0 len (applyCEs net (fun i => v (off + i))) =
      countOnesRange off len (applyCEs (shiftNet off net) v) := by
  apply sumFin_congr; intro k _
  have hsh := applyCEs_shift off net v k
  have hfn : (fun i => v (i + off)) = (fun i => v (off + i)) := by funext i; rw [Nat.add_comm]
  rw [hfn, Nat.add_comm k off] at hsh
  simp only [Nat.zero_add, hsh]

/-- Exact specification bundle for one `CHmix5` asymmetric `(nA, nA / invb)` `AttRec_2(s1, s2)` core. -/
structure CHCoreSpec where
  invb : Nat
  s1 : Nat
  s2 : Nat
  dA1 : Nat
  dA2 : Nat
  dH1 : Nat
  dB1 : Nat
  dB2 : Nat
  crADn : Nat
  crAUp : Nat
  crtDn : Nat
  crtUp : Nat
  x2m1 : Nat
  coDx : Nat
  P1 : Nat
  tinyA1 : Nat
  boxes1 : List (Nat × Nat × Nat)
  P2 : Nat
  tinyA2 : Nat
  boxes2 : List (Nat × Nat × Nat)
  cCA1P : Nat
  cCH1P : Nat
  coreNum : Nat
  coreDen : Nat
  hinvb_pow : ∃ k, invb = 2 ^ k
  hs1_pow : ∃ k, 1 ≤ k ∧ s1 = 2 ^ k
  hs2_pow : ∃ k, 1 ≤ k ∧ s2 = 2 ^ k
  hdA1 : 1 ≤ dA1
  hdA2 : 1 ≤ dA2
  hdH1 : 1 ≤ dH1
  hdB1 : 1 ≤ dB1
  hdB2 : 1 ≤ dB2
  hdvd_H1 : invb ∣ s1 ∧ (s1 / invb) ∣ dH1
  hdvd_B1 : (s1 - 1) ∣ dB1
  hdvd_B2 : (s2 - 1) ∣ dB2
  hcrA_le : crADn ≤ crAUp
  hcrt_le : crtDn ≤ crtUp
  hcrt_lt : crtDn < SC
  hP1_le : P1 ≤ SC
  hP2_le : P2 ≤ SC
  hcoDx_le : coDx ≤ SC
  hs1_x2m1 : s1 * x2m1 ≤ crADn
  hs2_dx : s2 * muSC coDx crAUp ≤ crADn
  hfp : P1 + muSC (muSC (SC - P1) coDx) (P2 + muSC (SC - P2) coDx) ≤ coDx
  hchH1 : chEntryOk dH1 invb s1 400 199 SC crtUp x2m1 = true
  hpeelB1 : verifyCorePeelB s1 dB1 crtUp x2m1 crtDn 64 = true
  hpeelB2 : verifyCorePeelB s2 dB2 crtUp (muSC coDx crAUp) crtDn 64 = true
  hslope1 : verifySlopeBoxes dA1 (s1 - 1) 1 (s1 * crAUp) (invb * SC) P1 SC tinyA1 boxes1 = true
  hslope2 : verifySlopeBoxes dA2 (s2 - 1) 1 (s2 * muSC coDx crAUp) (invb * SC) P2 SC tinyA2 boxes2 = true
  hboxes1_lt : ∀ b ∈ boxes1, 1 ≤ b.1 ∧ b.1 < 2 ^ 64
  hboxes2_lt : ∀ b ∈ boxes2, 1 ≤ b.1 ∧ b.1 < 2 ^ 64
  htiny1_lt : tinyA1 < 2 ^ 64
  htiny2_lt : tinyA2 < 2 ^ 64
  hsmall_s : 3 * (s1 - 1) < 2 ^ 64 ∧ 3 * (s2 - 1) < 2 ^ 64 ∧ s1 < 2 ^ 64
  hcurveCA1 : ∀ i, i ≤ 200 →
    let v := getCol BITS_V MASK_V cCA1P i
    (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V cCA1P (i - 1)) v) = true ∧
    (match i with
      | 0 => true
      | _ =>
        let xSC := ceilDiv (i * s1 * SC) (200 * 1)
        let cap := natMin (ceilDiv ((s1 - 1) * SC) 1) xSC
        Nat.ble cap v || chEntryOk dA1 (s1 - 1) 1 400 199 SC xSC v) = true
  hcurveCH1 : ∀ i, i ≤ 200 →
    let v := getCol BITS_V MASK_V cCH1P i
    (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V cCH1P (i - 1)) v) = true ∧
    (match i with
      | 0 => true
      | _ =>
        let xSC := ceilDiv (i * (s1 + invb) * SC) (200 * s1)
        let cap := natMin (ceilDiv (invb * SC) s1) xSC
        Nat.ble cap v || chEntryOk dH1 invb s1 400 199 SC xSC v) = true
  hcoreDen_pos : 0 < coreDen
  hcost_rec : ∀ nA, invb * s1 * s2 ∣ nA →
    coreDen * (dA1 * ((s1 - 1) * (nA / s1)) + dH1 * (nA / s1) + dB1 * ((nA / invb) / s1) +
               dA2 * ((s2 - 1) * ((nA / s1) / s2)) + dB2 * (((nA / invb) / s1) / s2)) +
      coreNum * (nA / s1) + coreNum * ((nA / s1) / s2) ≤ coreNum * nA
  hbase_cost : ∀ e, invb ∣ 2 ^ e → 2 ^ e < invb * s1 * s2 →
    ∃ k, 2 ^ e + 2 ^ e / invb ≤ 2 ^ k ∧ coreDen * (k * (k + 1) * 2 ^ k / 4) ≤ coreNum * 2 ^ e

/-- Existence & soundness of `CHmix5` `Core(nA)` for every power-of-2 `nA = 2^e` with `invb ∣ 2^e`. -/
theorem exists_ch_core (C : CHCoreSpec) :
    ∀ e : Nat, C.invb ∣ 2 ^ e →
      let nA := 2 ^ e
      let nB := nA / C.invb
      ∃ core : List (Nat × Nat),
        (∀ g ∈ core, g.1 < g.2 ∧ g.2 < nA + nB) ∧
        C.coreDen * core.length ≤ C.coreNum * nA ∧
        (∀ v : Nat → Bool,
          countOnesRange 0 nA v * SC ≤ C.crADn * nB →
          countOnesRange 0 (nA + nB) v * SC ≤ C.crtDn * nB →
          countOnesRange 0 nA (applyCEs core v) * SC ≤ C.coDx * countOnesRange 0 nA v) ∧
        (∀ s : Nat, 0 < s → C.invb * C.s1 * C.s2 ∣ nA → SC ∣ (s * nA) →
          let m := s * nA
          let Mb := s * C.invb
          let sc1 := s * C.s1
          ∀ v : Nat → Bool, ∀ a2p y1h : Nat,
            countOnesRange 0 nA v * SC ≤ a2p * m →
            countOnesRange nA nB v * SC ≤ y1h * m →
            let ca1 := min a2p (min (ceilDiv ((C.s1 - 1) * SC) sc1)
              (ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1))
            let ca2 := a2p - ca1
            let cwH := (a2p + y1h) - ca1
            let ca2p := min ca2 (min (ceilDiv SC sc1)
              (ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb))
            countOnesRange 0 nA (applyCEs core v) * SC ≤ min a2p (ca1 + ca2p) * m) := by
  have hSC_pos : 0 < SC := by decide
  rcases C.hinvb_pow with ⟨ki, hki⟩
  rcases C.hs1_pow with ⟨k1, hk1_pos, hk1⟩
  rcases C.hs2_pow with ⟨k2, hk2_pos, hk2⟩
  have hinvb_pos : 0 < C.invb := by rw [hki]; exact Nat.two_pow_pos _
  have hs1_ge2 : 2 ≤ C.s1 := by
    rw [hk1]; have := Nat.pow_le_pow_right (n := 2) (by omega) hk1_pos; simpa using this
  have hs2_ge2 : 2 ≤ C.s2 := by
    rw [hk2]; have := Nat.pow_le_pow_right (n := 2) (by omega) hk2_pos; simpa using this
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro hdiv_invb
    let nA := 2 ^ e
    let nB := nA / C.invb
    have hnA_pos : 0 < nA := Nat.two_pow_pos e
    have hnB_eq : C.invb * nB = nA := Nat.mul_div_cancel' hdiv_invb
    have hnB_pos : 0 < nB := by
      cases h : nB with | zero => rw [h, Nat.mul_zero] at hnB_eq; omega | succ _ => omega
    by_cases hbase : nA < C.invb * C.s1 * C.s2
    · rcases C.hbase_cost e hdiv_invb hbase with ⟨k, hle_pow, hcost_b⟩
      rcases exists_sortingNet_any_le_pow2 hle_pow with ⟨net, hsort, hlen⟩
      refine ⟨net, hsort.1, ?_, ?_, ?_⟩
      · have hlen_div : net.length ≤ k * (k + 1) * 2 ^ k / 4 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact hlen)
        exact Nat.le_trans (Nat.mul_le_mul_left C.coreDen hlen_div) hcost_b
      · intro v _ ht
        have htot_lt : countOnesRange 0 (nA + nB) v < nB := by
          have h1 : countOnesRange 0 (nA + nB) v * SC < SC * nB :=
            Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_right C.hcrt_lt hnB_pos)
          rw [Nat.mul_comm SC nB] at h1
          exact Nat.lt_of_mul_lt_mul_right h1
        have h0 : countOnesRange 0 nA (applyCEs net v) = 0 := by
          have hs1 := sortingNet_ones_left hsort v
          dsimp only [nA, nB] at htot_lt hs1 ⊢
          rw [hs1]; omega
        dsimp only [nA] at h0; rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      · intro _ _ hdvd
        exfalso
        have hle := Nat.le_of_dvd hnA_pos hdvd
        omega
    · -- Recursive case: `C.invb * C.s1 * C.s2 ≤ nA`, so `ki + k1 + k2 ≤ e`!
      have he_ge : ki + k1 + k2 ≤ e := by
        have hprod : C.invb * C.s1 * C.s2 = 2 ^ (ki + k1 + k2) := by
          rw [hki, hk1, hk2, Nat.pow_add, Nat.pow_add]
        rw [hprod] at hbase
        apply Classical.byContradiction; intro hlt
        have := Nat.pow_lt_pow_right (a := 2) (by omega) (by omega : e < ki + k1 + k2)
        omega
      have hdiv_all : C.invb * C.s1 * C.s2 ∣ nA := by
        have hprod : C.invb * C.s1 * C.s2 = 2 ^ (ki + k1 + k2) := by
          rw [hki, hk1, hk2, Nat.pow_add, Nat.pow_add]
        rw [hprod]; exact Nat.pow_dvd_pow 2 he_ge
      have hdiv_s1 : C.s1 ∣ nA := Nat.dvd_trans (⟨C.invb * C.s2, by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]⟩) hdiv_all
      have hnA1_eq : 2 ^ (e - k1) = nA / C.s1 := by
        dsimp only [nA]; rw [hk1]
        have : 2 ^ e = 2 ^ (e - k1) * 2 ^ k1 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [this, Nat.mul_div_cancel _ (Nat.two_pow_pos k1)]
      have hnA2_eq : 2 ^ (e - k1 - k2) = (nA / C.s1) / C.s2 := by
        rw [← hnA1_eq, hk2]
        have : 2 ^ (e - k1) = 2 ^ (e - k1 - k2) * 2 ^ k2 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [this, Nat.mul_div_cancel _ (Nat.two_pow_pos k2)]
      have hdiv_invb1 : C.invb ∣ 2 ^ (e - k1) := by rw [hki]; exact Nat.pow_dvd_pow 2 (by omega)
      have hdiv_invb2 : C.invb ∣ 2 ^ (e - k1 - k2) := by rw [hki]; exact Nat.pow_dvd_pow 2 (by omega)
      let nA1 := nA / C.s1
      let nB1 := nB / C.s1
      let nA2 := nA1 / C.s2
      let nB2 := nB1 / C.s2
      have hnA1_pos : 0 < nA1 := by dsimp only [nA1]; rw [← hnA1_eq]; exact Nat.two_pow_pos _
      have hnA2_pos : 0 < nA2 := by dsimp only [nA2, nA1]; rw [← hnA2_eq]; exact Nat.two_pow_pos _
      have hs1_nA1 : C.s1 * nA1 = nA := Nat.mul_div_cancel' hdiv_s1
      have hdiv_s2_1 : C.s2 ∣ nA1 := by dsimp only [nA1]; rw [← hnA1_eq, hk2]; exact Nat.pow_dvd_pow 2 (by omega)
      have hs2_nA2 : C.s2 * nA2 = nA1 := Nat.mul_div_cancel' hdiv_s2_1
      have hdiv_B_s1 : C.s1 ∣ nB := by
        have h1 : C.invb * C.s1 ∣ C.invb * nB := by rw [hnB_eq]; exact Nat.dvd_trans (⟨C.s2, rfl⟩) hdiv_all
        rcases h1 with ⟨q, hq⟩
        exact ⟨q, Nat.eq_of_mul_eq_mul_left hinvb_pos (by rw [← Nat.mul_assoc]; exact hq)⟩
      have hs1_nB1 : C.s1 * nB1 = nB := Nat.mul_div_cancel' hdiv_B_s1
      have hnB1_eq : nA1 / C.invb = nB1 := by
        have h1 : C.s1 * (C.invb * nB1) = C.s1 * nA1 := by
          rw [← Nat.mul_left_comm, hs1_nB1, hnB_eq, hs1_nA1]
        have h2 : C.invb * nB1 = nA1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < C.s1) h1
        rw [← h2, Nat.mul_div_cancel_left _ hinvb_pos]
      have hnB1_pos : 0 < nB1 := by
        cases h : nB1 with | zero => rw [h, Nat.mul_zero] at hs1_nB1; omega | succ _ => omega
      have hdiv_B1_s2 : C.s2 ∣ nB1 := by
        have h1 : C.invb * C.s1 * C.s2 ∣ C.invb * (C.s1 * nB1) := by rw [hs1_nB1, hnB_eq]; exact hdiv_all
        rcases h1 with ⟨q, hq⟩
        have h2 : (C.invb * C.s1) * nB1 = (C.invb * C.s1) * (C.s2 * q) := by
          simp only [Nat.mul_assoc] at hq ⊢; exact hq
        exact ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hinvb_pos (by omega)) h2⟩
      have hs2_nB2 : C.s2 * nB2 = nB1 := Nat.mul_div_cancel' hdiv_B1_s2
      have hnB2_eq : nA2 / C.invb = nB2 := by
        have h1 : C.s2 * (C.invb * nB2) = C.s2 * nA2 := by
          rw [← Nat.mul_left_comm, hs2_nB2, hs2_nA2, ← hnB1_eq]
          exact Nat.mul_div_cancel' (by dsimp only [nA1]; rw [← hnA1_eq]; exact hdiv_invb1)
        have h2 : C.invb * nB2 = nA2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < C.s2) h1
        rw [← h2, Nat.mul_div_cancel_left _ hinvb_pos]
      have hnB2_pos : 0 < nB2 := by
        cases h : nB2 with | zero => rw [h, Nat.mul_zero] at hs2_nB2; omega | succ _ => omega
      -- Recursive sub-cores via IH:
      rcases ih (e - k1) (by omega) hdiv_invb1 with ⟨core1, hcore1_std, hcore1_len, hcore1_box, _⟩
      rcases ih (e - k1 - k2) (by omega) hdiv_invb2 with ⟨core2, hcore2_std, hcore2_len, hcore2_box, _⟩
      rw [hnA1_eq] at hcore1_std hcore1_len hcore1_box
      rw [hnB1_eq] at hcore1_std hcore1_box
      rw [hnA2_eq] at hcore2_std hcore2_len hcore2_box
      rw [hnB2_eq] at hcore2_std hcore2_box
      -- Construct constituent halvers & peels!
      let nL1 := (C.s1 - 1) * nA1
      have hnL1_pos : 0 < nL1 := Nat.mul_pos (by omega) hnA1_pos
      have hnL1_add : nL1 + nA1 = nA := by
        dsimp only [nL1]; rw [Nat.sub_mul, Nat.one_mul, hs1_nA1]; have : nA1 ≤ nA := Nat.div_le_self ..; omega
      rcases exists_asym_1s_multi_halver (nL := nL1) (nR := nA1) (d := C.dA1) (knum := C.s1 - 1) (kden := 1)
        hnL1_pos hnA1_pos C.hdA1 (by omega) (by omega) (by dsimp only [nL1]; simp [Nat.mul_comm]) (Or.inl rfl)
        (some (C.s1, 1, 200, C.cCA1P))
        (fun _ _ _ _ h => by cases h; exact ⟨by omega, by omega, by omega, C.hcurveCA1⟩)
        (some (C.s1 * C.crAUp, C.invb * SC, C.P1, C.tinyA1, C.boxes1))
        (fun _ _ _ _ _ h => by
          cases h
          exact ⟨Nat.mul_pos hinvb_pos hSC_pos, C.hsmall_s.1, by decide, C.htiny1_lt, C.hboxes1_lt, C.hslope1⟩)
        none (fun _ _ h => by cases h) with ⟨peelA1, hpA1_bip, hpA1_len, hpA1_crv, hpA1_slp, _⟩
      have hrat_H1 : nA1 * C.s1 = nB * C.invb := by rw [Nat.mul_comm nA1 C.s1, hs1_nA1, Nat.mul_comm nB C.invb, hnB_eq]
      rcases exists_asym_1s_multi_halver (nL := nA1) (nR := nB) (d := C.dH1) (knum := C.invb) (kden := C.s1)
        hnA1_pos hnB_pos C.hdH1 hinvb_pos (by omega) hrat_H1 (Or.inr C.hdvd_H1)
        (some (C.s1 + C.invb, C.s1, 200, C.cCH1P))
        (fun _ _ _ _ h => by cases h; exact ⟨by omega, by omega, by omega, C.hcurveCH1⟩)
        none (fun _ _ _ _ _ h => by cases h)
        (some (C.crtUp, C.x2m1)) (fun _ _ h => by cases h; exact C.hchH1) with ⟨H1, hH1_bip, hH1_len, hH1_crv, _, hH1_pt⟩
      rcases verifyCorePeelB_exists C.hpeelB1 hs1_ge2 C.hdB1 C.hdvd_B1 (by omega) nB1 hnB1_pos with
        ⟨peelB1, hpB1_bip, hpB1_len, hpB1_snd⟩
      let nL2 := (C.s2 - 1) * nA2
      have hnL2_pos : 0 < nL2 := Nat.mul_pos (by omega) hnA2_pos
      have hnL2_add : nL2 + nA2 = nA1 := by
        dsimp only [nL2]; rw [Nat.sub_mul, Nat.one_mul, hs2_nA2]; have : nA2 ≤ nA1 := Nat.div_le_self ..; omega
      rcases exists_asym_1s_multi_halver (nL := nL2) (nR := nA2) (d := C.dA2) (knum := C.s2 - 1) (kden := 1)
        hnL2_pos hnA2_pos C.hdA2 (by omega) (by omega) (by dsimp only [nL2]; simp [Nat.mul_comm]) (Or.inl rfl)
        none (fun _ _ _ _ h => by cases h)
        (some (C.s2 * muSC C.coDx C.crAUp, C.invb * SC, C.P2, C.tinyA2, C.boxes2))
        (fun _ _ _ _ _ h => by
          cases h
          exact ⟨Nat.mul_pos hinvb_pos hSC_pos, C.hsmall_s.2.1, by decide, C.htiny2_lt, C.hboxes2_lt, C.hslope2⟩)
        none (fun _ _ h => by cases h) with ⟨peelA2, hpA2_bip, hpA2_len, _, hpA2_slp, _⟩
      rcases verifyCorePeelB_exists C.hpeelB2 hs2_ge2 C.hdB2 C.hdvd_B2 (by omega) nB2 hnB2_pos with
        ⟨peelB2, hpB2_bip, hpB2_len, hpB2_snd⟩
      -- Assemble `core` on `[0, nA + nB)`:
      -- 1. `peelA1` on `[0, nA)` (splits `A_1 = [0, nL1)` and `A_2 = [nL1, nA)`)
      -- 2. `shiftNet nL1 H1` on `[nL1, nA + nB)` (`A_2` vs `B`)
      -- 3. `shiftNet nA peelB1` on `[nA, nA + nB)` (splits `B_1 = [nA, nA + nB1)` and `B_2`)
      -- 4. `shiftNet nL1 core1` on `[nL1, nA + nB1)` (`A_2` vs `B_1`)
      -- 5. `shiftNet nL1 peelA2` on `[nL1, nA)` (splits `A_{21} = [nL1, nL1 + nL2)` and `A_{22} = [nL1 + nL2, nA)`)
      -- 6. `shiftNet nA peelB2` on `[nA, nA + nB1)` (splits `B_{11} = [nA, nA + nB2)` and `B_{12}`)
      -- 7. `shiftNet (nL1 + nL2) core2` on `[nL1 + nL2, nA + nB2)` (`A_{22}` vs `B_{11}`)
      let afterH1 := shiftNet nA peelB1 ++ shiftNet nL1 core1 ++
                     shiftNet nL1 peelA2 ++ shiftNet nA peelB2 ++ shiftNet (nL1 + nL2) core2
      let core := peelA1 ++ shiftNet nL1 H1 ++ afterH1
      have hB1_add : nB1 + (C.s1 - 1) * nB1 = nB := by
        rw [Nat.sub_mul, Nat.one_mul, hs1_nB1]; have : nB1 ≤ nB := Nat.div_le_self ..; omega
      have hB2_add : nB2 + (C.s2 - 1) * nB2 = nB1 := by
        rw [Nat.sub_mul, Nat.one_mul, hs2_nB2]; have : nB2 ≤ nB1 := Nat.div_le_self ..; omega
      have hafterH1_std : ∀ g ∈ afterH1, nL1 ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < nA + nB := by
        intro g hg
        simp only [afterH1, List.mem_append, shiftNet, List.mem_map] at hg
        rcases hg with ((((⟨g', h, rfl⟩ | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩)
        · have := isAsymBipNet_valid hpB1_bip g' h; omega
        · have := hcore1_std g' h; have : nB1 ≤ nB := Nat.div_le_self ..; omega
        · have := isAsymBipNet_valid hpA2_bip g' h; omega
        · have := isAsymBipNet_valid hpB2_bip g' h; have : nB1 ≤ nB := Nat.div_le_self ..; omega
        · have := hcore2_std g' h
          have h1 : nB2 ≤ nB1 := Nat.div_le_self ..
          have h2 : nB1 ≤ nB := Nat.div_le_self ..
          change g'.1 < g'.2 ∧ g'.2 < nA2 + nB2 at this
          omega
      have hcore_std : ∀ g ∈ core, g.1 < g.2 ∧ g.2 < nA + nB := by
        intro g hg
        simp only [core, List.mem_append, shiftNet, List.mem_map] at hg
        rcases hg with (h1 | ⟨g', h2, rfl⟩) | h3
        · have := isAsymBipNet_valid hpA1_bip g h1; omega
        · have := isAsymBipNet_valid hH1_bip g' h2; omega
        · exact ⟨(hafterH1_std g h3).2.1, (hafterH1_std g h3).2.2⟩
      -- Cost bound!
      have hcore_len : C.coreDen * core.length ≤ C.coreNum * nA := by
        have hlen_le : core.length ≤
            (C.dA1 * ((C.s1 - 1) * nA1) + C.dH1 * nA1 + C.dB1 * nB1 +
             C.dA2 * ((C.s2 - 1) * nA2) + C.dB2 * nB2) + core1.length + core2.length := by
          simp only [core, afterH1, List.length_append, shiftNet_length]
          dsimp only [nL1, nL2] at hpA1_len hpA2_len
          omega
        have h1 := Nat.mul_le_mul_left C.coreDen hlen_le
        rw [Nat.mul_add, Nat.mul_add] at h1
        have hrec := C.hcost_rec nA hdiv_all
        dsimp only [nA1, nA2, nB1, nB2, nB] at h1 hcore1_len hcore2_len ⊢
        omega
      -- Box contraction (`inBox = true`)!
      have hcore_box : ∀ v : Nat → Bool,
          countOnesRange 0 nA v * SC ≤ C.crADn * nB →
          countOnesRange 0 (nA + nB) v * SC ≤ C.crtDn * nB →
          countOnesRange 0 nA (applyCEs core v) * SC ≤ C.coDx * countOnesRange 0 nA v := by
        intro v ha_b ht_b
        -- Step 1A: `peelA1` on `[0, nA)` -> `v1`
        let v1 := applyCEs peelA1 v
        have hpA1_rng : ∀ g ∈ peelA1, 0 ≤ g.1 ∧ g.1 < 0 + nA ∧ 0 ≤ g.2 ∧ g.2 < 0 + nA := fun g hg => by
          have := isAsymBipNet_valid hpA1_bip g hg; omega
        have hv1_A : countOnesRange 0 nA v1 = countOnesRange 0 nA v := countOnesRange_applyCEs_inside hpA1_rng v
        have hv1_B : countOnesRange nA nB v1 = countOnesRange nA nB v :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpA1_rng g hg; omega), Or.inl (by have := hpA1_rng g hg; omega)⟩) v
        have hxm1 : countOnesRange 0 (nL1 + nA1) v * (C.invb * SC) ≤ (C.s1 * C.crAUp) * nA1 := by
          rw [hnL1_add]
          calc countOnesRange 0 nA v * (C.invb * SC)
              = C.invb * (countOnesRange 0 nA v * SC) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ C.invb * (C.crADn * nB) := Nat.mul_le_mul_left C.invb ha_b
            _ ≤ C.invb * (C.crAUp * nB) := Nat.mul_le_mul_left C.invb (Nat.mul_le_mul_right nB C.hcrA_le)
            _ = C.crAUp * nA := by rw [← hnB_eq]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = (C.s1 * C.crAUp) * nA1 := by rw [← hs1_nA1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have ha1_slp : countOnesRange 0 nL1 v1 * SC ≤ C.P1 * countOnesRange 0 nA v := by
          have := hpA1_slp _ _ _ _ _ rfl v hxm1; rwa [hnL1_add] at this
        have ha1_le : countOnesRange 0 nL1 v1 ≤ countOnesRange 0 nA v := by
          rw [← hv1_A]; have := countOnesRange_add 0 nL1 nA1 v1; rw [hnL1_add] at this; omega
        have ha2_eq : countOnesRange nL1 nA1 v1 = countOnesRange 0 nA v - countOnesRange 0 nL1 v1 := by
          have := countOnesRange_add 0 nL1 nA1 v1; rw [Nat.zero_add, hnL1_add, hv1_A] at this; omega
        -- Step 1B: `shiftNet nL1 H1` on `[nL1, nA + nB)` -> `v2`
        let v2 := applyCEs (shiftNet nL1 H1) v1
        have hv2_A1 : countOnesRange 0 nL1 v2 = countOnesRange 0 nL1 v1 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v1
        have hv1_A2B_le : countOnesRange nL1 (nA1 + nB) v1 ≤ countOnesRange 0 (nA + nB) v := by
          have h1 := countOnesRange_add 0 nL1 (nA1 + nB) v1
          have h2 : countOnesRange 0 (nA + nB) v1 = countOnesRange 0 (nA + nB) v := by
            rw [countOnesRange_add, countOnesRange_add, Nat.zero_add, hv1_A, hv1_B]
          rw [Nat.zero_add, show nL1 + (nA1 + nB) = nA + nB by omega, h2] at h1; omega
        have hv2_A2_le_v1 : countOnesRange nL1 nA1 v2 ≤ countOnesRange nL1 nA1 v1 :=
          countOnesRange_applyCEs_le_prefix (off := nL1) (len := nA1 + nB) (k := nA1) (by omega)
            (fun g hg => by
              simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
              have := isAsymBipNet_valid hH1_bip g' hg'; exact ⟨by omega, by omega, by omega⟩) v1
        have hv2_A2_x2m1 : countOnesRange nL1 nA1 v2 * SC ≤ C.x2m1 * nB := by
          let uH : Nat → Bool := fun i => v1 (nL1 + i)
          have huH_tot : countOnesRange 0 (nA1 + nB) uH = countOnesRange nL1 (nA1 + nB) v1 := by
            apply sumFin_congr; intro k _; simp [uH]
          have huH_out : countOnesRange 0 nA1 (applyCEs H1 uH) = countOnesRange nL1 nA1 v2 :=
            countOnesRange_applyCEs_shift nL1 nA1 H1 v1
          rw [← huH_out]
          exact hH1_pt _ _ rfl uH (by
            rw [huH_tot]; exact Nat.le_trans (Nat.mul_le_mul_right SC hv1_A2B_le)
              (Nat.le_trans ht_b (Nat.mul_le_mul_right nB C.hcrt_le)))
        have hv2_A2_crADn : countOnesRange nL1 nA1 v2 * SC ≤ C.crADn * nB1 := by
          apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < C.s1)
          calc C.s1 * (countOnesRange nL1 nA1 v2 * SC)
              ≤ C.s1 * (C.x2m1 * nB) := Nat.mul_le_mul_left C.s1 hv2_A2_x2m1
            _ = (C.s1 * C.x2m1) * nB := (Nat.mul_assoc ..).symm
            _ ≤ C.crADn * nB := Nat.mul_le_mul_right nB C.hs1_x2m1
            _ = C.s1 * (C.crADn * nB1) := by rw [← hs1_nB1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hv2_A2B_eq : countOnesRange nL1 (nA1 + nB) v2 = countOnesRange nL1 (nA1 + nB) v1 :=
          countOnesRange_applyCEs_inside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
            have := isAsymBipNet_valid hH1_bip g' hg'; omega) v1
        -- Step 1C: `shiftNet nA peelB1` on `[nA, nA + nB)` -> `v3`
        let v3 := applyCEs (shiftNet nA peelB1) v2
        have hv3_A1 : countOnesRange 0 nL1 v3 = countOnesRange 0 nL1 v2 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v2
        have hv3_A2 : countOnesRange nL1 nA1 v3 = countOnesRange nL1 nA1 v2 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v2
        have hv3_tot_crtDn : countOnesRange nL1 (nA1 + nB1) v3 * SC ≤ C.crtDn * nB1 := by
          let uB : Nat → Bool := fun i => v2 (nA + i)
          have huB_B : countOnesRange 0 (C.s1 * nB1) uB = countOnesRange nA nB v2 := by
            rw [hs1_nB1]; apply sumFin_congr; intro k _; simp [uB]
          have huB_out : countOnesRange 0 nB1 (applyCEs peelB1 uB) = countOnesRange nA nB1 v3 :=
            countOnesRange_applyCEs_shift nA nB1 peelB1 v2
          have hsp_v2 : countOnesRange nL1 nA1 v2 + countOnesRange nA nB v2 = countOnesRange nL1 (nA1 + nB) v2 := by
            simpa [hnL1_add] using (countOnesRange_add nL1 nA1 nB v2).symm
          have hsp_v3 : countOnesRange nL1 (nA1 + nB1) v3 = countOnesRange nL1 nA1 v2 + countOnesRange nA nB1 v3 := by
            rw [countOnesRange_add, hv3_A2, hnL1_add]
          rw [hsp_v3, ← huB_out]
          exact hpB1_snd uB (countOnesRange nL1 nA1 v2) (by rw [hs1_nB1]; exact hv2_A2_x2m1)
            (by rw [huB_B, hsp_v2, hv2_A2B_eq, hs1_nB1]
                exact Nat.le_trans (Nat.mul_le_mul_right SC hv1_A2B_le) (Nat.le_trans ht_b (Nat.mul_le_mul_right nB C.hcrt_le)))
        -- Step 1D: `shiftNet nL1 core1` on `[nL1, nA + nB1)` -> `v4`
        let v4 := applyCEs (shiftNet nL1 core1) v3
        have hv4_A1 : countOnesRange 0 nL1 v4 = countOnesRange 0 nL1 v3 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v3
        have hv4_A2_dx : countOnesRange nL1 nA1 v4 * SC ≤ C.coDx * countOnesRange nL1 nA1 v2 := by
          let u1 : Nat → Bool := fun i => v3 (nL1 + i)
          have hu1_A : countOnesRange 0 nA1 u1 = countOnesRange nL1 nA1 v2 := by
            rw [← hv3_A2]; apply sumFin_congr; intro k _; simp [u1]
          have hu1_T : countOnesRange 0 (nA1 + nB1) u1 = countOnesRange nL1 (nA1 + nB1) v3 := by
            apply sumFin_congr; intro k _; simp [u1]
          have hu1_out : countOnesRange 0 nA1 (applyCEs core1 u1) = countOnesRange nL1 nA1 v4 :=
            countOnesRange_applyCEs_shift nL1 nA1 core1 v3
          rw [← hu1_out, ← hu1_A]
          exact hcore1_box u1 (by rw [hu1_A]; exact hv2_A2_crADn) (by rw [hu1_T]; exact hv3_tot_crtDn)
        have hv4_A2_dx_v1 : countOnesRange nL1 nA1 v4 * SC ≤ C.coDx * countOnesRange nL1 nA1 v1 :=
          Nat.le_trans hv4_A2_dx (Nat.mul_le_mul_left C.coDx hv2_A2_le_v1)
        have hv4_A2_mu : countOnesRange nL1 nA1 v4 * SC ≤ muSC C.coDx C.crAUp * nB1 := by
          apply Nat.le_of_mul_le_mul_right _ hSC_pos
          calc countOnesRange nL1 nA1 v4 * SC * SC
              ≤ (C.coDx * countOnesRange nL1 nA1 v2) * SC := Nat.mul_le_mul_right SC hv4_A2_dx
            _ = C.coDx * (countOnesRange nL1 nA1 v2 * SC) := Nat.mul_assoc ..
            _ ≤ C.coDx * (C.crAUp * nB1) := Nat.mul_le_mul_left C.coDx (Nat.le_trans hv2_A2_crADn (Nat.mul_le_mul_right nB1 C.hcrA_le))
            _ = (C.coDx * C.crAUp) * nB1 := (Nat.mul_assoc ..).symm
            _ ≤ (SC * muSC C.coDx C.crAUp) * nB1 := Nat.mul_le_mul_right nB1 (muSC_spec C.coDx C.crAUp)
            _ = muSC C.coDx C.crAUp * nB1 * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hv4_tot_crtDn : countOnesRange nL1 (nA1 + nB1) v4 * SC ≤ C.crtDn * nB1 := by
          have := countOnesRange_applyCEs_inside (lo := nL1) (len := nA1 + nB1) (net := shiftNet nL1 core1)
            (fun g hg => by
              simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
              have := hcore1_std g' hg'; omega) v3
          rw [this]; exact hv3_tot_crtDn
        -- Step 2A: `shiftNet nL1 peelA2` on `[nL1, nA)` -> `v5`
        let v5 := applyCEs (shiftNet nL1 peelA2) v4
        have hv5_A1 : countOnesRange 0 nL1 v5 = countOnesRange 0 nL1 v4 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v4
        have hv5_A2_pres : countOnesRange nL1 nA1 v5 = countOnesRange nL1 nA1 v4 :=
          countOnesRange_applyCEs_inside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
            have := isAsymBipNet_valid hpA2_bip g' hg'; omega) v4
        have hv5_B1_pres : countOnesRange nA nB1 v5 = countOnesRange nA nB1 v4 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
            have := isAsymBipNet_valid hpA2_bip g' hg'; exact ⟨Or.inl (by omega), Or.inl (by omega)⟩) v4
        have ha21_slp : countOnesRange nL1 nL2 v5 * SC ≤ C.P2 * countOnesRange nL1 nA1 v4 := by
          let u2 : Nat → Bool := fun i => v4 (nL1 + i)
          have hu2_tot : countOnesRange 0 (nL2 + nA2) u2 = countOnesRange nL1 nA1 v4 := by
            rw [hnL2_add]; apply sumFin_congr; intro k _; simp [u2]
          have hu2_out : countOnesRange 0 nL2 (applyCEs peelA2 u2) = countOnesRange nL1 nL2 v5 :=
            countOnesRange_applyCEs_shift nL1 nL2 peelA2 v4
          rw [← hu2_out, ← hu2_tot]
          apply hpA2_slp _ _ _ _ _ rfl u2
          rw [hu2_tot]
          have hnB1_mul : C.invb * nB1 = nA1 := by rw [← hnB1_eq]; exact Nat.mul_div_cancel' (by dsimp only [nA1]; rw [← hnA1_eq]; exact hdiv_invb1)
          calc countOnesRange nL1 nA1 v4 * (C.invb * SC)
              = C.invb * (countOnesRange nL1 nA1 v4 * SC) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ C.invb * (muSC C.coDx C.crAUp * nB1) := Nat.mul_le_mul_left C.invb hv4_A2_mu
            _ = muSC C.coDx C.crAUp * nA1 := by rw [← hnB1_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = (C.s2 * muSC C.coDx C.crAUp) * nA2 := by rw [← hs2_nA2]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have ha21_le : countOnesRange nL1 nL2 v5 ≤ countOnesRange nL1 nA1 v4 := by
          rw [← hv5_A2_pres]; have := countOnesRange_add nL1 nL2 nA2 v5; rw [hnL2_add] at this; omega
        have ha22_eq : countOnesRange (nL1 + nL2) nA2 v5 = countOnesRange nL1 nA1 v4 - countOnesRange nL1 nL2 v5 := by
          have := countOnesRange_add nL1 nL2 nA2 v5; rw [hnL2_add, hv5_A2_pres] at this; omega
        have ha22_mu : countOnesRange (nL1 + nL2) nA2 v5 * SC ≤ muSC C.coDx C.crAUp * nB1 :=
          Nat.le_trans (Nat.mul_le_mul_right SC (by omega : countOnesRange (nL1 + nL2) nA2 v5 ≤ countOnesRange nL1 nA1 v4)) hv4_A2_mu
        have ha22_crADn : countOnesRange (nL1 + nL2) nA2 v5 * SC ≤ C.crADn * nB2 := by
          apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < C.s2)
          calc C.s2 * (countOnesRange (nL1 + nL2) nA2 v5 * SC)
              ≤ C.s2 * (muSC C.coDx C.crAUp * nB1) := Nat.mul_le_mul_left C.s2 ha22_mu
            _ = (C.s2 * muSC C.coDx C.crAUp) * nB1 := (Nat.mul_assoc ..).symm
            _ ≤ C.crADn * nB1 := Nat.mul_le_mul_right nB1 C.hs2_dx
            _ = C.s2 * (C.crADn * nB2) := by rw [← hs2_nB2]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        -- Step 2B: `shiftNet nA peelB2` on `[nA, nA + nB1)` -> `v6`
        let v6 := applyCEs (shiftNet nA peelB2) v5
        have hv6_A1 : countOnesRange 0 nL1 v6 = countOnesRange 0 nL1 v5 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v5
        have hv6_A21 : countOnesRange nL1 nL2 v6 = countOnesRange nL1 nL2 v5 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v5
        have hv6_A22 : countOnesRange (nL1 + nL2) nA2 v6 = countOnesRange (nL1 + nL2) nA2 v5 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v5
        have hv6_tot_crtDn : countOnesRange (nL1 + nL2) (nA2 + nB2) v6 * SC ≤ C.crtDn * nB2 := by
          let uB2 : Nat → Bool := fun i => v5 (nA + i)
          have huB2_B : countOnesRange 0 (C.s2 * nB2) uB2 = countOnesRange nA nB1 v5 := by
            rw [hs2_nB2]; apply sumFin_congr; intro k _; simp [uB2]
          have huB2_out : countOnesRange 0 nB2 (applyCEs peelB2 uB2) = countOnesRange nA nB2 v6 :=
            countOnesRange_applyCEs_shift nA nB2 peelB2 v5
          have hsp_v6 : countOnesRange (nL1 + nL2) (nA2 + nB2) v6 = countOnesRange (nL1 + nL2) nA2 v5 + countOnesRange nA nB2 v6 := by
            rw [countOnesRange_add, hv6_A22, show nL1 + nL2 + nA2 = nA by omega]
          have hv5_sub : countOnesRange (nL1 + nL2) nA2 v5 + countOnesRange nA nB1 v5 ≤ countOnesRange nL1 (nA1 + nB1) v4 := by
            have h1 := countOnesRange_add nL1 nA1 nB1 v4
            rw [hnL1_add] at h1; rw [hv5_B1_pres]; omega
          rw [hsp_v6, ← huB2_out]
          exact hpB2_snd uB2 (countOnesRange (nL1 + nL2) nA2 v5) (by rw [hs2_nB2]; exact ha22_mu)
            (by rw [huB2_B, hs2_nB2]
                exact Nat.le_trans (Nat.mul_le_mul_right SC hv5_sub) (Nat.le_trans hv4_tot_crtDn (Nat.mul_le_mul_right nB1 C.hcrt_le)))
        -- Step 2C: `shiftNet (nL1 + nL2) core2` on `[nL1 + nL2, nA + nB2)` -> `v7 = applyCEs core v`!
        let v7 := applyCEs (shiftNet (nL1 + nL2) core2) v6
        have hv7_eq : applyCEs core v = v7 := by
          simp only [core, afterH1, v7, v6, v5, v4, v3, v2, v1, applyCEs_append]
        have hv7_A1 : countOnesRange 0 nL1 v7 = countOnesRange 0 nL1 v1 := by
          rw [← hv2_A1, ← hv3_A1, ← hv4_A1, ← hv5_A1, ← hv6_A1]
          exact countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v6
        have hv7_A21 : countOnesRange nL1 nL2 v7 = countOnesRange nL1 nL2 v5 := by
          rw [← hv6_A21]
          exact countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v6
        have hv7_A22_dx : countOnesRange (nL1 + nL2) nA2 v7 * SC ≤ C.coDx * countOnesRange (nL1 + nL2) nA2 v5 := by
          let u2c : Nat → Bool := fun i => v6 (nL1 + nL2 + i)
          have hu2c_A : countOnesRange 0 nA2 u2c = countOnesRange (nL1 + nL2) nA2 v5 := by
            rw [← hv6_A22]; apply sumFin_congr; intro k _; simp [u2c]
          have hu2c_T : countOnesRange 0 (nA2 + nB2) u2c = countOnesRange (nL1 + nL2) (nA2 + nB2) v6 := by
            apply sumFin_congr; intro k _; simp [u2c]
          have hu2c_out : countOnesRange 0 nA2 (applyCEs core2 u2c) = countOnesRange (nL1 + nL2) nA2 v7 :=
            countOnesRange_applyCEs_shift (nL1 + nL2) nA2 core2 v6
          rw [← hu2c_out, ← hu2c_A]
          exact hcore2_box u2c (by rw [hu2c_A]; exact ha22_crADn) (by rw [hu2c_T]; exact hv6_tot_crtDn)
        have hdecomp : countOnesRange 0 nA v7 =
            countOnesRange 0 nL1 v1 + (countOnesRange nL1 nL2 v5 + countOnesRange (nL1 + nL2) nA2 v7) := by
          have h1 := countOnesRange_add 0 nL1 nA1 v7
          have h2 := countOnesRange_add nL1 nL2 nA2 v7
          rw [Nat.zero_add, hnL1_add] at h1; rw [hnL2_add] at h2
          rw [h1, h2, hv7_A1, hv7_A21]
        rw [hv7_eq, hdecomp]
        exact attrec2_contraction_step C.hP1_le C.hP2_le C.hcoDx_le ha1_le ha1_slp
          (by rw [← ha2_eq]; exact hv4_A2_dx_v1) ha21_le ha21_slp
          (by rw [← ha22_eq]; exact hv7_A22_dx) C.hfp
      -- Fallback bound (`inBox = false`, uses ONLY `peelA1` + `H1` + prefix monotonicity of `afterH1`!)
      have hcore_fb : ∀ s : Nat, 0 < s → C.invb * C.s1 * C.s2 ∣ nA → SC ∣ (s * nA) →
          let m := s * nA
          let Mb := s * C.invb
          let sc1 := s * C.s1
          ∀ v : Nat → Bool, ∀ a2p y1h : Nat,
            countOnesRange 0 nA v * SC ≤ a2p * m →
            countOnesRange nA nB v * SC ≤ y1h * m →
            let ca1 := min a2p (min (ceilDiv ((C.s1 - 1) * SC) sc1)
              (ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1))
            let ca2 := a2p - ca1
            let cwH := (a2p + y1h) - ca1
            let ca2p := min ca2 (min (ceilDiv SC sc1)
              (ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb))
            countOnesRange 0 nA (applyCEs core v) * SC ≤ min a2p (ca1 + ca2p) * m := by
        intro s hs_pos _ hSCm m Mb sc1 v a2p y1h ha2p hy1h ca1 ca2 cwH ca2p
        have hsc1_pos : 0 < sc1 := Nat.mul_pos hs_pos (by omega)
        have hMb_pos : 0 < Mb := Nat.mul_pos hs_pos hinvb_pos
        have hsc1_nA1 : sc1 * nA1 = m := by dsimp only [sc1, m]; rw [Nat.mul_assoc, hs1_nA1]
        have hMb_nB : Mb * nB = m := by dsimp only [Mb, m]; rw [Nat.mul_assoc, hnB_eq]
        have hpref_core : countOnesRange 0 nA (applyCEs core v) ≤ countOnesRange 0 nA v :=
          countOnesRange_applyCEs_le_prefix (off := 0) (len := nA + nB) (k := nA) (by omega)
            (fun g hg => ⟨Nat.zero_le _, (hcore_std g hg).1, by have := (hcore_std g hg).2; omega⟩) v
        by_cases hmin : a2p ≤ ca1 + ca2p
        · rw [Nat.min_eq_left hmin]
          exact Nat.le_trans (Nat.mul_le_mul_right SC hpref_core) ha2p
        · rw [Nat.min_eq_right (Nat.le_of_not_ge hmin)]
          let v1 := applyCEs peelA1 v
          have hpA1_rng : ∀ g ∈ peelA1, 0 ≤ g.1 ∧ g.1 < 0 + nA ∧ 0 ≤ g.2 ∧ g.2 < 0 + nA := fun g hg => by
            have := isAsymBipNet_valid hpA1_bip g hg; omega
          have hv1_A : countOnesRange 0 nA v1 = countOnesRange 0 nA v := countOnesRange_applyCEs_inside hpA1_rng v
          have hv1_B : countOnesRange nA nB v1 = countOnesRange nA nB v :=
            countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpA1_rng g hg; omega), Or.inl (by have := hpA1_rng g hg; omega)⟩) v
          -- Bound `ones(A_{c,1}) * SC ≤ ca1 * m`:
          have hca1_b : countOnesRange 0 nL1 v1 * SC ≤ ca1 * m := by
            have h1 : countOnesRange 0 nL1 v1 * SC ≤ a2p * m := by
              have hle : countOnesRange 0 nL1 v1 ≤ countOnesRange 0 nA v := by
                rw [← hv1_A]; have := countOnesRange_add 0 nL1 nA1 v1; rw [hnL1_add] at this; omega
              exact Nat.le_trans (Nat.mul_le_mul_right SC hle) ha2p
            have h2 : countOnesRange 0 nL1 v1 * SC ≤ ceilDiv ((C.s1 - 1) * SC) sc1 * m := by
              have hle := countOnesRange_le 0 nL1 v1
              have hsp := ceilDiv_spec (a := (C.s1 - 1) * SC) (b := sc1) hsc1_pos
              apply Nat.le_of_mul_le_mul_left _ hsc1_pos
              calc sc1 * (countOnesRange 0 nL1 v1 * SC)
                  ≤ sc1 * (((C.s1 - 1) * nA1) * SC) := Nat.mul_le_mul_left sc1 (Nat.mul_le_mul_right SC hle)
                _ = ((C.s1 - 1) * SC) * m := by rw [← hsc1_nA1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ (sc1 * ceilDiv ((C.s1 - 1) * SC) sc1) * m := Nat.mul_le_mul_right m hsp
                _ = sc1 * (ceilDiv ((C.s1 - 1) * SC) sc1 * m) := Nat.mul_assoc ..
            have h3 : countOnesRange 0 nL1 v1 * SC ≤
                ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1 * m := by
              have hc := hpA1_crv _ _ _ _ rfl v (sc1 * a2p) (by
                rw [hnL1_add, show (sc1 * a2p) * nA1 = a2p * m by rw [← hsc1_nA1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
                exact ha2p)
              apply Nat.le_of_mul_le_mul_left _ hsc1_pos
              calc sc1 * (countOnesRange 0 nL1 v1 * SC)
                  ≤ sc1 * (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p) * nA1) := Nat.mul_le_mul_left sc1 hc
                _ = lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p) * m := by rw [← hsc1_nA1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ (sc1 * ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1) * m :=
                    Nat.mul_le_mul_right m (ceilDiv_spec hsc1_pos)
                _ = sc1 * (ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1 * m) := Nat.mul_assoc ..
            dsimp only [ca1]
            by_cases c1 : a2p ≤ min (ceilDiv ((C.s1 - 1) * SC) sc1) (ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1)
            · rw [Nat.min_eq_left c1]; exact h1
            · rw [Nat.min_eq_right (Nat.le_of_not_ge c1)]
              by_cases c2 : ceilDiv ((C.s1 - 1) * SC) sc1 ≤ ceilDiv (lookupCurve1S (C.s1 - 1) 1 C.s1 1 200 C.cCA1P (sc1 * a2p)) sc1
              · rw [Nat.min_eq_left c2]; exact h2
              · rw [Nat.min_eq_right (Nat.le_of_not_ge c2)]; exact h3
          -- Apply `scaled_residual_drop_bound` to `rest := shiftNet nL1 H1 ++ afterH1` on `[nL1, nA + nB)`!
          let rest := shiftNet nL1 H1 ++ afterH1
          have hrest_rng : ∀ g ∈ rest,
              nL1 ≤ g.1 ∧ g.1 < nL1 + (nA1 + nB) ∧ nL1 ≤ g.2 ∧ g.2 < nL1 + (nA1 + nB) := by
            intro g hg
            simp only [rest, List.mem_append, shiftNet, List.mem_map] at hg
            rcases hg with ⟨g', hg', rfl⟩ | h2
            · have := isAsymBipNet_valid hH1_bip g' hg'; omega
            · have := hafterH1_std g h2; omega
          have hsp_out : countOnesRange 0 nA (applyCEs core v) =
              countOnesRange 0 nL1 v1 + countOnesRange nL1 nA1 (applyCEs rest v1) := by
            have h1 : applyCEs core v = applyCEs rest v1 := by simp [core, rest, v1, applyCEs_append]
            rw [h1]
            have hsp := countOnesRange_add 0 nL1 nA1 (applyCEs rest v1)
            rw [Nat.zero_add, hnL1_add] at hsp
            rw [hsp, countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hrest_rng g hg; omega), Or.inr (by have := hrest_rng g hg; omega)⟩) v1]
          rw [hsp_out]
          have ha_sp : countOnesRange 0 nL1 v1 + countOnesRange nL1 nA1 v1 = countOnesRange 0 nA v := by
            rw [← hv1_A]; simpa [hnL1_add] using (countOnesRange_add 0 nL1 nA1 v1).symm
          have ht_sp : countOnesRange 0 nL1 v1 + countOnesRange nL1 (nA1 + nB) v1 = countOnesRange 0 nA v + countOnesRange nA nB v := by
            have h1 := countOnesRange_add 0 nL1 (nA1 + nB) v1
            have h2 := countOnesRange_add 0 nA nB v1
            rw [Nat.zero_add, show nL1 + (nA1 + nB) = nA + nB by omega] at h1
            rw [Nat.zero_add, hv1_A, hv1_B] at h2; omega
          exact scaled_residual_drop_bound hSCm hrest_rng v1 hca1_b
            (by rw [ha_sp]; exact ha2p)
            (by rw [ht_sp, Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add ha2p hy1h)
            (F := ca2p) (by
              intro u huA huT
              have hle_after : countOnesRange nL1 nA1 (applyCEs rest u) ≤ countOnesRange nL1 nA1 (applyCEs (shiftNet nL1 H1) u) := by
                dsimp only [rest]; rw [applyCEs_append]
                exact countOnesRange_applyCEs_le_prefix (off := nL1) (len := nA1 + nB) (k := nA1) (by omega)
                  (fun g hg => ⟨(hafterH1_std g hg).1, (hafterH1_std g hg).2.1, by have := (hafterH1_std g hg).2.2; omega⟩) _
              have hle_H1 : countOnesRange nL1 nA1 (applyCEs (shiftNet nL1 H1) u) ≤ countOnesRange nL1 nA1 u :=
                countOnesRange_applyCEs_le_prefix (off := nL1) (len := nA1 + nB) (k := nA1) (by omega)
                  (fun g hg => by
                    simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
                    have := isAsymBipNet_valid hH1_bip g' hg'; exact ⟨by omega, by omega, by omega⟩) u
              have h1 : countOnesRange nL1 nA1 (applyCEs rest u) * SC ≤ ca2 * m :=
                Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hle_after hle_H1)) huA
              have h2 : countOnesRange nL1 nA1 (applyCEs rest u) * SC ≤ ceilDiv SC sc1 * m := by
                have hle := countOnesRange_le nL1 nA1 (applyCEs rest u)
                have hsp := ceilDiv_spec (a := SC) (b := sc1) hsc1_pos
                apply Nat.le_of_mul_le_mul_left _ hsc1_pos
                calc sc1 * (countOnesRange nL1 nA1 (applyCEs rest u) * SC)
                    ≤ sc1 * (nA1 * SC) := Nat.mul_le_mul_left sc1 (Nat.mul_le_mul_right SC hle)
                  _ = SC * m := by rw [← hsc1_nA1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ ≤ (sc1 * ceilDiv SC sc1) * m := Nat.mul_le_mul_right m hsp
                  _ = sc1 * (ceilDiv SC sc1 * m) := Nat.mul_assoc ..
              have h3 : countOnesRange nL1 nA1 (applyCEs rest u) * SC ≤
                  ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb * m := by
                let uS : Nat → Bool := fun i => u (nL1 + i)
                have huS_tot : countOnesRange 0 (nA1 + nB) uS = countOnesRange nL1 (nA1 + nB) u := by
                  apply sumFin_congr; intro k _; simp [uS]
                have huS_out : countOnesRange 0 nA1 (applyCEs H1 uS) = countOnesRange nL1 nA1 (applyCEs (shiftNet nL1 H1) u) :=
                  countOnesRange_applyCEs_shift nL1 nA1 H1 u
                have hcrv := hH1_crv _ _ _ _ rfl uS (Mb * cwH) (by
                  rw [huS_tot, show (Mb * cwH) * nB = cwH * m by rw [← hMb_nB]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
                  exact huT)
                rw [huS_out] at hcrv
                apply Nat.le_of_mul_le_mul_left _ hMb_pos
                calc Mb * (countOnesRange nL1 nA1 (applyCEs rest u) * SC)
                    ≤ Mb * (countOnesRange nL1 nA1 (applyCEs (shiftNet nL1 H1) u) * SC) :=
                      Nat.mul_le_mul_left Mb (Nat.mul_le_mul_right SC hle_after)
                  _ ≤ Mb * (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH) * nB) :=
                      Nat.mul_le_mul_left Mb hcrv
                  _ = lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH) * m := by
                      rw [← hMb_nB]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ ≤ (Mb * ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb) * m :=
                      Nat.mul_le_mul_right m (ceilDiv_spec hMb_pos)
                  _ = Mb * (ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb * m) := Nat.mul_assoc ..
              dsimp only [ca2p]
              by_cases c1 : ca2 ≤ min (ceilDiv SC sc1) (ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb)
              · rw [Nat.min_eq_left c1]; exact h1
              · rw [Nat.min_eq_right (Nat.le_of_not_ge c1)]
                by_cases c2 : ceilDiv SC sc1 ≤ ceilDiv (lookupCurve1S C.invb C.s1 (C.s1 + C.invb) C.s1 200 C.cCH1P (Mb * cwH)) Mb
                · rw [Nat.min_eq_left c2]; exact h2
                · rw [Nat.min_eq_right (Nat.le_of_not_ge c2)]; exact h3)
      exact ⟨core, hcore_std, hcore_len, hcore_box, hcore_fb⟩

/-! ### Section 2: One Outer `CHmix5` Wrap Stage (`CHmix5_stageStep`) -/

/-- Exact specification bundle for one outer `CHmix5` wrap stage on `(m, m)` wires. -/
structure CHStageSpec where
  s : Nat
  dA : Nat
  dH : Nat
  hasH : Bool
  core : CHCoreSpec
  cAP : Nat
  cHP : Nat
  rIn : Nat
  rOut : Nat
  rtUp : Nat
  x2m : Nat
  P : Nat
  tinyA : Nat
  boxes : List (Nat × Nat × Nat)
  hs_pow : ∃ k, 1 ≤ k ∧ s = 2 ^ k
  hdA : 1 ≤ dA
  hH_cfg : (hasH = false ∧ dH = 0) ∨ (hasH = true ∧ 1 ≤ dH ∧ s ∣ dH ∧
    chEntryOk dH 1 s 400 199 SC rtUp x2m = true ∧
    ∀ i, i ≤ 200 →
      let v := getCol BITS_V MASK_V cHP i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V cHP (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * 2 * SC) (200 * 1)
          let cap := natMin (ceilDiv (1 * SC) s) xSC
          Nat.ble cap v || chEntryOk dH 1 s 400 199 SC xSC v) = true)
  hnoH_x2m : hasH = false → x2m = rIn
  hMb_x2m : (s * core.invb) * x2m ≤ core.crADn
  hMb_tot : (s * core.invb - 1) * x2m + rtUp ≤ core.crtDn
  hP_le : P ≤ SC
  hsmall_s : 3 * (s - 1) < 2 ^ 64
  htiny_lt : tinyA < 2 ^ 64
  hboxes_lt : ∀ b ∈ boxes, 1 ≤ b.1 ∧ b.1 < 2 ^ 64
  hslope : verifySlopeBoxes dA (s - 1) 1 (s * rIn) SC P SC tinyA boxes = true
  hcurveA : ∀ i, i ≤ 200 →
    let v := getCol BITS_V MASK_V cAP i
    (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V cAP (i - 1)) v) = true ∧
    (match i with
      | 0 => true
      | _ =>
        let xSC := ceilDiv (i * s * SC) (200 * 1)
        let cap := natMin (ceilDiv ((s - 1) * SC) 1) xSC
        Nat.ble cap v || chEntryOk dA (s - 1) 1 400 199 SC xSC v) = true

/-- Existence & soundness of one `CHmix5` stage on `2 * 2^e` wires (`e ≥ 20`):
    simultaneously proves box contraction (`P + muSC (SC - P) core.coDx`) AND the exact
    `CHmix5_stageStep` global bound! -/
theorem exists_ch_stage (S : CHStageSpec) (e : Nat) (he : 20 ≤ e)
    (hdiv_full : S.s * S.core.invb * S.core.s1 * S.core.s2 ∣ 2 ^ e) :
    let m := 2 ^ e
    let Mb := S.s * S.core.invb
    ∃ stNet : List (Nat × Nat),
      (∀ g ∈ stNet, g.1 < g.2 ∧ g.2 < 2 * m) ∧
      S.core.coreDen * stNet.length ≤
        S.core.coreDen * (S.dA * ((S.s - 1) * (m / S.s)) + S.dH * (m / S.s) + (Mb - 1) * (m / Mb)) +
        S.core.coreNum * (m / S.s) ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 m v * SC ≤ S.rIn * m →
        countOnesRange 0 (2 * m) v * SC ≤ S.rtUp * m →
        countOnesRange 0 m (applyCEs stNet v) * SC ≤
          (S.P + muSC (SC - S.P) S.core.coDx) * countOnesRange 0 m v) ∧
      (∀ v : Nat → Bool, ∀ a t : Nat,
        countOnesRange 0 m v * SC ≤ a * m →
        countOnesRange 0 (2 * m) v * SC ≤ t * m →
        countOnesRange 0 m (applyCEs stNet v) * SC ≤
          CHmix5_stageStep S.s S.core.invb S.core.s1 S.core.crADn S.core.crtDn S.core.coDx
            S.cAP S.cHP S.core.cCA1P S.core.cCH1P S.hasH a t * m) := by
  have hSC_pos : 0 < SC := by decide
  let m := 2 ^ e
  let Mb := S.s * S.core.invb
  have hm_pos : 0 < m := Nat.two_pow_pos e
  have hSCm : SC ∣ m := by
    have : SC = 2 ^ 20 := by decide
    rw [this]; exact Nat.pow_dvd_pow 2 he
  rcases S.hs_pow with ⟨ks, hks_pos, hks⟩
  rcases S.core.hinvb_pow with ⟨ki, hki⟩
  have hs_ge2 : 2 ≤ S.s := by rw [hks]; have := Nat.pow_le_pow_right (n := 2) (by omega) hks_pos; simpa using this
  have hinvb_pos : 0 < S.core.invb := by rw [hki]; exact Nat.two_pow_pos _
  have hMb_ge2 : 2 ≤ Mb := by dsimp only [Mb]; have := Nat.mul_le_mul hs_ge2 hinvb_pos; omega
  have hdiv_s : S.s ∣ m := Nat.dvd_trans (⟨S.core.invb * S.core.s1 * S.core.s2, by simp [Nat.mul_assoc]⟩) hdiv_full
  have hdiv_Mb : Mb ∣ m := Nat.dvd_trans (⟨S.core.s1 * S.core.s2, by dsimp only [Mb]; simp [Nat.mul_assoc]⟩) hdiv_full
  have hks_le : ks ≤ e := by
    have hle := Nat.le_of_dvd hm_pos hdiv_s
    rw [hks] at hle
    apply Classical.byContradiction; intro hgt
    have := Nat.pow_lt_pow_right (a := 2) (by omega) (by omega : e < ks)
    omega
  let nA := m / S.s
  have hnA_eq : 2 ^ (e - ks) = nA := by
    dsimp only [nA, m]; rw [hks]
    have : 2 ^ e = 2 ^ (e - ks) * 2 ^ ks := by rw [← Nat.pow_add, Nat.sub_add_cancel hks_le]
    rw [this, Nat.mul_div_cancel _ (Nat.two_pow_pos ks)]
  have hnA_pos : 0 < nA := by rw [← hnA_eq]; exact Nat.two_pow_pos _
  have hs_nA : S.s * nA = m := Nat.mul_div_cancel' hdiv_s
  have hdiv_core : S.core.invb * S.core.s1 * S.core.s2 ∣ nA := by
    rcases hdiv_full with ⟨q, hq⟩
    refine ⟨q, Nat.eq_of_mul_eq_mul_left (by omega : 0 < S.s) ?_⟩
    calc S.s * nA = m := hs_nA
      _ = S.s * S.core.invb * S.core.s1 * S.core.s2 * q := hq
      _ = S.s * (S.core.invb * S.core.s1 * S.core.s2 * q) := by simp [Nat.mul_assoc]
  have hdiv_invb : S.core.invb ∣ 2 ^ (e - ks) := by
    rw [hnA_eq]; exact Nat.dvd_trans (⟨S.core.s1 * S.core.s2, by simp [Nat.mul_assoc]⟩) hdiv_core
  let nB := nA / S.core.invb
  have hnB_eq_Mb : nB = m / Mb := by
    dsimp only [nB, nA, Mb]; rw [Nat.div_div_eq_div_mul]
  have hMb_nB : Mb * nB = m := by rw [hnB_eq_Mb]; exact Nat.mul_div_cancel' hdiv_Mb
  have hnB_pos : 0 < nB := by
    cases h : nB with | zero => rw [h, Nat.mul_zero] at hMb_nB; omega | succ _ => omega
  -- Fetch `core` on `(nA, nB)`!
  rcases exists_ch_core S.core (e - ks) hdiv_invb with ⟨core, hcore_std, hcore_len, hcore_box, hcore_fb⟩
  rw [hnA_eq] at hcore_std hcore_len hcore_box hcore_fb
  -- Fetch `peelA` on `(nL = (s - 1) * nA, nR = nA)`!
  let nL := (S.s - 1) * nA
  have hnL_pos : 0 < nL := Nat.mul_pos (by omega) hnA_pos
  have hnL_add : nL + nA = m := by
    dsimp only [nL]; rw [Nat.sub_mul, Nat.one_mul, hs_nA]; have : nA ≤ m := Nat.div_le_self ..; omega
  rcases exists_asym_1s_multi_halver (nL := nL) (nR := nA) (d := S.dA) (knum := S.s - 1) (kden := 1)
    hnL_pos hnA_pos S.hdA (by omega) (by omega) (by dsimp only [nL]; simp [Nat.mul_comm]) (Or.inl rfl)
    (some (S.s, 1, 200, S.cAP))
    (fun _ _ _ _ h => by cases h; exact ⟨by omega, by omega, by omega, S.hcurveA⟩)
    (some (S.s * S.rIn, SC, S.P, S.tinyA, S.boxes))
    (fun _ _ _ _ _ h => by cases h; exact ⟨hSC_pos, S.hsmall_s, by decide, S.htiny_lt, S.hboxes_lt, S.hslope⟩)
    none (fun _ _ h => by cases h) with ⟨peelA, hpA_bip, hpA_len, hpA_crv, hpA_slp, _⟩
  -- Fetch optional `H` on `(nA, m)`!
  have hH_ex : ∃ H : List (Nat × Nat),
      (∀ g ∈ H, g.1 < nA ∧ nA ≤ g.2 ∧ g.2 < nA + m) ∧
      H.length ≤ S.dH * nA ∧
      (S.hasH = true → ∀ v : Nat → Bool, ∀ X : Nat,
        countOnesRange 0 (nA + m) v * SC ≤ X * m →
        countOnesRange 0 nA (applyCEs H v) * SC ≤ lookupCurve1S 1 S.s 2 1 200 S.cHP X * m) ∧
      (S.hasH = true → ∀ v : Nat → Bool,
        countOnesRange 0 (nA + m) v * SC ≤ S.rtUp * m →
        countOnesRange 0 nA (applyCEs H v) * SC ≤ S.x2m * m) := by
    rcases S.hH_cfg with ⟨hno, hd0⟩ | ⟨hyes, hd1, hsdvd, hpt, hcrv⟩
    · refine ⟨[], (fun _ h => by cases h), (by simp), (fun h => by rw [hno] at h; cases h), (fun h => by rw [hno] at h; cases h)⟩
    · rcases exists_asym_1s_multi_halver (nL := nA) (nR := m) (d := S.dH) (knum := 1) (kden := S.s)
        hnA_pos hm_pos hd1 (by omega) (by omega) (by rw [Nat.mul_one, Nat.mul_comm, hs_nA])
        (Or.inr ⟨Nat.one_dvd _, by simpa using hsdvd⟩)
        (some (2, 1, 200, S.cHP))
        (fun _ _ _ _ h => by cases h; exact ⟨by omega, by omega, by omega, hcrv⟩)
        none (fun _ _ _ _ _ h => by cases h)
        (some (S.rtUp, S.x2m)) (fun _ _ h => by cases h; exact hpt) with ⟨H, hHbip, hHlen, hHcrv, _, hHpt⟩
      exact ⟨H, hHbip, hHlen, fun _ v X hX => hHcrv _ _ _ _ rfl v X hX, fun _ v hX => hHpt _ _ rfl v hX⟩
  rcases hH_ex with ⟨H, hH_bip, hH_len, hH_crv, hH_pt⟩
  -- Deterministic `starPeelNet nB (Mb - 1)` on `B = [m, 2 * m)`!
  let peelB := starPeelNet nB (Mb - 1)
  have hB_add : nB + (Mb - 1) * nB = m := by
    rw [Nat.sub_mul, Nat.one_mul, hMb_nB]
    have : nB ≤ m := by rw [hnB_eq_Mb]; exact Nat.div_le_self ..
    omega
  -- Assemble `stNet`!
  let tailNet := shiftNet nL H ++ shiftNet m peelB ++ shiftNet nL core
  let stNet := peelA ++ tailNet
  have htail_rng : ∀ g ∈ tailNet, nL ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < 2 * m := by
    intro g hg
    simp only [tailNet, List.mem_append, shiftNet, List.mem_map] at hg
    rcases hg with (⟨g', h, rfl⟩ | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩
    · have := hH_bip g' h; omega
    · have := isAsymBipNet_valid (starPeelNet_bip nB (Mb - 1)) g' h; omega
    · have := hcore_std g' h
      have : nB ≤ m := by rw [hnB_eq_Mb]; exact Nat.div_le_self ..
      omega
  have hst_std : ∀ g ∈ stNet, g.1 < g.2 ∧ g.2 < 2 * m := by
    intro g hg
    simp only [stNet, List.mem_append] at hg
    rcases hg with h1 | h2
    · have := isAsymBipNet_valid hpA_bip g h1; omega
    · exact ⟨(htail_rng g h2).2.1, (htail_rng g h2).2.2⟩
  refine ⟨stNet, hst_std, ?_, ?_, ?_⟩
  · -- Cost bound!
    have hlen : stNet.length ≤ (S.dA * ((S.s - 1) * nA) + S.dH * nA + (Mb - 1) * nB) + core.length := by
      simp only [stNet, tailNet, peelB, List.length_append, shiftNet_length, starPeelNet_length]
      dsimp only [nL] at hpA_len
      omega
    have h1 := Nat.mul_le_mul_left S.core.coreDen hlen
    rw [Nat.mul_add] at h1
    rw [← hnB_eq_Mb]
    dsimp only [nA] at h1 hcore_len ⊢
    exact Nat.le_trans h1 (Nat.add_le_add_left hcore_len _)
  · -- Box contraction (`ones(A) * SC ≤ rIn * m` and `ones(A ∪ B) * SC ≤ rtUp * m`)!
    intro v ha_b ht_b
    let v1 := applyCEs peelA v
    have hpA_rng : ∀ g ∈ peelA, 0 ≤ g.1 ∧ g.1 < 0 + m ∧ 0 ≤ g.2 ∧ g.2 < 0 + m := fun g hg => by
      have := isAsymBipNet_valid hpA_bip g hg; omega
    have hv1_A : countOnesRange 0 m v1 = countOnesRange 0 m v := countOnesRange_applyCEs_inside hpA_rng v
    have hv1_B : countOnesRange m m v1 = countOnesRange m m v :=
      countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpA_rng g hg; omega), Or.inl (by have := hpA_rng g hg; omega)⟩) v
    have ha1_slp : countOnesRange 0 nL v1 * SC ≤ S.P * countOnesRange 0 m v := by
      have hxm : countOnesRange 0 (nL + nA) v * SC ≤ (S.s * S.rIn) * nA := by
        rw [hnL_add, show (S.s * S.rIn) * nA = S.rIn * m by rw [← hs_nA]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
        exact ha_b
      have := hpA_slp _ _ _ _ _ rfl v hxm; rwa [hnL_add] at this
    have ha1_le : countOnesRange 0 nL v1 ≤ countOnesRange 0 m v := by
      rw [← hv1_A]; have := countOnesRange_add 0 nL nA v1; rw [hnL_add] at this; omega
    have ha2_eq : countOnesRange nL nA v1 = countOnesRange 0 m v - countOnesRange 0 nL v1 := by
      have := countOnesRange_add 0 nL nA v1; rw [Nat.zero_add, hnL_add, hv1_A] at this; omega
    let v2 := applyCEs (shiftNet nL H) v1
    have hv2_A2_le : countOnesRange nL nA v2 ≤ countOnesRange nL nA v1 :=
      countOnesRange_applyCEs_le_prefix (off := nL) (len := nA + m) (k := nA) (by omega)
        (fun g hg => by
          simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
          have := hH_bip g' hg'; exact ⟨by omega, by omega, by omega⟩) v1
    have hv1_A2B_le : countOnesRange nL (nA + m) v1 ≤ countOnesRange 0 (2 * m) v := by
      have h1 := countOnesRange_add 0 nL (nA + m) v1
      have h2 : countOnesRange 0 (2 * m) v1 = countOnesRange 0 (2 * m) v := by
        rw [show 2 * m = m + m by omega, countOnesRange_add, countOnesRange_add, Nat.zero_add, hv1_A, hv1_B]
      rw [Nat.zero_add, show nL + (nA + m) = 2 * m by omega, h2] at h1; omega
    have hv2_A2B_eq : countOnesRange nL (nA + m) v2 = countOnesRange nL (nA + m) v1 :=
      countOnesRange_applyCEs_inside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
        have := hH_bip g' hg'; omega) v1
    have hv2_A2_x2m : countOnesRange nL nA v2 * SC ≤ S.x2m * m := by
      cases hh : S.hasH
      · rw [S.hnoH_x2m hh]
        exact Nat.le_trans (Nat.mul_le_mul_right SC (by omega : countOnesRange nL nA v2 ≤ countOnesRange 0 m v)) ha_b
      · let uH : Nat → Bool := fun i => v1 (nL + i)
        have huH_tot : countOnesRange 0 (nA + m) uH = countOnesRange nL (nA + m) v1 := by
          apply sumFin_congr; intro k _; simp [uH]
        have huH_out : countOnesRange 0 nA (applyCEs H uH) = countOnesRange nL nA v2 :=
          countOnesRange_applyCEs_shift nL nA H v1
        rw [← huH_out]
        exact hH_pt hh uH (by rw [huH_tot]; exact Nat.le_trans (Nat.mul_le_mul_right SC hv1_A2B_le) ht_b)
    -- `starPeelNet` on `B = [m, 2 * m)` -> `v3`
    let v3 := applyCEs (shiftNet m peelB) v2
    have hv3_A2 : countOnesRange nL nA v3 = countOnesRange nL nA v2 :=
      countOnesRange_applyCEs_outside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v2
    have hstar : Mb * countOnesRange m nB v3 ≤ countOnesRange m m v2 := by
      let uB : Nat → Bool := fun i => v2 (m + i)
      have huB_B : countOnesRange 0 (Mb * nB) uB = countOnesRange m m v2 := by
        rw [hMb_nB]; apply sumFin_congr; intro k _; simp [uB]
      have huB_out : countOnesRange 0 nB (applyCEs peelB uB) = countOnesRange m nB v3 :=
        countOnesRange_applyCEs_shift m nB peelB v2
      have hb := starPeelNet_ones_bound nB (Mb - 1) uB
      rw [show Mb - 1 + 1 = Mb by omega, huB_out, huB_B] at hb; exact hb
    -- Check `core` box preconditions!
    have hv3_crADn : countOnesRange nL nA v3 * SC ≤ S.core.crADn * nB := by
      rw [hv3_A2]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Mb)
      calc Mb * (countOnesRange nL nA v2 * SC)
          ≤ Mb * (S.x2m * m) := Nat.mul_le_mul_left Mb hv2_A2_x2m
        _ = (Mb * S.x2m) * m := (Nat.mul_assoc ..).symm
        _ ≤ S.core.crADn * m := Nat.mul_le_mul_right m S.hMb_x2m
        _ = Mb * (S.core.crADn * nB) := by rw [← hMb_nB]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hv3_crtDn : countOnesRange nL (nA + nB) v3 * SC ≤ S.core.crtDn * nB := by
      have hsp3 : countOnesRange nL (nA + nB) v3 = countOnesRange nL nA v2 + countOnesRange m nB v3 := by
        rw [countOnesRange_add, hv3_A2, hnL_add]
      have hsp2 : countOnesRange nL nA v2 + countOnesRange m m v2 = countOnesRange nL (nA + m) v2 := by
        simpa [hnL_add] using (countOnesRange_add nL nA m v2).symm
      rw [hsp3]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Mb)
      calc Mb * ((countOnesRange nL nA v2 + countOnesRange m nB v3) * SC)
          = (Mb * countOnesRange nL nA v2 + Mb * countOnesRange m nB v3) * SC := by
              rw [← Nat.mul_assoc, Nat.mul_add]
        _ ≤ (Mb * countOnesRange nL nA v2 + countOnesRange m m v2) * SC :=
              Nat.mul_le_mul_right SC (Nat.add_le_add_left hstar _)
        _ = ((Mb - 1) * countOnesRange nL nA v2 + countOnesRange nL (nA + m) v2) * SC := by
              congr 1; rw [Nat.sub_mul, Nat.one_mul]; have : countOnesRange nL nA v2 ≤ Mb * countOnesRange nL nA v2 :=
                Nat.le_mul_of_pos_left _ (by omega); omega
        _ = (Mb - 1) * (countOnesRange nL nA v2 * SC) + countOnesRange nL (nA + m) v1 * SC := by
              rw [Nat.add_mul, Nat.mul_assoc, hv2_A2B_eq]
        _ ≤ (Mb - 1) * (S.x2m * m) + S.rtUp * m :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hv2_A2_x2m) (Nat.le_trans (Nat.mul_le_mul_right SC hv1_A2B_le) ht_b)
        _ = ((Mb - 1) * S.x2m + S.rtUp) * m := by rw [← Nat.mul_assoc, ← Nat.add_mul]
        _ ≤ S.core.crtDn * m := Nat.mul_le_mul_right m S.hMb_tot
        _ = Mb * (S.core.crtDn * nB) := by rw [← hMb_nB]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    -- Apply `core` box contraction!
    let v4 := applyCEs (shiftNet nL core) v3
    have hv4_eq : applyCEs stNet v = v4 := by simp only [stNet, tailNet, v4, v3, v2, v1, applyCEs_append]
    have hv4_A2_dx : countOnesRange nL nA v4 * SC ≤ S.core.coDx * countOnesRange nL nA v1 := by
      let uC : Nat → Bool := fun i => v3 (nL + i)
      have huC_A : countOnesRange 0 nA uC = countOnesRange nL nA v3 := by apply sumFin_congr; intro k _; simp [uC]
      have huC_T : countOnesRange 0 (nA + nB) uC = countOnesRange nL (nA + nB) v3 := by apply sumFin_congr; intro k _; simp [uC]
      have huC_out : countOnesRange 0 nA (applyCEs core uC) = countOnesRange nL nA v4 :=
        countOnesRange_applyCEs_shift nL nA core v3
      rw [← huC_out]
      exact Nat.le_trans (hcore_box uC (by rw [huC_A]; exact hv3_crADn) (by rw [huC_T]; exact hv3_crtDn))
        (Nat.mul_le_mul_left S.core.coDx (by rw [huC_A, hv3_A2]; exact hv2_A2_le))
    have hsp_fin : countOnesRange 0 m v4 = countOnesRange 0 nL v1 + countOnesRange nL nA v4 := by
      have h1 := countOnesRange_add 0 nL nA v4
      rw [Nat.zero_add, hnL_add] at h1
      have h2 : countOnesRange 0 nL v4 = countOnesRange 0 nL v1 := by
        rw [show v4 = applyCEs tailNet v1 by simp only [tailNet, v4, v3, v2, applyCEs_append]]
        exact countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := htail_rng g hg; omega), Or.inr (by have := htail_rng g hg; omega)⟩) v1
      rw [h1, h2]
    rw [hv4_eq, hsp_fin]
    exact contraction_combine S.hP_le S.core.hcoDx_le ha1_le ha1_slp (by rw [← ha2_eq]; exact hv4_A2_dx)
  · -- Global `CHmix5_stageStep` bound!
    intro v a t ha ht
    have hpref_st : countOnesRange 0 m (applyCEs stNet v) ≤ countOnesRange 0 m v :=
      countOnesRange_applyCEs_le_prefix (off := 0) (len := 2 * m) (k := m) (by omega)
        (fun g hg => ⟨Nat.zero_le _, (hst_std g hg).1, by have := (hst_std g hg).2; omega⟩) v
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : countOnesRange 0 m v = 0 := by
        simp at ha; cases hc : countOnesRange 0 m v with
        | zero => rfl | succ k => rw [hc] at ha; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
      have h0' : countOnesRange 0 m (applyCEs stNet v) = 0 := by omega
      dsimp only [m] at h0'; rw [h0', Nat.zero_mul]; exact Nat.zero_le _
    · by_cases ht0 : t = 0
      · subst ht0
        have h0 : countOnesRange 0 (2 * m) v = 0 := by
          simp at ht; cases hc : countOnesRange 0 (2 * m) v with
          | zero => rfl | succ k => rw [hc] at ht; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
        have hle : countOnesRange 0 m v ≤ countOnesRange 0 (2 * m) v := by
          rw [show 2 * m = m + m by omega, countOnesRange_add]; omega
        have h0' : countOnesRange 0 m (applyCEs stNet v) = 0 := by omega
        dsimp only [m] at h0'; rw [h0', Nat.zero_mul]; exact Nat.zero_le _
      · unfold CHmix5_stageStep
        rw [beq_eq_false.mpr ha0, beq_eq_false.mpr ht0, Bool.or_self]
        repeat rw [eagerReduce_eq]
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, natMin_eq_min]
        let invs := ceilDiv SC S.s
        let wA := ceilDiv ((S.s - 1) * SC) S.s
        let a2CapDn := S.core.crADn / Mb
        let a1Hi := min a (min wA (ceilDiv (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a)) S.s))
        let a2 := a - a1Hi
        let wH := t - a1Hi
        let a2p0 := min a2 invs
        let a2p := match S.hasH with
          | false => a2p0
          | true => min a2p0 (lookupCurve1S 1 S.s 2 1 200 S.cHP wH)
        let inBox := Nat.ble a2p a2CapDn && Nat.ble ((Mb - 1) * a2p + wH) S.core.crtDn
        let a2out := match inBox with
          | true => muSC S.core.coDx a2p
          | false =>
            let y1h := ceilDiv wH Mb
            let sc1 := S.s * S.core.s1
            let ca1 := min a2p (min (ceilDiv ((S.core.s1 - 1) * SC) sc1)
              (ceilDiv (lookupCurve1S (S.core.s1 - 1) 1 S.core.s1 1 200 S.core.cCA1P (sc1 * a2p)) sc1))
            let ca2 := a2p - ca1
            let cwH := (a2p + y1h) - ca1
            let ca2p := min ca2 (min (ceilDiv SC sc1)
              (ceilDiv (lookupCurve1S S.core.invb S.core.s1 (S.core.s1 + S.core.invb) S.core.s1 200 S.core.cCH1P (Mb * cwH)) Mb))
            min a2p (ca1 + ca2p)
        -- Outer min with `a` and `t`:
        have hle_a : countOnesRange 0 m (applyCEs stNet v) * SC ≤ a * m :=
          Nat.le_trans (Nat.mul_le_mul_right SC hpref_st) ha
        have hle_t : countOnesRange 0 m (applyCEs stNet v) * SC ≤ t * m := by
          have hle : countOnesRange 0 m v ≤ countOnesRange 0 (2 * m) v := by
            rw [show 2 * m = m + m by omega, countOnesRange_add]; omega
          exact Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hpref_st hle)) ht
        suffices hmain : countOnesRange 0 m (applyCEs stNet v) * SC ≤ (a1Hi + a2out) * m by
          have h2 : countOnesRange 0 m (applyCEs stNet v) * SC ≤ min t (a1Hi + a2out) * m := by
            by_cases h : t ≤ a1Hi + a2out
            · rw [Nat.min_eq_left h]; exact hle_t
            · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hmain
          have h3 : countOnesRange 0 m (applyCEs stNet v) * SC ≤ min a (min t (a1Hi + a2out)) * m := by
            by_cases h : a ≤ min t (a1Hi + a2out)
            · rw [Nat.min_eq_left h]; exact hle_a
            · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact h2
          exact h3
        -- Split `stNet = peelA ++ tailNet` and bound `ones(A_1) * SC ≤ a1Hi * m`!
        let v1 := applyCEs peelA v
        have hpA_rng : ∀ g ∈ peelA, 0 ≤ g.1 ∧ g.1 < 0 + m ∧ 0 ≤ g.2 ∧ g.2 < 0 + m := fun g hg => by
          have := isAsymBipNet_valid hpA_bip g hg; omega
        have hv1_A : countOnesRange 0 m v1 = countOnesRange 0 m v := countOnesRange_applyCEs_inside hpA_rng v
        have hv1_B : countOnesRange m m v1 = countOnesRange m m v :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpA_rng g hg; omega), Or.inl (by have := hpA_rng g hg; omega)⟩) v
        have ha1_b : countOnesRange 0 nL v1 * SC ≤ a1Hi * m := by
          have h1 : countOnesRange 0 nL v1 * SC ≤ a * m := by
            have hle : countOnesRange 0 nL v1 ≤ countOnesRange 0 m v := by
              rw [← hv1_A]; have := countOnesRange_add 0 nL nA v1; rw [hnL_add] at this; omega
            exact Nat.le_trans (Nat.mul_le_mul_right SC hle) ha
          have h2 : countOnesRange 0 nL v1 * SC ≤ wA * m := by
            have hle := countOnesRange_le 0 nL v1
            have hsp := ceilDiv_spec (a := (S.s - 1) * SC) (b := S.s) (by omega)
            apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < S.s)
            calc S.s * (countOnesRange 0 nL v1 * SC)
                ≤ S.s * (((S.s - 1) * nA) * SC) := Nat.mul_le_mul_left S.s (Nat.mul_le_mul_right SC hle)
              _ = ((S.s - 1) * SC) * m := by rw [← hs_nA]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ ≤ (S.s * wA) * m := Nat.mul_le_mul_right m hsp
              _ = S.s * (wA * m) := Nat.mul_assoc ..
          have h3 : countOnesRange 0 nL v1 * SC ≤
              ceilDiv (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a)) S.s * m := by
            have hc := hpA_crv _ _ _ _ rfl v (S.s * a) (by
              rw [hnL_add, show (S.s * a) * nA = a * m by rw [← hs_nA]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
              exact ha)
            apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < S.s)
            calc S.s * (countOnesRange 0 nL v1 * SC)
                ≤ S.s * (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a) * nA) := Nat.mul_le_mul_left S.s hc
              _ = lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a) * m := by rw [← hs_nA]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ ≤ (S.s * ceilDiv (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a)) S.s) * m := Nat.mul_le_mul_right m (ceilDiv_spec (by omega))
              _ = S.s * (ceilDiv (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a)) S.s * m) := Nat.mul_assoc ..
          dsimp only [a1Hi]
          by_cases c1 : a ≤ min wA (ceilDiv (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a)) S.s)
          · rw [Nat.min_eq_left c1]; exact h1
          · rw [Nat.min_eq_right (Nat.le_of_not_ge c1)]
            by_cases c2 : wA ≤ ceilDiv (lookupCurve1S (S.s - 1) 1 S.s 1 200 S.cAP (S.s * a)) S.s
            · rw [Nat.min_eq_left c2]; exact h2
            · rw [Nat.min_eq_right (Nat.le_of_not_ge c2)]; exact h3
        -- Apply `scaled_residual_drop_bound` to `tailNet` on `[nL, 2 * m)`!
        have htail_rng' : ∀ g ∈ tailNet,
            nL ≤ g.1 ∧ g.1 < nL + (nA + m) ∧ nL ≤ g.2 ∧ g.2 < nL + (nA + m) := fun g hg => by
          have := htail_rng g hg; omega
        have hsp_fin : countOnesRange 0 m (applyCEs stNet v) =
            countOnesRange 0 nL v1 + countOnesRange nL nA (applyCEs tailNet v1) := by
          rw [show applyCEs stNet v = applyCEs tailNet v1 by simp [stNet, v1, applyCEs_append]]
          have hsp := countOnesRange_add 0 nL nA (applyCEs tailNet v1)
          rw [Nat.zero_add, hnL_add] at hsp
          rw [hsp, countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := htail_rng' g hg; omega), Or.inr (by have := htail_rng' g hg; omega)⟩) v1]
        have ha_sp : countOnesRange 0 nL v1 + countOnesRange nL nA v1 = countOnesRange 0 m v := by
          rw [← hv1_A]; simpa [hnL_add] using (countOnesRange_add 0 nL nA v1).symm
        have ht_sp : countOnesRange 0 nL v1 + countOnesRange nL (nA + m) v1 = countOnesRange 0 (2 * m) v := by
          have h1 := countOnesRange_add 0 nL (nA + m) v1
          have h2 : countOnesRange 0 (2 * m) v1 = countOnesRange 0 (2 * m) v := by
            rw [show 2 * m = m + m by omega, countOnesRange_add, countOnesRange_add, Nat.zero_add, hv1_A, hv1_B]
          rw [Nat.zero_add, show nL + (nA + m) = 2 * m by omega, h2] at h1; omega
        rw [hsp_fin]
        exact scaled_residual_drop_bound hSCm htail_rng' v1 ha1_b
          (by rw [ha_sp]; exact ha) (by rw [ht_sp]; exact ht) (F := a2out) (by
            intro u huA huT
            -- Execute `shiftNet nL H` -> `u2`, `shiftNet m peelB` -> `u3`, `shiftNet nL core` -> `u4`!
            let u2 := applyCEs (shiftNet nL H) u
            let u3 := applyCEs (shiftNet m peelB) u2
            let u4 := applyCEs (shiftNet nL core) u3
            have hu4_eq : applyCEs tailNet u = u4 := by simp only [tailNet, u4, u3, u2, applyCEs_append]
            have hu2_A2_le_u : countOnesRange nL nA u2 ≤ countOnesRange nL nA u :=
              countOnesRange_applyCEs_le_prefix (off := nL) (len := nA + m) (k := nA) (by omega)
                (fun g hg => by
                  simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
                  have := hH_bip g' hg'; exact ⟨by omega, by omega, by omega⟩) u
            have hu2_A2_invs : countOnesRange nL nA u2 * SC ≤ invs * m := by
              have hle := countOnesRange_le nL nA u2
              have hsp := ceilDiv_spec (a := SC) (b := S.s) (by omega)
              apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < S.s)
              calc S.s * (countOnesRange nL nA u2 * SC)
                  ≤ S.s * (nA * SC) := Nat.mul_le_mul_left S.s (Nat.mul_le_mul_right SC hle)
                _ = SC * m := by rw [← hs_nA]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ (S.s * invs) * m := Nat.mul_le_mul_right m hsp
                _ = S.s * (invs * m) := Nat.mul_assoc ..
            have hu2_A2_a2p0 : countOnesRange nL nA u2 * SC ≤ a2p0 * m := by
              have h1 : countOnesRange nL nA u2 * SC ≤ a2 * m :=
                Nat.le_trans (Nat.mul_le_mul_right SC hu2_A2_le_u) huA
              dsimp only [a2p0]
              by_cases h : a2 ≤ invs
              · rw [Nat.min_eq_left h]; exact h1
              · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hu2_A2_invs
            have hu2_A2_a2p : countOnesRange nL nA u2 * SC ≤ a2p * m := by
              dsimp only [a2p]
              cases hh : S.hasH
              · exact hu2_A2_a2p0
              · have hcrv_u : countOnesRange nL nA u2 * SC ≤ lookupCurve1S 1 S.s 2 1 200 S.cHP wH * m := by
                  let uH : Nat → Bool := fun i => u (nL + i)
                  have huH_tot : countOnesRange 0 (nA + m) uH = countOnesRange nL (nA + m) u := by
                    apply sumFin_congr; intro k _; simp [uH]
                  have huH_out : countOnesRange 0 nA (applyCEs H uH) = countOnesRange nL nA u2 :=
                    countOnesRange_applyCEs_shift nL nA H u
                  rw [← huH_out]; exact hH_crv hh uH wH (by rw [huH_tot]; exact huT)
                by_cases h : a2p0 ≤ lookupCurve1S 1 S.s 2 1 200 S.cHP wH
                · rw [Nat.min_eq_left h]; exact hu2_A2_a2p0
                · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hcrv_u
            have hu2_tot_eq : countOnesRange nL (nA + m) u2 = countOnesRange nL (nA + m) u :=
              countOnesRange_applyCEs_inside (fun g hg => by
                simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
                have := hH_bip g' hg'; omega) u
            have hu3_A2 : countOnesRange nL nA u3 = countOnesRange nL nA u2 :=
              countOnesRange_applyCEs_outside (fun g hg => by
                simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) u2
            have hstar : Mb * countOnesRange m nB u3 ≤ countOnesRange m m u2 := by
              let uB : Nat → Bool := fun i => u2 (m + i)
              have huB_B : countOnesRange 0 (Mb * nB) uB = countOnesRange m m u2 := by
                rw [hMb_nB]; apply sumFin_congr; intro k _; simp [uB]
              have huB_out : countOnesRange 0 nB (applyCEs peelB uB) = countOnesRange m nB u3 :=
                countOnesRange_applyCEs_shift m nB peelB u2
              have hb := starPeelNet_ones_bound nB (Mb - 1) uB
              rw [show Mb - 1 + 1 = Mb by omega, huB_out, huB_B] at hb; exact hb
            -- Shift `u3` to `uC` on `nA + nB` wires!
            let uC : Nat → Bool := fun i => u3 (nL + i)
            have huC_A : countOnesRange 0 nA uC = countOnesRange nL nA u2 := by
              rw [← hu3_A2]; apply sumFin_congr; intro k _; simp [uC]
            have huC_B : countOnesRange nA nB uC = countOnesRange m nB u3 := by
              apply sumFin_congr; intro k _; simp [uC, show nL + (nA + k) = m + k by omega]
            have huC_out : countOnesRange 0 nA (applyCEs core uC) = countOnesRange nL nA u4 :=
              countOnesRange_applyCEs_shift nL nA core u3
            rw [hu4_eq, ← huC_out]
            -- Dispatch on `inBox`!
            cases hbx : inBox
            · -- `inBox = false`: invoke `hcore_fb`!
              dsimp only [a2out]; rw [hbx]
              have huC_B_y1h : countOnesRange nA nB uC * SC ≤ ceilDiv wH Mb * m := by
                rw [huC_B]
                have hB_le : countOnesRange m m u2 ≤ countOnesRange nL (nA + m) u := by
                  rw [← hu2_tot_eq, countOnesRange_add, hnL_add]; omega
                apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Mb)
                calc Mb * (countOnesRange m nB u3 * SC)
                    = (Mb * countOnesRange m nB u3) * SC := (Nat.mul_assoc ..).symm
                  _ ≤ countOnesRange m m u2 * SC := Nat.mul_le_mul_right SC hstar
                  _ ≤ countOnesRange nL (nA + m) u * SC := Nat.mul_le_mul_right SC hB_le
                  _ ≤ wH * m := huT
                  _ ≤ (Mb * ceilDiv wH Mb) * m := Nat.mul_le_mul_right m (ceilDiv_spec (by omega))
                  _ = Mb * (ceilDiv wH Mb * m) := Nat.mul_assoc ..
              have hfb := hcore_fb S.s (by omega) hdiv_core (by rw [hs_nA]; exact hSCm) uC a2p (ceilDiv wH Mb)
                (by rw [huC_A, hs_nA]; exact hu2_A2_a2p) (by rw [hs_nA]; exact huC_B_y1h)
              simpa [hs_nA, Mb] using hfb
            · -- `inBox = true`: invoke `hcore_box`!
              dsimp only [a2out]; rw [hbx]
              dsimp only [inBox] at hbx
              rw [Bool.and_eq_true] at hbx
              have hcap : a2p ≤ S.core.crADn / Mb := Nat.ble_eq.mp hbx.1
              have htot_b : (Mb - 1) * a2p + wH ≤ S.core.crtDn := Nat.ble_eq.mp hbx.2
              have huC_crADn : countOnesRange 0 nA uC * SC ≤ S.core.crADn * nB := by
                rw [huC_A]
                have hMb_cap : Mb * a2p ≤ S.core.crADn :=
                  Nat.le_trans (Nat.mul_le_mul_left Mb hcap) (Nat.mul_div_le S.core.crADn Mb)
                apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Mb)
                calc Mb * (countOnesRange nL nA u2 * SC)
                    ≤ Mb * (a2p * m) := Nat.mul_le_mul_left Mb hu2_A2_a2p
                  _ = (Mb * a2p) * m := (Nat.mul_assoc ..).symm
                  _ ≤ S.core.crADn * m := Nat.mul_le_mul_right m hMb_cap
                  _ = Mb * (S.core.crADn * nB) := by rw [← hMb_nB]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              have huC_crtDn : countOnesRange 0 (nA + nB) uC * SC ≤ S.core.crtDn * nB := by
                have hsp : countOnesRange 0 (nA + nB) uC = countOnesRange nL nA u2 + countOnesRange m nB u3 := by
                  rw [countOnesRange_add, Nat.zero_add, huC_A, huC_B]
                have hsp2 : countOnesRange nL nA u2 + countOnesRange m m u2 = countOnesRange nL (nA + m) u2 := by
                  simpa [hnL_add] using (countOnesRange_add nL nA m u2).symm
                rw [hsp]
                apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Mb)
                calc Mb * ((countOnesRange nL nA u2 + countOnesRange m nB u3) * SC)
                    = (Mb * countOnesRange nL nA u2 + Mb * countOnesRange m nB u3) * SC := by
                        rw [← Nat.mul_assoc, Nat.mul_add]
                  _ ≤ (Mb * countOnesRange nL nA u2 + countOnesRange m m u2) * SC :=
                        Nat.mul_le_mul_right SC (Nat.add_le_add_left hstar _)
                  _ = ((Mb - 1) * countOnesRange nL nA u2 + countOnesRange nL (nA + m) u2) * SC := by
                        congr 1; rw [Nat.sub_mul, Nat.one_mul]
                        have : countOnesRange nL nA u2 ≤ Mb * countOnesRange nL nA u2 := Nat.le_mul_of_pos_left _ (by omega); omega
                  _ = (Mb - 1) * (countOnesRange nL nA u2 * SC) + countOnesRange nL (nA + m) u * SC := by
                        rw [Nat.add_mul, Nat.mul_assoc, hu2_tot_eq]
                  _ ≤ (Mb - 1) * (a2p * m) + wH * m := Nat.add_le_add (Nat.mul_le_mul_left _ hu2_A2_a2p) huT
                  _ = ((Mb - 1) * a2p + wH) * m := by rw [← Nat.mul_assoc, ← Nat.add_mul]
                  _ ≤ S.core.crtDn * m := Nat.mul_le_mul_right m htot_b
                  _ = Mb * (S.core.crtDn * nB) := by rw [← hMb_nB]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              have hbox_u := hcore_box uC huC_crADn huC_crtDn
              rw [huC_A] at hbox_u
              apply Nat.le_of_mul_le_mul_right _ hSC_pos
              calc countOnesRange 0 nA (applyCEs core uC) * SC * SC
                  ≤ (S.core.coDx * countOnesRange nL nA u2) * SC := Nat.mul_le_mul_right SC hbox_u
                _ = S.core.coDx * (countOnesRange nL nA u2 * SC) := Nat.mul_assoc ..
                _ ≤ S.core.coDx * (a2p * m) := Nat.mul_le_mul_left S.core.coDx hu2_A2_a2p
                _ = (S.core.coDx * a2p) * m := (Nat.mul_assoc ..).symm
                _ ≤ (SC * muSC S.core.coDx a2p) * m := Nat.mul_le_mul_right m (muSC_spec S.core.coDx a2p)
                _ = muSC S.core.coDx a2p * m * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])

end SubQuadraticSortCHWrap
