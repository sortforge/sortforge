module

public import TwoValueDPPrice

/-!
# `TwoValueDPSound`: Soundness of the Stopping-Option DP Certificate & `P2AtLeast` Bridge

Proves by strong induction on height `h` that any kernel-checked `BinTable EntryWit`
certificate yields valid lower bounds on `max_sel (2^12 * S.score xVal sel p)`, and
bridges this with Lemma 2 (`localized_kraft`) to prove `P2AtLeast n (L + 1)`.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Stop-Option & Continue-Option Branch Lemmas -/

private theorem branch_stop_bound {n h d j k bidx : Nat} {xVal : Nat → Rat} {A B : MTree n}
    {ent : DPEntry} {kStop : Nat} {p : Rat}
    (hh : (MTree.branch bidx A B).height ≤ h) (hn0 : ent.n0 ≤ (MTree.branch bidx A B).leaves)
    (heIdx_ok : ent.eIdx = 0 ∨ h ≤ ent.eIdx) (hp : priceOK d ent.eIdx p)
    (hnotA : A.hasBranchIdx bidx = false) (hnotB : B.hasBranchIdx bidx = false)
    (hj_eq : xVal bidx = ((2 ^ j : Nat) : Rat)) (hjk : d + k = j)
    (hstop_ok : ent.val ≤ stopVal ent.n0 h ent.eIdx kStop) (hk_stop : kStop ≤ k) :
    ∃ sel, (MTree.branch bidx A B).AncestorClosed sel ∧
      ((ent.val : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤
        ((2 ^ 12 : Nat) : Rat) * (MTree.branch bidx A B).score xVal sel p := by
  let sel : Nat → Bool := fun i => decide (i = bidx)
  have hno_sub : ∀ T : MTree n, T.hasBranchIdx bidx = false → T.hasSelectedBranch sel = false := fun T h => by
    induction T with
    | leaf _ => rfl | pass _ _ ihc => exact ihc h
    | branch i x y ihx ihy =>
      simp only [MTree.hasBranchIdx, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp [MTree.hasSelectedBranch, sel, h.1.1, ihx h.1.2, ihy h.2]
  have hnoA := hno_sub A hnotA; have hnoB := hno_sub B hnotB
  have hAC_no : ∀ T : MTree n, T.hasSelectedBranch sel = false → T.AncestorClosed sel := fun T h => by
    induction T with
    | leaf _ => trivial | pass _ _ ihc => exact ihc h
    | branch i x y _ _ =>
      simp only [MTree.hasSelectedBranch, Bool.or_eq_false_iff] at h
      exact ⟨fun hs => by simp [h.1.1] at hs, fun _ => ⟨h.1.2, h.2⟩⟩
  have hAC : (MTree.branch bidx A B).AncestorClosed sel :=
    ⟨fun _ => ⟨hAC_no A hnoA, hAC_no B hnoB⟩, fun hf => by simp [sel] at hf⟩
  refine ⟨sel, hAC, ?_⟩
  have hcongr_pass : ∀ T : MTree n, T.hasSelectedBranch sel = false → ∀ q,
      T.sumPass xVal sel q = T.sumPass xVal (fun _ => false) q := fun T h => by
    induction T with
    | leaf _ => intro _; rfl | pass _ _ ihc => intro q; simp [MTree.sumPass, ihc h]
    | branch i x y ihx ihy =>
      simp only [MTree.hasSelectedBranch, Bool.or_eq_false_iff] at h
      intro q; simp [MTree.sumPass, h.1.1, ihx h.1.2, ihy h.2]
  have hsp_eq : (MTree.branch bidx A B).sumPass xVal sel p =
      (MTree.branch bidx A B).sumPass xVal (fun _ => false) p := by
    simp [MTree.sumPass, sel, hnoA, hnoB, hcongr_pass A hnoA, hcongr_pass B hnoB]
  have hsel_eq : (MTree.branch bidx A B).sumSel xVal sel = xVal bidx := by
    simp only [MTree.sumSel, sel, A.sumSel_eq_zero_of_no_branch xVal sel hnoA,
               B.sumSel_eq_zero_of_no_branch xVal sel hnoB]; simp; grind
  rw [(MTree.branch bidx A B).score_eq_sub xVal sel hAC, hsel_eq, hsp_eq, hj_eq]
  have hpass_bd := empty_sumPass_bound xVal (MTree.branch bidx A B) hh heIdx_ok hp
  have hstop_mono : stopVal ent.n0 h ent.eIdx kStop ≤
      ((2 ^ (12 + k) : Nat) : Int) - 2 * pDivH h ent.eIdx * ((2 ^ h - (MTree.branch bidx A B).leaves : Nat) : Int) := by
    unfold stopVal
    have hp1 : 2 ^ (12 + kStop) ≤ 2 ^ (12 + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpd0 : (0 : Int) ≤ pDivH h ent.eIdx := by
      unfold pDivH; split
      · omega
      · exact Int.natCast_nonneg _
    have hsub_i : 2 * pDivH h ent.eIdx * ((2 ^ h - (MTree.branch bidx A B).leaves : Nat) : Int) ≤
        2 * pDivH h ent.eIdx * ((2 ^ h - ent.n0 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by omega)
    omega
  have hval_r : ((ent.val : Int) : Rat) ≤
      ((2 ^ (12 + k) : Nat) : Rat) - ((2 * pDivH h ent.eIdx * ((2 ^ h - (MTree.branch bidx A B).leaves : Nat) : Int) : Int) : Rat) := by
    have := Rat.intCast_le_intCast.mpr (Int.le_trans hstop_ok hstop_mono)
    simp only [Rat.intCast_sub, Rat.intCast_natCast] at this; exact this
  have hpow_j : ((2 ^ 12 : Nat) : Rat) * ((2 ^ j : Nat) : Rat) = ((2 ^ (12 + k) : Nat) : Rat) * ((2 ^ d : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  have := Rat.mul_le_mul_of_nonneg_right hval_r (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ d)))
  grind

private theorem branch_continue_bound {n d j k sk bidx : Nat} {xVal : Nat → Rat} {A B : MTree n}
    {val vL vR : Int} {p : Rat} {selA selB : Nat → Bool}
    (hnotA : A.hasBranchIdx bidx = false) (hnotB : B.hasBranchIdx bidx = false)
    (hdisjAB : ∀ i, ¬ (A.hasBranchIdx i = true ∧ B.hasBranchIdx i = true))
    (hj_eq : xVal bidx = ((2 ^ j : Nat) : Rat)) (hjk : d + k = j) (hsk : sk ≤ k)
    (hval_ok : val ≤ ((2 ^ (12 + sk) : Nat) : Int) + 2 * vL + 2 * vR)
    (hACA : A.AncestorClosed selA) (hACB : B.AncestorClosed selB)
    (hscA : ((vL : Int) : Rat) * ((2 ^ (d + 1) : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * A.score xVal selA (max p ((2 ^ j : Nat) : Rat) / 2))
    (hscB : ((vR : Int) : Rat) * ((2 ^ (d + 1) : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * B.score xVal selB (max p ((2 ^ j : Nat) : Rat) / 2)) :
    ∃ sel, (MTree.branch bidx A B).AncestorClosed sel ∧
      ((val : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤
        ((2 ^ 12 : Nat) : Rat) * (MTree.branch bidx A B).score xVal sel p := by
  let p' := max p ((2 ^ j : Nat) : Rat) / 2
  let sel : Nat → Bool := fun i => decide (i = bidx) || if A.hasBranchIdx i then selA i else selB i
  have hA_eq : ∀ i, A.hasBranchIdx i = true → sel i = selA i := fun i hi => by
    have hne : i ≠ bidx := fun e => by subst e; rw [hnotA] at hi; cases hi
    simp [sel, hne, hi]
  have hB_eq : ∀ i, B.hasBranchIdx i = true → sel i = selB i := fun i hi => by
    have hne : i ≠ bidx := fun e => by subst e; rw [hnotB] at hi; cases hi
    have hna : A.hasBranchIdx i = false := by cases h : A.hasBranchIdx i; rfl; exact absurd ⟨h, hi⟩ (hdisjAB i)
    simp [sel, hne, hna]
  have ⟨_, hACA_iff, hscA_eq⟩ := sel_congr_score xVal sel selA A hA_eq
  have ⟨_, hACB_iff, hscB_eq⟩ := sel_congr_score xVal sel selB B hB_eq
  have hAC : (MTree.branch bidx A B).AncestorClosed sel :=
    ⟨fun _ => ⟨hACA_iff.mpr hACA, hACB_iff.mpr hACB⟩, fun hf => by simp [sel] at hf⟩
  refine ⟨sel, hAC, ?_⟩
  have hp_le : p / 2 ≤ p' := by
    have : p ≤ max p ((2 ^ j : Nat) : Rat) := by show p ≤ if p ≤ _ then _ else _; split <;> grind
    dsimp [p']; grind
  have hscA' : A.score xVal sel p' ≤ A.score xVal sel (if B.hasSelectedBranch sel then p' else p / 2) := by
    split; exact Rat.le_refl; exact A.score_antitone_p xVal sel (hACA_iff.mpr hACA) hp_le
  have hscB' : B.score xVal sel p' ≤ B.score xVal sel (if A.hasSelectedBranch sel then p' else p / 2) := by
    split; exact Rat.le_refl; exact B.score_antitone_p xVal sel (hACB_iff.mpr hACB) hp_le
  have hbr_sc : (MTree.branch bidx A B).score xVal sel p =
      ((2 ^ j : Nat) : Rat) + A.score xVal sel (if B.hasSelectedBranch sel then p' else p / 2) +
      B.score xVal sel (if A.hasSelectedBranch sel then p' else p / 2) := by
    simp only [MTree.score, sel, hj_eq, p', decide_true, Bool.true_or, ↓reduceIte]
  have hpow_le : ((2 ^ (12 + sk) : Nat) : Int) ≤ ((2 ^ (12 + k) : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
  have hval_r : ((val : Int) : Rat) ≤ ((2 ^ (12 + k) : Nat) : Rat) + 2 * ((vL : Int) : Rat) + 2 * ((vR : Int) : Rat) := by
    have := Rat.intCast_le_intCast.mpr (show val ≤ ((2 ^ (12 + k) : Nat) : Int) + 2 * vL + 2 * vR by omega)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast] at this; exact this
  have h2d : ((2 ^ (d + 1) : Nat) : Rat) = 2 * ((2 ^ d : Nat) : Rat) := by
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat]; grind
  have hpow_j : ((2 ^ 12 : Nat) : Rat) * ((2 ^ j : Nat) : Rat) = ((2 ^ (12 + k) : Nat) : Rat) * ((2 ^ d : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  rw [h2d] at hscA hscB; rw [hscA_eq p'] at hscA'; rw [hscB_eq p'] at hscB'
  have := Rat.mul_le_mul_of_nonneg_right hval_r (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ d)))
  rw [hbr_sc]; grind

private theorem lookupBound_sound {tables : Nat → BinTable DPEntry} {n h d ceIdx m chIdx : Nat}
    {vC : Int} {xVal : Nat → Rat} {C : MTree n} {p' : Rat}
    (hih : ∀ h', h' < h → 1 ≤ h' → ∀ {idx ent}, (tables h').get idx = some ent →
      C.height = h' → ent.n0 ≤ C.leaves → priceOK d ent.eIdx p' →
      ∃ selC, C.AncestorClosed selC ∧ ((ent.val : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * C.score xVal selC p')
    (hCh_lt : C.height < h) (hm : m ≤ C.leaves) (hp' : priceOK d ceIdx p')
    (hlk : lookupBound tables C.height m ceIdx chIdx = some vC) :
    ∃ selC, C.AncestorClosed selC ∧
      ((vC : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * C.score xVal selC p' := by
  unfold lookupBound at hlk
  by_cases hC0 : C.height = 0
  · simp only [hC0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
    refine ⟨fun _ => false, ancestorClosed_false C, ?_⟩
    cases C with
    | leaf _ => simp [MTree.score]
    | pass _ _ => simp [MTree.height] at hC0
    | branch _ _ _ => simp [MTree.height] at hC0
  · simp only [hC0, beq_iff_eq, ↓reduceIte] at hlk
    by_cases hidx0 : chIdx = 0
    · simp only [hidx0, ↓reduceIte] at hlk; split at hlk
      · rename_i hce_ok; cases hlk
        have hce_or : ceIdx = 0 ∨ C.height ≤ ceIdx := by
          rcases hce_ok with h1 | h2; exact Or.inr h1; exact Or.inl h2
        exact ⟨fun _ => false, ancestorClosed_false C, empty_score_bound xVal C rfl hce_or hp'⟩
      · cases hlk
    · simp only [hidx0, ↓reduceIte] at hlk
      cases hgC : (tables C.height).get (chIdx - 1) with
      | none => rw [hgC] at hlk; cases hlk
      | some entC =>
        rw [hgC] at hlk; dsimp at hlk; split at hlk
        · rename_i hcond; cases hlk
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcond
          exact hih C.height hCh_lt (by omega) hgC rfl (by omega) (priceOK_weaken hp' hcond.2)
        · cases hlk

private theorem branch_step_sound {tables : Nat → BinTable DPEntry} {n h d bidx j a' b' : Nat}
    {xVal : Nat → Rat} {A B : MTree n} {ent : DPEntry} {splits : List SplitWit} {p : Rat}
    (hih : ∀ (C : MTree n), C.height < h → 1 ≤ C.height → C.DisjointIndices → ValidWeights xVal (d + 1) C →
      ∀ {idx entC} {q : Rat}, (tables C.height).get idx = some entC → entC.n0 ≤ C.leaves → priceOK (d + 1) entC.eIdx q →
      ∃ selC, C.AncestorClosed selC ∧ ((entC.val : Int) : Rat) * ((2 ^ (d + 1) : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * C.score xVal selC q)
    (heIdx_ok : ent.eIdx = 0 ∨ h ≤ ent.eIdx) (hp : priceOK d ent.eIdx p)
    (hsplits : checkAllSplits tables ent h splits = true)
    (hvwA : ValidWeights xVal (d + 1) A) (hvwB : ValidWeights xVal (d + 1) B)
    (hdiA : A.DisjointIndices) (hdiB : B.DisjointIndices)
    (hnotA : A.hasBranchIdx bidx = false) (hnotB : B.hasBranchIdx bidx = false)
    (hdisjAB : ∀ i, ¬ (A.hasBranchIdx i = true ∧ B.hasBranchIdx i = true))
    (hab : a' + b' = ent.n0) (hle_ab : a' ≤ b') (ha1 : 1 ≤ a') (haL : a' ≤ A.leaves) (_hb1 : 1 ≤ b') (hbR : b' ≤ B.leaves)
    (hmaxAB : max A.height B.height = h - 1) (hh1 : 1 ≤ h) (hj_eq : xVal bidx = ((2 ^ j : Nat) : Rat))
    (hjAB : d + 1 + A.height + B.height ≤ j) :
    ∃ sel, (MTree.branch bidx A B).AncestorClosed sel ∧
      ((ent.val : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * (MTree.branch bidx A B).score xVal sel p := by
  let hl := A.height; let hr := B.height
  have hhl_lt : hl < h := by omega
  have hhr_lt : hr < h := by omega
  have ha_lo : max 1 (ent.n0 - 2 ^ hr) ≤ a' := by have : B.leaves ≤ 2 ^ hr := B.leaves_le_pow_height; omega
  have ha_hi : a' ≤ min (ent.n0 / 2) (2 ^ hl) := by have : A.leaves ≤ 2 ^ hl := A.leaves_le_pow_height; omega
  unfold checkAllSplits at hsplits
  have hhr_rng : hr - (if hl == h - 1 then 0 else h - 1) < h - (if hl == h - 1 then 0 else h - 1) := by
    by_cases hhl : hl = h - 1
    · simp only [hhl, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [hhl, beq_iff_eq, ↓reduceIte]; omega
  have hhr_eq : (if hl == h - 1 then 0 else h - 1) + (hr - (if hl == h - 1 then 0 else h - 1)) = hr := by
    by_cases hhl : hl = h - 1
    · simp only [hhl, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [hhl, beq_iff_eq, ↓reduceIte]; omega
  have hsp_inner := List.all_eq_true.mp (List.all_eq_true.mp hsplits hl (List.mem_range.mpr hhl_lt))
    (hr - (if hl == h - 1 then 0 else h - 1)) (List.mem_range.mpr hhr_rng)
  rw [hhr_eq] at hsp_inner; simp only [show ¬ (min (ent.n0 / 2) (2 ^ hl) < max 1 (ent.n0 - 2 ^ hr)) by omega, ↓reduceIte] at hsp_inner
  cases hfind : findSplit hl hr splits with
  | none => rw [hfind] at hsp_inner; cases hsp_inner
  | some sp =>
    rw [hfind] at hsp_inner; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp_inner
    rcases hsp_inner with ⟨⟨hk0_le, hstop_ok⟩, hksteps⟩
    let k := j - d
    by_cases hk_stop : sp.kStop ≤ k
    · exact branch_stop_bound (by simp [MTree.height]; omega) (by simp [MTree.leaves]; omega)
        heIdx_ok hp hnotA hnotB hj_eq (by omega) hstop_ok hk_stop
    · rcases checkKSteps_cover hksteps k (by omega) (by omega) with ⟨st, _, hsk_le, hce_le, hivs_ok⟩
      rcases checkIntervals_cover hivs_ok a' ha_lo ha_hi with ⟨iv, _, hiv_lo, hiv_hi, vL, vR, hL_ok, hR_ok, hval_ok⟩
      let p' := max p ((2 ^ j : Nat) : Rat) / 2
      have hp'_k : priceOK (d + 1) (binaryCE ent.eIdx k) p' := by
        have := priceOK_binary (k := k) hp (by omega); rwa [show d + k = j by omega] at this
      have hp'_ce : priceOK (d + 1) (binaryCE ent.eIdx st.k) p' :=
        priceOK_weaken hp'_k (Or.inr ⟨by unfold binaryCE; omega, hce_le⟩)
      have ⟨selA, hACA, hscA⟩ := lookupBound_sound
        (fun h' hlt h1 {idx entC} hget hh' => hih A (hh' ▸ hlt) (hh' ▸ h1) hdiA hvwA (hh' ▸ hget))
        hhl_lt (by omega) hp'_ce hL_ok
      have ⟨selB, hACB, hscB⟩ := lookupBound_sound
        (fun h' hlt h1 {idx entC} hget hh' => hih B (hh' ▸ hlt) (hh' ▸ h1) hdiB hvwB (hh' ▸ hget))
        hhr_lt (by omega) hp'_ce hR_ok
      exact branch_continue_bound hnotA hnotB hdisjAB hj_eq (by omega) hsk_le hval_ok hACA hACB hscA hscB

/-! ### Part 2: Main DP Certificate Soundness & `P2AtLeast` Bridge -/

/-- **Main DP Certificate Soundness:** If every height `1 ≤ h ≤ Hmax` passes `checkEntryWit`,
    then every stored entry `(n0, eIdx, val)` at height `h ≥ 1` is a valid lower bound on
    `max_sel (2^12 * S.score xVal sel p)` for every `S` with `S.height = h`, `n0 ≤ S.leaves`. -/
theorem dpCert_sound (Hmax : Nat) (wits : Nat → BinTable EntryWit)
    (hok : ∀ h, 1 ≤ h → h ≤ Hmax →
      (wits h).allWith (checkEntryWit (fun h' => (wits h').map (·.entry)) h) = true) :
    let tables := fun h' => (wits h').map (·.entry)
    ∀ h, 1 ≤ h → h ≤ Hmax → ∀ {n d : Nat} (xVal : Nat → Rat) (S : MTree n) (p : Rat),
      S.height = h → S.DisjointIndices → ValidWeights xVal d S →
      ∀ {idx : Nat} {ent : DPEntry}, (tables h).get idx = some ent →
        ent.n0 ≤ S.leaves → priceOK d ent.eIdx p →
        ∃ sel, S.AncestorClosed sel ∧
          ((ent.val : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * S.score xVal sel p := by
  intro tables h; induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hh1 hhMax n d xVal S p hSh hSdi hSvw idx ent hget hn0 hp
    have hw_ex : ∃ w : EntryWit, (wits h).get idx = some w ∧ w.entry = ent := by
      rw [BinTable.get_map] at hget; cases hw : (wits h).get idx <;> simp [hw] at hget; exact ⟨_, rfl, hget⟩
    rcases hw_ex with ⟨w, hw_get, hw_ent⟩
    have hchk := BinTable.get_allWith (hok h hh1 hhMax) hw_get
    unfold checkEntryWit at hchk; rw [hw_ent] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hn0_2, hn0_pow⟩, heIdx_ok⟩, hunary⟩, hsplits⟩
    cases S with
    | leaf _ => simp [MTree.height] at hSh; omega
    | pass _ c =>
      have hch : c.height = h - 1 := by simp [MTree.height] at hSh; omega
      have hn0_half : ent.n0 ≤ 2 ^ (h - 1) := Nat.le_trans hn0 (hch ▸ c.leaves_le_pow_height)
      have hh2 : 1 ≤ h - 1 := by cases h with | zero => omega | succ m => cases m with | zero => simp at hn0_half; omega | succ _ => omega
      simp only [hn0_half, ↓reduceIte] at hunary
      cases hu : w.uIdx with
      | none => rw [hu] at hunary; cases hunary
      | some uidx =>
        rw [hu] at hunary; dsimp at hunary
        cases hc_get : (tables (h - 1)).get uidx with
        | none => dsimp [tables] at hc_get; rw [hc_get] at hunary; cases hunary
        | some cent =>
          have hc_get' := hc_get; dsimp [tables] at hc_get'
          rw [hc_get'] at hunary; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hunary
          rcases hunary with ⟨⟨hcn0, hce⟩, hval_u⟩
          have hc_le : cent.n0 ≤ c.leaves := by simp only [MTree.leaves] at hn0; omega
          have ⟨sel, hACc, hsc_c⟩ := ih (h - 1) (by omega) hh2 (by omega) xVal c (p / 2) hch hSdi hSvw hc_get hc_le (priceOK_weaken (priceOK_unary hp) hce)
          refine ⟨sel, hACc, ?_⟩; simp only [MTree.score]; have hps := priceOK_scale hp
          have hv_r : ((ent.val : Int) : Rat) ≤ 2 * ((cent.val : Int) : Rat) - ((pScaled ent.eIdx : Int) : Rat) := by
            have := Rat.intCast_le_intCast.mpr hval_u; simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat] at this; exact this
          have h2d : ((2 ^ (d + 1) : Nat) : Rat) = 2 * ((2 ^ d : Nat) : Rat) := by rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat]; grind
          rw [h2d] at hsc_c; have := Rat.mul_le_mul_of_nonneg_right hv_r (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ d))); grind
    | branch bidx l r =>
      rcases hSvw with ⟨⟨j, hj_eq, hj_lo⟩, hvwL, hvwR⟩; rcases hSdi with ⟨hdiL, hdiR, hnotL, hnotR, hdisjLR⟩
      have hmax_lr : max l.height r.height = h - 1 := by simp [MTree.height] at hSh; omega
      let a0 := min l.leaves (ent.n0 - 1); let b0 := ent.n0 - a0
      have hl1 := l.leaves_pos; have hr1 := r.leaves_pos
      have hih_sub : ∀ (C : MTree n), C.height < h → 1 ≤ C.height → C.DisjointIndices → ValidWeights xVal (d + 1) C →
          ∀ {idx entC} {q : Rat}, (tables C.height).get idx = some entC → entC.n0 ≤ C.leaves → priceOK (d + 1) entC.eIdx q →
          ∃ selC, C.AncestorClosed selC ∧ ((entC.val : Int) : Rat) * ((2 ^ (d + 1) : Nat) : Rat) ≤ ((2 ^ 12 : Nat) : Rat) * C.score xVal selC q :=
        fun C hlt h1 hdi hvw {idx entC} {q} hget hn hq => ih C.height hlt h1 (by omega) xVal C q rfl hdi hvw hget hn hq
      have hlr_n0 : ent.n0 ≤ l.leaves + r.leaves := by simpa [MTree.leaves] using hn0
      by_cases hab : a0 ≤ b0
      · exact branch_step_sound (a' := a0) (b' := b0) hih_sub heIdx_ok hp hsplits hvwL hvwR hdiL hdiR hnotL hnotR hdisjLR
          (by omega) hab (by omega) (Nat.min_le_left _ _) (by omega) (by omega) hmax_lr hh1 hj_eq hj_lo
      · have ⟨sel, hACs, hscs⟩ := branch_step_sound (a' := b0) (b' := a0) hih_sub heIdx_ok hp hsplits hvwR hvwL hdiR hdiL hnotR hnotL
          (fun i h => hdisjLR i h.symm) (by omega) (by omega) (by omega) (by omega)
          (by omega) (Nat.min_le_left _ _) (by omega) hh1 hj_eq (by omega)
        refine ⟨sel, ⟨fun hs => (hACs.1 hs).symm, fun hf => (hACs.2 hf).symm⟩, ?_⟩
        have hsym : (MTree.branch bidx l r).score xVal sel p = (MTree.branch bidx r l).score xVal sel p := by
          simp only [MTree.score]; split <;> grind
        rw [hsym]; exact hscs

/-- **Unconditional Stopping-Option DP Lower Bound Bridge:**
    If `wits` passes `checkEntryWit` up to `Hmax`, and every feasible height `h ∈ [⌈log₂ n⌉, L - ⌈log₂ (n-1)⌉]`
    has a certified root entry (`eIdx = 0`, `n0 ≤ n`) strictly exceeding `2^(12 + L)`, then `P2AtLeast n (L + 1)`. -/
theorem dpCert_implies_p2AtLeast (Hmax : Nat) (wits : Nat → BinTable EntryWit)
    (hok : ∀ h, 1 ≤ h → h ≤ Hmax →
      (wits h).allWith (checkEntryWit (fun h' => (wits h').map (·.entry)) h) = true)
    {n L : Nat} (hn : 2 ≤ n)
    (hcover : ∀ h, ceilLog2 n ≤ h → h + ceilLog2 (n - 1) ≤ L →
      h ≤ Hmax ∧ ∃ idx ent, ((wits h).map (·.entry)).get idx = some ent ∧
        ent.n0 ≤ n ∧ ent.eIdx = 0 ∧ ((2 ^ (12 + L) : Nat) : Int) < ent.val) :
    P2AtLeast n (L + 1) := by
  intro net o1 o2 hneq ho12 htop
  apply Classical.byContradiction; intro hnone
  have hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L := fun x y hxy =>
    Classical.byContradiction fun hgt => hnone ⟨x, y, hxy, by omega⟩
  rcases extract_maxTree hn net o1 o2 hneq htop hL with ⟨T, hT_F, hnone_F, hleaves, hdisj, hvalid, hlo, hhi⟩
  rcases hcover T.height hlo hhi with ⟨hhMax, idx, ent, hget, hn0, he0, hgt⟩
  have hh1 : 1 ≤ T.height := by
    have : 1 ≤ ceilLog2 n := by rw [ceilLog2_eq]; simp [show ¬ (n ≤ 1) by omega]
    omega
  have hvw := maxTree_validWeights net hneq hL hT_F hnone_F hvalid hdisj
  have hdi := validTree_disjointIndices net hneq hvalid hdisj
  have hp0 : priceOK 0 ent.eIdx 0 := ⟨Rat.le_refl, by simp [he0]⟩
  have ⟨sel, hAC, hsc⟩ := dpCert_sound Hmax wits hok T.height hh1 hhMax _ T 0 rfl hdi hvw hget (hleaves.symm ▸ hn0) hp0
  have hlk := localized_kraft net o1 o2 hneq htop hL hT_F hnone_F hvalid hdisj sel hAC
  have hgt_r : ((2 ^ (12 + L) : Nat) : Rat) < ((ent.val : Int) : Rat) := by
    have := Rat.intCast_lt_intCast.mpr hgt; simpa using this
  have hpow : ((2 ^ 12 : Nat) : Rat) * ((2 ^ L : Nat) : Rat) = ((2 ^ (12 + L) : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Nat.pow_add]
  have hmul := Rat.mul_le_mul_of_nonneg_left hlk (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ 12)))
  simp only [Nat.pow_zero, Rat.natCast_ofNat] at hsc; grind

end TwoValue
