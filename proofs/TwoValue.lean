module

public import TwoValueCert
public import TwoValueDPSound
public import TwoValuePrune
public import TwoValueMono
public import TwoValueUpper

/-!
# `TwoValue`: 93-Wire Van Voorhis Counterexample, Theorem 1 (`2 ≤ n ≤ 512`), and Sorting-Network Lower Bounds

Headline results formalized unconditionally in pure core Lean 4.35 (zero Mathlib, zero custom axioms):
1. `two93_counterexample`: The 183-gate standard 93-wire comparator network `two93Net` routes
   every ordered pair `(x, y)` (`x ≠ y`) to `(92, 91)` with exact touch-count histogram
   `{14: 176, 15: 8380}`, proving `P(2, 93) = 15 < 16 = ⌈log₂ F(93)⌉` (`F(93) = 32832`).
2. `two_value_theorem1`: For every `2 ≤ n ≤ 512`, `93` is the **unique** counterexample to
   Van Voorhis's formula `P(2, n) = ⌈log₂ F(n)⌉`.
3. `sortsWeight12_two_value_lb`: General two-value stopping-option lower bound for ANY
   comparator network sorting weight-1 and weight-2 Boolean inputs (hence any sorting network).
4. `sort_48_ge_sort_20_add_171`, `sort_63_ge_sort_19_add_282`, `sort_64_ge_sort_20_add_283`,
   and `sort_48_ge_252`, `sort_63_ge_358`, `sort_64_ge_364` (using Tomar's `S(19) ≥ 76`,
   `S(20) ≥ 81` as explicit hypotheses, zero axioms!).
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Assembling Certified DP & Van Voorhis Tables -/

theorem dpCert_all_ok : ∀ h, 1 ≤ h → h ≤ 11 →
    (dpWits h).allWith (checkEntryWit (fun h' => (dpWits h').map (·.entry)) h) = true := by
  intro h h1 h11
  rw [← dpEnts_eq]
  match h with
  | 1 => exact dpCert_h1_ok | 2 => exact dpCert_h2_ok | 3 => exact dpCert_h3_ok
  | 4 => exact dpCert_h4_ok | 5 => exact dpCert_h5_ok | 6 => exact dpCert_h6_ok
  | 7 => exact dpCert_h7_ok | 8 => exact dpCert_h8_ok | 9 => exact dpCert_h9_ok
  | 10 => exact dpCert_h10_ok | 11 => exact dpCert_h11_ok
  | 0 => omega | _ + 12 => omega

private theorem rootCover_sound {n L : Nat} {hIdxs : List (Nat × Nat)}
    (hn : 2 ≤ n) (hh : L - ceilLog2 (n - 1) ≤ 11)
    (hok : checkRootCover n L hIdxs = true) :
    P2AtLeast n (L + 1) := by
  apply dpCert_implies_p2AtLeast 11 dpWits dpCert_all_ok hn
  intro h hlo hhi
  refine ⟨by omega, ?_⟩
  unfold checkRootCover at hok
  have h1 := List.all_eq_true.mp hok (h - ceilLog2 n) (List.mem_range.mpr (by omega))
  dsimp only at h1
  rw [show ceilLog2 n + (h - ceilLog2 n) = h by omega] at h1
  cases hf : hIdxs.find? (fun p => p.1 == h) with
  | none => rw [hf] at h1; cases h1
  | some p =>
    rw [hf] at h1; rcases p with ⟨_, idx⟩; dsimp only at h1
    cases hg : (dpEnts h).get idx with
    | none => rw [hg] at h1; cases h1
    | some ent =>
      rw [hg] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have hg' : ((dpWits h).map (·.entry)).get idx = some ent := by
        simpa [dpEnts_eq] using hg
      exact ⟨idx, ent, hg', h1.1.1, h1.1.2, h1.2⟩

private theorem p2AtLeast_three : P2AtLeast 3 3 := by
  apply dpCert_implies_p2AtLeast 11 dpWits dpCert_all_ok (n := 3) (L := 2) (by omega)
  intro h hlo hhi
  have h3 : ceilLog2 3 = 2 := by decide
  have h2 : ceilLog2 (3 - 1) = 1 := by decide
  omega

private theorem p2AtLeast_four : P2AtLeast 4 4 := by
  apply dpCert_implies_p2AtLeast 11 dpWits dpCert_all_ok (n := 4) (L := 3) (by omega)
  intro h hlo hhi
  have h4 : ceilLog2 4 = 2 := by decide
  have h3 : ceilLog2 (4 - 1) = 2 := by decide
  omega

/-- Exact certified lower bound `P(2, n) ≥ p2ThreshVal n` for every `n ≥ 2`. -/
theorem p2AtLeast_thresh (n : Nat) (hn : 2 ≤ n) : P2AtLeast n (p2ThreshVal n) := by
  unfold p2ThreshVal
  by_cases h2 : n < 2; · omega
  simp only [h2, ↓reduceIte]
  by_cases h3 : n < 3; · simp only [h3, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) p2AtLeast_two
  simp only [h3, ↓reduceIte]
  by_cases h4 : n < 4; · simp only [h4, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) p2AtLeast_three
  simp only [h4, ↓reduceIte]
  by_cases h5 : n < 5; · simp only [h5, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) p2AtLeast_four
  simp only [h5, ↓reduceIte]
  by_cases h7 : n < 7; · simp only [h7, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_5_ok)
  simp only [h7, ↓reduceIte]
  by_cases h9 : n < 9; · simp only [h9, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_7_ok)
  simp only [h9, ↓reduceIte]
  by_cases h12 : n < 12; · simp only [h12, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_9_ok)
  simp only [h12, ↓reduceIte]
  by_cases h17 : n < 17; · simp only [h17, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_12_ok)
  simp only [h17, ↓reduceIte]
  by_cases h21 : n < 21; · simp only [h21, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_17_ok)
  simp only [h21, ↓reduceIte]
  by_cases h28 : n < 28; · simp only [h28, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_21_ok)
  simp only [h28, ↓reduceIte]
  by_cases h37 : n < 37; · simp only [h37, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_28_ok)
  simp only [h37, ↓reduceIte]
  by_cases h49 : n < 49; · simp only [h49, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_37_ok)
  simp only [h49, ↓reduceIte]
  by_cases h65 : n < 65; · simp only [h65, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_49_ok)
  simp only [h65, ↓reduceIte]
  by_cases h94 : n < 94; · simp only [h94, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_65_ok)
  simp only [h94, ↓reduceIte]
  by_cases h129 : n < 129; · simp only [h129, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_94_ok)
  simp only [h129, ↓reduceIte]
  by_cases h172 : n < 172; · simp only [h172, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_129_ok)
  simp only [h172, ↓reduceIte]
  by_cases h257 : n < 257; · simp only [h257, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_172_ok)
  simp only [h257, ↓reduceIte]
  by_cases h321 : n < 321; · simp only [h321, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_257_ok)
  simp only [h321, ↓reduceIte]
  by_cases h465 : n < 465; · simp only [h465, ↓reduceIte]; exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_321_ok)
  simp only [h465, ↓reduceIte]
  exact p2AtLeast_mono (by omega) (by omega) (rootCover_sound (by omega) (by decide) rootCover_465_ok)

theorem vvTable_512_sound : ∀ n, 1 ≤ n → n ≤ 512 → IsVVMin n (vvGetF vvFPacked n) := by
  apply vvTable_sound vvFPacked vvSPacked vvLPacked 512 vv_log_ok
  intro n h1 h512
  by_cases c0 : n ≤ 128; · exact checkVVRange_get vv_cert_0 h1 c0
  by_cases c1 : n ≤ 256; · exact checkVVRange_get vv_cert_1 (by omega) c1
  by_cases c2 : n ≤ 384; · exact checkVVRange_get vv_cert_2 (by omega) c2
  exact checkVVRange_get vv_cert_3 (by omega) h512

/-! ### Part 2: Headline Theorem 1 — 93-Wire Counterexample & Uniqueness through `n = 512` -/

/-- **93-Wire Van Voorhis Counterexample:**
    `two93Net` is a 183-comparator standard 93-wire network routing every ordered pair `(x, y)`
    (`x ≠ y`) to `(92, 91)` with exact touch-count histogram `{14: 176, 15: 8380}`, proving
    `P(2, 93) = 15 < 16 = ⌈log₂ F(93)⌉` where `F(93) = 32832`. -/
theorem two93_counterexample :
    two93Net.length = 183 ∧
    (∀ c ∈ two93Net, c.lo.val < c.hi.val) ∧
    Top2Correct two93Net ⟨92, by decide⟩ ⟨91, by decide⟩ ∧
    (∀ x y : Fin 93, x ≠ y → touchedCount two93Net (probe2 x y) = 14 ∨ touchedCount two93Net (probe2 x y) = 15) ∧
    countPairsCost two93Net 14 = 176 ∧
    countPairsCost two93Net 15 = 8380 ∧
    P2Exact 93 15 ∧
    IsVVMin 93 32832 ∧
    ceilLog2 32832 = 16 := by
  have hstd : ∀ c ∈ two93Net, c.lo.val < c.hi.val := fun c hc =>
    decide_eq_true_eq.mp (List.all_eq_true.mp two93Net_std c hc)
  have ⟨htop, hvals, h14, h15, hub⟩ :=
    checkNet1415_4chunks_sound (n := 93) (k1 := 24) (k2 := 48) (k3 := 72)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hstd
      two93Net_chunk0 two93Net_chunk1 two93Net_chunk2 two93Net_chunk3
  have hlb : P2AtLeast 93 15 := by
    have := p2AtLeast_thresh 93 (by omega)
    rwa [show p2ThreshVal 93 = 15 by decide] at this
  have hvv : IsVVMin 93 32832 := by
    have := vvTable_512_sound 93 (by omega) (by omega)
    rwa [vvF_93_val] at this
  exact ⟨two93Net_len, hstd, htop, hvals, h14, h15, ⟨hlb, hub⟩, hvv, by decide⟩

/-- **Theorem 1 (`2 ≤ n ≤ 512`):** For all `2 ≤ n ≤ 512`, `P(2, n) = ⌈log₂ F(n)⌉` except
    at the unique counterexample `n = 93`, where `F(93) = 32832` (`⌈log₂ F(93)⌉ = 16`) and
    `P(2, 93) = 15`. -/
theorem two_value_theorem1 :
    ∀ n, 2 ≤ n → n ≤ 512 →
      IsVVMin n (vvGetF vvFPacked n) ∧
      (n = 93 → vvGetF vvFPacked 93 = 32832 ∧ ceilLog2 (vvGetF vvFPacked 93) = 16 ∧ P2Exact 93 15) ∧
      (n ≠ 93 → P2Exact n (ceilLog2 (vvGetF vvFPacked n))) := by
  intro n h2 h512
  have hvv := vvTable_512_sound n (by omega) h512
  have hmatch := List.all_eq_true.mp p2Thresh_matches_vv_512 (n - 2) (List.mem_range.mpr (by omega))
  rw [show n - 2 + 2 = n by omega] at hmatch
  refine ⟨hvv, ?_, ?_⟩
  · intro hn93; subst hn93
    exact ⟨vvF_93_val, by rw [vvF_93_val]; decide, two93_counterexample.2.2.2.2.2.2.1⟩
  · intro hne
    have hnb : (n == 93) = false := beq_false_of_ne hne
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hmatch
    have hlb : P2AtLeast n (ceilLog2 (vvGetF vvFPacked n)) := hmatch ▸ p2AtLeast_thresh n h2
    rcases hvv.2 with ⟨B, hBl, _, hBs⟩
    have hub : P2AtMost n (ceilLog2 (vvGetF vvFPacked n)) :=
      vvTree_implies_p2AtMost h2 B hBl (hBs.symm ▸ le_pow_ceilLog2 _)
    exact ⟨hlb, hub⟩

/-! ### Part 3: General Two-Value Lower Bound for Weight-1/2 Sorters & Full Sorting Networks -/

/-- Any comparator network on `n ≥ 2` wires that sorts all 0-1 inputs of weight 1 and weight 2
    (in particular, any sorting network `Sorts n net`) touches at least `p2ThreshVal n`
    comparators on some weight-2 probe and therefore has length at least `p2ThreshVal n`. -/
theorem sortsWeight12_two_value_lb {n : Nat} (hn : 2 ≤ n) (net : Net n)
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (hw : SortsWeight12 net) :
    (∃ x y : Fin n, x ≠ y ∧ p2ThreshVal n ≤ touchedCount net (probe2 x y)) ∧
    p2ThreshVal n ≤ net.length := by
  have htop := sortsWeight12_implies_top2Correct hn net hw
  have ho12 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun e => by
    have := congrArg Fin.val e; dsimp at this; omega
  have hex := p2AtLeast_thresh n hn net ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ hneq ho12 htop
  rcases hex with ⟨x, y, hxy, htc⟩
  exact ⟨⟨x, y, hxy, htc⟩, Nat.le_trans htc (touchedCount_le_length net (probe2 x y))⟩

/-- Cumulative two-value pruning lower bound over `k` steps `m + 2k → m + 2(k-1) → ... → m`. -/
def prune2Sum (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => p2ThreshVal (m + 2 * (k + 1)) + prune2Sum m k

theorem prune2_iter (m : Nat) (hm : 2 ≤ m) :
    ∀ k (net : Net (m + 2 * k)), Sorts (m + 2 * k) net →
      ∃ net' : Net m, Sorts m net' ∧ net'.length + prune2Sum m k ≤ net.length := by
  intro k; induction k with
  | zero => intro net hsort; exact ⟨net, hsort, by simp [prune2Sum]⟩
  | succ k ih =>
    intro net hsort
    have hB := p2AtLeast_thresh (m + 2 * (k + 1)) (by omega)
    rcases prune2_sort (by omega) hB net hsort with ⟨net1, hs1, hlen1⟩
    have heq : m + 2 * (k + 1) - 2 = m + 2 * k := by omega
    have hs1' : Sorts (m + 2 * k) (heq ▸ net1) := by cases heq; exact hs1
    rcases ih (heq ▸ net1) hs1' with ⟨net', hs', hlen'⟩
    have hlen1' : (heq ▸ net1).length = net1.length := by cases heq; rfl
    refine ⟨net', hs', ?_⟩
    simp only [prune2Sum]; omega

/-- **Unconditional Pruning Reduction `S(48) ≥ S(20) + 171`.** -/
theorem sort_48_ge_sort_20_add_171 (net : Net 48) (hsort : Sorts 48 net) :
    ∃ net20 : Net 20, Sorts 20 net20 ∧ net20.length + 171 ≤ net.length := by
  have hsum : prune2Sum 20 14 = 171 := by decide +kernel
  rcases prune2_iter 20 (by omega) 14 net hsort with ⟨net20, hs20, hlen⟩
  exact ⟨net20, hs20, hsum ▸ hlen⟩

/-- **Unconditional Pruning Reduction `S(63) ≥ S(19) + 282`.** -/
theorem sort_63_ge_sort_19_add_282 (net : Net 63) (hsort : Sorts 63 net) :
    ∃ net19 : Net 19, Sorts 19 net19 ∧ net19.length + 282 ≤ net.length := by
  have hsum : prune2Sum 19 22 = 282 := by decide +kernel
  rcases prune2_iter 19 (by omega) 22 net hsort with ⟨net19, hs19, hlen⟩
  exact ⟨net19, hs19, hsum ▸ hlen⟩

/-- **Unconditional Pruning Reduction `S(64) ≥ S(20) + 283`.** -/
theorem sort_64_ge_sort_20_add_283 (net : Net 64) (hsort : Sorts 64 net) :
    ∃ net20 : Net 20, Sorts 20 net20 ∧ net20.length + 283 ≤ net.length := by
  have hsum : prune2Sum 20 22 = 283 := by decide +kernel
  rcases prune2_iter 20 (by omega) 22 net hsort with ⟨net20, hs20, hlen⟩
  exact ⟨net20, hs20, hsum ▸ hlen⟩

/-- **Sorting-Network Bound `S(48) ≥ 252`** (from `S(20) ≥ 81`, Tomar 2025). -/
theorem sort_48_ge_252 (hS20 : ∀ net20 : Net 20, Sorts 20 net20 → 81 ≤ net20.length)
    (net : Net 48) (hsort : Sorts 48 net) : 252 ≤ net.length := by
  rcases sort_48_ge_sort_20_add_171 net hsort with ⟨net20, hs20, hlen⟩
  have := hS20 net20 hs20; omega

/-- **Sorting-Network Bound `S(63) ≥ 358`** (from `S(19) ≥ 76`, Tomar 2025). -/
theorem sort_63_ge_358 (hS19 : ∀ net19 : Net 19, Sorts 19 net19 → 76 ≤ net19.length)
    (net : Net 63) (hsort : Sorts 63 net) : 358 ≤ net.length := by
  rcases sort_63_ge_sort_19_add_282 net hsort with ⟨net19, hs19, hlen⟩
  have := hS19 net19 hs19; omega

/-- **Sorting-Network Bound `S(64) ≥ 364`** (from `S(20) ≥ 81`, Tomar 2025). -/
theorem sort_64_ge_364 (hS20 : ∀ net20 : Net 20, Sorts 20 net20 → 81 ≤ net20.length)
    (net : Net 64) (hsort : Sorts 64 net) : 364 ≤ net.length := by
  rcases sort_64_ge_sort_20_add_283 net hsort with ⟨net20, hs20, hlen⟩
  have := hS20 net20 hs20; omega

private theorem sort_ge_p2 {n : Nat} (hn : 2 ≤ n) (net : Net n) (hsort : Sorts n net) :
    p2ThreshVal n ≤ net.length := by
  have hfilt : ∀ (g : Net n) (v : Fin n → Bool),
      applyNet (g.filter (fun c => decide (c.lo ≠ c.hi))) v = applyNet g v := by
    intro g; induction g with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro v; simp only [List.filter_cons]
      by_cases hc : c.lo ≠ c.hi
      · simp only [decide_eq_true hc, ↓reduceIte, applyNet]; exact ih (c.applyBool v)
      · have heq : c.lo = c.hi := Classical.byContradiction hc
        have hid : c.applyBool v = v := by
          funext w; unfold CE.applyBool; rw [heq]; by_cases h : w = c.hi <;> simp [h]
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, applyNet, hid]; exact ih v
  let net' := net.filter (fun c => decide (c.lo ≠ c.hi))
  have hneq' : ∀ c ∈ net', c.lo ≠ c.hi := fun c hc => decide_eq_true_eq.mp (List.mem_filter.mp hc).2
  have hsort' : Sorts n net' := fun v => hfilt net v ▸ hsort v
  have hlb := (sortsWeight12_two_value_lb hn net' hneq' (sorts_implies_sortsWeight12 hsort')).2
  have hlen : net'.length ≤ net.length := List.length_filter_le _ net
  omega

/-- Zero-hypothesis unconditional lower bounds from `S(2) ≥ 1`, `S(3) ≥ 3` + two-value pruning. -/
theorem sort_48_ge_244_unconditional (net : Net 48) (hsort : Sorts 48 net) : 244 ≤ net.length := by
  have hsum : prune2Sum 2 23 = 243 := by decide +kernel
  rcases prune2_iter 2 (by omega) 23 net hsort with ⟨net2, hs2, hlen⟩
  have h2 : 1 ≤ net2.length := by have := sort_ge_p2 (by omega) net2 hs2; rwa [show p2ThreshVal 2 = 1 by decide] at this
  omega

theorem sort_63_ge_352_unconditional (net : Net 63) (hsort : Sorts 63 net) : 352 ≤ net.length := by
  have hsum : prune2Sum 3 30 = 349 := by decide +kernel
  rcases prune2_iter 3 (by omega) 30 net hsort with ⟨net3, hs3, hlen⟩
  have h3 : 3 ≤ net3.length := by have := sort_ge_p2 (by omega) net3 hs3; rwa [show p2ThreshVal 3 = 3 by decide] at this
  omega

theorem sort_64_ge_356_unconditional (net : Net 64) (hsort : Sorts 64 net) : 356 ≤ net.length := by
  have hsum : prune2Sum 2 31 = 355 := by decide +kernel
  rcases prune2_iter 2 (by omega) 31 net hsort with ⟨net2, hs2, hlen⟩
  have h2 : 1 ≤ net2.length := by have := sort_ge_p2 (by omega) net2 hs2; rwa [show p2ThreshVal 2 = 1 by decide] at this
  omega

end TwoValue
