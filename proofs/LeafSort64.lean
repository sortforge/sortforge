module

/-
  LeafSort64.lean — Kernel-verified 64-wire sorting network `S64` (521 gates =
  64 diamond + 4 * 60 Sort16 + 217 suffix) from `TerminalCapsLeavesCert.s64_suf_cert`.
-/

public import BitSim
public import LeafSorters
public import TerminalCapsLeavesCert
public import YoungCornerSort

@[expose] public section

namespace LeafSort64

open BitSim LeafSorters TerminalCapsLeavesCert YoungCornerSort

private theorem testBit_repMask_mul (u v a : Nat) (hv : 0 < v) (ha : a ≤ v) :
    let repV := runMask (u * v) / runMask v
    (∀ m, u * v ≤ m → Nat.testBit (runMask a * repV) m = false) ∧
    ∀ j k, j < u → k < v → Nat.testBit (runMask a * repV) (j * v + k) = decide (k < a) := by
  have hdiv : ∀ n, runMask (n * v) = runMask v * (runMask (n * v) / runMask v) ∧
      (n = 0 → runMask (n * v) / runMask v = 0) ∧
      runMask ((n + 1) * v) / runMask v = runMask (n * v) / runMask v + 2 ^ (n * v) := by
    intro n; induction n with
    | zero =>
      have hvpos : 0 < runMask v := by
        unfold runMask; rw [Nat.shiftLeft_eq, Nat.one_mul]
        have : 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega : 0 < 2) hv; omega
      refine ⟨by simp [runMask], fun _ => by simp [runMask], ?_⟩
      simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.pow_zero]
      have : runMask 0 = 0 := rfl
      rw [this, Nat.zero_div, Nat.zero_add, Nat.div_self hvpos]
    | succ m ih =>
      have hvpos : 0 < runMask v := by
        unfold runMask; rw [Nat.shiftLeft_eq, Nat.one_mul]
        have : 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega : 0 < 2) hv; omega
      have hstep : ∀ k, runMask ((k + 1) * v) = runMask (k * v) + runMask v * 2 ^ (k * v) := fun k => by
        unfold runMask; simp only [Nat.shiftLeft_eq, Nat.one_mul]
        have h1 : 2 ^ ((k + 1) * v) = 2 ^ v * 2 ^ (k * v) := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        have h2 : 1 ≤ 2 ^ v := Nat.pow_pos (by omega)
        have h3 : 1 ≤ 2 ^ (k * v) := Nat.pow_pos (by omega)
        have h4 : 2 ^ (k * v) ≤ 2 ^ v * 2 ^ (k * v) := Nat.le_mul_of_pos_left _ h2
        rw [h1, Nat.sub_mul, Nat.one_mul]; omega
      have hq : runMask ((m + 1) * v) / runMask v = runMask (m * v) / runMask v + 2 ^ (m * v) := ih.2.2
      have hq2 : runMask ((m + 2) * v) / runMask v = runMask ((m + 1) * v) / runMask v + 2 ^ ((m + 1) * v) := by
        rw [hstep (m + 1), Nat.mul_comm (runMask v), Nat.add_mul_div_right _ _ hvpos]
      refine ⟨?_, fun h => by omega, hq2⟩
      rw [hq, Nat.mul_add, ← ih.1, ← hstep m]
  intro repV; dsimp only [repV]
  induction u with
  | zero =>
    have h0 : runMask (0 * v) / runMask v = 0 := (hdiv 0).2.1 rfl
    rw [h0, Nat.mul_zero]; exact ⟨fun _ _ => Nat.zero_testBit _, fun _ _ hj => by omega⟩
  | succ m ih =>
    rw [(hdiv m).2.2, Nat.mul_add]
    have hdisj : runMask a * (runMask (m * v) / runMask v) + runMask a * 2 ^ (m * v) =
        runMask a * (runMask (m * v) / runMask v) ||| (runMask a <<< (m * v)) := by
      rw [Nat.shiftLeft_eq]; exact (or_eq_add_of_disjoint _ _ fun b => by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        by_cases hb : m * v ≤ b
        · rw [ih.1 b hb]; rfl
        · simp [hb]).symm
    rw [hdisj]
    refine ⟨fun b hb => ?_, fun j k hj hk => ?_⟩
    · rw [Nat.testBit_or, ih.1 b (by rw [Nat.add_mul, Nat.one_mul] at hb; omega), Nat.testBit_shiftLeft, testBit_runMask]
      rw [Nat.add_mul, Nat.one_mul] at hb; simp [show ¬ (b - m * v < a) by omega]
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hjm : j < m
      · have hlt : j * v + k < m * v := by
          have : j * v + v ≤ m * v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hjm
          omega
        rw [ih.2 j k hjm hk]; simp [show ¬ (m * v ≤ j * v + k) by omega]
      · have hjeq : j = m := by omega
        subst hjeq
        rw [ih.1 (j * v + k) (by omega), Bool.false_or, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left, testBit_runMask]

private theorem zipOrShift_spec (sh : Nat) : ∀ (n : Nat) (xs ys : List Nat),
    xs.length = n → ys.length = n →
    (zipOrShift sh xs ys).length = n ∧
    ∀ i, i < n → (zipOrShift sh xs ys).getD i 0 = (xs.getD i 0 ||| (ys.getD i 0 <<< sh)) := by
  intro n; induction n with
  | zero =>
    intro xs ys hxs hys
    cases xs with
    | nil => cases ys with | nil => exact ⟨rfl, fun _ hi => by omega⟩ | cons _ _ => cases hys
    | cons _ _ => cases hxs
  | succ m ih =>
    intro xs ys hxs hys; cases xs with | nil => cases hxs | cons x xs' => cases ys with | nil => cases hys | cons y ys' =>
      have h' := ih xs' ys' (by simpa using hxs) (by simpa using hys)
      refine ⟨by simp [zipOrShift, h'.1], fun i hi => ?_⟩; cases i with | zero => rfl | succ i' => exact h'.2 i' (by omega)

private theorem buildS64Loop_spec (z1 z2 cnt : Nat) (acc : List Nat) (hz1 : z1 ≤ 16) (hz2 : z2 ≤ 16)
    (hlen : acc.length = 64) (hhi : ∀ w, w < 64 → ∀ m, cnt ≤ m → Nat.testBit (acc.getD w 0) m = false) :
    (buildS64Loop z1 z2 cnt acc).2.length = 64 ∧ cnt ≤ (buildS64Loop z1 z2 cnt acc).1 ∧
    (∀ w, w < 64 → ∀ m, (buildS64Loop z1 z2 cnt acc).1 ≤ m → Nat.testBit ((buildS64Loop z1 z2 cnt acc).2.getD w 0) m = false) ∧
    (∀ idx, idx < cnt → ∀ w, w < 64 → Nat.testBit ((buildS64Loop z1 z2 cnt acc).2.getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
    ∀ z0 z3, max z1 z2 ≤ z0 → z0 ≤ 16 → z3 ≤ min z1 z2 →
      ∃ idx, cnt ≤ idx ∧ idx < (buildS64Loop z1 z2 cnt acc).1 ∧ ∀ w, w < 64 →
        Nat.testBit ((buildS64Loop z1 z2 cnt acc).2.getD w 0) idx =
          decide ((if w % 4 = 0 then z0 else if w % 4 = 1 then z1 else if w % 4 = 2 then z2 else z3) ≤ w / 4) := by
  unfold buildS64Loop
  let lo := min z1 z2; let hi := max z1 z2; let u := 17 - hi; let v := lo + 1
  let filled := (List.range 64).map fun w =>
    let r := w / 4; let q := w % 4
    if q == 0 then (if hi ≤ r then runMask ((min u (r + 1 - hi)) * v) else 0)
    else if q == 1 then (if z1 ≤ r then runMask (u * v) else 0)
    else if q == 2 then (if z2 ≤ r then runMask (u * v) else 0)
    else runMask (min v (r + 1)) * (runMask (u * v) / runMask v)
  change (if cnt == 0 then filled else zipOrShift cnt acc filled).length = 64 ∧ cnt ≤ cnt + u * v ∧
    (∀ w, w < 64 → ∀ m, cnt + u * v ≤ m → Nat.testBit ((if cnt == 0 then filled else zipOrShift cnt acc filled).getD w 0) m = false) ∧
    (∀ idx, idx < cnt → ∀ w, w < 64 → Nat.testBit ((if cnt == 0 then filled else zipOrShift cnt acc filled).getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
    ∀ z0 z3, max z1 z2 ≤ z0 → z0 ≤ 16 → z3 ≤ min z1 z2 →
      ∃ idx, cnt ≤ idx ∧ idx < cnt + u * v ∧ ∀ w, w < 64 →
        Nat.testBit ((if cnt == 0 then filled else zipOrShift cnt acc filled).getD w 0) idx =
          decide ((if w % 4 = 0 then z0 else if w % 4 = 1 then z1 else if w % 4 = 2 then z2 else z3) ≤ w / 4)
  have hfl : filled.length = 64 := by simp [filled]
  have hfg : ∀ w, w < 64 → filled.getD w 0 =
      (if w % 4 == 0 then (if hi ≤ w / 4 then runMask ((min u (w / 4 + 1 - hi)) * v) else 0)
       else if w % 4 == 1 then (if z1 ≤ w / 4 then runMask (u * v) else 0)
       else if w % 4 == 2 then (if z2 ≤ w / 4 then runMask (u * v) else 0)
       else runMask (min v (w / 4 + 1)) * (runMask (u * v) / runMask v)) := fun w hw => by
    simp [filled, List.getD_eq_getElem?_getD, hw]
  have hfhi : ∀ w, w < 64 → ∀ m, u * v ≤ m → Nat.testBit (filled.getD w 0) m = false := by
    intro w hw m hm; rw [hfg w hw]
    split
    · split; { rw [testBit_runMask]; have : min u (w / 4 + 1 - hi) * v ≤ u * v := Nat.mul_le_mul_right v (Nat.min_le_left _ _); simp [show ¬ (m < min u (w / 4 + 1 - hi) * v) by omega] }; { simp }
    · split
      · split; { rw [testBit_runMask]; simp [show ¬ (m < u * v) by omega] }; { simp }
      · split
        · split; { rw [testBit_runMask]; simp [show ¬ (m < u * v) by omega] }; { simp }
        · exact (testBit_repMask_mul u v (min v (w / 4 + 1)) (by omega) (Nat.min_le_left _ _)).1 m hm
  have hzs := zipOrShift_spec cnt 64 acc filled hlen hfl
  refine ⟨by split; { exact hfl }; { exact hzs.1 }, by omega, ?_, ?_, ?_⟩
  · intro w hw m hm; split
    · next h0 => have hc0 : cnt = 0 := beq_iff_eq.mp h0; exact hfhi w hw m (by omega)
    · rw [hzs.2 w hw, Nat.testBit_or, Nat.testBit_shiftLeft, hhi w hw m (by omega)]
      simp only [show cnt ≤ m by omega, decide_true, Bool.true_and, Bool.false_or]; exact hfhi w hw (m - cnt) (by omega)
  · intro idx hidx w hw; split
    · next h0 => have hc0 : cnt = 0 := beq_iff_eq.mp h0; omega
    · rw [hzs.2 w hw, Nat.testBit_or, Nat.testBit_shiftLeft]; simp only [show ¬ (cnt ≤ idx) by omega, decide_false, Bool.false_and, Bool.or_false]
  · intro z0 z3 hz0lo hz0hi hz3
    let j := z0 - hi
    have hj : j < u := by omega
    have hlt_sz : j * v + z3 < u * v := by
      have : j * v + v ≤ u * v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hj
      omega
    refine ⟨cnt + (j * v + z3), by omega, by omega, fun w hw => ?_⟩
    have hft : Nat.testBit (filled.getD w 0) (j * v + z3) =
        decide ((if w % 4 = 0 then z0 else if w % 4 = 1 then z1 else if w % 4 = 2 then z2 else z3) ≤ w / 4) := by
      rw [hfg w hw]; have hq : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
      rcases hq with h | h | h | h
      · simp only [h, beq_self_eq_true, ↓reduceIte]
        by_cases hhr : hi ≤ w / 4
        · simp only [hhr, ↓reduceIte, testBit_runMask, decide_eq_decide]
          have h1 : j * v + z3 < min u (w / 4 + 1 - hi) * v ↔ j < min u (w / 4 + 1 - hi) := by
            constructor
            · intro hlt; refine Nat.lt_of_not_le fun hge => ?_
              have := Nat.mul_le_mul_right v hge; omega
            · intro hlt; have : j * v + v ≤ min u (w / 4 + 1 - hi) * v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hlt
              omega
          rw [h1]; omega
        · simp [hhr, show ¬ (z0 ≤ w / 4) by omega]
      · simp only [h, show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, show (1 : Nat) ≠ 0 by omega]
        by_cases h1 : z1 ≤ w / 4 <;> simp [h1, testBit_runMask, hlt_sz]
      · simp only [h, show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
        by_cases h2 : z2 ≤ w / 4 <;> simp [h2, testBit_runMask, hlt_sz]
      · simp only [h, show (3 == 0) = false by decide, show (3 == 1) = false by decide, show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega]
        rw [(testBit_repMask_mul u v (min v (w / 4 + 1)) (by omega) (Nat.min_le_left _ _)).2 j z3 hj (by omega), decide_eq_decide]; omega
    split
    · next h0 => have hc0 : cnt = 0 := beq_iff_eq.mp h0; subst hc0; simpa using hft
    · rw [hzs.2 w hw, Nat.testBit_or, Nat.testBit_shiftLeft, hhi w hw (cnt + (j * v + z3)) (by omega)]
      simp only [Nat.le_add_right, decide_true, Bool.true_and, Bool.false_or, Nat.add_sub_cancel_left]; exact hft

private theorem buildS64Z2_spec (z1 : Nat) (hz1 : z1 ≤ 16) : ∀ z2max cnt acc, z2max ≤ 16 → acc.length = 64 →
    (∀ w, w < 64 → ∀ m, cnt ≤ m → Nat.testBit (acc.getD w 0) m = false) →
    (buildS64Z2 z1 z2max cnt acc).2.length = 64 ∧ cnt ≤ (buildS64Z2 z1 z2max cnt acc).1 ∧
    (∀ w, w < 64 → ∀ m, (buildS64Z2 z1 z2max cnt acc).1 ≤ m → Nat.testBit ((buildS64Z2 z1 z2max cnt acc).2.getD w 0) m = false) ∧
    (∀ idx, idx < cnt → ∀ w, w < 64 → Nat.testBit ((buildS64Z2 z1 z2max cnt acc).2.getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
    ∀ z2 z0 z3, z2 ≤ z2max → max z1 z2 ≤ z0 → z0 ≤ 16 → z3 ≤ min z1 z2 →
      ∃ idx, cnt ≤ idx ∧ idx < (buildS64Z2 z1 z2max cnt acc).1 ∧ ∀ w, w < 64 →
        Nat.testBit ((buildS64Z2 z1 z2max cnt acc).2.getD w 0) idx =
          decide ((if w % 4 = 0 then z0 else if w % 4 = 1 then z1 else if w % 4 = 2 then z2 else z3) ≤ w / 4) := by
  intro z2max; induction z2max with
  | zero =>
    intro cnt acc _ hlen hhi; simp only [buildS64Z2]
    have h := buildS64Loop_spec z1 0 cnt acc hz1 (by omega) hlen hhi
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z2 z0 z3 hz2 h0lo h0hi h3 => by
      have : z2 = 0 := by omega
      subst this; exact h.2.2.2.2 z0 z3 h0lo h0hi h3⟩
  | succ k ih =>
    intro cnt acc hk hlen hhi; simp only [buildS64Z2]
    have h1 := buildS64Loop_spec z1 (k + 1) cnt acc hz1 hk hlen hhi
    have h2 := ih _ _ (by omega) h1.1 h1.2.2.1
    refine ⟨h2.1, by omega, h2.2.2.1, fun idx hidx w hw => by rw [h2.2.2.2.1 idx (by omega) w hw, h1.2.2.2.1 idx hidx w hw], ?_⟩
    intro z2 z0 z3 hz2 h0lo h0hi h3
    by_cases hz2k : z2 ≤ k
    · rcases h2.2.2.2.2 z2 z0 z3 hz2k h0lo h0hi h3 with ⟨idx, hi1, hi2, hiEq⟩; exact ⟨idx, by omega, hi2, hiEq⟩
    · have : z2 = k + 1 := by omega
      subst this; rcases h1.2.2.2.2 z0 z3 h0lo h0hi h3 with ⟨idx, hi1, hi2, hiEq⟩
      exact ⟨idx, hi1, by omega, fun w hw => by rw [h2.2.2.2.1 idx hi2 w hw, hiEq w hw]⟩

private theorem buildS64All_spec : ∀ z1max cnt acc, z1max ≤ 16 → acc.length = 64 →
    (∀ w, w < 64 → ∀ m, cnt ≤ m → Nat.testBit (acc.getD w 0) m = false) →
    (buildS64All z1max cnt acc).2.length = 64 ∧ cnt ≤ (buildS64All z1max cnt acc).1 ∧
    (∀ w, w < 64 → ∀ m, (buildS64All z1max cnt acc).1 ≤ m → Nat.testBit ((buildS64All z1max cnt acc).2.getD w 0) m = false) ∧
    (∀ idx, idx < cnt → ∀ w, w < 64 → Nat.testBit ((buildS64All z1max cnt acc).2.getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
    ∀ z1 z2 z0 z3, z1 ≤ z1max → z2 ≤ 16 → max z1 z2 ≤ z0 → z0 ≤ 16 → z3 ≤ min z1 z2 →
      ∃ idx, cnt ≤ idx ∧ idx < (buildS64All z1max cnt acc).1 ∧ ∀ w, w < 64 →
        Nat.testBit ((buildS64All z1max cnt acc).2.getD w 0) idx =
          decide ((if w % 4 = 0 then z0 else if w % 4 = 1 then z1 else if w % 4 = 2 then z2 else z3) ≤ w / 4) := by
  intro z1max; induction z1max with
  | zero =>
    intro cnt acc _ hlen hhi; simp only [buildS64All]
    have h := buildS64Z2_spec 0 (by omega) 16 cnt acc (by omega) hlen hhi
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z1 z2 z0 z3 hz1 hz2 h0lo h0hi h3 => by
      have : z1 = 0 := by omega
      subst this; exact h.2.2.2.2 z2 z0 z3 hz2 h0lo h0hi h3⟩
  | succ k ih =>
    intro cnt acc hk hlen hhi; simp only [buildS64All]
    have h1 := buildS64Z2_spec (k + 1) hk 16 cnt acc (by omega) hlen hhi
    have h2 := ih _ _ (by omega) h1.1 h1.2.2.1
    refine ⟨h2.1, by omega, h2.2.2.1, fun idx hidx w hw => by rw [h2.2.2.2.1 idx (by omega) w hw, h1.2.2.2.1 idx hidx w hw], ?_⟩
    intro z1 z2 z0 z3 hz1 hz2 h0lo h0hi h3
    by_cases hz1k : z1 ≤ k
    · rcases h2.2.2.2.2 z1 z2 z0 z3 hz1k hz2 h0lo h0hi h3 with ⟨idx, hi1, hi2, hiEq⟩; exact ⟨idx, by omega, hi2, hiEq⟩
    · have : z1 = k + 1 := by omega
      subst this; rcases h1.2.2.2.2 z2 z0 z3 hz2 h0lo h0hi h3 with ⟨idx, hi1, hi2, hiEq⟩
      exact ⟨idx, hi1, by omega, fun w hw => by rw [h2.2.2.2.1 idx hi2 w hw, hiEq w hw]⟩

def diamond64 : List (Nat × Nat) :=
  mapCopies 16 (fun i q => 4 * i + q) [(0, 1), (2, 3), (0, 2), (1, 3)]

theorem exists_sort64_521 : ∃ net : List (Nat × Nat), IsSortingNet 64 net ∧ net.length = 521 := by
  rcases exists_sort16_60 with ⟨s16, hs16, hs16len⟩
  refine ⟨diamond64 ++ mapCopies 4 (fun q i => 4 * i + q) s16 ++ s64SufGates, ?_, ?_⟩
  · have hwfS : ∀ g ∈ s64SufGates, g.1 < g.2 ∧ g.2 < 64 := fun g hg => of_decide_eq_true (List.all_eq_true.mp s64_valid.1 g hg)
    have hwfD : ∀ g ∈ diamond64, g.1 < g.2 ∧ g.2 < 64 := by decide
    have hwfM : ∀ g ∈ mapCopies 4 (fun q i => 4 * i + q) s16, g.1 < g.2 ∧ g.2 < 64 := fun g hg => by
      unfold mapCopies relabelNet at hg; rcases List.mem_flatMap.mp hg with ⟨q, hq, hm⟩
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩; have := List.mem_range.mp hq; have := hs16.1 e he; dsimp only; exact ⟨by omega, by omega⟩
    refine ⟨fun g hg => by rcases List.mem_append.mp hg with h1 | h2; { rcases List.mem_append.mp h1 with h1a | h1b; { exact hwfD g h1a }; { exact hwfM g h1b } }; { exact hwfS g h2 }, fun v => ?_⟩
    rw [YoungCornerSort.applyCEs_append, YoungCornerSort.applyCEs_append]
    let v1 := YoungCornerSort.applyCEs diamond64 v
    have hdm := (applyCEs_mapCopies 16 4 (fun i q => 4 * i + q) (fun i1 q1 i2 q2 _ h1 _ h2 heq => ⟨by omega, by omega⟩)
      [(0, 1), (2, 3), (0, 2), (1, 3)] (by decide) v).1
    have hord : ∀ i, i < 16 → (v1 (4 * i) = true → v1 (4 * i + 1) = true) ∧ (v1 (4 * i) = true → v1 (4 * i + 2) = true) ∧
        (v1 (4 * i + 1) = true → v1 (4 * i + 3) = true) ∧ (v1 (4 * i + 2) = true → v1 (4 * i + 3) = true) := by
      intro i hi; dsimp only [v1]; unfold diamond64
      have h0 := hdm i 0 hi (by omega); have h1 := hdm i 1 hi (by omega); have h2 := hdm i 2 hi (by omega); have h3 := hdm i 3 hi (by omega)
      simp only [Nat.add_zero] at h0; rw [h0, h1, h2, h3]
      simp only [YoungCornerSort.applyCEs, YoungCornerSort.applyCE]
      cases v (4 * i) <;> cases v (4 * i + 1) <;> cases v (4 * i + 2) <;> cases v (4 * i + 3) <;> decide
    let z : Nat → Nat := fun q => countZeros 16 (fun i => v1 (4 * i + q))
    have hcz_le : ∀ q1 q2, (∀ i, i < 16 → v1 (4 * i + q1) = true → v1 (4 * i + q2) = true) → z q2 ≤ z q1 := fun q1 q2 h => by
      unfold z countZeros PeriodicMerge.countZeros1D; refine PeriodicMerge.sumRange_mono _ _ 16 fun i hi => ?_
      by_cases hv1 : v1 (4 * i + q1) = true
      · simp [hv1, h i hi hv1]
      · simp [show v1 (4 * i + q1) = false by cases hv : v1 (4 * i + q1) <;> simp_all]; split <;> omega
    have hz01 : z 1 ≤ z 0 := hcz_le 0 1 (fun i hi => (hord i hi).1)
    have hz02 : z 2 ≤ z 0 := hcz_le 0 2 (fun i hi => (hord i hi).2.1)
    have hz13 : z 3 ≤ z 1 := hcz_le 1 3 (fun i hi => (hord i hi).2.2.1)
    have hz23 : z 3 ≤ z 2 := hcz_le 2 3 (fun i hi => (hord i hi).2.2.2)
    have hrephi : ∀ w, w < 64 → ∀ m, 0 ≤ m → Nat.testBit ((List.replicate 64 0).getD w 0) m = false := by
      have hget : ∀ n w, (List.replicate n 0).getD w 0 = 0 := by
        intro n; induction n with | zero => intro _; rfl | succ k ih => intro w; cases w with | zero => rfl | succ w' => exact ih w'
      intro w _ m _; rw [hget]; exact Nat.zero_testBit m
    have hspec := buildS64All_spec 16 0 (List.replicate 64 0) (Nat.le_refl 16) (by simp) hrephi
    rcases hspec.2.2.2.2 (z 1) (z 2) (z 0) (z 3) (countZeros_le 16 _) (countZeros_le 16 _) (by omega) (countZeros_le 16 _) (by omega) with ⟨idx, _, _, hidxEq⟩
    have hcert := s64_suf_cert; unfold checkS64Suf at hcert
    generalize hbm : buildS64All 16 0 (List.replicate 64 0) = bm at hcert hidxEq
    have hm16 := (applyCEs_mapCopies 4 16 (fun q i => 4 * i + q) (fun q1 i1 q2 i2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      s16 (fun g hg => ⟨Nat.lt_trans (hs16.1 g hg).1 (hs16.1 g hg).2, (hs16.1 g hg).2⟩) v1).1
    have hinit : ∀ w, w < 2 ^ 6 → Nat.testBit (Tree.get 6 (buildTree (fun w => bm.2.getD w 0) 6 0) w) idx =
        YoungCornerSort.applyCEs (mapCopies 4 (fun q i => 4 * i + q) s16) v1 w := fun w hw => by
      rw [buildTree_get _ 6 0 w hw, Nat.zero_add, hidxEq w hw]
      have h := hm16 (w % 4) (w / 4) (by omega) (by omega)
      rw [show 4 * (w / 4) + w % 4 = w by omega] at h; rw [h]
      rw [isSorted_iff_decide_countZeros 16 _ (hs16.2 _) (w / 4) (by omega),
          countZeros_applyCEs 16 s16 (fun g hg => ⟨Nat.lt_trans (hs16.1 g hg).1 (hs16.1 g hg).2, (hs16.1 g hg).2⟩)]
      have hq : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
      rcases hq with h' | h' | h' | h' <;> simp [h', z]
    have hev := testBit_applyGatesT 6 s64SufGates hwfS _ (buildTree_full _ 6 0) _ idx hinit
    have hst := isSorted_of_checkSortedT 6 64 _ idx hcert
    intro i j hij hj hi; rw [← hev j hj]; rw [← hev i (by omega)] at hi; exact hst i j hij hj hi
  · have hd : diamond64.length = 64 := by decide
    have hm : (mapCopies 4 (fun q i => 4 * i + q) s16).length = 240 := by
      unfold mapCopies relabelNet; simp [List.range_succ, hs16len]
    rw [List.length_append, List.length_append, hd, hm, s64_valid.2]

end LeafSort64
