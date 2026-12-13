module

public import TwoValueTree
public import TwoValueQTree

/-!
# `TwoValue93`: Fast Chunked Backward 4-Way-Trie Verifier for Two-Value Networks

Verifies `Top2Correct` and exact ordered-pair touch-count histograms in
`O(n · |net| · log₄ n)` kernel steps via `QTree` (depth 4 covers up to 256 wires)
with parallelizable row-range chunks.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Fast Backward Simulator on `List (Nat × Nat)` -/

def toPairs {n : Nat} (net : Net n) : List (Nat × Nat) := net.map fun c => (c.lo.val, c.hi.val)
private theorem toPairs_cons {n : Nat} (c : CE n) (rest : Net n) :
    toPairs (c :: rest) = (c.lo.val, c.hi.val) :: toPairs rest := rfl

def runOneQ : List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], p, c => (p, c)
  | (a, b) :: rest, p, c =>
    if p == a then runOneQ rest b (c + 1)
    else if p == b then runOneQ rest b (c + 1)
    else runOneQ rest p c

def runBackQ : List (Nat × Nat) → Nat → QTree (Nat × Nat)
  | [], _ => QTree.ofFn 4 (fun q => (q, 0))
  | (a, b) :: rest, p =>
    let st := runBackQ rest (if p == a then b else p)
    if p == a then st.set b (st.get a)
    else if p == b then st
    else let v := st.get b; (st.set a (v.1, v.2 + 1)).set b (v.1, v.2 + 1)

private theorem runOneQ_spec {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ (p : Fin n) (acc : Nat), runOneQ (toPairs net) p.val acc = ((runOne net p).val, acc + cost2 net p) := by
  induction net with
  | nil => intro p acc; simp [toPairs, runOneQ, runOne, cost2]
  | cons c rest ih =>
    intro p acc
    have hc : c.lo ≠ c.hi := hneq c (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, g.lo ≠ g.hi := fun g hg => hneq g (List.mem_cons_of_mem c hg)
    rw [toPairs_cons]; simp only [runOneQ, runOne, cost2]
    by_cases hpa : p = c.lo
    · subst hpa
      have h1 : stepOne c c.lo = c.hi := by simp [stepOne]
      have h2 : touched2 c c.lo = true := by simp [touched2]
      simp only [beq_self_eq_true, ↓reduceIte, h1, h2]
      rw [ih hrest c.hi (acc + 1)]; simp only [Prod.mk.injEq, true_and]; omega
    · have hpa_v : p.val ≠ c.lo.val := fun e => hpa (Fin.ext e)
      simp only [hpa_v, beq_iff_eq, ↓reduceIte]
      by_cases hpb : p = c.hi
      · subst hpb
        have h1 : stepOne c c.hi = c.hi := by simp [stepOne, Ne.symm hc]
        have h2 : touched2 c c.hi = true := by simp [touched2]
        simp only [↓reduceIte, h1, h2]
        rw [ih hrest c.hi (acc + 1)]; simp only [Prod.mk.injEq, true_and]; omega
      · have hpb_v : p.val ≠ c.hi.val := fun e => hpb (Fin.ext e)
        have h1 : stepOne c p = p := by simp [stepOne, hpa]
        have h2 : touched2 c p = false := by simp [touched2, hpa, hpb]
        simp only [hpb_v, ↓reduceIte, h1, h2, Bool.false_eq_true, Nat.zero_add]
        exact ih hrest p acc

private theorem runBackQ_full : ∀ (gs : List (Nat × Nat)) (p : Nat), (runBackQ gs p).Full 4
  | [], _ => QTree.ofFn_full 4 _
  | (a, b) :: rest, p => by
    simp only [runBackQ]
    by_cases hpa : p = a
    · simp only [hpa, beq_self_eq_true, ↓reduceIte]; exact QTree.set_full (runBackQ_full rest b) _ _
    · simp only [hpa, beq_iff_eq, ↓reduceIte]
      by_cases hpb : p = b
      · simp only [hpb, ↓reduceIte]; exact runBackQ_full rest b
      · simp only [hpb, ↓reduceIte]; exact QTree.set_full (QTree.set_full (runBackQ_full rest p) _ _) _ _

private theorem runBackQ_spec {n : Nat} (hd : n ≤ 256) (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ (p q : Fin n), q ≠ p →
      (runBackQ (toPairs net) p.val).get q.val = ((runPair net p q).2.val, cost1Away net p q) := by
  have hd4 : n ≤ 4 ^ 4 := hd
  induction net with
  | nil =>
    intro p q _; simp only [toPairs, List.map_nil, runBackQ, runPair, cost1Away]
    exact QTree.get_ofFn 4 (fun k => (k, 0)) q.val (Nat.lt_of_lt_of_le q.isLt hd4)
  | cons c rest ih =>
    intro p q hqp
    have hc : c.lo ≠ c.hi := hneq c (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, g.lo ≠ g.hi := fun g hg => hneq g (List.mem_cons_of_mem c hg)
    have hlo_lt : c.lo.val < 4 ^ 4 := Nat.lt_of_lt_of_le c.lo.isLt hd4
    have hhi_lt : c.hi.val < 4 ^ 4 := Nat.lt_of_lt_of_le c.hi.isLt hd4
    have hq_lt : q.val < 4 ^ 4 := Nat.lt_of_lt_of_le q.isLt hd4
    rw [toPairs_cons]; simp only [runBackQ, runPair, cost1Away]
    by_cases hpa : p = c.lo
    · subst hpa
      have h2 : touched1Away c c.lo q = false := by simp [touched1Away]
      simp only [beq_self_eq_true, ↓reduceIte, h2, Bool.false_eq_true, Nat.zero_add]
      rw [QTree.get_set (runBackQ_full _ _) _ hhi_lt hq_lt]
      by_cases hqb : q = c.hi
      · subst hqb
        have hsp : stepPair c c.lo c.hi = (c.hi, c.lo) := by simp [stepPair, stepOne]
        simp only [↓reduceIte, hsp]; exact ih hrest c.hi c.lo hc
      · have hne : q.val ≠ c.hi.val := fun e => hqb (Fin.ext e)
        have hsp : stepPair c c.lo q = (c.hi, q) := by simp [stepPair, stepOne, hqb]
        simp only [hne, ↓reduceIte, hsp]; exact ih hrest c.hi q hqb
    · have hpa_v : p.val ≠ c.lo.val := fun e => hpa (Fin.ext e)
      simp only [hpa_v, beq_iff_eq, ↓reduceIte]
      by_cases hpb : p = c.hi
      · subst hpb
        have h2 : touched1Away c c.hi q = false := by simp [touched1Away]
        have hsp : stepPair c c.hi q = (c.hi, q) := by simp [stepPair, stepOne, Ne.symm hc]
        simp only [↓reduceIte, h2, Bool.false_eq_true, Nat.zero_add, hsp]; exact ih hrest c.hi q hqp
      · have hpb_v : p.val ≠ c.hi.val := fun e => hpb (Fin.ext e)
        simp only [hpb_v, ↓reduceIte]
        rw [QTree.get_set (QTree.set_full (runBackQ_full _ _) _ _) _ hhi_lt hq_lt]
        by_cases hqb : q = c.hi
        · subst hqb
          have h2 : touched1Away c p c.hi = true := by simp [touched1Away, hpa, hpb]
          have hsp : stepPair c p c.hi = (p, c.hi) := by simp [stepPair, stepOne, hpa, hpb, Ne.symm hc]
          simp only [↓reduceIte, h2, hsp]
          rw [ih hrest p c.hi (Ne.symm hpb)]; simp [Nat.add_comm]
        · have hqb_v : q.val ≠ c.hi.val := fun e => hqb (Fin.ext e)
          simp only [hqb_v, ↓reduceIte]
          rw [QTree.get_set (runBackQ_full _ _) _ hlo_lt hq_lt]
          by_cases hqa : q = c.lo
          · subst hqa
            have h2 : touched1Away c p c.lo = true := by simp [touched1Away, hpa, hpb]
            have hsp : stepPair c p c.lo = (p, c.hi) := by simp [stepPair, stepOne, hpa, hpb]
            simp only [↓reduceIte, h2, hsp]
            rw [ih hrest p c.hi (Ne.symm hpb)]; simp [Nat.add_comm]
          · have hqa_v : q.val ≠ c.lo.val := fun e => hqa (Fin.ext e)
            have h2 : touched1Away c p q = false := by simp [touched1Away, hqa, hqb]
            have hsp : stepPair c p q = (p, q) := by simp [stepPair, stepOne, hpa, hqa]
            simp only [hqa_v, ↓reduceIte, h2, Bool.false_eq_true, Nat.zero_add, hsp]
            exact ih hrest p q hqp

/-! ### Part 2: Chunkable Histogram Checker & Soundness Theorem -/

/-- Exact count of ordered pairs `(x, y)` (`x ≠ y`) with `touchedCount net (probe2 x y) = k`. -/
def countPairsCost {n : Nat} (net : Net n) (k : Nat) : Nat :=
  (List.finRange n).foldl (fun acc x =>
    acc + (List.finRange n).foldl (fun acc2 y =>
      if x ≠ y ∧ touchedCount net (probe2 x y) = k then acc2 + 1 else acc2) 0) 0

def checkRowQ (o2 c2 : Nat) (st : QTree (Nat × Nat)) (p : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a14, a15 => some (a14, a15)
  | q + 1, a14, a15 =>
    if q == p then checkRowQ o2 c2 st p q a14 a15
    else let (pos1, c1) := st.get q; let tot := c2 + c1
      if pos1 == o2 && tot == 14 then checkRowQ o2 c2 st p q (a14 + 1) a15
      else if pos1 == o2 && tot == 15 then checkRowQ o2 c2 st p q a14 (a15 + 1)
      else none

def checkRowsChunk (gs : List (Nat × Nat)) (n o1 o2 : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | _, 0, a14, a15 => some (a14, a15)
  | lo, cnt + 1, a14, a15 =>
    let p := lo + cnt; let (pos2, c2) := runOneQ gs p 0
    if pos2 != o1 then none
    else match checkRowQ o2 c2 (runBackQ gs p) p n a14 a15 with
      | none => none | some (b14, b15) => checkRowsChunk gs n o1 o2 lo cnt b14 b15

private theorem checkRowQ_sound {n : Nat} {net : Net n} {o2 : Nat} {st : QTree (Nat × Nat)} {p : Fin n}
    (hst : ∀ q : Fin n, q ≠ p → st.get q.val = ((runPair net p q).2.val, cost1Away net p q))
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ (m : Nat) (_hm : m ≤ n) (a14 a15 b14 b15 : Nat),
      checkRowQ o2 (cost2 net p) st p m a14 a15 = some (b14, b15) →
      (∀ q : Fin n, q.val < m → q ≠ p → (runPair net p q).2.val = o2 ∧
        (touchedCount net (probe2 p q) = 14 ∨ touchedCount net (probe2 p q) = 15)) ∧
      b14 = a14 + ((List.finRange n).take m).foldl
        (fun acc q => if p ≠ q ∧ touchedCount net (probe2 p q) = 14 then acc + 1 else acc) 0 ∧
      b15 = a15 + ((List.finRange n).take m).foldl
        (fun acc q => if p ≠ q ∧ touchedCount net (probe2 p q) = 15 then acc + 1 else acc) 0 := by
  intro m; induction m with
  | zero => intro _ a14 a15 b14 b15 h; simp [checkRowQ] at h; exact ⟨fun _ hlt => by omega, by simp; omega, by simp; omega⟩
  | succ m ih =>
    intro hm a14 a15 b14 b15 h
    let q : Fin n := ⟨m, by omega⟩
    have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [q] := by
      have hlen : m < (List.finRange n).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]; simp [q]
    simp only [checkRowQ] at h
    by_cases hqp : q = p
    · have hmv : m = p.val := congrArg Fin.val hqp
      have hmb : (m == p.val) = true := beq_iff_eq.mpr hmv
      rw [hmb] at h; simp only [↓reduceIte] at h
      rcases ih (by omega) a14 a15 b14 b15 h with ⟨hall, h14, h15⟩
      refine ⟨fun x hlt hne => ?_, ?_, ?_⟩
      · by_cases hxm : x.val < m
        · exact hall x hxm hne
        · exact absurd (Fin.ext (by omega)) hne
      · rw [htake, List.foldl_append]; simp [hqp, h14]
      · rw [htake, List.foldl_append]; simp [hqp, h15]
    · have hmv : m ≠ p.val := fun e => hqp (Fin.ext e)
      have hpq : p ≠ q := Ne.symm hqp
      have hmb : (m == p.val) = false := beq_false_of_ne hmv
      simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h
      have hget : st.get m = ((runPair net p q).2.val, cost1Away net p q) := hst q hqp
      rw [hget] at h
      have htc : cost2 net p + cost1Away net p q = touchedCount net (probe2 p q) :=
        (touchedCount_probe2_eq net hneq hpq).symm
      simp only [htc] at h
      by_cases h14c : (runPair net p q).2.val = o2 ∧ touchedCount net (probe2 p q) = 14
      · simp only [h14c.1, h14c.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
        rcases ih (by omega) (a14 + 1) a15 b14 b15 h with ⟨hall, h14, h15⟩
        refine ⟨fun x hlt hne => ?_, ?_, ?_⟩
        · by_cases hxm : x.val < m; · exact hall x hxm hne
          have hxq : x = q := Fin.ext (by dsimp [q]; omega)
          rw [hxq]; exact ⟨h14c.1, Or.inl h14c.2⟩
        · rw [htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          have hc : p ≠ q ∧ touchedCount net (probe2 p q) = 14 := ⟨hpq, h14c.2⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]; omega
        · rw [htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          have hnc : ¬ (p ≠ q ∧ touchedCount net (probe2 p q) = 15) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnc)]; exact h15
      · have h14b : (((runPair net p q).2.val == o2) && (touchedCount net (probe2 p q) == 14)) = false := by
          rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
          by_cases h1 : (runPair net p q).2.val = o2; exact Or.inr fun h2 => h14c ⟨h1, h2⟩; exact Or.inl h1
        simp only [h14b, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h15c : (runPair net p q).2.val = o2 ∧ touchedCount net (probe2 p q) = 15
        · simp only [h15c.1, h15c.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
          rcases ih (by omega) a14 (a15 + 1) b14 b15 h with ⟨hall, h14, h15⟩
          refine ⟨fun x hlt hne => ?_, ?_, ?_⟩
          · by_cases hxm : x.val < m; · exact hall x hxm hne
            have hxq : x = q := Fin.ext (by dsimp [q]; omega)
            rw [hxq]; exact ⟨h15c.1, Or.inr h15c.2⟩
          · rw [htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
            have hnc : ¬ (p ≠ q ∧ touchedCount net (probe2 p q) = 14) := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnc)]; exact h14
          · rw [htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
            have hc : p ≠ q ∧ touchedCount net (probe2 p q) = 15 := ⟨hpq, h15c.2⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]; omega
        · have h15b : (((runPair net p q).2.val == o2) && (touchedCount net (probe2 p q) == 15)) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
            by_cases h1 : (runPair net p q).2.val = o2; exact Or.inr fun h2 => h15c ⟨h1, h2⟩; exact Or.inl h1
          simp only [h15b, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem checkRowsChunk_sound {n : Nat} (hd : n ≤ 256) {net : Net n} {o1 o2 : Nat}
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (lo : Nat) :
    ∀ (cnt : Nat) (_hhi : lo + cnt ≤ n) (a14 a15 b14 b15 : Nat),
      checkRowsChunk (toPairs net) n o1 o2 lo cnt a14 a15 = some (b14, b15) →
      (∀ p : Fin n, lo ≤ p.val → p.val < lo + cnt → (runOne net p).val = o1 ∧
        ∀ q : Fin n, q ≠ p → (runPair net p q).2.val = o2 ∧
          (touchedCount net (probe2 p q) = 14 ∨ touchedCount net (probe2 p q) = 15)) ∧
      b14 = a14 + (((List.finRange n).drop lo).take cnt).foldl (fun acc p =>
        acc + (List.finRange n).foldl (fun acc2 q =>
          if p ≠ q ∧ touchedCount net (probe2 p q) = 14 then acc2 + 1 else acc2) 0) 0 ∧
      b15 = a15 + (((List.finRange n).drop lo).take cnt).foldl (fun acc p =>
        acc + (List.finRange n).foldl (fun acc2 q =>
          if p ≠ q ∧ touchedCount net (probe2 p q) = 15 then acc2 + 1 else acc2) 0) 0 := by
  intro cnt; induction cnt with
  | zero => intro _ a14 a15 b14 b15 h; simp [checkRowsChunk] at h; exact ⟨fun _ _ _ => by omega, by simp; omega, by simp; omega⟩
  | succ cnt ih =>
    intro hhi a14 a15 b14 b15 h
    let p : Fin n := ⟨lo + cnt, by omega⟩
    have htake : ((List.finRange n).drop lo).take (cnt + 1) = ((List.finRange n).drop lo).take cnt ++ [p] := by
      have hlen : cnt < ((List.finRange n).drop lo).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]; simp [p]
    simp only [checkRowsChunk] at h
    have hr1 : runOneQ (toPairs net) (lo + cnt) 0 = ((runOne net p).val, cost2 net p) := by
      simpa [Nat.zero_add] using runOneQ_spec net hneq p 0
    rw [hr1] at h
    by_cases ho1 : (runOne net p).val = o1
    · have ho1_b : ((runOne net p).val != o1) = false := by simp [ho1]
      rw [ho1_b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hrow : checkRowQ o2 (cost2 net p) (runBackQ (toPairs net) (lo + cnt)) (lo + cnt) n a14 a15 with
      | none => rw [hrow] at h; cases h
      | some m =>
        rw [hrow] at h
        rcases checkRowQ_sound (runBackQ_spec hd net hneq p) hneq n (Nat.le_refl n) a14 a15 m.1 m.2 hrow with ⟨hrow_all, hm14, hm15⟩
        rcases ih (by omega) m.1 m.2 b14 b15 h with ⟨hrest_all, hb14, hb15⟩
        have htn : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
        rw [htn] at hm14 hm15
        refine ⟨fun x hx1 hx2 => ?_, ?_, ?_⟩
        · by_cases hxc : x.val < lo + cnt; · exact hrest_all x hx1 hxc
          have hxp : x = p := Fin.ext (by dsimp [p]; omega)
          rw [hxp]; exact ⟨ho1, fun q hqp => hrow_all q q.isLt hqp⟩
        · rw [htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; omega
        · rw [htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; omega
    · have hne : ((runOne net p).val != o1) = true := bne_iff_ne.mpr ho1
      rw [hne] at h; simp only [↓reduceIte] at h; cases h

/-- Combines 4 row-range chunk checks `[0..k1), [k1..k2), [k2..k3), [k3..n)` into `Top2Correct`
    and exact ordered-pair `{14, 15}` counts. -/
theorem checkNet1415_4chunks_sound {n : Nat} (hd : n ≤ 256) {net : Net n}
    {o1 o2 k1 k2 k3 a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (ho1 : o1 < n) (ho2 : o2 < n) (ho12 : o1 ≠ o2)
    (hk1 : k1 ≤ k2) (hk2 : k2 ≤ k3) (hk3 : k3 ≤ n)
    (hstd : ∀ c ∈ net, c.lo.val < c.hi.val)
    (hc1 : checkRowsChunk (toPairs net) n o1 o2 0 k1 0 0 = some (a1, b1))
    (hc2 : checkRowsChunk (toPairs net) n o1 o2 k1 (k2 - k1) 0 0 = some (a2, b2))
    (hc3 : checkRowsChunk (toPairs net) n o1 o2 k2 (k3 - k2) 0 0 = some (a3, b3))
    (hc4 : checkRowsChunk (toPairs net) n o1 o2 k3 (n - k3) 0 0 = some (a4, b4)) :
    Top2Correct net ⟨o1, ho1⟩ ⟨o2, ho2⟩ ∧
    (∀ x y : Fin n, x ≠ y → touchedCount net (probe2 x y) = 14 ∨ touchedCount net (probe2 x y) = 15) ∧
    countPairsCost net 14 = a1 + a2 + a3 + a4 ∧ countPairsCost net 15 = b1 + b2 + b3 + b4 ∧
    P2AtMost n 15 := by
  have hneq : ∀ c ∈ net, c.lo ≠ c.hi := fun c hc e => Nat.lt_irrefl _ (e ▸ hstd c hc)
  have ⟨h1, ha1, hb1⟩ := checkRowsChunk_sound hd hneq 0 k1 (by omega) 0 0 a1 b1 hc1
  have ⟨h2, ha2, hb2⟩ := checkRowsChunk_sound hd hneq k1 (k2 - k1) (by omega) 0 0 a2 b2 hc2
  have ⟨h3, ha3, hb3⟩ := checkRowsChunk_sound hd hneq k2 (k3 - k2) (by omega) 0 0 a3 b3 hc3
  have ⟨h4, ha4, hb4⟩ := checkRowsChunk_sound hd hneq k3 (n - k3) (by omega) 0 0 a4 b4 hc4
  have hall : ∀ p : Fin n, (runOne net p).val = o1 ∧
      ∀ q : Fin n, q ≠ p → (runPair net p q).2.val = o2 ∧
        (touchedCount net (probe2 p q) = 14 ∨ touchedCount net (probe2 p q) = 15) := fun p => by
    by_cases c1 : p.val < k1; · exact h1 p (Nat.zero_le _) (by omega)
    by_cases c2 : p.val < k2; · exact h2 p (by omega) (by omega)
    by_cases c3 : p.val < k3; · exact h3 p (by omega) (by omega)
    exact h4 p (by omega) (by omega)
  have hsplit : List.finRange n =
      ((List.finRange n).drop 0).take k1 ++ ((List.finRange n).drop k1).take (k2 - k1) ++
      ((List.finRange n).drop k2).take (k3 - k2) ++ ((List.finRange n).drop k3).take (n - k3) := by
    have hlen : (List.finRange n).length = n := List.length_finRange
    have hA : (List.finRange n).take k1 ++ ((List.finRange n).drop k1).take (k2 - k1) = (List.finRange n).take k2 := by
      rw [← List.take_add, show k1 + (k2 - k1) = k2 by omega]
    have hB : (List.finRange n).take k2 ++ ((List.finRange n).drop k2).take (k3 - k2) = (List.finRange n).take k3 := by
      rw [← List.take_add, show k2 + (k3 - k2) = k3 by omega]
    have hC : (List.finRange n).take k3 ++ ((List.finRange n).drop k3).take (n - k3) = (List.finRange n).take n := by
      rw [← List.take_add, show k3 + (n - k3) = n by omega]
    rw [List.drop_zero, hA, hB, hC, List.take_of_length_le (by omega)]
  have hfold_add : ∀ (f : Fin n → Nat) (xs : List (Fin n)) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
    intro f xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (init + f x), ih (f x)]; omega
  have hcnt : ∀ k, countPairsCost net k =
      (((List.finRange n).drop 0).take k1).foldl (fun acc p => acc + (List.finRange n).foldl (fun acc2 q => if p ≠ q ∧ touchedCount net (probe2 p q) = k then acc2 + 1 else acc2) 0) 0 +
      (((List.finRange n).drop k1).take (k2 - k1)).foldl (fun acc p => acc + (List.finRange n).foldl (fun acc2 q => if p ≠ q ∧ touchedCount net (probe2 p q) = k then acc2 + 1 else acc2) 0) 0 +
      (((List.finRange n).drop k2).take (k3 - k2)).foldl (fun acc p => acc + (List.finRange n).foldl (fun acc2 q => if p ≠ q ∧ touchedCount net (probe2 p q) = k then acc2 + 1 else acc2) 0) 0 +
      (((List.finRange n).drop k3).take (n - k3)).foldl (fun acc p => acc + (List.finRange n).foldl (fun acc2 q => if p ≠ q ∧ touchedCount net (probe2 p q) = k then acc2 + 1 else acc2) 0) 0 := by
    intro k
    have h0 := congrArg (List.foldl (fun acc p => acc + (List.finRange n).foldl (fun acc2 q => if p ≠ q ∧ touchedCount net (probe2 p q) = k then acc2 + 1 else acc2) 0) 0) hsplit
    change countPairsCost net k = _ at h0
    rw [h0]; simp only [List.foldl_append]; rw [hfold_add, hfold_add, hfold_add]
  have htop : Top2Correct net ⟨o1, ho1⟩ ⟨o2, ho2⟩ := by
    intro x y hxy; have ⟨hx1, hx2⟩ := hall x; have ⟨hr2, _⟩ := hx2 y (Ne.symm hxy)
    have ⟨happly, _, hr1⟩ := applyNetNat_probe2 net hneq hxy
    have h_o1 : (runPair net x y).1 = ⟨o1, ho1⟩ := Fin.ext ((congrArg Fin.val hr1).trans hx1)
    have h_o2 : (runPair net x y).2 = ⟨o2, ho2⟩ := Fin.ext hr2
    rw [happly, h_o1, h_o2]; unfold probe2; simp [Ne.symm ho12]
  have hvals : ∀ x y : Fin n, x ≠ y → touchedCount net (probe2 x y) = 14 ∨ touchedCount net (probe2 x y) = 15 :=
    fun x y hxy => ((hall x).2 y (Ne.symm hxy)).2
  exact ⟨htop, hvals, by rw [hcnt 14]; omega, by rw [hcnt 15]; omega,
    ⟨net, ⟨o1, ho1⟩, ⟨o2, ho2⟩, hneq, fun e => ho12 (congrArg Fin.val e), htop,
      fun x y hxy => by rcases hvals x y hxy with h | h <;> omega⟩⟩

end TwoValue
