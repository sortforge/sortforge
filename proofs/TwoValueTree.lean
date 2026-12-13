module

public import TwoValueCore

/-!
# `TwoValueTree`: Position Semantics, Height Bound, and `MTree`

Position-tracking semantics for `probe2`, the runner-up Kraft height upper bound
`cost2 net x + ceilLog2 (n - 1) ≤ L`, and the `MTree` inductive type.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Exact Position Tracking for `probe2` -/

def stepOne {n : Nat} (c : CE n) (p : Fin n) : Fin n :=
  if p = c.lo then c.hi else p

def runOne {n : Nat} : Net n → Fin n → Fin n
  | [], p => p
  | c :: cs, p => runOne cs (stepOne c p)

def stepPair {n : Nat} (c : CE n) (p q : Fin n) : Fin n × Fin n :=
  (stepOne c p,
   if p = c.lo ∧ q = c.hi then c.lo
   else if p ≠ c.lo ∧ p ≠ c.hi ∧ q = c.lo then c.hi
   else q)

def runPair {n : Nat} : Net n → Fin n → Fin n → Fin n × Fin n
  | [], p, q => (p, q)
  | c :: cs, p, q => let (p', q') := stepPair c p q; runPair cs p' q'

def touched2 {n : Nat} (c : CE n) (p : Fin n) : Bool :=
  decide (p = c.lo ∨ p = c.hi)

def touched1Away {n : Nat} (c : CE n) (p q : Fin n) : Bool :=
  decide (p ≠ c.lo ∧ p ≠ c.hi ∧ (q = c.lo ∨ q = c.hi))

def cost2 {n : Nat} : Net n → Fin n → Nat
  | [], _ => 0
  | c :: cs, p => (if touched2 c p then 1 else 0) + cost2 cs (stepOne c p)

def cost1Away {n : Nat} : Net n → Fin n → Fin n → Nat
  | [], _, _ => 0
  | c :: cs, p, q =>
    let (p', q') := stepPair c p q
    (if touched1Away c p q then 1 else 0) + cost1Away cs p' q'

theorem stepPair_ne {n : Nat} {c : CE n} (hneq : c.lo ≠ c.hi) {p q : Fin n} (hpq : p ≠ q) :
    (stepPair c p q).1 ≠ (stepPair c p q).2 := by
  unfold stepPair stepOne; grind

theorem ce_applyNat_probe2 {n : Nat} {c : CE n} (hneq : c.lo ≠ c.hi) {p q : Fin n} (hpq : p ≠ q) :
    c.applyNat (probe2 p q) = probe2 (stepPair c p q).1 (stepPair c p q).2 := by
  funext w; unfold CE.applyNat probe2 stepPair stepOne; grind

theorem applyNetNat_probe2 {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {p q : Fin n} (hpq : p ≠ q) :
    applyNetNat net (probe2 p q) = probe2 (runPair net p q).1 (runPair net p q).2 ∧
    (runPair net p q).1 ≠ (runPair net p q).2 ∧ (runPair net p q).1 = runOne net p := by
  induction net generalizing p q with
  | nil => exact ⟨rfl, hpq, rfl⟩
  | cons c cs ih =>
    have hc := hneq c (List.mem_cons_self ..)
    have hcs : ∀ d ∈ cs, d.lo ≠ d.hi := fun d hd => hneq d (List.mem_cons_of_mem c hd)
    have ⟨ha, hb, h1⟩ := ih hcs (stepPair_ne hc hpq)
    exact ⟨by simp only [applyNetNat, ce_applyNat_probe2 hc hpq, runPair]; exact ha, hb, h1⟩

theorem touchedCount_probe2_eq {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {p q : Fin n} (hpq : p ≠ q) :
    touchedCount net (probe2 p q) = cost2 net p + cost1Away net p q := by
  induction net generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have hc := hneq c (List.mem_cons_self ..)
    have hcs : ∀ d ∈ cs, d.lo ≠ d.hi := fun d hd => hneq d (List.mem_cons_of_mem c hd)
    simp only [touchedCount, cost2, cost1Away, ce_applyNat_probe2 hc hpq, ih hcs (stepPair_ne hc hpq)]
    have hsplit : (if c.touched (probe2 p q) then 1 else 0) =
        (if touched2 c p then 1 else 0) + (if touched1Away c p q then 1 else 0) := by
      unfold CE.touched touched2 touched1Away probe2; grind
    change (if c.touched (probe2 p q) then 1 else 0) + _ = _
    rw [hsplit]; simp only [stepPair]; omega

theorem runOne_append {n : Nat} (net1 net2 : Net n) (p : Fin n) :
    runOne (net1 ++ net2) p = runOne net2 (runOne net1 p) := by
  induction net1 generalizing p with | nil => rfl | cons c cs ih => exact ih _

theorem cost2_append {n : Nat} (net1 net2 : Net n) (p : Fin n) :
    cost2 (net1 ++ net2) p = cost2 net1 p + cost2 net2 (runOne net1 p) := by
  induction net1 generalizing p with
  | nil => simp [cost2, runOne]
  | cons c cs ih => simp only [List.cons_append, cost2, runOne, ih]; omega

theorem runPair_append {n : Nat} (net1 net2 : Net n) (p q : Fin n) :
    runPair (net1 ++ net2) p q = runPair net2 (runPair net1 p q).1 (runPair net1 p q).2 := by
  induction net1 generalizing p q with | nil => rfl | cons c cs ih => exact ih _ _

theorem cost1Away_append {n : Nat} (net1 net2 : Net n) (p q : Fin n) :
    cost1Away (net1 ++ net2) p q =
      cost1Away net1 p q + cost1Away net2 (runPair net1 p q).1 (runPair net1 p q).2 := by
  induction net1 generalizing p q with
  | nil => simp [cost1Away, runPair]
  | cons c cs ih => simp only [List.cons_append, cost1Away, runPair, ih]; omega

/-! ### Part 2: Runner-Up Kraft Lower Bound (Tree Height Upper Bound) -/

private def powWeight : Option Nat → Nat | none => 0 | some k => 2 ^ k
private def optMax : Option Nat → Option Nat → Option Nat
  | none, y => y | x, none => x | some a, some b => some (max a b)
private def optSucc : Option Nat → Option Nat | none => none | some a => some (a + 1)

private def stepRunner {n : Nat} (c : CE n) (p : Fin n) (f : Fin n → Option Nat) : Fin n → Option Nat :=
  if p = c.lo then fun w => f (swapFin c.lo c.hi w)
  else if p = c.hi then f
  else fun w =>
    if w = c.lo then none
    else if w = c.hi then optSucc (optMax (f c.lo) (f c.hi))
    else f w

private def runRunner {n : Nat} : Net n → Fin n → (Fin n → Option Nat) → Fin n → Option Nat
  | [], _, f => f
  | c :: cs, p, f => runRunner cs (stepOne c p) (stepRunner c p f)

private theorem sumFin_stepRunner_mono {n : Nat} {c : CE n} (hneq : c.lo ≠ c.hi) (p : Fin n)
    (f : Fin n → Option Nat) :
    sumFin (fun w => powWeight (f w)) ≤ sumFin (fun w => powWeight (stepRunner c p f w)) := by
  unfold stepRunner
  by_cases h1 : p = c.lo
  · simp only [h1, ↓reduceIte]
    rw [sumFin_swap c.lo c.hi (fun w => powWeight (f w))]; exact Nat.le_refl _
  · by_cases h2 : p = c.hi
    · subst h2; simp only [Ne.symm hneq, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h1, h2, ↓reduceIte]
      rw [sumFin_split_two c.lo c.hi hneq (fun w => powWeight (f w)),
          sumFin_split_two c.lo c.hi hneq (fun w => powWeight (if w = c.lo then none else if w = c.hi then optSucc (optMax (f c.lo) (f c.hi)) else f w))]
      have hrest : sumFin (fun i => if i = c.lo ∨ i = c.hi then 0 else powWeight (f i)) =
          sumFin (fun i => if i = c.lo ∨ i = c.hi then 0 else
            powWeight (if i = c.lo then none else if i = c.hi then optSucc (optMax (f c.lo) (f c.hi)) else f i)) := by
        congr 1; funext i; grind
      rw [← hrest]; simp only [↓reduceIte, Ne.symm hneq]
      have h0 : powWeight none = 0 := rfl
      have hpair : powWeight (f c.lo) + powWeight (f c.hi) ≤ powWeight (optSucc (optMax (f c.lo) (f c.hi))) := by
        cases hlo : f c.lo <;> cases hhi : f c.hi <;> simp [optMax, optSucc, powWeight, Nat.pow_succ]
        · omega
        · omega
        · rename_i a b
          have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_max_left a b)
          have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_max_right a b)
          omega
      omega

private theorem runRunner_realizable {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ (p : Fin n) (f : Fin n → Option Nat), f p = none →
      ∀ (q' : Fin n) (k' : Nat), runRunner net p f q' = some k' →
        ∃ q k, q ≠ p ∧ f q = some k ∧ runPair net p q = (runOne net p, q') ∧ k + cost1Away net p q = k' := by
  induction net with
  | nil =>
    intro p f hfp q' k' hq'; simp only [runRunner] at hq'
    refine ⟨q', k', (fun h => by subst h; rw [hfp] at hq'; cases hq'), hq', rfl, Nat.add_zero k'⟩
  | cons c cs ih =>
    intro p f hfp q' k' hq'
    have hc := hneq c (List.mem_cons_self ..)
    have hcs : ∀ d ∈ cs, d.lo ≠ d.hi := fun d hd => hneq d (List.mem_cons_of_mem c hd)
    have hfp' : stepRunner c p f (stepOne c p) = none := by unfold stepRunner stepOne swapFin; grind
    rcases ih hcs (stepOne c p) (stepRunner c p f) hfp' q' k' hq' with ⟨q1, k1, hq1ne, hstep, hpair, hcost⟩
    unfold stepRunner at hstep
    by_cases h1 : p = c.lo
    · simp only [h1, ↓reduceIte] at hstep
      have hsp : stepPair c p (swapFin c.lo c.hi q1) = (stepOne c p, q1) := by
        unfold stepPair stepOne swapFin; unfold stepOne at hq1ne; grind
      have ht : touched1Away c p (swapFin c.lo c.hi q1) = false := by unfold touched1Away; simp [h1]
      refine ⟨swapFin c.lo c.hi q1, k1, ?_, hstep, by simp [runPair, runOne, hsp, hpair], by simp [cost1Away, hsp, ht, hcost]⟩
      intro heq; apply hq1ne; rw [← swapFin_involutive c.lo c.hi q1, heq]; unfold stepOne swapFin; grind
    · by_cases h2 : p = c.hi
      · simp only [h2, Ne.symm hc, ↓reduceIte] at hstep
        have hsp : stepPair c p q1 = (stepOne c p, q1) := by unfold stepPair stepOne; grind
        have ht : touched1Away c p q1 = false := by unfold touched1Away; simp [h2]
        exact ⟨q1, k1, by simpa [stepOne, h1] using hq1ne, hstep,
               by simp [runPair, runOne, hsp, hpair], by simp [cost1Away, hsp, ht, hcost]⟩
      · simp only [h1, h2, ↓reduceIte] at hstep
        by_cases hqlo : q1 = c.lo
        · simp [hqlo] at hstep
        · by_cases hqhi : q1 = c.hi
          · simp only [hqhi, Ne.symm hc, ↓reduceIte] at hstep
            have hcases : ∃ q0, (q0 = c.lo ∨ q0 = c.hi) ∧ ∃ k0, f q0 = some k0 ∧ k1 = k0 + 1 := by
              cases ha : f c.lo <;> cases hb : f c.hi <;> simp [ha, hb, optMax, optSucc] at hstep
              · exact ⟨c.hi, Or.inr rfl, _, hb, hstep.symm⟩
              · exact ⟨c.lo, Or.inl rfl, _, ha, hstep.symm⟩
              · rename_i a b
                by_cases hle : a ≤ b
                · exact ⟨c.hi, Or.inr rfl, b, hb, by omega⟩
                · exact ⟨c.lo, Or.inl rfl, a, ha, by omega⟩
            rcases hcases with ⟨q0, hq0, k0, hfq0, hk1⟩
            have hsp : stepPair c p q0 = (stepOne c p, q1) := by
              unfold stepPair stepOne; rcases hq0 with rfl | rfl <;> grind
            have ht : touched1Away c p q0 = true := by
              unfold touched1Away; rcases hq0 with rfl | rfl <;> simp [h1, h2]
            exact ⟨q0, k0, by rcases hq0 with rfl | rfl <;> grind, hfq0,
                   by simp [runPair, runOne, hsp, hpair], by simp only [cost1Away, hsp, ht, ↓reduceIte]; omega⟩
          · simp only [hqlo, hqhi, ↓reduceIte] at hstep
            have hsp : stepPair c p q1 = (stepOne c p, q1) := by unfold stepPair stepOne; grind
            have ht : touched1Away c p q1 = false := by unfold touched1Away; simp [hqlo, hqhi]
            exact ⟨q1, k1, by simpa [stepOne, h1] using hq1ne, hstep,
                   by simp [runPair, runOne, hsp, hpair], by simp [cost1Away, hsp, ht, hcost]⟩

/-- **Runner-Up Height Bound:** Fixing `2` at any input `x`, some `y ≠ x` has
    `ceilLog2 (n - 1) ≤ cost1Away net x y`, hence `cost2 net x + ceilLog2 (n - 1) ≤ L`. -/
theorem exists_cost1Away_ge_ceilLog2 {n L : Nat} (hn : 2 ≤ n) (net : Net n) (o1 o2 : Fin n)
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (htop : Top2Correct net o1 o2)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L) (x : Fin n) :
    cost2 net x + ceilLog2 (n - 1) ≤ L := by
  let f0 : Fin n → Option Nat := fun w => if w = x then none else some 0
  have hsum0 : sumFin (fun w => powWeight (f0 w)) = n - 1 := by
    have hall : sumFin (fun _ : Fin n => 1) = n := by
      unfold sumFin; suffices ∀ l : List (Fin n), sumList (fun _ => 1) l = l.length by
        rw [this]; exact List.length_finRange
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [sumList, ih]; omega
    have h1 := sumFin_split_one x (fun _ : Fin n => 1)
    have hcongr : sumFin (fun w => powWeight (f0 w)) = sumFin (fun i : Fin n => if i = x then 0 else 1) := by
      congr 1; funext i; by_cases h : i = x <;> simp [f0, h, powWeight]
    rw [hcongr]; omega
  have hmono : ∀ (cs : Net n) (_ : ∀ c ∈ cs, c.lo ≠ c.hi) (p : Fin n) (f : Fin n → Option Nat),
      sumFin (fun w => powWeight (f w)) ≤ sumFin (fun w => powWeight (runRunner cs p f w)) := by
    intro cs; induction cs with
    | nil => intro _ _ _; exact Nat.le_refl _
    | cons c rest ih =>
      intro hne p f
      exact Nat.le_trans (sumFin_stepRunner_mono (hne c (List.mem_cons_self ..)) p f)
        (ih (fun d hd => hne d (List.mem_cons_of_mem c hd)) _ _)
  let fout := runRunner net x f0
  have hge : n - 1 ≤ sumFin (fun w => powWeight (fout w)) := hsum0 ▸ hmono net hneq x f0
  have honly : ∀ w, w ≠ o2 → fout w = none := fun w hw => by
    cases hfw : fout w with
    | none => rfl
    | some k =>
      rcases runRunner_realizable net hneq x f0 (by simp [f0]) w k hfw with ⟨y, _, hyx, _, hpair, _⟩
      have ⟨ha, _, _⟩ := applyNetNat_probe2 net hneq (Ne.symm hyx)
      have ho2 := (htop x y (Ne.symm hyx)).2
      rw [ha, hpair] at ho2; unfold probe2 at ho2; grind
  have hle : sumFin (fun w => powWeight (fout w)) ≤ 2 ^ (L - cost2 net x) := by
    rw [sumFin_split_one o2, sumFin_zero_of (fun i => by
      by_cases h : i = o2 <;> simp [h, honly, powWeight]), Nat.add_zero]
    cases hfo2 : fout o2 with
    | none => simp [powWeight]
    | some k =>
      rcases runRunner_realizable net hneq x f0 (by simp [f0]) o2 k hfo2 with ⟨y, k0, hyx, hfy, _, hcost⟩
      have hk0 : k0 = 0 := by simp [f0, hyx] at hfy; exact hfy.symm
      have htc := touchedCount_probe2_eq net hneq (Ne.symm hyx)
      have hleL := hL x y (Ne.symm hyx)
      exact Nat.pow_le_pow_right (by omega) (by omega)
  have hcl : ceilLog2 (n - 1) ≤ L - cost2 net x := ceilLog2_le_of_le_pow (Nat.le_trans hge hle)
  have hle2 : cost2 net x ≤ L := by
    by_cases hx0 : x.val = 0
    · have hne : x ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have := touchedCount_probe2_eq net hneq hne; have := hL x ⟨1, by omega⟩ hne; omega
    · have hne : x ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have := touchedCount_probe2_eq net hneq hne; have := hL x ⟨0, by omega⟩ hne; omega
  omega

/-! ### Part 3: Maximum Tree `MTree` -/

inductive MTree (n : Nat) where
  | leaf (x : Fin n) : MTree n
  | pass (idx : Nat) (child : MTree n) : MTree n
  | branch (idx : Nat) (left right : MTree n) : MTree n

def MTree.leaves {n : Nat} : MTree n → Nat
  | .leaf _ => 1 | .pass _ c => c.leaves | .branch _ l r => l.leaves + r.leaves

def MTree.height {n : Nat} : MTree n → Nat
  | .leaf _ => 0 | .pass _ c => c.height + 1 | .branch _ l r => 1 + max l.height r.height

def MTree.hasLeaf {n : Nat} (x : Fin n) : MTree n → Bool
  | .leaf y => decide (x = y) | .pass _ c => c.hasLeaf x | .branch _ l r => l.hasLeaf x || r.hasLeaf x

def MTree.disjointLeaves {n : Nat} : MTree n → Prop
  | .leaf _ => True
  | .pass _ c => c.disjointLeaves
  | .branch _ l r => l.disjointLeaves ∧ r.disjointLeaves ∧ ∀ x, ¬ (l.hasLeaf x = true ∧ r.hasLeaf x = true)

def MTree.depthOf {n : Nat} (x : Fin n) : MTree n → Nat
  | .leaf _ => 0
  | .pass _ c => c.depthOf x + 1
  | .branch _ l r => if l.hasLeaf x then l.depthOf x + 1 else r.depthOf x + 1

def MTree.deepestLeaf {n : Nat} : MTree n → Fin n
  | .leaf x => x
  | .pass _ c => c.deepestLeaf
  | .branch _ l r => if l.height ≥ r.height then l.deepestLeaf else r.deepestLeaf

theorem MTree.leaves_pos {n : Nat} (T : MTree n) : 1 ≤ T.leaves := by
  induction T with
  | leaf _ => exact Nat.le_refl 1 | pass _ _ ih => exact ih
  | branch _ _ _ ihl ihr => simp [MTree.leaves]; omega

theorem MTree.leaves_le_pow_height {n : Nat} (T : MTree n) : T.leaves ≤ 2 ^ T.height := by
  induction T with
  | leaf _ => simp [MTree.leaves, MTree.height]
  | pass _ c ih => simp only [MTree.leaves, MTree.height, Nat.pow_succ]; omega
  | branch _ l r ihl ihr =>
    simp only [MTree.leaves, MTree.height, Nat.add_comm 1, Nat.pow_succ]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_max_left l.height r.height)
    have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_max_right l.height r.height)
    omega

theorem MTree.deepestLeaf_spec {n : Nat} (T : MTree n) (hd : T.disjointLeaves) :
    T.hasLeaf T.deepestLeaf = true ∧ T.depthOf T.deepestLeaf = T.height := by
  induction T with
  | leaf x => simp [MTree.deepestLeaf, MTree.hasLeaf, MTree.depthOf, MTree.height]
  | pass _ c ih =>
    obtain ⟨h1, h2⟩ := ih hd
    exact ⟨h1, by simp [MTree.deepestLeaf, MTree.depthOf, MTree.height, h2]⟩
  | branch _ l r ihl ihr =>
    obtain ⟨hdl, hdr, hdisj⟩ := hd
    obtain ⟨hl1, hl2⟩ := ihl hdl; obtain ⟨hr1, hr2⟩ := ihr hdr
    simp only [MTree.deepestLeaf, MTree.hasLeaf, MTree.depthOf, MTree.height]
    by_cases hge : l.height ≥ r.height
    · simp only [hge, ↓reduceIte, hl1, Bool.true_or, hl2, true_and]; omega
    · have hnotl : l.hasLeaf r.deepestLeaf = false := by
        cases h : l.hasLeaf r.deepestLeaf
        · rfl
        · exact absurd ⟨h, hr1⟩ (hdisj r.deepestLeaf)
      simp only [hge, ↓reduceIte, hr1, Bool.or_true, hnotl, Bool.false_eq_true, hr2, true_and]; omega

end TwoValue
