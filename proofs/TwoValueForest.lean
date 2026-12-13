module

public import TwoValueTree

/-!
# `TwoValueForest`: Maximum Forest Construction, `runPair` Meet Decomposition, and Equation (1)

Builds `forestAt net t` and extracts the unique maximum tree `T_root` for any non-degenerate
`Top2Correct` network, proving the meet-splitting identity and Equation (1) (`d_v + 1 + l_v + r_v + τ_v ≤ L`).
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Forest Construction & Prefix Invariants -/

abbrev Forest (n : Nat) := Fin n → Option (MTree n)

def initForest (n : Nat) : Forest n := fun w => some (MTree.leaf w)

def stepForest {n : Nat} (idx : Nat) (c : CE n) (F : Forest n) : Forest n :=
  fun w =>
    if w = c.lo then none
    else if w = c.hi then
      match F c.lo, F c.hi with
      | some tL, some tR => some (MTree.branch idx tL tR)
      | some tL, none    => some (MTree.pass idx tL)
      | none,    some tR => some (MTree.pass idx tR)
      | none,    none    => none
    else F w

def buildForestAux {n : Nat} : Nat → Net n → Forest n → Forest n
  | _, [], F => F
  | idx, c :: cs, F => buildForestAux (idx + 1) cs (stepForest idx c F)

def forestAt {n : Nat} (net : Net n) (t : Nat) : Forest n :=
  buildForestAux 0 (net.take t) (initForest n)

def isRed {n : Nat} (net : Net n) (t : Nat) (w : Fin n) : Bool :=
  (forestAt net t w).isSome

def tauAt {n : Nat} (net : Net n) (idx : Nat) : Nat :=
  match net[idx]? with
  | none => 0
  | some c => cost1Away (net.drop (idx + 1)) c.hi c.lo

theorem buildForestAux_append {n : Nat} (k : Nat) (net1 net2 : Net n) (F : Forest n) :
    buildForestAux k (net1 ++ net2) F =
      buildForestAux (k + net1.length) net2 (buildForestAux k net1 F) := by
  induction net1 generalizing k F with
  | nil => simp [buildForestAux]
  | cons c cs ih =>
    simp only [List.cons_append, buildForestAux, List.length_cons]
    rw [ih (k + 1) (stepForest k c F)]; congr 1; omega

theorem forestAt_succ {n : Nat} (net : Net n) {t : Nat} (ht : t < net.length) :
    forestAt net (t + 1) = stepForest t net[t] (forestAt net t) := by
  unfold forestAt
  rw [List.take_succ_eq_append_getElem ht, buildForestAux_append]
  simp [buildForestAux, List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]

private theorem stepForest_leaves_sum {n : Nat} (idx : Nat) {c : CE n} (hc : c.lo ≠ c.hi) (F : Forest n) :
    sumFin (fun w => match stepForest idx c F w with | none => 0 | some T => T.leaves) =
    sumFin (fun w => match F w with | none => 0 | some T => T.leaves) := by
  rw [sumFin_split_two c.lo c.hi hc, sumFin_split_two c.lo c.hi hc (fun w => match F w with | none => 0 | some T => T.leaves)]
  have hrest : sumFin (fun i => if i = c.lo ∨ i = c.hi then 0 else
        match stepForest idx c F i with | none => 0 | some T => T.leaves) =
      sumFin (fun i => if i = c.lo ∨ i = c.hi then 0 else match F i with | none => 0 | some T => T.leaves) := by
    congr 1; funext i; by_cases h : i = c.lo ∨ i = c.hi
    · simp [h]
    · simp [stepForest, show i ≠ c.lo from fun e => h (Or.inl e), show i ≠ c.hi from fun e => h (Or.inr e)]
  rw [hrest]; simp only [stepForest, ↓reduceIte, Ne.symm hc]
  cases hlo : F c.lo <;> cases hhi : F c.hi <;> simp [MTree.leaves]

private theorem stepForest_disjoint {n : Nat} (k : Nat) {c : CE n} (hc : c.lo ≠ c.hi)
    {F : Fin n → Option (MTree n)} (hdisj : ∀ w T, F w = some T → T.disjointLeaves)
    (huniq : ∀ x w1 w2 T1 T2, w1 ≠ w2 → F w1 = some T1 → F w2 = some T2 → ¬ (T1.hasLeaf x = true ∧ T2.hasLeaf x = true)) :
    ∀ w T, stepForest k c F w = some T → T.disjointLeaves := by
  intro w T hT; unfold stepForest at hT
  by_cases h1 : w = c.lo; · simp [h1] at hT
  by_cases h2 : w = c.hi
  · subst h2; simp only [Ne.symm hc, ↓reduceIte] at hT
    cases hlo : F c.lo <;> cases hhi : F c.hi <;> simp [hlo, hhi] at hT
    · subst hT; dsimp [MTree.disjointLeaves]; exact hdisj c.hi _ hhi
    · subst hT; dsimp [MTree.disjointLeaves]; exact hdisj c.lo _ hlo
    · subst hT; exact ⟨hdisj c.lo _ hlo, hdisj c.hi _ hhi, fun x h => huniq x c.lo c.hi _ _ hc hlo hhi h⟩
  · simp only [h1, h2, ↓reduceIte] at hT; exact hdisj w T hT

/-- Core prefix invariant of `forestAt net t`: every input `x` sits in a unique tree at `runOne (net.take t) x`,
    with exact depth `cost2 (net.take t) x`, disjoint leaves, and total leaves `n`. -/
theorem forestAt_spec {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ t ≤ net.length,
      (sumFin (fun w => match forestAt net t w with | none => 0 | some T => T.leaves) = n) ∧
      (∀ w T, forestAt net t w = some T → T.disjointLeaves) ∧
      (∀ x : Fin n,
        (∃ T, forestAt net t (runOne (net.take t) x) = some T ∧
              T.hasLeaf x = true ∧ T.depthOf x = cost2 (net.take t) x) ∧
        (∀ w T, w ≠ runOne (net.take t) x → forestAt net t w = some T → T.hasLeaf x = false)) := by
  intro t ht; induction t with
  | zero =>
    refine ⟨?_, fun w T h => by simp [forestAt, buildForestAux, initForest] at h; subst h; trivial, fun x => ?_⟩
    · simp only [forestAt, List.take_zero, buildForestAux, initForest, MTree.leaves]
      unfold sumFin; suffices ∀ l : List (Fin n), sumList (fun _ => 1) l = l.length by rw [this]; exact List.length_finRange
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [sumList, ih]; omega
    · refine ⟨⟨MTree.leaf x, rfl, by simp [MTree.hasLeaf], rfl⟩, fun w T hw hT => ?_⟩
      simp only [forestAt, List.take_zero, buildForestAux, initForest, Option.some.injEq] at hT
      subst hT; simp only [List.take_zero, runOne] at hw; simp [MTree.hasLeaf, Ne.symm hw]
  | succ k ih =>
    have hk : k < net.length := by omega
    have ⟨hsum, hdisj, hloc⟩ := ih (Nat.le_of_lt hk)
    let c := net[k]; have hc : c.lo ≠ c.hi := hneq c (List.getElem_mem hk)
    have hF : forestAt net (k + 1) = stepForest k c (forestAt net k) := forestAt_succ net hk
    have htake : net.take (k + 1) = net.take k ++ [c] := List.take_succ_eq_append_getElem hk
    have huniq : ∀ x w1 w2 T1 T2, w1 ≠ w2 → forestAt net k w1 = some T1 → forestAt net k w2 = some T2 →
        ¬ (T1.hasLeaf x = true ∧ T2.hasLeaf x = true) := fun x w1 w2 T1 T2 hne h1 h2 ⟨ha, hb⟩ => by
      by_cases hrx : runOne (net.take k) x = w1
      · exact Bool.false_ne_true (((hloc x).2 w2 T2 (hrx ▸ Ne.symm hne) h2).symm.trans hb)
      · exact Bool.false_ne_true (((hloc x).2 w1 T1 (Ne.symm hrx) h1).symm.trans ha)
    refine ⟨by rw [hF]; exact (stepForest_leaves_sum k hc (forestAt net k)).trans hsum,
            by rw [hF]; exact stepForest_disjoint k hc hdisj huniq, fun x => ?_⟩
    rcases (hloc x).1 with ⟨Tx, hFx, hTx_has, hTx_dep⟩; have hnot := (hloc x).2
    have hr : runOne (net.take (k + 1)) x = stepOne c (runOne (net.take k) x) := by rw [htake, runOne_append]; rfl
    have hc2 : cost2 (net.take (k + 1)) x = cost2 (net.take k) x + (if touched2 c (runOne (net.take k) x) then 1 else 0) := by
      rw [htake, cost2_append]; simp [cost2]
    rw [hF, hr, hc2]
    by_cases h1 : runOne (net.take k) x = c.lo
    · rw [h1] at hFx ⊢; simp only [touched2, stepOne, ↓reduceIte, stepForest, Ne.symm hc, hFx]
      cases hhi : forestAt net k c.hi with
      | none =>
        refine ⟨⟨MTree.pass k Tx, rfl, hTx_has, by simp [MTree.depthOf, hTx_dep]⟩, fun w T hw hT => ?_⟩
        by_cases hw1 : w = c.lo; · simp [hw1] at hT
        simp only [hw1, hw, ↓reduceIte] at hT; exact hnot w T (h1 ▸ hw1) hT
      | some Tr =>
        refine ⟨⟨MTree.branch k Tx Tr, rfl, by simp [MTree.hasLeaf, hTx_has], by simp [MTree.depthOf, hTx_has, hTx_dep]⟩, fun w T hw hT => ?_⟩
        by_cases hw1 : w = c.lo; · simp [hw1] at hT
        simp only [hw1, hw, ↓reduceIte] at hT; exact hnot w T (h1 ▸ hw1) hT
    · by_cases h2 : runOne (net.take k) x = c.hi
      · rw [h2] at hFx ⊢; simp only [touched2, stepOne, Ne.symm hc, ↓reduceIte, stepForest, hFx]
        cases hlo : forestAt net k c.lo with
        | none =>
          refine ⟨⟨MTree.pass k Tx, rfl, hTx_has, by simp [MTree.depthOf, hTx_dep]⟩, fun w T hw hT => ?_⟩
          by_cases hw1 : w = c.lo; · simp [hw1] at hT
          simp only [hw1, hw, ↓reduceIte] at hT; exact hnot w T (h2 ▸ hw) hT
        | some Tl =>
          have hnotl : Tl.hasLeaf x = false := hnot c.lo Tl (h2 ▸ hc) hlo
          refine ⟨⟨MTree.branch k Tl Tx, rfl, by simp [MTree.hasLeaf, hTx_has], by simp [MTree.depthOf, hnotl, hTx_dep]⟩, fun w T hw hT => ?_⟩
          by_cases hw1 : w = c.lo; · simp [hw1] at hT
          simp only [hw1, hw, ↓reduceIte] at hT; exact hnot w T (h2 ▸ hw) hT
      · simp only [touched2, stepOne, h1, h2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, stepForest]
        refine ⟨⟨Tx, hFx, hTx_has, hTx_dep⟩, fun w T hw hT => ?_⟩
        by_cases hw1 : w = c.lo; · simp [hw1] at hT
        by_cases hw2 : w = c.hi
        · subst hw2; simp only [Ne.symm hc, ↓reduceIte] at hT
          cases hlo : forestAt net k c.lo <;> cases hhi : forestAt net k c.hi <;> simp [hlo, hhi] at hT
          · subst hT; dsimp [MTree.hasLeaf]; exact hnot c.hi _ (Ne.symm h2) hhi
          · subst hT; dsimp [MTree.hasLeaf]; exact hnot c.lo _ (Ne.symm h1) hlo
          · subst hT; simp [MTree.hasLeaf, hnot c.lo _ (Ne.symm h1) hlo, hnot c.hi _ (Ne.symm h2) hhi]
        · simp only [hw1, hw2, ↓reduceIte] at hT; exact hnot w T hw hT

/-! ### Part 2: Extracting `T_root` and Gate-Index Validity -/

def ValidTree {n : Nat} (net : Net n) : Nat → MTree n → Prop
  | _, .leaf _ => True
  | t, .pass idx c =>
    ∃ (hlt : idx < net.length), idx < t ∧
      ((forestAt net idx net[idx].lo = some c ∧ forestAt net idx net[idx].hi = none) ∨
       (forestAt net idx net[idx].lo = none ∧ forestAt net idx net[idx].hi = some c)) ∧
      ValidTree net idx c
  | t, .branch idx l r =>
    ∃ (hlt : idx < net.length), idx < t ∧
      forestAt net idx net[idx].lo = some l ∧ forestAt net idx net[idx].hi = some r ∧
      ValidTree net idx l ∧ ValidTree net idx r

theorem validTree_mono {n : Nat} (net : Net n) {t1 t2 : Nat} (hle : t1 ≤ t2) {T : MTree n}
    (hv : ValidTree net t1 T) : ValidTree net t2 T := by
  cases T with
  | leaf _ => trivial
  | pass idx c => rcases hv with ⟨hlt, h1, h2, h3⟩; exact ⟨hlt, by omega, h2, h3⟩
  | branch idx l r => rcases hv with ⟨hlt, h1, h2, h3, h4, h5⟩; exact ⟨hlt, by omega, h2, h3, h4, h5⟩

theorem forestAt_validTree {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ t ≤ net.length, ∀ w T, forestAt net t w = some T → ValidTree net t T := by
  intro t ht; induction t with
  | zero =>
    intro w T hT; simp only [forestAt, List.take_zero, buildForestAux, initForest, Option.some.injEq] at hT
    subst hT; trivial
  | succ k ih =>
    have hk : k < net.length := by omega
    have hc : net[k].lo ≠ net[k].hi := hneq _ (List.getElem_mem hk)
    intro w T hT; rw [forestAt_succ net hk] at hT; unfold stepForest at hT
    by_cases h1 : w = net[k].lo
    · simp [h1] at hT
    · by_cases h2 : w = net[k].hi
      · subst h2; simp only [Ne.symm hc, ↓reduceIte] at hT
        cases hlo : forestAt net k net[k].lo <;> cases hhi : forestAt net k net[k].hi <;> simp [hlo, hhi] at hT
        · subst hT; exact ⟨hk, by omega, Or.inr ⟨hlo, hhi⟩, ih (Nat.le_of_lt hk) _ _ hhi⟩
        · subst hT; exact ⟨hk, by omega, Or.inl ⟨hlo, hhi⟩, ih (Nat.le_of_lt hk) _ _ hlo⟩
        · subst hT; exact ⟨hk, by omega, hlo, hhi, ih (Nat.le_of_lt hk) _ _ hlo, ih (Nat.le_of_lt hk) _ _ hhi⟩
      · simp only [h1, h2, ↓reduceIte] at hT
        exact validTree_mono net (Nat.le_succ k) (ih (Nat.le_of_lt hk) w T hT)

theorem forestAt_leaf_loc {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {t : Nat} (ht : t ≤ net.length) {w : Fin n} {T : MTree n}
    (hF : forestAt net t w = some T) {x : Fin n} (hx : T.hasLeaf x = true) :
    runOne (net.take t) x = w ∧ T.depthOf x = cost2 (net.take t) x := by
  have ⟨⟨Tx, hFx, _, hdep⟩, hnot⟩ := (forestAt_spec net hneq t ht).2.2 x
  have heq : runOne (net.take t) x = w := Classical.byContradiction fun hne =>
    Bool.false_ne_true ((hnot w T (Ne.symm hne) hF).symm.trans hx)
  rw [heq] at hFx; rw [hFx] at hF; cases hF; exact ⟨heq, hdep⟩

/-- **Unique Maximum Tree Extraction:** For any non-degenerate `Top2Correct` network on `n ≥ 2` wires,
    `forestAt net net.length` has a unique tree `T_root` at `o1` with `n` leaves and
    `ceilLog2 n ≤ T_root.height ≤ L - ceilLog2 (n - 1)`. -/
theorem extract_maxTree {n L : Nat} (hn : 2 ≤ n) (net : Net n) (o1 o2 : Fin n)
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (htop : Top2Correct net o1 o2)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L) :
    ∃ T : MTree n,
      forestAt net net.length o1 = some T ∧ (∀ w, w ≠ o1 → forestAt net net.length w = none) ∧
      T.leaves = n ∧ T.disjointLeaves ∧ ValidTree net net.length T ∧
      ceilLog2 n ≤ T.height ∧ T.height + ceilLog2 (n - 1) ≤ L := by
  have hrun : ∀ x : Fin n, runOne net x = o1 := fun x => by
    let y : Fin n := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hxy : x ≠ y := fun h => by
      have := congrArg Fin.val h; dsimp [y] at this
      by_cases hx0 : x.val = 0 <;> simp [hx0] at this <;> omega
    have ⟨ha, _, h1⟩ := applyNetNat_probe2 net hneq hxy
    have ho1 := (htop x y hxy).1; rw [ha, h1] at ho1; unfold probe2 at ho1; grind
  have ⟨hsum, hdisj, hloc⟩ := forestAt_spec net hneq net.length (Nat.le_refl _)
  have hnone : ∀ w, w ≠ o1 → forestAt net net.length w = none := fun w hw => by
    cases hFw : forestAt net net.length w with
    | none => rfl
    | some Tw =>
      have ⟨hlocw, _⟩ := forestAt_leaf_loc net hneq (Nat.le_refl _) hFw (Tw.deepestLeaf_spec (hdisj w Tw hFw)).1
      rw [List.take_length, hrun] at hlocw; exact absurd hlocw.symm hw
  rcases (hloc ⟨0, by omega⟩).1 with ⟨T, hT, _, _⟩
  rw [List.take_length, hrun] at hT
  have hleaves : T.leaves = n := by
    rw [sumFin_split_one o1, sumFin_zero_of (fun i => by by_cases h : i = o1 <;> simp [h, hnone]),
        Nat.add_zero, hT] at hsum; exact hsum
  have ⟨hdl_in, hdl_dep⟩ := T.deepestLeaf_spec (hdisj o1 T hT)
  have ⟨_, hcost⟩ := forestAt_leaf_loc net hneq (Nat.le_refl _) hT hdl_in
  rw [List.take_length] at hcost
  have hht_hi := exists_cost1Away_ge_ceilLog2 hn net o1 o2 hneq htop hL T.deepestLeaf
  have hpow : n ≤ 2 ^ T.height := by have := T.leaves_le_pow_height; omega
  exact ⟨T, hT, hnone, hleaves, hdisj o1 T hT, forestAt_validTree net hneq net.length (Nat.le_refl _) o1 T hT,
         ceilLog2_le_of_le_pow hpow, by omega⟩

/-! ### Part 3: Unified Meet-Splitting Lemma and Equation (1) -/

/-- **Unified Meet-Splitting Identity:** If `p` and `q` stay disjoint before step `k` and meet at `k`,
    then `cost1Away cs p q = cost2 (cs.take k) q + cost1Away (cs.drop (k + 1)) ck.hi ck.lo`. -/
theorem cost1Away_split_at_meet {n : Nat} :
    ∀ (cs : Net n) (k : Nat) (hk : k < cs.length) (p q : Fin n),
      (∀ (s : Nat) (hs : s < k), let cs_s := cs[s]'(Nat.lt_trans hs hk)
        let ps := runOne (cs.take s) p; let qs := runOne (cs.take s) q
        ps ≠ qs ∧ ¬ ((ps = cs_s.lo ∧ qs = cs_s.hi) ∨ (ps = cs_s.hi ∧ qs = cs_s.lo))) →
      ((runOne (cs.take k) p = (cs[k]'hk).lo ∧ runOne (cs.take k) q = (cs[k]'hk).hi) ∨
       (runOne (cs.take k) p = (cs[k]'hk).hi ∧ runOne (cs.take k) q = (cs[k]'hk).lo)) →
      cost1Away cs p q = cost2 (cs.take k) q + cost1Away (cs.drop (k + 1)) (cs[k]'hk).hi (cs[k]'hk).lo := by
  intro cs; induction cs with
  | nil => intro k hk; simp at hk
  | cons c rest ih =>
    intro k hk p q hdisj hmeet; cases k with
    | zero =>
      simp only [List.take_zero, runOne, List.getElem_cons_zero] at hmeet
      simp only [List.take_zero, cost2, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
                 List.getElem_cons_zero, cost1Away]
      have hsp : stepPair c p q = (c.hi, c.lo) := by
        unfold stepPair stepOne; rcases hmeet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
      have ht : touched1Away c p q = false := by
        unfold touched1Away; rcases hmeet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
      simp [hsp, ht]
    | succ m =>
      have ⟨hpq0, hnm0⟩ := hdisj 0 (Nat.zero_lt_succ m)
      simp only [List.take_zero, runOne, List.getElem_cons_zero] at hpq0 hnm0
      have hsp : stepPair c p q = (stepOne c p, stepOne c q) := by unfold stepPair stepOne; grind
      have ht : touched1Away c p q = touched2 c q := by unfold touched1Away touched2; grind
      simp only [cost1Away, hsp, ht, List.take_succ_cons, cost2, List.drop_succ_cons, List.getElem_cons_succ]
      have hrec := ih m (by simpa using hk) (stepOne c p) (stepOne c q)
        (fun s hs => by simpa [List.take_succ_cons, runOne] using hdisj (s + 1) (Nat.succ_lt_succ hs))
        (by simpa [List.take_succ_cons, runOne] using hmeet)
      omega

/-- **Equation (1) Weight Constraint:** Every branch `branch idx l r` at depth `d` in `T_root`
    satisfies `d + 1 + l.height + r.height + tauAt net idx ≤ L`. -/
theorem branch_weight_bound {n L : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L)
    {o1 : Fin n} {T : MTree n} (hT_F : forestAt net net.length o1 = some T)
    (hnone : ∀ w, w ≠ o1 → forestAt net net.length w = none)
    {idx d : Nat} {l r : MTree n} (hidx : idx < net.length)
    (hl_F : forestAt net idx net[idx].lo = some l) (hr_F : forestAt net idx net[idx].hi = some r)
    (hdep : ∀ x, l.hasLeaf x = true → T.depthOf x = d + 1 + l.depthOf x) :
    d + 1 + l.height + r.height + tauAt net idx ≤ L := by
  have ⟨_, hdisj_idx, _⟩ := forestAt_spec net hneq idx (Nat.le_of_lt hidx)
  have ⟨hl_in, hl_dep⟩ := l.deepestLeaf_spec (hdisj_idx _ _ hl_F)
  have ⟨hr_in, hr_dep⟩ := r.deepestLeaf_spec (hdisj_idx _ _ hr_F)
  have ⟨hx_loc, _⟩ := forestAt_leaf_loc net hneq (Nat.le_of_lt hidx) hl_F hl_in
  have ⟨hy_loc, hy_cost⟩ := forestAt_leaf_loc net hneq (Nat.le_of_lt hidx) hr_F hr_in
  have hc : net[idx].lo ≠ net[idx].hi := hneq _ (List.getElem_mem hidx)
  have hxy : l.deepestLeaf ≠ r.deepestLeaf := fun h => hc (by rw [← hx_loc, ← hy_loc, h])
  have hsplit := cost1Away_split_at_meet net idx hidx l.deepestLeaf r.deepestLeaf (fun s hs => by
    have hns : runOne (net.take s) l.deepestLeaf ≠ runOne (net.take s) r.deepestLeaf := fun heq => hc (by
      rw [← hx_loc, ← hy_loc, ← List.take_append_drop s (net.take idx)]
      have ht : (net.take idx).take s = net.take s := List.take_take.trans (by simp [Nat.min_eq_left (Nat.le_of_lt hs)])
      rw [runOne_append, runOne_append, ht, heq])
    refine ⟨hns, fun hpair => hc ?_⟩
    have hstep_eq : runOne (net.take (s + 1)) l.deepestLeaf = runOne (net.take (s + 1)) r.deepestLeaf := by
      rw [List.take_succ_eq_append_getElem (by omega), runOne_append, runOne_append]
      simp only [runOne, stepOne]; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
    rw [← hx_loc, ← hy_loc, ← List.take_append_drop (s + 1) (net.take idx)]
    have ht : (net.take idx).take (s + 1) = net.take (s + 1) := List.take_take.trans (by simp [Nat.min_eq_left hs])
    rw [runOne_append, runOne_append, ht, hstep_eq]) (Or.inl ⟨hx_loc, hy_loc⟩)
  have htau : tauAt net idx = cost1Away (net.drop (idx + 1)) net[idx].hi net[idx].lo := by unfold tauAt; simp [hidx]
  have hx_cost2 : cost2 net l.deepestLeaf = d + 1 + l.height := by
    have ⟨Tx, hFx, _, hTx_dep⟩ := ((forestAt_spec net hneq net.length (Nat.le_refl _)).2.2 l.deepestLeaf).1
    have hro1 : runOne (net.take net.length) l.deepestLeaf = o1 := Classical.byContradiction fun hne => by
      rw [hnone _ hne] at hFx; cases hFx
    rw [hro1, hT_F] at hFx; cases hFx
    rw [List.take_length] at hTx_dep; rw [← hTx_dep, hdep _ hl_in, hl_dep]
  have htc := touchedCount_probe2_eq net hneq hxy; have hleL := hL _ _ hxy; omega

end TwoValue
