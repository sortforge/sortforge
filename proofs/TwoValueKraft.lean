module

public import TwoValueLCA

/-!
# `TwoValueKraft`: Localized Kraft Inequality (Lemma 2) and Valid Branch Weights

Combines `TwoValueLCA` and `TwoValueCap` to prove Lemma 2 of `two_value.tex`:
  `T.score (fun idx => 2^(L - tauAt net idx)) sel 0 ≤ 2^L`
and certifies Equation (1) (`d + 1 + l.height + r.height + tauAt net idx ≤ L`) at every
branch of `T`.
-/

@[expose] public section

namespace TwoValue

private theorem sumListRat_swap (f : Nat → Nat → Rat) (l1 l2 : List Nat) :
    sumListRat (fun v => sumListRat (fun q => f v q) l2) l1 =
    sumListRat (fun q => sumListRat (fun v => f v q) l1) l2 := by
  induction l1 with
  | nil =>
    simp only [sumListRat]
    induction l2 with | nil => rfl | cons _ _ ih => simp only [sumListRat]; rw [← ih]; grind
  | cons x xs ih => simp only [sumListRat, sumListRat_add]; rw [ih]

private theorem sumListRat_le_of_mem {f : Nat → Rat} {l : List Nat} {q : Nat}
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hm : q ∈ l) : f q ≤ sumListRat f l := by
  induction l with
  | nil => cases hm
  | cons a as ih =>
    simp only [sumListRat]; rcases List.mem_cons.mp hm with rfl | hmem
    · have := sumListRat_nonneg fun y hy => hnn y (List.mem_cons_of_mem q hy); grind
    · have := hnn a (List.mem_cons_self ..); have := ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) hmem; grind

private def outCap {n : Nat} (net : Net n) (o2 : Fin n) (v : Nat) : Rat :=
  match net[v]? with
  | none => 0
  | some c => if isBranch net v then capAt net net.length o2 (v + 1) c.lo else 0

private def passCap {n : Nat} (net : Net n) (q v : Nat) : Rat :=
  match net[v]?, net[q]? with
  | some cv, some cq => if v < q ∧ isBranch net v then capAt net q (blueIn net q cq) (v + 1) cv.lo else 0
  | _, _ => 0

private theorem kraft_pointwise_pass {n L v q b : Nat} (net : Net n) (o1 : Fin n)
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) {T lv : MTree n}
    (hT_F : forestAt net net.length o1 = some T) (hnone : ∀ w, w ≠ o1 → forestAt net net.length w = none)
    (hT_valid : ValidTree net net.length T) (hT_disj : T.disjointLeaves)
    (sel : Nat → Bool) (hv_len : v < net.length) (hbr : isBranch net v = true)
    (hsb : T.hasSelBranch sel v) (hll : T.hasLeaf lv.deepestLeaf = true)
    (hxv_v1 : runOne (net.take (v + 1)) lv.deepestLeaf = net[v].hi) (htau_v_le : tauAt net v ≤ L)
    (htr : TraceInv net (v + 1) net[v].hi net[v].lo 0 (.pass q b))
    (hps0 : ∀ q' ∈ List.range net.length, 0 ≤ T.passPrice (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) sel 0 q' * passCap net q' v) :
    ((2 ^ (L - tauAt net v) : Nat) : Rat) ≤
      sumListRat (fun q' => T.passPrice (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) sel 0 q' * passCap net q' v) (List.range net.length) := by
  rcases htr with ⟨hq_len, hvq', _, hpass_q, hcap, hpq1, hpq2, _, hcost⟩
  have hvq : v < q := by omega
  have hp_eq : runOne ((net.take q).drop (v + 1)) net[v].hi = runOne (net.take q) lv.deepestLeaf := by
    have ht : net.take q = net.take (v + 1) ++ (net.take q).drop (v + 1) := by
      have := (List.take_append_drop (v + 1) (net.take q)).symm
      rwa [List.take_take, Nat.min_eq_left (by omega)] at this
    have hrun := congrArg (fun cs => runOne cs lv.deepestLeaf) ht
    rw [runOne_append, hxv_v1] at hrun; exact hrun.symm
  rw [hp_eq] at hpq1 hpq2 hcost
  have hFq_ex : ∃ cq : MTree n, forestAt net (q + 1) net[q].hi = some (.pass q cq) := by
    rw [forestAt_succ net hq_len]; unfold stepForest
    simp only [Ne.symm (hneq _ (List.getElem_mem hq_len)), ↓reduceIte]
    unfold isPass isRed at hpass_q; rw [List.getElem?_eq_getElem hq_len] at hpass_q
    cases h1 : forestAt net q net[q].lo <;> cases h2 : forestAt net q net[q].hi <;> simp [h1, h2] at hpass_q ⊢
  rcases hFq_ex with ⟨cq, hFq⟩
  have ⟨_, hdq, _⟩ := forestAt_spec net hneq (q + 1) hq_len
  have hxq_in : cq.hasLeaf cq.deepestLeaf = true := (cq.deepestLeaf_spec (hdq _ (.pass q cq) hFq)).1
  have hxq_T : T.hasLeaf cq.deepestLeaf = true := by
    have ⟨Tx, hFx, hTx_in, _⟩ := ((forestAt_spec net hneq net.length (Nat.le_refl _)).2.2 cq.deepestLeaf).1
    have hro1 : runOne (net.take net.length) cq.deepestLeaf = o1 := Classical.byContradiction fun hne => by
      rw [hnone _ hne] at hFx; cases hFx
    rw [hro1, hT_F] at hFx; cases hFx; exact hTx_in
  have htau_v : tauAt net v = b + 1 + cost1Away (net.drop (q + 1)) (runOne (net.take q) lv.deepestLeaf) net[q].hi := by
    unfold tauAt; rw [List.getElem?_eq_getElem hv_len]; simpa using hcost
  have hlca := lca_reentry_bound net hneq sel hv_len hq_len hvq hFq hxv_v1 hxq_in ⟨hpq1, hpq2⟩
    htau_v htau_v_le hcap 0 Rat.le_refl hq_len (Nat.le_refl _) hT_F hT_valid hT_disj hsb hll hxq_T
  have hle_sum := sumListRat_le_of_mem hps0 (List.mem_range.mpr hq_len)
  have hterm : passCap net q v = capAt net q (blueIn net q net[q]) (v + 1) net[v].lo := by
    unfold passCap; rw [List.getElem?_eq_getElem hv_len, List.getElem?_eq_getElem hq_len]; simp [hvq, hbr]
  rw [hterm] at hle_sum; exact Rat.le_trans hlca hle_sum

private theorem kraft_pointwise {n L : Nat} (net : Net n) (o1 o2 : Fin n)
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (htop : Top2Correct net o1 o2)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L)
    {T : MTree n} (hT_F : forestAt net net.length o1 = some T)
    (hnone : ∀ w, w ≠ o1 → forestAt net net.length w = none)
    (hT_valid : ValidTree net net.length T) (hT_disj : T.disjointLeaves)
    (sel : Nat → Bool) {v : Nat} (hv_mem : v ∈ List.range net.length) :
    let xVal : Nat → Rat := fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)
    T.selWeight xVal sel v ≤ ((2 ^ L : Nat) : Rat) * outCap net o2 v +
      sumListRat (fun q => T.passPrice xVal sel 0 q * passCap net q v) (List.range net.length) := by
  intro xVal
  have hx0 : ∀ i, 0 ≤ xVal i := fun i => Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hv_len : v < net.length := List.mem_range.mp hv_mem
  have ⟨hsel1, hsel0⟩ := selWeight_eq net hneq xVal sel v hT_valid hT_disj
  have hout0 : 0 ≤ ((2 ^ L : Nat) : Rat) * outCap net o2 v :=
    Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (by
      unfold outCap; rw [List.getElem?_eq_getElem hv_len]; dsimp only
      split; exact capAt_nonneg _ _ _ _ _; exact Rat.le_refl)
  have hps0 : ∀ q ∈ List.range net.length, 0 ≤ T.passPrice xVal sel 0 q * passCap net q v := fun q hq =>
    Rat.mul_nonneg (T.passPrice_nonneg xVal hx0 sel q Rat.le_refl) (by
      unfold passCap; rw [List.getElem?_eq_getElem hv_len, List.getElem?_eq_getElem (List.mem_range.mp hq)]
      dsimp only; split; exact capAt_nonneg _ _ _ _ _; exact Rat.le_refl)
  by_cases hsb : T.hasSelBranch sel v
  · rw [hsel1 hsb]
    rcases validTree_hasLeaf_at net hneq hT_valid hT_disj hsb with ⟨_, lv, rv, _, hbr, hfl, hfr, hll, _⟩
    have ⟨_, hdv, _⟩ := forestAt_spec net hneq v (Nat.le_of_lt hv_len)
    have hxv_v := (forestAt_leaf_loc net hneq (Nat.le_of_lt hv_len) hfl (lv.deepestLeaf_spec (hdv _ _ hfl)).1).1
    have hxv_v1 : runOne (net.take (v + 1)) lv.deepestLeaf = net[v].hi := by
      rw [List.take_succ_eq_append_getElem hv_len, runOne_append, hxv_v]; simp [runOne, stepOne]
    have ⟨hxy, hpair_eq, htau_v_le⟩ := branch_runPair_and_tau_le net hneq hL hv_len hfl hfr
    have hpred : isRed net (v + 1) net[v].hi = true := by
      rw [isRed_step net hv_len]; simp [Ne.symm (hneq _ (List.getElem_mem hv_len)), show isRed net v net[v].lo = true by simp [isRed, hfl]]
    have hqblue : isRed net (v + 1) net[v].lo = false := by rw [isRed_step net hv_len]; simp
    have htr := runTraceAux_spec net hneq (net.length - (v + 1)) (v + 1) (by omega) net[v].hi net[v].lo 0 hpred hqblue
    cases hres : runTraceAux net (net.length - (v + 1)) (v + 1) net[v].hi net[v].lo 0 with
    | out b =>
      rw [hres] at htr; rcases htr with ⟨_, hcap, hcost⟩
      have htau_eq : tauAt net v = b := by unfold tauAt; rw [List.getElem?_eq_getElem hv_len]; simpa using hcost
      have hend : (runPair (net.drop (v + 1)) net[v].hi net[v].lo).2 = o2 := by
        have ⟨ha, _, _⟩ := applyNetNat_probe2 net hneq hxy
        have ho2 := (htop _ _ hxy).2; rw [ha, hpair_eq] at ho2; unfold probe2 at ho2; grind
      rw [hend] at hcap
      have hpow : (2 ^ L : Nat) = 2 ^ (L - b) * 2 ^ b := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hne : ((2 ^ b : Nat) : Rat) ≠ 0 := by have := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (a := 2) (n := b) (by decide)); grind
      have hxv_eq : xVal v = ((2 ^ L : Nat) : Rat) * (1 / ((2 ^ b : Nat) : Rat)) := by
        simp only [xVal, htau_eq]; rw [hpow, Rat.natCast_mul, Rat.div_def]; grind
      have h1 : xVal v ≤ ((2 ^ L : Nat) : Rat) * outCap net o2 v := by
        rw [hxv_eq]; unfold outCap; rw [List.getElem?_eq_getElem hv_len]; simp only [hbr, ↓reduceIte]
        exact Rat.mul_le_mul_of_nonneg_left hcap (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      have := sumListRat_nonneg hps0; grind
    | pass q b =>
      rw [hres] at htr
      have hcomb := kraft_pointwise_pass net o1 hneq hT_F hnone hT_valid hT_disj sel hv_len hbr hsb hll hxv_v1 htau_v_le htr hps0
      grind
  · rw [hsel0 hsb]; have := sumListRat_nonneg hps0; grind

/-- **Lemma 2 (Localized Kraft Inequality):** For any non-degenerate `Top2Correct` network `net`
    with budget `L`, its maximum tree `T`, and any ancestor-closed branch selection `sel`:
    `T.score (fun idx => 2^(L - tauAt net idx)) sel 0 ≤ 2^L`. -/
theorem localized_kraft {n L : Nat} (net : Net n) (o1 o2 : Fin n)
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (htop : Top2Correct net o1 o2)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L)
    {T : MTree n} (hT_F : forestAt net net.length o1 = some T)
    (hnone : ∀ w, w ≠ o1 → forestAt net net.length w = none)
    (hT_valid : ValidTree net net.length T) (hT_disj : T.disjointLeaves)
    (sel : Nat → Bool) (hAC : T.AncestorClosed sel) :
    T.score (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) sel 0 ≤ ((2 ^ L : Nat) : Rat) := by
  let xVal : Nat → Rat := fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)
  have hx0 : ∀ i, 0 ≤ xVal i := fun i => Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hsum := sumListRat_mono fun v hv => kraft_pointwise net o1 o2 hneq htop hL hT_F hnone hT_valid hT_disj sel hv
  rw [T.sumSel_eq_sumList net xVal sel hT_valid, sumListRat_add, sumListRat_mul_left, sumListRat_swap] at hsum
  have hout_le : sumListRat (outCap net o2) (List.range net.length) ≤ 1 :=
    capAt_sum_branches_le_one net hneq (Nat.le_refl _) o2
  have hpass_le : sumListRat (fun q => sumListRat (fun v => T.passPrice xVal sel 0 q * passCap net q v) (List.range net.length)) (List.range net.length) ≤
      T.sumPass xVal sel 0 := by
    rw [← T.sumPass_eq_sumList net xVal sel 0 hT_valid]
    apply sumListRat_mono; intro q hq_mem
    have hq_len : q < net.length := List.mem_range.mp hq_mem
    rw [sumListRat_mul_left]
    have hcap_q : sumListRat (fun v => passCap net q v) (List.range net.length) ≤ 1 := by
      have hsplit : List.range net.length = List.range q ++ (List.range net.length).drop q := by
        have := (List.take_append_drop q (List.range net.length)).symm
        rwa [List.take_range, Nat.min_eq_left (Nat.le_of_lt hq_len)] at this
      rw [hsplit, sumListRat_append]
      have hdrop0 : sumListRat (fun v => passCap net q v) ((List.range net.length).drop q) = 0 := by
        suffices ∀ l : List Nat, (∀ v ∈ l, q ≤ v) → sumListRat (fun v => passCap net q v) l = 0 from
          this _ (fun v hv => by rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩; simp [List.getElem_drop])
        intro l; induction l with
        | nil => intro _; rfl
        | cons a as iha =>
          intro ha; have h1 := ha a (List.mem_cons_self ..)
          have hz : passCap net q a = 0 := by
            unfold passCap; cases net[a]? <;> cases net[q]? <;> simp [show ¬ (a < q) by omega]
          simp only [sumListRat, hz, iha fun y hy => ha y (List.mem_cons_of_mem a hy)]; grind
      rw [hdrop0]
      have hcongr : sumListRat (fun v => passCap net q v) (List.range q) =
          sumListRat (fun v => match net[v]? with
            | none => 0 | some c => if isBranch net v then capAt net q (blueIn net q net[q]) (v + 1) c.lo else 0)
            (List.range q) :=
        sumListRat_congr fun v hv => by
          have hvq : v < q := List.mem_range.mp hv
          unfold passCap; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hq_len]; simp [hvq]
      rw [hcongr]; have := capAt_sum_branches_le_one net hneq (Nat.le_of_lt hq_len) (blueIn net q net[q]); grind
    have := Rat.mul_le_mul_of_nonneg_left hcap_q (T.passPrice_nonneg xVal hx0 sel q Rat.le_refl); grind
  have hout_mul := Rat.mul_le_mul_of_nonneg_left hout_le (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ L)))
  rw [T.score_eq_sub xVal sel hAC 0]; grind

/-! ### Part 2: Equation (1) Everywhere in `T` (`ValidWeights`) -/

/-- Recursive weight constraint (Equation 1): every branch at depth `d` has
    `xVal idx = 2^j` with `d + 1 + l.height + r.height ≤ j` (and pairwise distinct indices). -/
def ValidWeights {n : Nat} (xVal : Nat → Rat) : Nat → MTree n → Prop
  | _, .leaf _ => True
  | d, .pass _ c => ValidWeights xVal (d + 1) c
  | d, .branch idx l r =>
    (∃ j : Nat, xVal idx = ((2 ^ j : Nat) : Rat) ∧ d + 1 + l.height + r.height ≤ j) ∧
    ValidWeights xVal (d + 1) l ∧ ValidWeights xVal (d + 1) r

theorem maxTree_validWeights {n L : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L)
    {o1 : Fin n} {T : MTree n} (hT_F : forestAt net net.length o1 = some T)
    (hnone : ∀ w, w ≠ o1 → forestAt net net.length w = none)
    (hT_valid : ValidTree net net.length T) (hT_disj : T.disjointLeaves) :
    ValidWeights (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) 0 T := by
  suffices ∀ {t d : Nat} {S : MTree n}, ValidTree net t S → S.disjointLeaves →
      (∀ x, S.hasLeaf x = true → T.depthOf x = d + S.depthOf x) →
      ValidWeights (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) d S from
    this hT_valid hT_disj fun _ _ => (Nat.zero_add _).symm
  intro t d S hv hd hdep; induction S generalizing t d with
  | leaf _ => trivial
  | pass _ c ih =>
    rcases hv with ⟨_, _, _, hvc⟩
    exact ih hvc hd fun x hx => by have := hdep x hx; simp [MTree.depthOf] at this; omega
  | branch idx l r ihl ihr =>
    rcases hv with ⟨hidx, _, hfl, hfr, hvl, hvr⟩
    have hdepl : ∀ x, l.hasLeaf x = true → T.depthOf x = d + 1 + l.depthOf x := fun x hx => by
      have := hdep x (by simp [MTree.hasLeaf, hx]); simp [MTree.depthOf, hx] at this; omega
    have hdepr : ∀ x, r.hasLeaf x = true → T.depthOf x = d + 1 + r.depthOf x := fun x hx => by
      have hnl : l.hasLeaf x = false := by cases h : l.hasLeaf x; rfl; exact absurd ⟨h, hx⟩ (hd.2.2 x)
      have := hdep x (by simp [MTree.hasLeaf, hx]); simp [MTree.depthOf, hnl] at this; omega
    have hbd := branch_weight_bound net hneq hL hT_F hnone hidx hfl hfr hdepl
    exact ⟨⟨L - tauAt net idx, rfl, by omega⟩, ihl hvl hd.1 hdepl, ihr hvr hd.2.1 hdepr⟩

end TwoValue
