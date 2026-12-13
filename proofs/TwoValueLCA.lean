module

public import TwoValueSubtree

/-!
# `TwoValueLCA`: LCA Re-entry Inequality for Lemma 2

Proves `lca_reentry_bound`: if a selected branch `v` hits an off-path pass `q > v`,
then `xVal v ≤ T.passPrice xVal sel p q * capAt net q (blueIn q) (v + 1) lo_v`.
-/

@[expose] public section

namespace TwoValue

private theorem take_split_of_le {α : Type} (l : List α) {t1 t2 : Nat} (hle : t1 ≤ t2) :
    l.take t2 = l.take t1 ++ (l.take t2).drop t1 := by
  have := (List.take_append_drop t1 (l.take t2)).symm
  rwa [List.take_take, Nat.min_eq_left hle] at this

private theorem side_hasSelBranch {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {sel : Nat → Bool} {v e : Nat} (hv_len : v < net.length) (he_len : e < net.length) (hve : v < e)
    {xv : Fin n} (hxv_loc : runOne (net.take (v + 1)) xv = net[v].hi)
    {A B : MTree n} {wa wb : Fin n} (hwne : wa ≠ wb)
    (hFA : forestAt net e wa = some A) (hFB : forestAt net e wb = some B)
    (hvB : ValidTree net e B) (hdB : B.disjointLeaves)
    (hA_xv : A.hasLeaf xv = true) (hor : A.hasSelBranch sel v ∨ B.hasSelBranch sel v) :
    A.hasSelBranch sel v := hor.resolve_right fun hB => by
  rcases validTree_hasLeaf_at net hneq hvB hdB hB with ⟨_, lv, _, _, _, hflv, _, hllv, _⟩
  have hloc1 := (forestAt_leaf_loc net hneq (Nat.le_of_lt he_len) hFB hllv).1
  have hloc2 := (forestAt_leaf_loc net hneq (Nat.le_of_lt he_len) hFA hA_xv).1
  have hv1 : runOne (net.take (v + 1)) lv.deepestLeaf = net[v].hi := by
    rw [List.take_succ_eq_append_getElem hv_len, runOne_append]
    have ⟨_, hdv, _⟩ := forestAt_spec net hneq v (Nat.le_of_lt hv_len)
    rw [(forestAt_leaf_loc net hneq (Nat.le_of_lt hv_len) hflv (lv.deepestLeaf_spec (hdv _ _ hflv)).1).1]
    simp [runOne, stepOne]
  have hsame : runOne (net.take e) lv.deepestLeaf = runOne (net.take e) xv := by
    rw [take_split_of_le net (show v + 1 ≤ e by omega), runOne_append, runOne_append, hv1, hxv_loc]
  rw [hloc1, hloc2] at hsame; exact hwne hsame.symm

private theorem climb_meet_cost {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {q e : Nat} (hq_len : q < net.length) (he_len : e < net.length) (hqe : q < e)
    {cq A B : MTree n} (hFq : forestAt net (q + 1) net[q].hi = some (.pass q cq))
    {xv xq : Fin n} (hxq_in : cq.hasLeaf xq = true) (hpq_ne : runOne (net.take q) xv ≠ net[q].lo)
    (hAB : (forestAt net e net[e].lo = some A ∧ forestAt net e net[e].hi = some B) ∨
           (forestAt net e net[e].lo = some B ∧ forestAt net e net[e].hi = some A))
    (hA : A.hasLeaf xv = true) (hB : B.hasLeaf xq = true) :
    cost1Away (net.drop (q + 1)) (runOne (net.take q) xv) net[q].hi =
      (B.depthOf xq - (cq.depthOf xq + 1)) + tauAt net e := by
  have hcq_c2 : cq.depthOf xq + 1 = cost2 (net.take (q + 1)) xq := (forestAt_leaf_loc net hneq hq_len hFq hxq_in).2
  have hxq_loc : runOne (net.take (q + 1)) xq = net[q].hi := (forestAt_leaf_loc net hneq hq_len hFq hxq_in).1
  have hxv_q1 : runOne (net.take (q + 1)) xv = runOne (net.take q) xv := by
    rw [List.take_succ_eq_append_getElem hq_len, runOne_append]; simp [runOne, stepOne, hpq_ne]
  have ⟨hAloc, hBdep⟩ :
      ((runOne (net.take e) xv = net[e].lo ∧ runOne (net.take e) xq = net[e].hi) ∨
       (runOne (net.take e) xv = net[e].hi ∧ runOne (net.take e) xq = net[e].lo)) ∧
      B.depthOf xq = cost2 (net.take e) xq := by
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := forestAt_leaf_loc net hneq (Nat.le_of_lt he_len) h1 hA
      have b := forestAt_leaf_loc net hneq (Nat.le_of_lt he_len) h2 hB; exact ⟨Or.inl ⟨a.1, b.1⟩, b.2⟩
    · have a := forestAt_leaf_loc net hneq (Nat.le_of_lt he_len) h2 hA
      have b := forestAt_leaf_loc net hneq (Nat.le_of_lt he_len) h1 hB; exact ⟨Or.inr ⟨a.1, b.1⟩, b.2⟩
  let cs := net.drop (q + 1); let k := e - (q + 1)
  have hk : k < cs.length := by simp [cs, k]; omega
  have hce : cs[k]'hk = net[e] := by simp [cs, k, List.getElem_drop]; congr 1; omega
  have htake_eq : ∀ s ≤ k, net.take (q + 1 + s) = net.take (q + 1) ++ cs.take s := fun s hs => by
    rw [take_split_of_le net (show q + 1 ≤ q + 1 + s by omega)]
    congr 1; simp [cs, List.drop_take]
  have hmeet_run : ∀ s ≤ k,
      runOne (cs.take s) (runOne (net.take q) xv) = runOne (net.take (q + 1 + s)) xv ∧
      runOne (cs.take s) net[q].hi = runOne (net.take (q + 1 + s)) xq := fun s hs => by
    rw [htake_eq s hs, runOne_append, runOne_append, hxv_q1, hxq_loc]; exact ⟨rfl, rfl⟩
  have he_ne : net[e].lo ≠ net[e].hi := hneq _ (List.getElem_mem he_len)
  have hsp := cost1Away_split_at_meet cs k hk (runOne (net.take q) xv) net[q].hi (fun s hs => by
    have ⟨hp1, hq1⟩ := hmeet_run s (Nat.le_of_lt hs)
    have hns : runOne (net.take (q + 1 + s)) xv ≠ runOne (net.take (q + 1 + s)) xq := fun heq => by
      have : runOne (net.take e) xv = runOne (net.take e) xq := by
        rw [take_split_of_le net (show q + 1 + s ≤ e by omega), runOne_append, runOne_append, heq]
      rcases hAloc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;> exact he_ne (by grind)
    refine ⟨by rw [hp1, hq1]; exact hns, fun hpair => he_ne ?_⟩
    have hcs_s : cs[s]'(Nat.lt_trans hs hk) = net[q + 1 + s]'(by omega) := by simp [cs, List.getElem_drop]
    have hstep_eq : runOne (net.take (q + 1 + s + 1)) xv = runOne (net.take (q + 1 + s + 1)) xq := by
      rw [List.take_succ_eq_append_getElem (by omega), runOne_append, runOne_append]
      rw [hp1, hq1, hcs_s] at hpair; simp only [runOne, stepOne]; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
    have : runOne (net.take e) xv = runOne (net.take e) xq := by
      rw [take_split_of_le net (show q + 1 + s + 1 ≤ e by omega), runOne_append, runOne_append, hstep_eq]
    rcases hAloc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;> grind) (by
      have ⟨hp1, hq1⟩ := hmeet_run k (Nat.le_refl k)
      rw [hp1, hq1, hce]; have heq : q + 1 + k = e := by omega
      rw [heq]; exact hAloc)
  have hdrop_e : cs.drop (k + 1) = net.drop (e + 1) := by simp [cs, k, List.drop_drop]; congr 1; omega
  have htau_e : tauAt net e = cost1Away (net.drop (e + 1)) net[e].hi net[e].lo := by unfold tauAt; simp [he_len]
  have hc2_diff : cost2 (net.take e) xq = cost2 (net.take (q + 1)) xq + cost2 (cs.take k) net[q].hi := by
    have ht := htake_eq k (Nat.le_refl k); have heq : q + 1 + k = e := by omega
    rw [heq] at ht; rw [ht, cost2_append, hxq_loc]
  rw [hsp, hdrop_e, hce, ← htau_e]; omega

private theorem lca_finish {n L : Nat} (net : Net n) {v b e krel : Nat} {c : Rat} {pp : Rat}
    (htv_le : tauAt net v ≤ L) (htv : tauAt net v = b + (krel + 1) + tauAt net e)
    (hpp0 : 0 ≤ pp) (hcap : 1 / ((2 ^ b : Nat) : Rat) ≤ c)
    (hpp : ((2 ^ (L - tauAt net e) : Nat) : Rat) / ((2 ^ (krel + 1) : Nat) : Rat) ≤ pp) :
    ((2 ^ (L - tauAt net v) : Nat) : Rat) ≤ pp * c := by
  have hpow : (2 ^ (L - tauAt net e) : Nat) = 2 ^ (L - tauAt net v) * (2 ^ (krel + 1) * 2 ^ b) := by
    have hsub : L - tauAt net e = (L - tauAt net v) + (krel + 1) + b := by omega
    rw [hsub, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  have hne1 : ((2 ^ (krel + 1) : Nat) : Rat) ≠ 0 := by
    have := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (a := 2) (n := krel + 1) (by decide)); grind
  have hne2 : ((2 ^ b : Nat) : Rat) ≠ 0 := by
    have := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (a := 2) (n := b) (by decide)); grind
  have hx_eq : ((2 ^ (L - tauAt net v) : Nat) : Rat) =
      (((2 ^ (L - tauAt net e) : Nat) : Rat) / ((2 ^ (krel + 1) : Nat) : Rat)) * (1 / ((2 ^ b : Nat) : Rat)) := by
    rw [hpow, Rat.natCast_mul, Rat.natCast_mul, Rat.div_def, Rat.div_def]; grind
  have hinv0 : (0 : Rat) ≤ 1 / ((2 ^ b : Nat) : Rat) := by
    have hpos : (0 : Rat) < ((2 ^ b : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
    rw [Rat.div_def]; by_cases h : ((2 ^ b : Nat) : Rat)⁻¹ < 0
    · exfalso; have hmul := Rat.mul_lt_mul_of_pos_left h hpos; rw [Rat.mul_inv_cancel _ (by grind)] at hmul; grind
    · grind
  rw [hx_eq]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpp hinv0) (Rat.mul_le_mul_of_nonneg_left hcap hpp0)

private theorem lca_branch_cross {n L v q b e : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (sel : Nat → Bool) {cq A B : MTree n} {xv xq : Fin n} {p : Rat}
    (hv_len : v < net.length) (hq_len : q < net.length) (he_len : e < net.length) (hgt : q < e)
    (hFq : forestAt net (q + 1) net[q].hi = some (.pass q cq))
    (hxq_in : cq.hasLeaf xq = true) (hpq1 : runOne (net.take q) xv ≠ net[q].lo)
    (hAB : (forestAt net e net[e].lo = some A ∧ forestAt net e net[e].hi = some B) ∨
           (forestAt net e net[e].lo = some B ∧ forestAt net e net[e].hi = some A))
    (hvB : ValidTree net e B) (hdB : B.disjointLeaves)
    (hxA : A.hasLeaf xv = true) (hqB : B.hasLeaf xq = true)
    (htau_v : tauAt net v = b + 1 + cost1Away (net.drop (q + 1)) (runOne (net.take q) xv) net[q].hi)
    (htau_v_le : tauAt net v ≤ L) (hp : 0 ≤ p)
    (hcap : 1 / ((2 ^ b : Nat) : Rat) ≤ capAt net q (blueIn net q net[q]) (v + 1) net[v].lo)
    (hAB_ord : B.passPrice (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) sel (max p ((2 ^ (L - tauAt net e) : Nat) : Rat) / 2) q ≤
      (MTree.branch e A B).passPrice (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) sel p q) :
    ((2 ^ (L - tauAt net v) : Nat) : Rat) ≤
      (MTree.branch e A B).passPrice (fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)) sel p q *
        capAt net q (blueIn net q net[q]) (v + 1) net[v].lo := by
  let xVal : Nat → Rat := fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)
  have hx0 : ∀ i, 0 ≤ xVal i := fun i => Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hpass_both : cq.depthOf xq + 1 ≤ B.depthOf xq ∧ B.hasPassAt q (B.depthOf xq - (cq.depthOf xq + 1)) := by
    rcases hAB with ⟨_, h⟩ | ⟨h, _⟩ <;> exact validTree_hasPass_of_leaf net hneq hq_len hFq hxq_in hgt (Nat.le_of_lt he_len) h hvB hdB hqB
  rcases hpass_both with ⟨hdep, hpass⟩
  have hcost := climb_meet_cost net hneq hq_len he_len hgt hFq hxq_in hpq1 hAB hxA hqB
  have hle_max : xVal e / 2 ≤ max p (xVal e) / 2 := by
    have : xVal e ≤ max p (xVal e) := by show xVal e ≤ if p ≤ xVal e then xVal e else p; split <;> grind
    grind
  have hmax0 : 0 ≤ max p (xVal e) / 2 := by have := hx0 e; show 0 ≤ (if p ≤ xVal e then xVal e else p) / 2; split <;> grind
  have h1 := Rat.le_trans (rat_div_pow2_mono (k := B.depthOf xq - (cq.depthOf xq + 1)) hle_max)
    (B.passPrice_ge_inherited xVal hx0 sel q hmax0 hpass)
  refine lca_finish net (e := e) (krel := B.depthOf xq - (cq.depthOf xq + 1))
    htau_v_le (by omega) (MTree.passPrice_nonneg xVal hx0 sel q (.branch e A B) hp) hcap ?_
  rw [rat_div_pow2_succ]; grind

/-- **LCA Re-entry Inequality:** If selected branch `v` hits off-path pass `q > v`,
    `xVal v ≤ T.passPrice xVal sel p q * capAt net q (blueIn q) (v + 1) lo_v`. -/
theorem lca_reentry_bound {n L : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (sel : Nat → Bool) {v q b : Nat} (hv_len : v < net.length) (hq_len : q < net.length)
    (hvq : v < q) {cq : MTree n} (hFq : forestAt net (q + 1) net[q].hi = some (.pass q cq))
    {xv xq : Fin n} (hxv_loc : runOne (net.take (v + 1)) xv = net[v].hi)
    (hxq_in : cq.hasLeaf xq = true)
    (hpq_ne : runOne (net.take q) xv ≠ net[q].lo ∧ runOne (net.take q) xv ≠ net[q].hi)
    (htau_v : tauAt net v = b + 1 + cost1Away (net.drop (q + 1)) (runOne (net.take q) xv) net[q].hi)
    (htau_v_le : tauAt net v ≤ L)
    (hcap : 1 / ((2 ^ b : Nat) : Rat) ≤ capAt net q (blueIn net q net[q]) (v + 1) net[v].lo) :
    let xVal : Nat → Rat := fun idx => ((2 ^ (L - tauAt net idx) : Nat) : Rat)
    ∀ {t : Nat} {w : Fin n} {T : MTree n} (p : Rat),
      0 ≤ p → q < t → t ≤ net.length → forestAt net t w = some T →
      ValidTree net t T → T.disjointLeaves → T.hasSelBranch sel v →
      T.hasLeaf xv = true → T.hasLeaf xq = true →
      xVal v ≤ T.passPrice xVal sel p q * capAt net q (blueIn net q net[q]) (v + 1) net[v].lo := by
  intro xVal
  have hx0 : ∀ i, 0 ≤ xVal i := fun i => Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hxq_loc : runOne (net.take (q + 1)) xq = net[q].hi := (forestAt_leaf_loc net hneq hq_len hFq hxq_in).1
  have hxv_q1 : runOne (net.take (q + 1)) xv = runOne (net.take q) xv := by
    rw [List.take_succ_eq_append_getElem hq_len, runOne_append]; simp [runOne, stepOne, hpq_ne.1]
  have hrun_eq : ∀ s ≤ net.length, runOne (net.take s) xv = runOne (net.take s) xq → q < s := fun s hs heq =>
    Classical.byContradiction fun hle => hpq_ne.2 <| by
      have hq1 : runOne (net.take (q + 1)) xv = runOne (net.take (q + 1)) xq := by
        rw [take_split_of_le net (show s ≤ q + 1 by omega), runOne_append, runOne_append, heq]
      rwa [hxv_q1, hxq_loc] at hq1
  have hcap0 := capAt_nonneg net q (blueIn net q net[q]) (v + 1) net[v].lo
  intro t w T p hp hqt htl hFt hv hd hsb hxv hxq; induction T generalizing t w p with
  | leaf _ => cases hsb
  | pass idx c ih =>
    rcases hv with ⟨hlt_len, _, hfl | hfr, hvc⟩
    · have hgt := hrun_eq idx (Nat.le_of_lt hlt_len) (by rw [(forestAt_leaf_loc net hneq (Nat.le_of_lt hlt_len) hfl.1 hxv).1, (forestAt_leaf_loc net hneq (Nat.le_of_lt hlt_len) hfl.1 hxq).1])
      have := ih (p / 2) (by grind) hgt (Nat.le_of_lt hlt_len) hfl.1 hvc hd hsb hxv hxq
      simp only [MTree.passPrice]; split
      · have := Rat.mul_le_mul_of_nonneg_right (show c.passPrice xVal sel (p / 2) q ≤ p + c.passPrice xVal sel (p / 2) q by grind) hcap0; grind
      · grind
    · have hgt := hrun_eq idx (Nat.le_of_lt hlt_len) (by rw [(forestAt_leaf_loc net hneq (Nat.le_of_lt hlt_len) hfr.2 hxv).1, (forestAt_leaf_loc net hneq (Nat.le_of_lt hlt_len) hfr.2 hxq).1])
      have := ih (p / 2) (by grind) hgt (Nat.le_of_lt hlt_len) hfr.2 hvc hd hsb hxv hxq
      simp only [MTree.passPrice]; split
      · have := Rat.mul_le_mul_of_nonneg_right (show c.passPrice xVal sel (p / 2) q ≤ p + c.passPrice xVal sel (p / 2) q by grind) hcap0; grind
      · grind
  | branch e l r ihl ihr =>
    rcases hv with ⟨he_len, _, hfl, hfr, hvl, hvr⟩; rcases hsb with ⟨hse, hvb⟩
    have hFe : forestAt net (e + 1) net[e].hi = some (.branch e l r) := by
      rw [forestAt_succ net he_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem he_len)), hfl, hfr]
    have hgt : q < e := by
      have hq1 := hrun_eq (e + 1) he_len (by rw [(forestAt_leaf_loc net hneq he_len hFe hxv).1, (forestAt_leaf_loc net hneq he_len hFe hxq).1])
      have hne : e ≠ q := fun heq => by subst heq; rw [hFq] at hFe; cases hFe
      omega
    have hmax0 : 0 ≤ max p (xVal e) := by have := hx0 e; show 0 ≤ if p ≤ xVal e then xVal e else p; split <;> grind
    let pL := if r.hasSelectedBranch sel then max p (xVal e) / 2 else p / 2
    let pR := if l.hasSelectedBranch sel then max p (xVal e) / 2 else p / 2
    have hpL0 : 0 ≤ pL := by dsimp [pL]; split <;> grind
    have hpR0 : 0 ≤ pR := by dsimp [pR]; split <;> grind
    have hsb_lr : l.hasSelBranch sel v ∨ r.hasSelBranch sel v := hvb.resolve_left (by omega)
    by_cases hxl : l.hasLeaf xv = true
    · have hsl := side_hasSelBranch net hneq hv_len he_len (by omega) hxv_loc (hneq _ (List.getElem_mem he_len)) hfl hfr hvr hd.2.1 hxl hsb_lr
      by_cases hql : l.hasLeaf xq = true
      · have := ihl pL hpL0 hgt (Nat.le_of_lt he_len) hfl hvl hd.1 hsl hxl hql
        simp only [MTree.passPrice, hse, ↓reduceIte]; have := r.passPrice_nonneg xVal hx0 sel q hpR0
        have := Rat.mul_le_mul_of_nonneg_right (show l.passPrice xVal sel pL q ≤ l.passPrice xVal sel pL q + r.passPrice xVal sel pR q by grind) hcap0; grind
      · have hqr : r.hasLeaf xq = true := by simp [MTree.hasLeaf] at hxq; grind
        exact lca_branch_cross net hneq sel hv_len hq_len he_len hgt hFq hxq_in hpq_ne.1 (Or.inl ⟨hfl, hfr⟩) hvr hd.2.1 hxl hqr htau_v htau_v_le hp hcap
          (by simp only [MTree.passPrice, hse, ↓reduceIte, l.hasSelBranch_implies_hasSelected hsl]; have := l.passPrice_nonneg xVal hx0 sel q hpL0; grind)
    · have hxr : r.hasLeaf xv = true := by simp [MTree.hasLeaf] at hxv; grind
      have hsr := side_hasSelBranch net hneq hv_len he_len (by omega) hxv_loc (Ne.symm (hneq _ (List.getElem_mem he_len))) hfr hfl hvl hd.1 hxr hsb_lr.symm
      by_cases hql : l.hasLeaf xq = true
      · have hsym : (MTree.branch e r l).passPrice xVal sel p q = (MTree.branch e l r).passPrice xVal sel p q := by
          simp only [MTree.passPrice, hse, ↓reduceIte]; grind
        rw [← hsym]
        exact lca_branch_cross net hneq sel hv_len hq_len he_len hgt hFq hxq_in hpq_ne.1 (Or.inr ⟨hfl, hfr⟩) hvl hd.1 hxr hql htau_v htau_v_le hp hcap
          (by simp only [MTree.passPrice, hse, ↓reduceIte, r.hasSelBranch_implies_hasSelected hsr]; have := r.passPrice_nonneg xVal hx0 sel q hpR0; grind)
      · have hqr : r.hasLeaf xq = true := by simp [MTree.hasLeaf] at hxq; grind
        have := ihr pR hpR0 hgt (Nat.le_of_lt he_len) hfr hvr hd.2.1 hsr hxr hqr
        simp only [MTree.passPrice, hse, ↓reduceIte]; have := l.passPrice_nonneg xVal hx0 sel q hpL0
        have := Rat.mul_le_mul_of_nonneg_right (show r.passPrice xVal sel pR q ≤ l.passPrice xVal sel pL q + r.passPrice xVal sel pR q by grind) hcap0; grind

end TwoValue
