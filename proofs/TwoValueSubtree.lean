module

public import TwoValueTrace

/-!
# `TwoValueSubtree`: Branch-Index Uniqueness, Meet-Pair Identity, and Pass-Location

Subtree structural lemmas for `ValidTree` used by `TwoValueLCA` and `TwoValueKraft`.
-/

@[expose] public section

namespace TwoValue

theorem validTree_hasLeaf_at {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ {t : Nat} {T : MTree n}, ValidTree net t T → T.disjointLeaves →
      ∀ {v : Nat} {sel : Nat → Bool}, T.hasSelBranch sel v →
        ∃ (hv : v < net.length) (lv rv : MTree n),
          v < t ∧ isBranch net v = true ∧
          forestAt net v net[v].lo = some lv ∧ forestAt net v net[v].hi = some rv ∧
          T.hasLeaf lv.deepestLeaf = true ∧ T.hasLeaf rv.deepestLeaf = true := by
  intro t T hv hd v sel hsb; induction T generalizing t with
  | leaf _ => cases hsb
  | pass _ c ih =>
    rcases hv with ⟨_, hlt, _, hvc⟩
    rcases ih hvc hd hsb with ⟨hv', lv, rv, hvt, hbr, hfl, hfr, hll, hlr⟩
    exact ⟨hv', lv, rv, by omega, hbr, hfl, hfr, hll, hlr⟩
  | branch idx l r ihl ihr =>
    rcases hv with ⟨hlt_len, hlt, hfl, hfr, hvl, hvr⟩
    rcases hsb with ⟨_, rfl | hl | hr⟩
    · have ⟨_, hdisj_v, _⟩ := forestAt_spec net hneq idx (Nat.le_of_lt hlt_len)
      have hbr : isBranch net idx = true := by
        simp [isBranch, isRed, List.getElem?_eq_getElem hlt_len, hfl, hfr]
      exact ⟨hlt_len, l, r, hlt, hbr, hfl, hfr,
             by simp [MTree.hasLeaf, (l.deepestLeaf_spec (hdisj_v _ _ hfl)).1],
             by simp [MTree.hasLeaf, (r.deepestLeaf_spec (hdisj_v _ _ hfr)).1]⟩
    · rcases ihl hvl hd.1 hl with ⟨hv', lv, rv, hvt, hbr, hfl', hfr', hll, hlr⟩
      exact ⟨hv', lv, rv, by omega, hbr, hfl', hfr', by simp [MTree.hasLeaf, hll], by simp [MTree.hasLeaf, hlr]⟩
    · rcases ihr hvr hd.2.1 hr with ⟨hv', lv, rv, hvt, hbr, hfl', hfr', hll, hlr⟩
      exact ⟨hv', lv, rv, by omega, hbr, hfl', hfr', by simp [MTree.hasLeaf, hll], by simp [MTree.hasLeaf, hlr]⟩

theorem selWeight_eq {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (xVal : Nat → Rat) (sel : Nat → Bool) (v : Nat) :
    ∀ {t : Nat} {T : MTree n}, ValidTree net t T → T.disjointLeaves →
      (T.hasSelBranch sel v → T.selWeight xVal sel v = xVal v) ∧
      (¬ T.hasSelBranch sel v → T.selWeight xVal sel v = 0) := by
  intro t T hv hd; induction T generalizing t with
  | leaf _ => exact ⟨(fun h => nomatch h), fun _ => rfl⟩
  | pass _ c ih => rcases hv with ⟨_, _, _, hvc⟩; exact ih hvc hd
  | branch idx l r ihl ihr =>
    rcases hv with ⟨_, _, _, _, hvl, hvr⟩
    have ⟨hl1, hl0⟩ := ihl hvl hd.1; have ⟨hr1, hr0⟩ := ihr hvr hd.2.1
    have hnotl_self : ¬ l.hasSelBranch sel idx := fun h => by
      rcases validTree_hasLeaf_at net hneq hvl hd.1 h with ⟨_, _, _, hlt', _, _, _, _, _⟩; omega
    have hnotr_self : ¬ r.hasSelBranch sel idx := fun h => by
      rcases validTree_hasLeaf_at net hneq hvr hd.2.1 h with ⟨_, _, _, hlt', _, _, _, _, _⟩; omega
    have hnot_both : ¬ (l.hasSelBranch sel v ∧ r.hasSelBranch sel v) := fun ⟨hl, hr⟩ => by
      rcases validTree_hasLeaf_at net hneq hvl hd.1 hl with ⟨_, lv1, _, _, _, hfl1, _, hll1, _⟩
      rcases validTree_hasLeaf_at net hneq hvr hd.2.1 hr with ⟨_, lv2, _, _, _, hfl2, _, hll2, _⟩
      rw [hfl1] at hfl2; cases hfl2; exact hd.2.2 lv1.deepestLeaf ⟨hll1, hll2⟩
    constructor
    · intro hsb; rcases hsb with ⟨hs, rfl | hl | hr⟩
      · simp only [MTree.selWeight, hs, ↓reduceIte, hl0 hnotl_self, hr0 hnotr_self]; grind
      · have hne : idx ≠ v := fun e => by subst e; exact hnotl_self hl
        have hnr : ¬ r.hasSelBranch sel v := fun hr => hnot_both ⟨hl, hr⟩
        simp only [MTree.selWeight, hs, hne, ↓reduceIte, hl1 hl, hr0 hnr]; grind
      · have hne : idx ≠ v := fun e => by subst e; exact hnotr_self hr
        have hnl : ¬ l.hasSelBranch sel v := fun hl => hnot_both ⟨hl, hr⟩
        simp only [MTree.selWeight, hs, hne, ↓reduceIte, hl0 hnl, hr1 hr]; grind
    · intro hnsb; simp only [MTree.selWeight]
      by_cases hs : sel idx = true
      · have hne : idx ≠ v := fun e => hnsb ⟨hs, Or.inl e⟩
        have hnl : ¬ l.hasSelBranch sel v := fun hl => hnsb ⟨hs, Or.inr (Or.inl hl)⟩
        have hnr : ¬ r.hasSelBranch sel v := fun hr => hnsb ⟨hs, Or.inr (Or.inr hr)⟩
        simp only [hs, hne, ↓reduceIte, hl0 hnl, hr0 hnr]; grind
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]

theorem runPair_split_at_meet {n : Nat} :
    ∀ (cs : Net n) (k : Nat) (hk : k < cs.length) (p q : Fin n),
      (∀ (s : Nat) (hs : s < k), let cs_s := cs[s]'(Nat.lt_trans hs hk)
        let ps := runOne (cs.take s) p; let qs := runOne (cs.take s) q
        ps ≠ qs ∧ ¬ ((ps = cs_s.lo ∧ qs = cs_s.hi) ∨ (ps = cs_s.hi ∧ qs = cs_s.lo))) →
      ((runOne (cs.take k) p = (cs[k]'hk).lo ∧ runOne (cs.take k) q = (cs[k]'hk).hi) ∨
       (runOne (cs.take k) p = (cs[k]'hk).hi ∧ runOne (cs.take k) q = (cs[k]'hk).lo)) →
      runPair cs p q = runPair (cs.drop (k + 1)) (cs[k]'hk).hi (cs[k]'hk).lo := by
  intro cs; induction cs with
  | nil => intro k hk; simp at hk
  | cons c rest ih =>
    intro k hk p q hdisj hmeet; cases k with
    | zero =>
      simp only [List.take_zero, runOne, List.getElem_cons_zero] at hmeet
      simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero, runPair]
      have hsp : stepPair c p q = (c.hi, c.lo) := by
        unfold stepPair stepOne; rcases hmeet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
      rw [hsp]
    | succ m =>
      have ⟨hpq0, hnm0⟩ := hdisj 0 (Nat.zero_lt_succ m)
      simp only [List.take_zero, runOne, List.getElem_cons_zero] at hpq0 hnm0
      have hsp : stepPair c p q = (stepOne c p, stepOne c q) := by unfold stepPair stepOne; grind
      simp only [runPair, hsp, List.drop_succ_cons, List.getElem_cons_succ]
      exact ih m (by simpa using hk) (stepOne c p) (stepOne c q)
        (fun s hs => by simpa [List.take_succ_cons, runOne] using hdisj (s + 1) (Nat.succ_lt_succ hs))
        (by simpa [List.take_succ_cons, runOne] using hmeet)

theorem branch_runPair_and_tau_le {n L : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (hL : ∀ x y, x ≠ y → touchedCount net (probe2 x y) ≤ L)
    {v : Nat} (hv : v < net.length) {lv rv : MTree n}
    (hfl : forestAt net v net[v].lo = some lv) (hfr : forestAt net v net[v].hi = some rv) :
    lv.deepestLeaf ≠ rv.deepestLeaf ∧
    runPair net lv.deepestLeaf rv.deepestLeaf = runPair (net.drop (v + 1)) net[v].hi net[v].lo ∧
    tauAt net v ≤ L := by
  have ⟨_, hdv, _⟩ := forestAt_spec net hneq v (Nat.le_of_lt hv)
  have ⟨hx_loc, _⟩ := forestAt_leaf_loc net hneq (Nat.le_of_lt hv) hfl (lv.deepestLeaf_spec (hdv _ _ hfl)).1
  have ⟨hy_loc, _⟩ := forestAt_leaf_loc net hneq (Nat.le_of_lt hv) hfr (rv.deepestLeaf_spec (hdv _ _ hfr)).1
  have hc : net[v].lo ≠ net[v].hi := hneq _ (List.getElem_mem hv)
  have hxy : lv.deepestLeaf ≠ rv.deepestLeaf := fun h => hc (by rw [← hx_loc, ← hy_loc, h])
  have hdisj : ∀ (s : Nat) (hs : s < v), let cs_s := net[s]'(Nat.lt_trans hs hv)
      let ps := runOne (net.take s) lv.deepestLeaf; let qs := runOne (net.take s) rv.deepestLeaf
      ps ≠ qs ∧ ¬ ((ps = cs_s.lo ∧ qs = cs_s.hi) ∨ (ps = cs_s.hi ∧ qs = cs_s.lo)) := fun s hs => by
    have hns : runOne (net.take s) lv.deepestLeaf ≠ runOne (net.take s) rv.deepestLeaf := fun heq => hc (by
      rw [← hx_loc, ← hy_loc, ← List.take_append_drop s (net.take v)]
      have ht : (net.take v).take s = net.take s := List.take_take.trans (by simp [Nat.min_eq_left (Nat.le_of_lt hs)])
      rw [runOne_append, runOne_append, ht, heq])
    refine ⟨hns, fun hpair => hc ?_⟩
    have hstep_eq : runOne (net.take (s + 1)) lv.deepestLeaf = runOne (net.take (s + 1)) rv.deepestLeaf := by
      rw [List.take_succ_eq_append_getElem (by omega), runOne_append, runOne_append]
      simp only [runOne, stepOne]; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
    rw [← hx_loc, ← hy_loc, ← List.take_append_drop (s + 1) (net.take v)]
    have ht : (net.take v).take (s + 1) = net.take (s + 1) := List.take_take.trans (by simp [Nat.min_eq_left hs])
    rw [runOne_append, runOne_append, ht, hstep_eq]
  have hrp := runPair_split_at_meet net v hv lv.deepestLeaf rv.deepestLeaf hdisj (Or.inl ⟨hx_loc, hy_loc⟩)
  have hsp := cost1Away_split_at_meet net v hv lv.deepestLeaf rv.deepestLeaf hdisj (Or.inl ⟨hx_loc, hy_loc⟩)
  have htau : tauAt net v = cost1Away (net.drop (v + 1)) net[v].hi net[v].lo := by unfold tauAt; simp [hv]
  have htc := touchedCount_probe2_eq net hneq hxy; have hleL := hL _ _ hxy
  exact ⟨hxy, hrp, by omega⟩

private theorem cost2_take_mono {n : Nat} (net : Net n) {t1 t2 : Nat} (hle : t1 ≤ t2) (x : Fin n) :
    cost2 (net.take t1) x ≤ cost2 (net.take t2) x := by
  have h1 : net.take t2 = net.take t1 ++ (net.take t2).drop t1 := by
    have := (List.take_append_drop t1 (net.take t2)).symm
    rwa [List.take_take, Nat.min_eq_left hle] at this
  rw [h1, cost2_append]; omega

private theorem validTree_depth_eq_cost2 {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ {t : Nat} {T : MTree n}, ValidTree net t T → ∀ {x : Fin n}, T.hasLeaf x = true →
      match T with
      | .leaf _ => T.depthOf x = 0
      | .pass idx _ => T.depthOf x = cost2 (net.take (idx + 1)) x
      | .branch idx _ _ => T.depthOf x = cost2 (net.take (idx + 1)) x := by
  intro t T hv x hx; cases T with
  | leaf _ => rfl
  | pass idx c =>
    rcases hv with ⟨hlt_len, _, hfl | hfr, _⟩
    · have hF : forestAt net (idx + 1) net[idx].hi = some (.pass idx c) := by
        rw [forestAt_succ net hlt_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem hlt_len)), hfl.1, hfl.2]
      exact (forestAt_leaf_loc net hneq hlt_len hF hx).2
    · have hF : forestAt net (idx + 1) net[idx].hi = some (.pass idx c) := by
        rw [forestAt_succ net hlt_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem hlt_len)), hfr.1, hfr.2]
      exact (forestAt_leaf_loc net hneq hlt_len hF hx).2
  | branch idx l r =>
    rcases hv with ⟨hlt_len, _, hfl, hfr, _, _⟩
    have hF : forestAt net (idx + 1) net[idx].hi = some (.branch idx l r) := by
      rw [forestAt_succ net hlt_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem hlt_len)), hfl, hfr]
    exact (forestAt_leaf_loc net hneq hlt_len hF hx).2

theorem validTree_hasPass_of_leaf {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {q : Nat} (hq : q < net.length) {cq : MTree n}
    (hFq : forestAt net (q + 1) net[q].hi = some (.pass q cq))
    {x : Fin n} (hxq : cq.hasLeaf x = true) :
    ∀ {t : Nat} {w : Fin n} {T : MTree n}, q < t → t ≤ net.length → forestAt net t w = some T →
      ValidTree net t T → T.disjointLeaves → T.hasLeaf x = true →
      cq.depthOf x + 1 ≤ T.depthOf x ∧ T.hasPassAt q (T.depthOf x - (cq.depthOf x + 1)) := by
  have hcq_c2 : cq.depthOf x + 1 = cost2 (net.take (q + 1)) x := (forestAt_leaf_loc net hneq hq hFq hxq).2
  have hq_touch : cost2 (net.take q) x + 1 = cost2 (net.take (q + 1)) x := by
    have hq_in : runOne (net.take q) x = net[q].lo ∨ runOne (net.take q) x = net[q].hi := by
      rw [forestAt_succ net hq] at hFq; unfold stepForest at hFq
      simp only [Ne.symm (hneq _ (List.getElem_mem hq)), ↓reduceIte] at hFq
      cases h1 : forestAt net q net[q].lo <;> cases h2 : forestAt net q net[q].hi <;> simp [h1, h2] at hFq
      · subst hFq; exact Or.inr (forestAt_leaf_loc net hneq (Nat.le_of_lt hq) h2 hxq).1
      · subst hFq; exact Or.inl (forestAt_leaf_loc net hneq (Nat.le_of_lt hq) h1 hxq).1
    rw [List.take_succ_eq_append_getElem hq, cost2_append]; simp only [cost2, touched2]; rcases hq_in with h | h <;> simp [h]
  intro t w T hqt htl hFt hv hd hx; induction T generalizing t w with
  | leaf _ =>
    have hcT := (forestAt_leaf_loc net hneq htl hFt hx).2
    have := cost2_take_mono net (show q + 1 ≤ t by omega) x
    simp only [MTree.depthOf] at hcT; omega
  | pass idx c ih =>
    have hcT := (forestAt_leaf_loc net hneq htl hFt hx).2; have hidx_c2 := validTree_depth_eq_cost2 net hneq hv hx
    rcases hv with ⟨hlt_len, _, hfl | hfr, hvc⟩
    · by_cases heq : idx = q
      · subst heq
        have hFidx : forestAt net (idx + 1) net[idx].hi = some (.pass idx c) := by
          rw [forestAt_succ net hlt_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem hlt_len)), hfl.1, hfl.2]
        rw [hFq] at hFidx; cases hFidx; exact ⟨Nat.le_refl _, Or.inl ⟨rfl, by simp [MTree.depthOf]⟩⟩
      · have hgt : q < idx := Classical.byContradiction fun hle => by
          have := cost2_take_mono net (show idx + 1 ≤ q by omega) x
          have := cost2_take_mono net (show q + 1 ≤ t by omega) x; omega
        have ⟨h1, h2⟩ := ih hgt (Nat.le_of_lt hlt_len) hfl.1 hvc hd hx
        exact ⟨by simp [MTree.depthOf]; omega, Or.inr ⟨c.depthOf x - (cq.depthOf x + 1), by simp [MTree.depthOf]; omega, h2⟩⟩
    · by_cases heq : idx = q
      · subst heq
        have hFidx : forestAt net (idx + 1) net[idx].hi = some (.pass idx c) := by
          rw [forestAt_succ net hlt_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem hlt_len)), hfr.1, hfr.2]
        rw [hFq] at hFidx; cases hFidx; exact ⟨Nat.le_refl _, Or.inl ⟨rfl, by simp [MTree.depthOf]⟩⟩
      · have hgt : q < idx := Classical.byContradiction fun hle => by
          have := cost2_take_mono net (show idx + 1 ≤ q by omega) x
          have := cost2_take_mono net (show q + 1 ≤ t by omega) x; omega
        have ⟨h1, h2⟩ := ih hgt (Nat.le_of_lt hlt_len) hfr.2 hvc hd hx
        exact ⟨by simp [MTree.depthOf]; omega, Or.inr ⟨c.depthOf x - (cq.depthOf x + 1), by simp [MTree.depthOf]; omega, h2⟩⟩
  | branch idx l r ihl ihr =>
    have hcT := (forestAt_leaf_loc net hneq htl hFt hx).2; have hidx_c2 := validTree_depth_eq_cost2 net hneq hv hx
    rcases hv with ⟨hlt_len, _, hfl, hfr, hvl, hvr⟩
    have hneq_q : idx ≠ q := fun heq => by
      subst heq; have hFidx : forestAt net (idx + 1) net[idx].hi = some (.branch idx l r) := by
        rw [forestAt_succ net hlt_len]; unfold stepForest; simp [Ne.symm (hneq _ (List.getElem_mem hlt_len)), hfl, hfr]
      rw [hFq] at hFidx; cases hFidx
    have hgt : q < idx := Classical.byContradiction fun hle => by
      have := cost2_take_mono net (show idx + 1 ≤ q by omega) x
      have := cost2_take_mono net (show q + 1 ≤ t by omega) x; omega
    by_cases hxl : l.hasLeaf x = true
    · have ⟨h1, h2⟩ := ihl hgt (Nat.le_of_lt hlt_len) hfl hvl hd.1 hxl
      exact ⟨by simp [MTree.depthOf, hxl]; omega, ⟨l.depthOf x - (cq.depthOf x + 1), by simp [MTree.depthOf, hxl]; omega, Or.inl h2⟩⟩
    · have hxr : r.hasLeaf x = true := by simp [MTree.hasLeaf] at hx; grind
      have ⟨h1, h2⟩ := ihr hgt (Nat.le_of_lt hlt_len) hfr hvr hd.2.1 hxr
      exact ⟨by simp [MTree.depthOf, hxl]; omega, ⟨r.depthOf x - (cq.depthOf x + 1), by simp [MTree.depthOf, hxl]; omega, Or.inr h2⟩⟩

end TwoValue
