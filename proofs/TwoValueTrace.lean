module

public import TwoValueCap

/-!
# `TwoValueTrace`: Pass-Price Decomposition and Forward Blue-Wire Trace

Decomposes `MTree.sumSel` and `MTree.sumPass` by gate index and defines the forward
blue-wire trace from any branch's low output, relating trace length `b` to backward
capacity `capAt` and `cost1Away`.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Gate-Indexed `selWeight` and `passPrice` on `MTree` -/

def MTree.selWeight {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) (v : Nat) : MTree n → Rat
  | .leaf _ => 0
  | .pass _ c => c.selWeight xVal sel v
  | .branch idx l r =>
    if sel idx then (if idx = v then xVal idx else 0) + l.selWeight xVal sel v + r.selWeight xVal sel v
    else 0

def MTree.passPrice {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) : Rat → Nat → MTree n → Rat
  | _, _, .leaf _ => 0
  | p, q, .pass idx c => (if idx = q then p else 0) + c.passPrice xVal sel (p / 2) q
  | p, q, .branch idx l r =>
    if sel idx then
      let pL := if r.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2
      let pR := if l.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2
      l.passPrice xVal sel pL q + r.passPrice xVal sel pR q
    else
      l.passPrice xVal sel (p / 2) q + r.passPrice xVal sel (p / 2) q

def MTree.hasPassAt {n : Nat} (q : Nat) : MTree n → Nat → Prop
  | .leaf _, _ => False
  | .pass idx c, k => (idx = q ∧ k = 0) ∨ (∃ k', k = k' + 1 ∧ c.hasPassAt q k')
  | .branch _ l r, k => ∃ k', k = k' + 1 ∧ (l.hasPassAt q k' ∨ r.hasPassAt q k')
def MTree.hasSelBranch {n : Nat} (sel : Nat → Bool) (v : Nat) : MTree n → Prop
  | .leaf _ => False | .pass _ c => c.hasSelBranch sel v
  | .branch idx l r => sel idx = true ∧ (idx = v ∨ l.hasSelBranch sel v ∨ r.hasSelBranch sel v)
private theorem sumListRat_zero (l : List Nat) : sumListRat (fun _ => (0 : Rat)) l = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simp only [sumListRat, ih]; grind
private theorem sumListRat_ite_eq (t idx : Nat) (hlt : idx < t) (c : Rat) :
    sumListRat (fun q => if idx = q then c else 0) (List.range t) = c := by
  induction t with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, sumListRat_append]; simp only [sumListRat]
    by_cases h : idx = m
    · subst h
      have hz : sumListRat (fun q => if idx = q then c else 0) (List.range idx) = 0 := by
        suffices ∀ l : List Nat, (∀ x ∈ l, x < idx) → sumListRat (fun q => if idx = q then c else 0) l = 0 from
          this _ (fun x hx => List.mem_range.mp hx)
        intro l; induction l with
        | nil => intro _; rfl
        | cons a as iha =>
          intro ha; have h1 := ha a (List.mem_cons_self ..)
          simp only [sumListRat, show idx ≠ a by omega, ↓reduceIte,
                     iha fun y hy => ha y (List.mem_cons_of_mem a hy)]; grind
      rw [hz]; simp only [↓reduceIte]; grind
    · rw [ih (by omega)]; simp only [h, ↓reduceIte]; grind

theorem MTree.sumSel_eq_sumList {n : Nat} (net : Net n) (xVal : Nat → Rat) (sel : Nat → Bool) :
    ∀ {t : Nat} (T : MTree n), ValidTree net t T →
      sumListRat (fun v => T.selWeight xVal sel v) (List.range t) = T.sumSel xVal sel := by
  intro t T hv; induction T generalizing t with
  | leaf _ => exact sumListRat_zero _
  | pass idx c ih => rcases hv with ⟨_, hlt, _, hvc⟩; exact ih (validTree_mono net (Nat.le_of_lt hlt) hvc)
  | branch idx l r ihl ihr =>
    rcases hv with ⟨_, hlt, _, _, hvl, hvr⟩; simp only [MTree.selWeight, MTree.sumSel]
    by_cases hs : sel idx = true
    · simp only [hs, ↓reduceIte, sumListRat_add]
      rw [sumListRat_ite_eq t idx hlt (xVal idx), ihl (validTree_mono net (Nat.le_of_lt hlt) hvl),
          ihr (validTree_mono net (Nat.le_of_lt hlt) hvr)]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact sumListRat_zero _

theorem MTree.sumPass_eq_sumList {n : Nat} (net : Net n) (xVal : Nat → Rat) (sel : Nat → Bool) :
    ∀ {t : Nat} (T : MTree n) (p : Rat), ValidTree net t T →
      sumListRat (fun q => T.passPrice xVal sel p q) (List.range t) = T.sumPass xVal sel p := by
  intro t T p hv; induction T generalizing t p with
  | leaf _ => exact sumListRat_zero _
  | pass idx c ih =>
    rcases hv with ⟨_, hlt, _, hvc⟩; simp only [MTree.passPrice, MTree.sumPass, sumListRat_add]
    rw [sumListRat_ite_eq t idx hlt p, ih (p / 2) (validTree_mono net (Nat.le_of_lt hlt) hvc)]
  | branch idx l r ihl ihr =>
    rcases hv with ⟨_, hlt, _, _, hvl, hvr⟩; simp only [MTree.passPrice, MTree.sumPass]
    by_cases hs : sel idx = true
    · simp only [hs, ↓reduceIte, sumListRat_add]
      rw [ihl _ (validTree_mono net (Nat.le_of_lt hlt) hvl), ihr _ (validTree_mono net (Nat.le_of_lt hlt) hvr)]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, sumListRat_add]
      rw [ihl _ (validTree_mono net (Nat.le_of_lt hlt) hvl), ihr _ (validTree_mono net (Nat.le_of_lt hlt) hvr)]

theorem MTree.passPrice_nonneg {n : Nat} (xVal : Nat → Rat) (hx : ∀ i, 0 ≤ xVal i)
    (sel : Nat → Bool) (q : Nat) (T : MTree n) :
    ∀ {p : Rat}, 0 ≤ p → 0 ≤ T.passPrice xVal sel p q := by
  induction T with
  | leaf _ => intro _ _; exact Rat.le_refl
  | pass _ c ih => intro p hp; simp only [MTree.passPrice]; have := ih (show 0 ≤ p / 2 by grind); split <;> grind
  | branch idx l r ihl ihr =>
    intro p hp; simp only [MTree.passPrice]; have hxi := hx idx
    by_cases hs : sel idx = true
    · simp only [hs, ↓reduceIte]
      have hm : 0 ≤ max p (xVal idx) := by show 0 ≤ if p ≤ xVal idx then xVal idx else p; split <;> grind
      have := ihl (show 0 ≤ if r.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2 by split <;> grind)
      have := ihr (show 0 ≤ if l.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2 by split <;> grind)
      grind
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have := ihl (show 0 ≤ p / 2 by grind); have := ihr (show 0 ≤ p / 2 by grind); grind

theorem rat_div_pow2_succ (p : Rat) (k : Nat) :
    p / ((2 ^ (k + 1) : Nat) : Rat) = (p / 2) / ((2 ^ k : Nat) : Rat) := by
  rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat, Rat.div_def, Rat.div_def, Rat.div_def]; grind
theorem rat_div_pow2_mono {a b : Rat} {k : Nat} (h : a ≤ b) :
    a / ((2 ^ k : Nat) : Rat) ≤ b / ((2 ^ k : Nat) : Rat) := by
  induction k generalizing a b with
  | zero => simp only [Nat.pow_zero, Rat.natCast_ofNat]; grind
  | succ m ih => rw [rat_div_pow2_succ, rat_div_pow2_succ]; exact ih (by grind)

theorem MTree.passPrice_ge_inherited {n : Nat} (xVal : Nat → Rat) (hx : ∀ i, 0 ≤ xVal i)
    (sel : Nat → Bool) (q : Nat) (T : MTree n) :
    ∀ {p : Rat} {k : Nat}, 0 ≤ p → T.hasPassAt q k →
      p / ((2 ^ k : Nat) : Rat) ≤ T.passPrice xVal sel p q := by
  induction T with
  | leaf _ => intro _ _ _ h; cases h
  | pass idx c ih =>
    intro p k hp hq; simp only [MTree.passPrice]
    rcases hq with ⟨rfl, rfl⟩ | ⟨k', rfl, hc⟩
    · have := c.passPrice_nonneg xVal hx sel idx (p := p / 2) (by grind)
      simp only [↓reduceIte, Nat.pow_zero, Rat.natCast_ofNat]; grind
    · rw [rat_div_pow2_succ]; have := ih (show 0 ≤ p / 2 by grind) hc; split <;> grind
  | branch idx l r ihl ihr =>
    intro p k hp hq
    have hmax : p / 2 ≤ max p (xVal idx) / 2 := by
      have : p ≤ max p (xVal idx) := by show p ≤ if p ≤ xVal idx then xVal idx else p; split <;> grind
      grind
    have hmax0 : 0 ≤ max p (xVal idx) := by
      have := hx idx; show 0 ≤ if p ≤ xVal idx then xVal idx else p; split <;> grind
    have hbranch : ∀ (b1 b2 : Bool) (A B : MTree n)
        (ihA : ∀ {p : Rat} {k : Nat}, 0 ≤ p → A.hasPassAt q k → p / ((2 ^ k : Nat) : Rat) ≤ A.passPrice xVal sel p q)
        {k' : Nat} (hA : A.hasPassAt q k'),
        (p / 2) / ((2 ^ k' : Nat) : Rat) ≤
          A.passPrice xVal sel (if b1 then max p (xVal idx) / 2 else p / 2) q +
          B.passPrice xVal sel (if b2 then max p (xVal idx) / 2 else p / 2) q := by
      intro b1 b2 A B ihA k' hA
      let pA := if b1 then max p (xVal idx) / 2 else p / 2
      let pB := if b2 then max p (xVal idx) / 2 else p / 2
      have hpA : p / 2 ≤ pA := by cases b1; exact Rat.le_refl; exact hmax
      have h1 := Rat.le_trans (rat_div_pow2_mono (k := k') hpA) (ihA (by grind) hA)
      have h2 := B.passPrice_nonneg xVal hx sel q (p := pB) (by cases b2 <;> simp [pB] <;> grind)
      grind
    rcases hq with ⟨k', rfl, hl | hr⟩
    · rw [rat_div_pow2_succ]; simp only [MTree.passPrice]
      by_cases hs : sel idx = true
      · simp only [hs, ↓reduceIte]; exact hbranch _ _ l r ihl hl
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hbranch false false l r ihl hl
    · rw [rat_div_pow2_succ]; simp only [MTree.passPrice]
      by_cases hs : sel idx = true
      · simp only [hs, ↓reduceIte]; have := hbranch (l.hasSelectedBranch sel) (r.hasSelectedBranch sel) r l ihr hr; grind
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]; have := hbranch false false r l ihr hr; grind

theorem MTree.hasSelBranch_implies_hasSelected {n : Nat} {sel : Nat → Bool} {v : Nat} {T : MTree n}
    (h : T.hasSelBranch sel v) : T.hasSelectedBranch sel = true := by
  induction T with | leaf _ => cases h | pass _ _ ih => exact ih h | branch _ _ _ _ _ => simp [MTree.hasSelectedBranch, h.1]

/-! ### Part 2: Forward Blue-Wire Trace & Capacity Lower Bound -/

inductive TraceEnd where | out (b : Nat) | pass (q : Nat) (b : Nat)
def runTraceAux {n : Nat} (net : Net n) : Nat → Nat → Fin n → Fin n → Nat → TraceEnd
  | 0, _, _, _, b => .out b
  | rem + 1, t, p, q, b =>
    match net[t]? with
    | none => .out b
    | some c =>
      if isBlueBlue net t then
        runTraceAux net rem (t + 1) p (if q = c.lo ∨ q = c.hi then c.hi else q) (if q = c.lo ∨ q = c.hi then b + 1 else b)
      else if isPass net t then
        if p = c.lo ∨ p = c.hi then runTraceAux net rem (t + 1) c.hi (if q = blueIn net t c then c.lo else q) b
        else if q = blueIn net t c then .pass t b
        else runTraceAux net rem (t + 1) p q b
      else runTraceAux net rem (t + 1) (stepOne c p) q b

theorem isRed_step {n : Nat} (net : Net n) {t : Nat} (ht : t < net.length) (w : Fin n) :
    isRed net (t + 1) w =
      if w = net[t].lo then false
      else if w = net[t].hi then isRed net t net[t].lo || isRed net t net[t].hi
      else isRed net t w := by
  unfold isRed; rw [forestAt_succ net ht]; unfold stepForest
  by_cases h1 : w = net[t].lo
  · simp [h1]
  · by_cases h2 : w = net[t].hi
    · subst h2; simp only [h1, ↓reduceIte]
      cases hlo : forestAt net t net[t].lo <;> cases hhi : forestAt net t net[t].hi <;> simp
    · simp [h1, h2]

def TraceInv {n : Nat} (net : Net n) (t : Nat) (p q : Fin n) (b : Nat) : TraceEnd → Prop
  | .out b' =>
    b ≤ b' ∧
    1 / ((2 ^ (b' - b) : Nat) : Rat) ≤ capAt net net.length (runPair (net.drop t) p q).2 t q ∧
    cost1Away (net.drop t) p q = b' - b
  | .pass q_idx b' =>
    ∃ (hq : q_idx < net.length), t ≤ q_idx ∧ b ≤ b' ∧ isPass net q_idx = true ∧
    1 / ((2 ^ (b' - b) : Nat) : Rat) ≤ capAt net q_idx (blueIn net q_idx net[q_idx]) t q ∧
    let p_q := runOne ((net.take q_idx).drop t) p
    p_q ≠ net[q_idx].lo ∧ p_q ≠ net[q_idx].hi ∧ isRed net q_idx p_q = true ∧
    cost1Away (net.drop t) p q = (b' - b) + 1 + cost1Away (net.drop (q_idx + 1)) p_q net[q_idx].hi

private theorem traceInv_step {n : Nat} (net : Net n) {t : Nat} (htl : t < net.length)
    {p q p' q' : Fin n} {b b' : Nat} {res : TraceEnd} (hinc : b' = b + (if touched1Away net[t] p q then 1 else 0))
    (hsp : stepPair net[t] p q = (p', q')) (hp' : stepOne net[t] p = p')
    (hcap : ∀ tt tw, t < tt →
      (if touched1Away net[t] p q then capAt net tt tw (t + 1) q' / 2 else capAt net tt tw (t + 1) q') =
      capAt net tt tw t q)
    (hrec : TraceInv net (t + 1) p' q' b' res) : TraceInv net t p q b res := by
  have hdrop : net.drop t = net[t] :: net.drop (t + 1) := List.drop_eq_getElem_cons htl
  have hcap_lift : ∀ tt tw bout, t < tt → b' ≤ bout →
      1 / ((2 ^ (bout - b') : Nat) : Rat) ≤ capAt net tt tw (t + 1) q' →
      1 / ((2 ^ (bout - b) : Nat) : Rat) ≤ capAt net tt tw t q := fun tt tw bout htt hle hcp => by
    rw [← hcap tt tw htt]
    by_cases ht1 : touched1Away net[t] p q = true
    · have hsub : bout - b = (bout - b') + 1 := by simp [ht1] at hinc; omega
      rw [hsub, rat_div_pow2_succ]; simp only [ht1, ↓reduceIte]; grind
    · have hsub : bout - b = bout - b' := by simp [ht1] at hinc; omega
      simp only [ht1, Bool.false_eq_true, ↓reduceIte]; rwa [hsub]
  cases res with
  | out bout =>
    rcases hrec with ⟨hle, hcp, hcost⟩
    rw [TraceInv, hdrop]; simp only [runPair, cost1Away, hsp]
    exact ⟨by omega, hcap_lift net.length _ bout htl hle hcp, by omega⟩
  | pass q_idx bout =>
    rcases hrec with ⟨hq, htq, hle, hpass, hcp, hpq1, hpq2, hpr, hcost⟩
    have hdt : (net.take q_idx).drop t = net[t] :: (net.take q_idx).drop (t + 1) := by
      have : t < (net.take q_idx).length := by simp [List.length_take]; omega
      rw [List.drop_eq_getElem_cons this]; simp
    have hrun : runOne ((net.take q_idx).drop t) p = runOne ((net.take q_idx).drop (t + 1)) p' := by
      rw [hdt, runOne, hp']
    rw [TraceInv, hdrop, hrun]; simp only [cost1Away, hsp]
    exact ⟨hq, by omega, by omega, hpass, hcap_lift q_idx _ bout (by omega) hle hcp, hpq1, hpq2, hpr, by omega⟩

private theorem runTraceAux_pass_step {n : Nat} (net : Net n) {k t : Nat} (htl : t < net.length)
    (hc : net[t].lo ≠ net[t].hi) {p q : Fin n} {b : Nat} (hpRed : isRed net t p = true) (hqBlue : isRed net t q = false)
    (hbb : ¬ isBlueBlue net t = true) (hps : isPass net t = true)
    (ih : ∀ p' q' b', isRed net (t + 1) p' = true → isRed net (t + 1) q' = false → TraceInv net (t + 1) p' q' b' (runTraceAux net k (t + 1) p' q' b')) :
    TraceInv net t p q b (if p = net[t].lo ∨ p = net[t].hi then runTraceAux net k (t + 1) net[t].hi (if q = blueIn net t net[t] then net[t].lo else q) b
      else if q = blueIn net t net[t] then .pass t b else runTraceAux net k (t + 1) p q b) := by
  have hget : net[t]? = some net[t] := List.getElem?_eq_getElem htl
  have hxor : (isRed net t net[t].lo = true ∧ isRed net t net[t].hi = false) ∨ (isRed net t net[t].lo = false ∧ isRed net t net[t].hi = true) := by
    unfold isPass at hps; rw [hget] at hps; grind
  have hq_iff : (q = net[t].lo ∨ q = net[t].hi) ↔ q = blueIn net t net[t] := by
    unfold blueIn; rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] <;> grind
  by_cases hpon : p = net[t].lo ∨ p = net[t].hi
  · simp only [hpon, ↓reduceIte]
    let q' := if q = blueIn net t net[t] then net[t].lo else q
    have ht1 : touched1Away net[t] p q = false := by unfold touched1Away; rcases hpon with rfl | rfl <;> simp
    have hsp : stepPair net[t] p q = (net[t].hi, q') := by
      have hpnb : p ≠ blueIn net t net[t] := by unfold blueIn; rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] <;> intro h <;> rw [h] at hpRed <;> simp_all
      unfold stepPair stepOne; dsimp [q']; unfold blueIn at hpnb ⊢; rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] at hpnb ⊢ <;> grind
    refine traceInv_step net htl (p' := net[t].hi) (q' := q') (b' := b) (by simp [ht1]) hsp
      (by unfold stepOne; rcases hpon with rfl | rfl <;> simp [Ne.symm hc])
      (fun tt tw htt => by
        rw [capAt_step net tt tw htt]; unfold stepCapBack; rw [hget, ht1]; simp only [hbb, hps, Bool.false_eq_true, ↓reduceIte]
        dsimp [q']; by_cases hqb : q = blueIn net t net[t]
        · simp [hqb]
        · have hqne : ¬ (q = net[t].lo ∨ q = net[t].hi) := fun h => hqb (hq_iff.mp h); simp [hqb, hqne])
      (ih net[t].hi q' b
        (by rw [isRed_step net htl]; simp only [Ne.symm hc, ↓reduceIte]; rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
        (by rw [isRed_step net htl]; dsimp [q']; by_cases hqb : q = blueIn net t net[t]
            · simp [hqb]
            · have hqne : ¬ (q = net[t].lo ∨ q = net[t].hi) := fun h => hqb (hq_iff.mp h)
              simp [hqb, show q ≠ net[t].lo from fun e => hqne (Or.inl e), show q ≠ net[t].hi from fun e => hqne (Or.inr e), hqBlue]))
  · simp only [hpon, ↓reduceIte]
    have hpne1 : p ≠ net[t].lo := fun e => hpon (Or.inl e); have hpne2 : p ≠ net[t].hi := fun e => hpon (Or.inr e)
    by_cases hqb : q = blueIn net t net[t]
    · simp only [hqb, ↓reduceIte, TraceInv]
      have hqor : q = net[t].lo ∨ q = net[t].hi := hq_iff.mpr hqb
      have hsp : stepPair net[t] p q = (p, net[t].hi) := by unfold stepPair stepOne; rcases hqor with rfl | rfl <;> simp [hpne1, hpne2]
      have ht1 : touched1Away net[t] p q = true := by unfold touched1Away; simp [hpne1, hpne2, hqor]
      have hnil : (net.take t).drop t = [] := List.drop_of_length_le (by simp; omega)
      refine ⟨htl, Nat.le_refl _, Nat.le_refl _, hps, ?_, by rw [hnil]; exact hpne1, by rw [hnil]; exact hpne2, by rw [hnil]; exact hpRed, ?_⟩
      · rw [capAt_self, Nat.sub_self, Nat.pow_zero, Rat.natCast_ofNat, Rat.div_def]; simp only [↓reduceIte]; grind
      · rw [List.drop_eq_getElem_cons htl, hnil, ← hqb]; simp only [cost1Away, hsp, ht1, ↓reduceIte, runOne]; omega
    · simp only [hqb, ↓reduceIte]
      have hqne1 : q ≠ net[t].lo := fun e => hqb (hq_iff.mp (Or.inl e)); have hqne2 : q ≠ net[t].hi := fun e => hqb (hq_iff.mp (Or.inr e))
      have ht1 : touched1Away net[t] p q = false := by unfold touched1Away; simp [hqne1, hqne2]
      refine traceInv_step net htl (p' := p) (q' := q) (b' := b) (by simp [ht1]) (by unfold stepPair stepOne; grind) (by unfold stepOne; simp [hpne1])
        (fun tt tw htt => by rw [capAt_step net tt tw htt]; unfold stepCapBack; rw [hget, ht1]; simp [hbb, hps, hqb, hqne1, hqne2])
        (ih p q b (by rw [isRed_step net htl]; simp [hpne1, hpne2, hpRed]) (by rw [isRed_step net htl]; simp [hqne1, hqne2, hqBlue]))

/-- Core forward-trace invariant: `TraceInv net t p q b (runTraceAux net (net.length - t) t p q b)`. -/
theorem runTraceAux_spec {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ (rem t : Nat), t + rem = net.length → ∀ (p q : Fin n) (b : Nat),
      isRed net t p = true → isRed net t q = false →
      TraceInv net t p q b (runTraceAux net rem t p q b) := by
  intro rem; induction rem with
  | zero =>
    intro t ht p q b _ _; have htl : t = net.length := by omega
    rw [htl]; simp only [runTraceAux, TraceInv, List.drop_length, runPair, cost1Away, capAt_self, Nat.sub_self, Nat.pow_zero, Rat.natCast_ofNat, ↓reduceIte]
    exact ⟨Nat.le_refl _, by rw [Rat.div_def]; grind, trivial⟩
  | succ k ih =>
    intro t ht p q b hpRed hqBlue
    have htl : t < net.length := by omega
    have hc : net[t].lo ≠ net[t].hi := hneq net[t] (List.getElem_mem htl)
    have hget : net[t]? = some net[t] := List.getElem?_eq_getElem htl
    simp only [runTraceAux, hget]
    by_cases hbb : isBlueBlue net t = true
    · have hrlo : isRed net t net[t].lo = false := by unfold isBlueBlue at hbb; rw [hget] at hbb; grind
      have hrhi : isRed net t net[t].hi = false := by unfold isBlueBlue at hbb; rw [hget] at hbb; grind
      have hpne1 : p ≠ net[t].lo := fun h => by rw [h, hrlo] at hpRed; cases hpRed
      have hpne2 : p ≠ net[t].hi := fun h => by rw [h, hrhi] at hpRed; cases hpRed
      have ht1 : touched1Away net[t] p q = decide (q = net[t].lo ∨ q = net[t].hi) := by unfold touched1Away; simp [hpne1, hpne2]
      let q' := if q = net[t].lo ∨ q = net[t].hi then net[t].hi else q
      let b' := if q = net[t].lo ∨ q = net[t].hi then b + 1 else b
      simp only [hbb, ↓reduceIte]
      refine traceInv_step net htl (p' := p) (q' := q') (b' := b')
        (by dsimp [b']; rw [ht1]; by_cases hq : q = net[t].lo ∨ q = net[t].hi <;> simp [hq])
        (by unfold stepPair stepOne; dsimp [q']; grind) (by unfold stepOne; simp [hpne1])
        (fun tt tw htt => by rw [capAt_step net tt tw htt]; unfold stepCapBack; rw [hget, ht1]; simp only [hbb, ↓reduceIte]; dsimp [q']; by_cases hq : q = net[t].lo ∨ q = net[t].hi <;> simp [hq])
        (ih (t + 1) (by omega) p q' b' (by rw [isRed_step net htl]; simp [hpne1, hpne2, hpRed])
          (by rw [isRed_step net htl]; dsimp [q']; by_cases hq : q = net[t].lo ∨ q = net[t].hi
              · simp [hq, Ne.symm hc, hrlo, hrhi]
              · simp [show q ≠ net[t].lo from fun e => hq (Or.inl e), show q ≠ net[t].hi from fun e => hq (Or.inr e), hqBlue]))
    · by_cases hps : isPass net t = true
      · simp only [hbb, hps, Bool.false_eq_true, ↓reduceIte]
        exact runTraceAux_pass_step net htl hc hpRed hqBlue hbb hps (fun p' q' b' => ih (t + 1) (by omega) p' q' b')
      · simp only [hbb, hps, Bool.false_eq_true, ↓reduceIte]
        have hrlo : isRed net t net[t].lo = true := by unfold isBlueBlue at hbb; unfold isPass at hps; rw [hget] at hbb hps; grind
        have hrhi : isRed net t net[t].hi = true := by unfold isBlueBlue at hbb; unfold isPass at hps; rw [hget] at hbb hps; grind
        have hqne1 : q ≠ net[t].lo := fun e => by rw [e, hrlo] at hqBlue; cases hqBlue
        have hqne2 : q ≠ net[t].hi := fun e => by rw [e, hrhi] at hqBlue; cases hqBlue
        have ht1 : touched1Away net[t] p q = false := by unfold touched1Away; simp [hqne1, hqne2]
        refine traceInv_step net htl (p' := stepOne net[t] p) (q' := q) (b' := b) (by simp [ht1]) (by unfold stepPair; grind) rfl
          (fun tt tw htt => by rw [capAt_step net tt tw htt]; unfold stepCapBack; rw [hget, ht1]; simp [hbb, hps, hqne1, hqne2])
          (ih (t + 1) (by omega) (stepOne net[t] p) q b
            (by rw [isRed_step net htl]; unfold stepOne; by_cases h1 : p = net[t].lo <;> by_cases h2 : p = net[t].hi <;> simp [h1, h2, Ne.symm hc, hrlo, hpRed])
            (by rw [isRed_step net htl]; simp [hqne1, hqne2, hqBlue]))

end TwoValue
