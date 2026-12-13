module

public import TwoValueKraft

/-!
# `TwoValueDP`: Stopping-Option DP Certificate Checker and Soundness

Formalizes the pass-mass estimate, binary-tree indexed DP certificate checker, and
end-to-end soundness theorem bridging any kernel-checked DP certificate to `P2AtLeast n (L + 1)`.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Pass-Mass Bound and Disjoint-Indices Selection Combining -/

def MTree.passMass {n : Nat} : Nat → MTree n → Nat
  | _, .leaf _ => 0
  | h, .pass _ c => 2 ^ h + c.passMass (h - 1)
  | h, .branch _ l r => l.passMass (h - 1) + r.passMass (h - 1)

theorem MTree.passMass_le {n : Nat} :
    ∀ (T : MTree n) (h : Nat), T.height ≤ h → T.passMass h ≤ 2 * (2 ^ h - T.leaves) := by
  intro T; induction T with
  | leaf _ => intro h _; simp [MTree.passMass]
  | pass _ c ih =>
    intro h hh; cases h with
    | zero => simp [MTree.height] at hh
    | succ m =>
      have hc : c.height ≤ m := by simp [MTree.height] at hh; omega
      have hrec := ih m hc; have hpow := c.leaves_le_pow_height
      have hm : 2 ^ c.height ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hc
      simp only [MTree.passMass, MTree.leaves, Nat.add_sub_cancel, Nat.pow_succ] at hrec ⊢; omega
  | branch _ l r ihl ihr =>
    intro h hh; cases h with
    | zero => simp [MTree.height] at hh
    | succ m =>
      have hl : l.height ≤ m := by simp [MTree.height] at hh; omega
      have hr : r.height ≤ m := by simp [MTree.height] at hh; omega
      have h1 := ihl m hl; have h2 := ihr m hr
      have hpl := Nat.le_trans l.leaves_le_pow_height (Nat.pow_le_pow_right (by omega) hl)
      have hpr := Nat.le_trans r.leaves_le_pow_height (Nat.pow_le_pow_right (by omega) hr)
      simp only [MTree.passMass, MTree.leaves, Nat.add_sub_cancel, Nat.pow_succ] at h1 h2 ⊢; omega

theorem MTree.sumPass_empty {n : Nat} (xVal : Nat → Rat) :
    ∀ (T : MTree n) (h : Nat), T.height ≤ h → ∀ (p : Rat),
      T.sumPass xVal (fun _ => false) p * ((2 ^ h : Nat) : Rat) = p * ((T.passMass h : Nat) : Rat) := by
  intro T; induction T with
  | leaf _ => intro h _ p; simp only [MTree.sumPass, MTree.passMass, Rat.natCast_ofNat]; grind
  | pass _ c ih =>
    intro h hh p; cases h with
    | zero => simp [MTree.height] at hh
    | succ m =>
      have hc : c.height ≤ m := by simp [MTree.height] at hh; omega
      have hrec := ih m hc (p / 2)
      simp only [MTree.sumPass, MTree.passMass, Nat.add_sub_cancel, Nat.pow_succ,
                 Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hrec ⊢
      grind
  | branch _ l r ihl ihr =>
    intro h hh p; cases h with
    | zero => simp [MTree.height] at hh
    | succ m =>
      have hl : l.height ≤ m := by simp [MTree.height] at hh; omega
      have hr : r.height ≤ m := by simp [MTree.height] at hh; omega
      have h1 := ihl m hl (p / 2); have h2 := ihr m hr (p / 2)
      simp only [MTree.sumPass, MTree.passMass, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                 Nat.pow_succ, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at h1 h2 ⊢
      grind

def MTree.hasBranchIdx {n : Nat} (i : Nat) : MTree n → Bool
  | .leaf _ => false | .pass _ c => c.hasBranchIdx i
  | .branch idx l r => decide (idx = i) || l.hasBranchIdx i || r.hasBranchIdx i

def MTree.DisjointIndices {n : Nat} : MTree n → Prop
  | .leaf _ => True | .pass _ c => c.DisjointIndices
  | .branch idx l r =>
    l.DisjointIndices ∧ r.DisjointIndices ∧ l.hasBranchIdx idx = false ∧ r.hasBranchIdx idx = false ∧
    ∀ i, ¬ (l.hasBranchIdx i = true ∧ r.hasBranchIdx i = true)

theorem validTree_disjointIndices {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ {t : Nat} {T : MTree n}, ValidTree net t T → T.disjointLeaves → T.DisjointIndices := by
  have hlt_b : ∀ {t : Nat} {T : MTree n}, ValidTree net t T → ∀ i, T.hasBranchIdx i = true → i < t := by
    intro t T hv; induction T generalizing t with
    | leaf _ => intro _ h; cases h
    | pass _ c ih => rcases hv with ⟨_, hlt, _, hvc⟩; intro i hi; have := ih hvc i hi; omega
    | branch idx l r ihl ihr =>
      rcases hv with ⟨_, hlt, _, _, hvl, hvr⟩; intro i hi
      simp only [MTree.hasBranchIdx, Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with (rfl | hl) | hr
      · exact hlt
      · have := ihl hvl i hl; omega
      · have := ihr hvr i hr; omega
  have hleaf_b : ∀ {t : Nat} {T : MTree n}, ValidTree net t T → T.disjointLeaves →
      ∀ i, T.hasBranchIdx i = true → ∃ (hi : i < net.length) (li : MTree n),
        forestAt net i net[i].lo = some li ∧ T.hasLeaf li.deepestLeaf = true := by
    intro t T hv hd; induction T generalizing t with
    | leaf _ => intro _ h; cases h
    | pass _ c ih => rcases hv with ⟨_, _, _, hvc⟩; exact ih hvc hd
    | branch idx l r ihl ihr =>
      rcases hv with ⟨hidx, _, hfl, hfr, hvl, hvr⟩; intro i hi
      simp only [MTree.hasBranchIdx, Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with (rfl | hl) | hr
      · have ⟨_, hdi, _⟩ := forestAt_spec net hneq idx (Nat.le_of_lt hidx)
        exact ⟨hidx, l, hfl, by simp [MTree.hasLeaf, (l.deepestLeaf_spec (hdi _ _ hfl)).1]⟩
      · rcases ihl hvl hd.1 i hl with ⟨hi', li, hfli, hlli⟩
        exact ⟨hi', li, hfli, by simp [MTree.hasLeaf, hlli]⟩
      · rcases ihr hvr hd.2.1 i hr with ⟨hi', li, hfli, hlli⟩
        exact ⟨hi', li, hfli, by simp [MTree.hasLeaf, hlli]⟩
  intro t T hv hd; induction T generalizing t with
  | leaf _ => trivial
  | pass _ c ih => rcases hv with ⟨_, _, _, hvc⟩; exact ih hvc hd
  | branch idx l r ihl ihr =>
    rcases hv with ⟨_, _, _, _, hvl, hvr⟩
    refine ⟨ihl hvl hd.1, ihr hvr hd.2.1,
            Bool.eq_false_iff.mpr fun h => by have := hlt_b hvl idx h; omega,
            Bool.eq_false_iff.mpr fun h => by have := hlt_b hvr idx h; omega, fun i ⟨hl, hr⟩ => ?_⟩
    rcases hleaf_b hvl hd.1 i hl with ⟨_, li1, h1, hll1⟩
    rcases hleaf_b hvr hd.2.1 i hr with ⟨_, li2, h2, hll2⟩
    rw [h1] at h2; cases h2; exact hd.2.2 li1.deepestLeaf ⟨hll1, hll2⟩

theorem sel_congr_score {n : Nat} (xVal : Nat → Rat) (s1 s2 : Nat → Bool) (T : MTree n)
    (heq : ∀ i, T.hasBranchIdx i = true → s1 i = s2 i) :
    T.hasSelectedBranch s1 = T.hasSelectedBranch s2 ∧
    (T.AncestorClosed s1 ↔ T.AncestorClosed s2) ∧
    ∀ p, T.score xVal s1 p = T.score xVal s2 p := by
  induction T with
  | leaf _ => exact ⟨rfl, Iff.rfl, fun _ => rfl⟩
  | pass _ c ih =>
    have ⟨h1, h2, h3⟩ := ih heq
    exact ⟨h1, h2, fun p => by simp [MTree.score, h3]⟩
  | branch idx l r ihl ihr =>
    have hidx : s1 idx = s2 idx := heq idx (by simp [MTree.hasBranchIdx])
    have ⟨hl1, hl2, hl3⟩ := ihl fun i hi => heq i (by simp [MTree.hasBranchIdx, hi])
    have ⟨hr1, hr2, hr3⟩ := ihr fun i hi => heq i (by simp [MTree.hasBranchIdx, hi])
    refine ⟨by simp [MTree.hasSelectedBranch, hidx, hl1, hr1],
            by simp [MTree.AncestorClosed, hidx, hl1, hr1, hl2, hr2], fun p => ?_⟩
    simp [MTree.score, hidx, hl1, hr1, hl3, hr3]

/-! ### Part 2: Indexed Stopping-Option Certificate Schema & Checker -/

inductive BinTable (α : Type) where
  | empty : BinTable α | leaf (v : α) : BinTable α | node (l r : BinTable α) : BinTable α
  deriving Repr

def BinTable.getAux {α : Type} : Nat → Nat → BinTable α → Option α
  | _, _, .empty => none
  | _, _, .leaf v => some v
  | 0, _, .node _ _ => none
  | d + 1, k, .node l r => if k % 2 == 0 then l.getAux d (k / 2) else r.getAux d (k / 2)

def BinTable.get {α : Type} (t : BinTable α) (k : Nat) : Option α := t.getAux 12 k

structure DPEntry where
  n0 : Nat
  eIdx : Nat
  val : Int
  deriving Repr

structure IntervalWit where
  lo : Nat
  hi : Nat
  idxL : Nat
  idxR : Nat
  deriving Repr

structure KStepWit where
  k : Nat
  ivs : List IntervalWit
  deriving Repr

structure SplitWit where
  hl : Nat
  hr : Nat
  kStop : Nat
  steps : List KStepWit
  deriving Repr

structure EntryWit where
  entry : DPEntry
  uIdx : Option Nat
  splits : List SplitWit
  deriving Repr

def pScaled (eIdx : Nat) : Int := if eIdx == 0 then 0 else ((2 ^ eIdx : Nat) : Int)
def pDivH (h eIdx : Nat) : Int := if eIdx == 0 then 0 else ((2 ^ (eIdx - h) : Nat) : Int)
def stopVal (n0 h eIdx k : Nat) : Int :=
  ((2 ^ (12 + k) : Nat) : Int) - 2 * pDivH h eIdx * ((2 ^ h - n0 : Nat) : Int)
def unaryCE (eIdx : Nat) : Nat := if eIdx == 0 then 0 else if eIdx ≤ 2 then 1 else eIdx - 2
def binaryCE (eIdx k : Nat) : Nat := max eIdx (12 + k) - 2
def priceOK (d eIdx : Nat) (p : Rat) : Prop :=
  0 ≤ p ∧ (if eIdx = 0 then p = 0 else ((2 ^ 12 : Nat) : Rat) * p ≤ ((2 ^ (d + eIdx) : Nat) : Rat))

def lookupBound (tables : Nat → BinTable DPEntry) (h m ceIdx idx : Nat) : Option Int :=
  if h == 0 then some 0
  else if idx == 0 then
    if h ≤ ceIdx ∨ ceIdx == 0 then some (-2 * pDivH h ceIdx * ((2 ^ h - 1 : Nat) : Int)) else none
  else
    match (tables h).get (idx - 1) with
    | none => none
    | some ent =>
      if ent.n0 ≤ m && (ceIdx == 0 || (ent.eIdx != 0 && ceIdx ≤ ent.eIdx)) then some ent.val else none

def checkIntervals (tables : Nat → BinTable DPEntry) (n0 hl hr ceIdx : Nat) (own target : Int)
    (cur hi : Nat) : List IntervalWit → Bool
  | [] => hi < cur
  | w :: ws =>
    w.lo ≤ cur && cur ≤ w.hi && w.hi ≤ hi &&
    match lookupBound tables hl w.lo ceIdx w.idxL, lookupBound tables hr (n0 - w.hi) ceIdx w.idxR with
    | some vL, some vR => (target ≤ own + 2 * vL + 2 * vR) && checkIntervals tables n0 hl hr ceIdx own target (w.hi + 1) hi ws
    | _, _ => false

def checkKSteps (tables : Nat → BinTable DPEntry) (n0 h eIdx hl hr aLo aHi kStop : Nat) (target : Int) :
    Nat → List KStepWit → Bool
  | curK, [] => kStop ≤ curK
  | curK, s :: ss =>
    s.k == curK &&
    let ce := binaryCE eIdx curK
    let nextK := if curK == 1 + hl + hr && 12 + curK < eIdx then eIdx - 11 else curK + 1
    checkIntervals tables n0 hl hr ce ((2 ^ (12 + curK) : Nat) : Int) target aLo aHi s.ivs &&
    checkKSteps tables n0 h eIdx hl hr aLo aHi kStop target nextK ss

def findSplit (hl hr : Nat) : List SplitWit → Option SplitWit
  | [] => none
  | s :: ss => if s.hl == hl && s.hr == hr then some s else findSplit hl hr ss

def checkAllSplits (tables : Nat → BinTable DPEntry) (e : DPEntry) (h : Nat) (splits : List SplitWit) : Bool :=
  (List.range h).all fun hl =>
    let hrStart := if hl == h - 1 then 0 else h - 1
    (List.range (h - hrStart)).all fun dhr =>
      let hr := hrStart + dhr
      let aLo := max 1 (e.n0 - 2 ^ hr)
      let aHi := min (e.n0 / 2) (2 ^ hl)
      if aHi < aLo then true
      else match findSplit hl hr splits with
        | none => false
        | some sp =>
          let k0 := 1 + hl + hr
          k0 ≤ sp.kStop &&
          (e.val ≤ stopVal e.n0 h e.eIdx sp.kStop) &&
          checkKSteps tables e.n0 h e.eIdx hl hr aLo aHi sp.kStop e.val k0 sp.steps

def checkEntryWit (tables : Nat → BinTable DPEntry) (h : Nat) (w : EntryWit) : Bool :=
  let e := w.entry
  2 ≤ e.n0 && e.n0 ≤ 2 ^ h && (e.eIdx == 0 || h ≤ e.eIdx) &&
  (if e.n0 ≤ 2 ^ (h - 1) then
     match w.uIdx with
     | none => false
     | some idx =>
       match (tables (h - 1)).get idx with
       | none => false
       | some c =>
         let ce := unaryCE e.eIdx
         c.n0 ≤ e.n0 && (ce == 0 || (c.eIdx != 0 && ce ≤ c.eIdx)) && (e.val ≤ 2 * c.val - pScaled e.eIdx)
   else true) &&
  checkAllSplits tables e h w.splits

def BinTable.allWith {α : Type} (p : α → Bool) : BinTable α → Bool
  | .empty => true | .leaf v => p v | .node l r => l.allWith p && r.allWith p

def BinTable.map {α β : Type} (f : α → β) : BinTable α → BinTable β
  | .empty => .empty | .leaf v => .leaf (f v) | .node l r => .node (l.map f) (r.map f)

theorem BinTable.get_allWith {α : Type} {p : α → Bool} {t : BinTable α}
    (hall : t.allWith p = true) {k : Nat} {v : α} (hg : t.get k = some v) : p v = true := by
  unfold BinTable.get at hg
  suffices ∀ d k (t : BinTable α), t.allWith p = true → t.getAux d k = some v → p v = true from
    this 12 k t hall hg
  intro d; induction d with
  | zero => intro k t ha hg; cases t with | empty => cases hg | leaf x => cases hg; exact ha | node _ _ => cases hg
  | succ m ih =>
    intro k t ha hg; cases t with
    | empty => cases hg | leaf x => cases hg; exact ha
    | node l r =>
      simp only [BinTable.allWith, Bool.and_eq_true] at ha
      unfold BinTable.getAux at hg; split at hg
      · exact ih _ l ha.1 hg
      · exact ih _ r ha.2 hg

theorem BinTable.get_map {α β : Type} (f : α → β) (t : BinTable α) (k : Nat) :
    (t.map f).get k = (t.get k).map f := by
  unfold BinTable.get
  suffices ∀ d k (t : BinTable α), (t.map f).getAux d k = (t.getAux d k).map f from this 12 k t
  intro d; induction d with
  | zero => intro k t; cases t <;> rfl
  | succ m ih => intro k t; cases t with | empty => rfl | leaf _ => rfl | node l r => simp only [BinTable.map, BinTable.getAux]; split <;> exact ih _ _

end TwoValue
