module

public import PeriodicMerge
public import YoungCornerSort

/-!
# Pure-Kernel Bit-Parallel SWAR `Tree Nat` Engine

Shared bit-parallel evaluation and verification primitives for `CornerLift` and `TerminalCaps`.
-/

@[expose] public section

namespace BitSim

open YoungCornerSort

inductive Tree (α : Type) where
  | leaf (x : α)
  | node (l r : Tree α)

def Tree.full {α : Type} : Nat → Tree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Tree.full d l ∧ Tree.full d r
  | _, _ => False

def Tree.get {α : Type} : Nat → Tree α → Nat → α
  | _, .leaf x, _ => x
  | 0, .node l _, _ => Tree.get 0 l 0
  | d + 1, .node l r, i =>
    let half := 1 <<< d
    if Nat.blt i half then Tree.get d l i else Tree.get d r (i - half)

def Tree.set {α : Type} : Nat → Tree α → Nat → α → Tree α
  | _, .leaf _, _, v => .leaf v
  | 0, .node l r, _, v => .node (Tree.set 0 l 0 v) r
  | d + 1, .node l r, i, v =>
    let half := 1 <<< d
    if Nat.blt i half then .node (Tree.set d l i v) r
    else .node l (Tree.set d r (i - half) v)

def buildTree {α : Type} (f : Nat → α) : Nat → Nat → Tree α
  | 0, off => .leaf (f off)
  | d + 1, off => .node (buildTree f d off) (buildTree f d (off + (1 <<< d)))

def applyGateT (d : Nat) (t : Tree Nat) (g : Nat × Nat) : Tree Nat :=
  let a := Tree.get d t g.1
  let b := Tree.get d t g.2
  Tree.set d (Tree.set d t g.1 (a &&& b)) g.2 (a ||| b)

def applyGatesT (d : Nat) : List (Nat × Nat) → Tree Nat → Tree Nat
  | [], t => t
  | g :: rest, t => applyGatesT d rest (applyGateT d t g)

def checkSortedFrom (d len : Nat) (t : Tree Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
    if i + 1 < len then
      let a := Tree.get d t i
      let b := Tree.get d t (i + 1)
      if (a &&& b) == a then checkSortedFrom d len t k (i + 1) else false
    else true

def checkSortedT (d len : Nat) (t : Tree Nat) : Bool := checkSortedFrom d len t len 0

def eqMaskFrom (d W : Nat) (allOnes : Nat) (t : Tree Nat) (pat : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc =>
    let wi := Tree.get d t i
    let m := if Nat.testBit pat i then wi else (allOnes ^^^ wi)
    eqMaskFrom d W allOnes t pat k (i + 1) (acc &&& m)

def eqMaskT (d W allOnes : Nat) (t : Tree Nat) (pat : Nat) : Nat :=
  eqMaskFrom d W allOnes t pat W 0 allOnes

def unionEqMasks (d W allOnes : Nat) (t : Tree Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => unionEqMasks d W allOnes t ps (acc ||| eqMaskT d W allOnes t p)

def checkInSetT (d W allOnes : Nat) (imgs : List Nat) (t : Tree Nat) : Bool :=
  unionEqMasks d W allOnes t imgs 0 == allOnes

private theorem shl_one (d : Nat) : (1 <<< d : Nat) = 2 ^ d := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem blt_false_of_not_lt {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp hc) h

theorem buildTree_full {α : Type} (f : Nat → α) (d off : Nat) : Tree.full d (buildTree f d off) := by
  induction d generalizing off with
  | zero => trivial
  | succ k ih => exact ⟨ih off, ih (off + (1 <<< k))⟩

theorem buildTree_get {α : Type} (f : Nat → α) (d off i : Nat) (hi : i < 2 ^ d) :
    Tree.get d (buildTree f d off) i = f (off + i) := by
  induction d generalizing off i with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ k ih =>
    simp only [buildTree, Tree.get, shl_one]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases h : i < 2 ^ k
    · simp only [Nat.blt_eq.mpr h, ↓reduceIte]; exact ih off i h
    · simp only [blt_false_of_not_lt h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (off + 2 ^ k) (i - 2 ^ k) (by omega), show off + 2 ^ k + (i - 2 ^ k) = off + i by omega]

theorem tree_set_full {α : Type} (d : Nat) (t : Tree α) (hf : Tree.full d t) (i : Nat) (v : α) :
    Tree.full d (Tree.set d t i v) := by
  induction d generalizing t i with
  | zero => cases t with | leaf _ => trivial | node _ _ => exact False.elim hf
  | succ k ih =>
    cases t with
    | leaf _ => exact False.elim hf
    | node l r =>
      simp only [Tree.set]
      split
      · exact ⟨ih l hf.1 i, hf.2⟩
      · exact ⟨hf.1, ih r hf.2 (i - (1 <<< k))⟩

theorem tree_get_set {α : Type} (d : Nat) (t : Tree α) (hf : Tree.full d t)
    (i j : Nat) (hi : i < 2 ^ d) (hj : j < 2 ^ d) (v : α) :
    Tree.get d (Tree.set d t i v) j = if j = i then v else Tree.get d t j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | node _ _ => exact False.elim hf
    | leaf x => have : i = 0 := by omega
                have : j = 0 := by omega
                subst_vars; rfl
  | succ k ih =>
    cases t with
    | leaf _ => exact False.elim hf
    | node l r =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      by_cases hil : i < 2 ^ k <;> by_cases hjl : j < 2 ^ k
      · simp only [Tree.set, Tree.get, shl_one, Nat.blt_eq.mpr hil, Nat.blt_eq.mpr hjl, ↓reduceIte]
        exact ih l hf.1 i j hil hjl
      · simp only [Tree.set, Tree.get, shl_one, Nat.blt_eq.mpr hil, blt_false_of_not_lt hjl,
          Bool.false_eq_true, ↓reduceIte, show j ≠ i by omega]
      · simp only [Tree.set, Tree.get, shl_one, blt_false_of_not_lt hil, Nat.blt_eq.mpr hjl,
          Bool.false_eq_true, ↓reduceIte, show j ≠ i by omega]
      · simp only [Tree.set, Tree.get, shl_one, blt_false_of_not_lt hil, blt_false_of_not_lt hjl,
          Bool.false_eq_true, ↓reduceIte]
        rw [ih r hf.2 (i - 2 ^ k) (j - 2 ^ k) (by omega) (by omega)]
        by_cases hji : j = i <;> simp [hji, show (j - 2 ^ k = i - 2 ^ k) ↔ j = i by omega]

theorem testBit_applyGatesT (d : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ d) (t : Tree Nat) (hf : Tree.full d t)
    (v : Nat → Bool) (idx : Nat) (hinit : ∀ w, w < 2 ^ d → Nat.testBit (Tree.get d t w) idx = v w) :
    ∀ w, w < 2 ^ d → Nat.testBit (Tree.get d (applyGatesT d net t) w) idx = applyCEs net v w := by
  induction net generalizing t v with
  | nil => exact hinit
  | cons g rest ih =>
    have hg := hb g (List.mem_cons_self ..)
    have hf1 := tree_set_full d t hf g.1 (Tree.get d t g.1 &&& Tree.get d t g.2)
    have hf2 := tree_set_full d _ hf1 g.2 (Tree.get d t g.1 ||| Tree.get d t g.2)
    refine ih (fun q hq => hb q (List.mem_cons_of_mem _ hq)) (applyGateT d t g) hf2 (applyCE g.1 g.2 v) ?_
    intro w hw
    simp only [applyGateT, applyCE]
    rw [tree_get_set d _ hf1 g.2 w hg.2 hw]
    by_cases hw2 : w = g.2
    · simp only [hw2, ↓reduceIte, show g.2 ≠ g.1 by omega, Nat.testBit_or, hinit g.1 (by omega), hinit g.2 hg.2]
    · simp only [hw2, ↓reduceIte]
      rw [tree_get_set d t hf g.1 w (by omega) hw]
      by_cases hw1 : w = g.1
      · simp only [hw1, ↓reduceIte, Nat.testBit_and, hinit g.1 (by omega), hinit g.2 hg.2]
      · simp only [hw1, ↓reduceIte, hinit w hw]

theorem isSorted_of_checkSortedT (d len : Nat) (t : Tree Nat) (idx : Nat)
    (hc : checkSortedT d len t = true) :
    IsSorted len (fun w => Nat.testBit (Tree.get d t w) idx) := by
  have hstep : ∀ k s, checkSortedFrom d len t k s = true →
      ∀ i, s ≤ i → i < s + k → i + 1 < len →
        Nat.testBit (Tree.get d t i) idx = true → Nat.testBit (Tree.get d t (i + 1)) idx = true := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _; omega
    | succ m ih =>
      intro s hcs i hsi him hlt hi
      simp only [checkSortedFrom] at hcs
      by_cases hs : s + 1 < len
      · simp only [hs, ↓reduceIte] at hcs
        by_cases hland : ((Tree.get d t s &&& Tree.get d t (s + 1)) == Tree.get d t s) = true
        · simp only [hland, ↓reduceIte] at hcs
          by_cases his : i = s
          · subst his
            have htb := congrArg (fun x => Nat.testBit x idx) (beq_iff_eq.mp hland)
            rw [Nat.testBit_and, hi, Bool.true_and] at htb; exact htb
          · exact ih (s + 1) hcs i (by omega) (by omega) hlt hi
        · simp only [hland] at hcs; cases hcs
      · omega
  intro i j hij hj hi
  have hrec : ∀ delta, i + delta < len → Nat.testBit (Tree.get d t (i + delta)) idx = true := by
    intro delta
    induction delta with
    | zero => intro _; exact hi
    | succ m ih =>
      intro hlt
      exact hstep len 0 hc (i + m) (Nat.zero_le _) (by omega) (by omega) (ih (by omega))
  have h := hrec (j - i) (by omega)
  rwa [show i + (j - i) = j by omega] at h

theorem testBit_eqMaskT (d W M : Nat) (t : Tree Nat) (pat idx : Nat) (hidx : idx < M) :
    Nat.testBit (eqMaskT d W ((1 <<< M) - 1) t pat) idx = true ↔
      ∀ w, w < W → Nat.testBit (Tree.get d t w) idx = Nat.testBit pat w := by
  have hall : Nat.testBit ((1 <<< M) - 1) idx = true := by
    rw [shl_one, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hidx
  have haux : ∀ k s acc,
      Nat.testBit (eqMaskFrom d W ((1 <<< M) - 1) t pat k s acc) idx = true ↔
        Nat.testBit acc idx = true ∧ ∀ w, s ≤ w → w < s + k → Nat.testBit (Tree.get d t w) idx = Nat.testBit pat w := by
    intro k
    induction k with
    | zero => intro s acc; simp only [eqMaskFrom]; exact ⟨fun h => ⟨h, fun _ _ _ => by omega⟩, fun h => h.1⟩
    | succ m ih =>
      intro s acc
      simp only [eqMaskFrom]
      rw [ih (s + 1), Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hacc, hm⟩, hrest⟩
        refine ⟨hacc, fun w hsw hwm => ?_⟩
        by_cases hws : w = s
        · subst hws
          cases hp : Nat.testBit pat w <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hm
          · rw [Nat.testBit_xor, hall] at hm
            cases htw : Nat.testBit (Tree.get d t w) idx <;> simp_all
          · exact hm
        · exact hrest w (by omega) (by omega)
      · rintro ⟨hacc, hallw⟩
        refine ⟨⟨hacc, ?_⟩, fun w h1 h2 => hallw w (by omega) (by omega)⟩
        have hw := hallw s (Nat.le_refl s) (by omega)
        cases hp : Nat.testBit pat s <;> simp only [↓reduceIte, Bool.false_eq_true]
        · rw [Nat.testBit_xor, hall, hw, hp]; rfl
        · rw [hw, hp]
  simpa [eqMaskT, hall] using haux W 0 ((1 <<< M) - 1)

theorem mem_of_checkInSetT (d W M : Nat) (imgs : List Nat) (t : Tree Nat) (idx : Nat) (hidx : idx < M)
    (hc : checkInSetT d W ((1 <<< M) - 1) imgs t = true) :
    ∃ p ∈ imgs, ∀ w, w < W → Nat.testBit (Tree.get d t w) idx = Nat.testBit p w := by
  have hall : Nat.testBit ((1 <<< M) - 1) idx = true := by
    rw [shl_one, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hidx
  have hbit : Nat.testBit (unionEqMasks d W ((1 <<< M) - 1) t imgs 0) idx = true := by
    rw [beq_iff_eq.mp hc]; exact hall
  have hrec : ∀ ps acc, Nat.testBit (unionEqMasks d W ((1 <<< M) - 1) t ps acc) idx = true →
      Nat.testBit acc idx = true ∨ ∃ p ∈ ps, Nat.testBit (eqMaskT d W ((1 <<< M) - 1) t p) idx = true := by
    intro ps
    induction ps with
    | nil => intro acc h; exact Or.inl h
    | cons p rest ih =>
      intro acc h
      rcases ih _ h with h1 | ⟨q, hq, hqbit⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with hacc | hp
        · exact Or.inl hacc
        · exact Or.inr ⟨p, List.mem_cons_self .., hp⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqbit⟩
  rcases hrec imgs 0 hbit with h0 | ⟨p, hp, hpbit⟩
  · simp at h0
  · exact ⟨p, hp, (testBit_eqMaskT d W M t p idx hidx).mp hpbit⟩

end BitSim
