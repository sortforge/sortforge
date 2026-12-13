module

public import TwoValueDP

/-!
# `TwoValueVV`: Van Voorhis Full Binary Trees and Packed-`Nat` Certified `F(n)` Table

Defines full binary trees `BTree`, Van Voorhis's weight sum `f(B) = ∑_v 2^{d_v + 1 + l_v + r_v}`,
and proves soundness of a packed-`Nat` kernel certificate computing exact `F(n) = min_B f(B)`.
-/

@[expose] public section

namespace TwoValue

inductive BTree where
  | leaf : BTree
  | node (l r : BTree) : BTree
  deriving Repr

def BTree.leaves : BTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def BTree.height : BTree → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

/-- Van Voorhis's sum `f(B) = ∑_v 2^{d_v + 1 + l_v + r_v}` over all internal branches `v`. -/
def BTree.vvSum : BTree → Nat
  | .leaf => 0
  | .node l r => 2 * (l.vvSum + r.vvSum + 2 ^ (l.height + r.height))

def BTree.vvSumAt (d : Nat) : BTree → Nat
  | .leaf => 0
  | .node l r => 2 ^ (d + 1 + l.height + r.height) + l.vvSumAt (d + 1) + r.vvSumAt (d + 1)

theorem BTree.vvSumAt_eq (d : Nat) (B : BTree) : B.vvSumAt d = 2 ^ d * B.vvSum := by
  induction B generalizing d with
  | leaf => simp [BTree.vvSumAt, BTree.vvSum]
  | node l r ihl ihr =>
    simp only [BTree.vvSumAt, BTree.vvSum, ihl (d + 1), ihr (d + 1)]
    have h1 : 2 ^ (d + 1 + l.height + r.height) = 2 ^ d * (2 * 2 ^ (l.height + r.height)) := by
      rw [show d + 1 + l.height + r.height = d + (1 + (l.height + r.height)) by omega,
          Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
    rw [h1, h2]; grind

theorem BTree.leaves_pos (B : BTree) : 1 ≤ B.leaves := by
  induction B with | leaf => simp [BTree.leaves] | node _ _ i1 i2 => simp [BTree.leaves]; omega

theorem BTree.leaves_le_pow_height (B : BTree) : B.leaves ≤ 2 ^ B.height := by
  induction B with
  | leaf => simp [BTree.leaves, BTree.height]
  | node l r ihl ihr =>
    simp only [BTree.leaves, BTree.height]
    have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [Nat.add_comm 1, Nat.pow_succ']; omega

theorem BTree.ceilLog2_le_height (B : BTree) : ceilLog2 B.leaves ≤ B.height :=
  ceilLog2_le_of_le_pow B.leaves_le_pow_height

/-- Exact Van Voorhis value `F(n) = min { B.vvSum | B.leaves = n }`. -/
def IsVVMin (n val : Nat) : Prop :=
  (∀ B : BTree, B.leaves = n → val ≤ B.vvSum) ∧
  (∃ B : BTree, B.leaves = n ∧ B.height = ceilLog2 n ∧ B.vvSum = val)

/-! ### Packed-`Nat` Kernel Checker for the `F(n)` Table -/

def vvGetF (vvFP n : Nat) : Nat := (vvFP >>> (24 * n)) &&& 0xFFFFFF
def vvGetS (vvSP n : Nat) : Nat := (vvSP >>> (10 * n)) &&& 0x3FF
def vvGetL (vvLP n : Nat) : Nat := (vvLP >>> (4 * n)) &&& 0xF

def checkVVLog (vvLP Nmax : Nat) : Bool :=
  (List.range Nmax).all fun i => vvGetL vvLP (i + 1) == ceilLog2 (i + 1)

def checkVVOne (vvFP vvSP vvLP n : Nat) : Bool :=
  if n ≤ 1 then vvGetF vvFP n == 0
  else
    let fn := vvGetF vvFP n
    let s := vvGetS vvSP n
    let fs := vvGetF vvFP s
    let fr := vvGetF vvFP (n - s)
    (1 ≤ s) && (s < n) &&
    (fn == 2 * (fs + fr + 2 ^ (vvGetL vvLP s + vvGetL vvLP (n - s)))) &&
    (1 + max (vvGetL vvLP s) (vvGetL vvLP (n - s)) == vvGetL vvLP n) &&
    (List.range (n / 2)).all fun i =>
      let a := i + 1
      fn ≤ 2 * (vvGetF vvFP a + vvGetF vvFP (n - a) + 2 ^ (vvGetL vvLP a + vvGetL vvLP (n - a)))

def checkVVRange (vvFP vvSP vvLP lo hi : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun d => checkVVOne vvFP vvSP vvLP (lo + d)

theorem checkVVRange_get {vvFP vvSP vvLP lo hi n : Nat}
    (hok : checkVVRange vvFP vvSP vvLP lo hi = true) (h1 : lo ≤ n) (h2 : n ≤ hi) :
    checkVVOne vvFP vvSP vvLP n = true := by
  have := List.all_eq_true.mp hok (n - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (n - lo) = n by omega] at this

theorem vvTable_sound (vvFP vvSP vvLP Nmax : Nat)
    (hlog : checkVVLog vvLP Nmax = true)
    (hok : ∀ n, 1 ≤ n → n ≤ Nmax → checkVVOne vvFP vvSP vvLP n = true) :
    ∀ n, 1 ≤ n → n ≤ Nmax → IsVVMin n (vvGetF vvFP n) := by
  have hL : ∀ k, 1 ≤ k → k ≤ Nmax → vvGetL vvLP k = ceilLog2 k := fun k hk1 hk2 => by
    have := List.all_eq_true.mp hlog (k - 1) (List.mem_range.mpr (by omega))
    rw [show k - 1 + 1 = k by omega] at this; exact beq_iff_eq.mp this
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1 hN
    have hchk := hok n h1 hN
    unfold checkVVOne at hchk
    by_cases hn1 : n ≤ 1
    · have heq : n = 1 := by omega
      subst heq
      simp only [show (1 : Nat) ≤ 1 by omega, ↓reduceIte, beq_iff_eq] at hchk
      refine ⟨fun B _ => by omega, ⟨.leaf, rfl, by rw [ceilLog2_eq]; simp [BTree.height], by simp [BTree.vvSum, hchk]⟩⟩
    · simp only [hn1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hs1, hslt⟩, hfn⟩, hht⟩, hall⟩
      refine ⟨?_, ?_⟩
      · intro B hBl
        cases B with
        | leaf => simp [BTree.leaves] at hBl; omega
        | node l r =>
          have hll : 1 ≤ l.leaves := l.leaves_pos
          have hrl : 1 ≤ r.leaves := r.leaves_pos
          have hsum : l.leaves + r.leaves = n := hBl
          have hfl := (ih l.leaves (by omega) hll (by omega)).1 l rfl
          have hfr := (ih r.leaves (by omega) hrl (by omega)).1 r rfl
          have hhl := l.ceilLog2_le_height
          have hhr := r.ceilLog2_le_height
          simp only [BTree.vvSum]
          have hstep : ∀ a b, a + b = n → 1 ≤ a → a ≤ n / 2 →
              vvGetF vvFP n ≤ 2 * (vvGetF vvFP a + vvGetF vvFP b + 2 ^ (ceilLog2 a + ceilLog2 b)) := by
            intro a b hab ha1 hal
            have := List.all_eq_true.mp hall (a - 1) (List.mem_range.mpr (by omega))
            simp only [decide_eq_true_eq] at this
            rw [show a - 1 + 1 = a by omega, show n - a = b by omega,
                hL a ha1 (by omega), hL b (by omega) (by omega)] at this
            exact this
          have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (show ceilLog2 l.leaves + ceilLog2 r.leaves ≤ l.height + r.height by omega)
          by_cases hle : l.leaves ≤ r.leaves
          · have := hstep l.leaves r.leaves hsum hll (by omega); omega
          · have := hstep r.leaves l.leaves (by omega) hrl (by omega)
            rw [Nat.add_comm (ceilLog2 r.leaves) (ceilLog2 l.leaves)] at this; omega
      · let s := vvGetS vvSP n
        have ⟨Bl, hBl_l, hBl_h, hBl_s⟩ := (ih s (by omega) hs1 (by omega)).2
        have ⟨Br, hBr_l, hBr_h, hBr_s⟩ := (ih (n - s) (by omega) (by omega) (by omega)).2
        rw [hL s hs1 (by omega), hL (n - s) (by omega) (by omega)] at hfn hht
        rw [hL n h1 hN] at hht
        refine ⟨.node Bl Br, ?_, ?_, ?_⟩
        · simp [BTree.leaves, hBl_l, hBr_l]; omega
        · simp [BTree.height, hBl_h, hBr_h, s, hht]
        · simp [BTree.vvSum, hBl_s, hBr_s, hBl_h, hBr_h, s, hfn]

end TwoValue
