module

public import TwoValueVV
public import TwoValueTree

/-!
# `TwoValueTour`: Stage 1 Maximum Tournament Construction from `BTree`

Builds a standard comparator network realizing any full binary tree `B : BTree` on a
contiguous wire slice `[off, off + B.leaves)` and tracks all `B.leaves - 1` distinct
loser wires with exact Kraft sum `B.vvSum`.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Untouched-Wire Lemmas -/

theorem runOne_untouched {n : Nat} (net : Net n) {p : Fin n}
    (h : ∀ c ∈ net, p ≠ c.lo ∧ p ≠ c.hi) :
    runOne net p = p ∧ cost2 net p = 0 := by
  induction net with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have hcs := fun g hg => h g (List.mem_cons_of_mem c hg)
    have h1 : stepOne c p = p := by simp [stepOne, hc.1]
    have h2 : touched2 c p = false := by simp [touched2, hc.1, hc.2]
    simp only [runOne, cost2, h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih hcs

theorem runPair_untouched_p {n : Nat} (net : Net n) {p q : Fin n}
    (h : ∀ c ∈ net, p ≠ c.lo ∧ p ≠ c.hi) :
    runPair net p q = (p, runOne net q) ∧ cost1Away net p q = cost2 net q := by
  induction net generalizing q with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have hcs := fun g hg => h g (List.mem_cons_of_mem c hg)
    have hsp : stepPair c p q = (p, stepOne c q) := by
      unfold stepPair stepOne; grind
    have ht : touched1Away c p q = touched2 c q := by
      simp [touched1Away, touched2, hc.1, hc.2]
    simp only [runPair, runOne, cost1Away, cost2, hsp, ht]
    rcases ih (q := stepOne c q) hcs with ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

theorem runPair_untouched_q {n : Nat} (net : Net n) {p q : Fin n}
    (h : ∀ c ∈ net, q ≠ c.lo ∧ q ≠ c.hi) :
    runPair net p q = (runOne net p, q) ∧ cost1Away net p q = 0 := by
  induction net generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have hcs := fun g hg => h g (List.mem_cons_of_mem c hg)
    have hsp : stepPair c p q = (stepOne c p, q) := by
      unfold stepPair; simp [hc.1, hc.2]
    have ht : touched1Away c p q = false := by
      simp [touched1Away, hc.1, hc.2]
    simp only [runPair, runOne, cost1Away, hsp, ht, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih hcs

/-! ### Part 2: Kraft Sum & Stage-1 Tournament -/

def kraftSum {n : Nat} : List (Fin n × Nat) → Nat
  | [] => 0
  | (_, e) :: rest => 2 ^ e + kraftSum rest

theorem kraftSum_append {n : Nat} (xs ys : List (Fin n × Nat)) :
    kraftSum (xs ++ ys) = kraftSum xs + kraftSum ys := by
  induction xs with | nil => simp [kraftSum] | cons p xs ih => simp [kraftSum, ih]; omega

theorem kraftSum_map_succ {n : Nat} (xs : List (Fin n × Nat)) :
    kraftSum (xs.map fun p => (p.1, p.2 + 1)) = 2 * kraftSum xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.map_cons, kraftSum, ih, Nat.pow_succ]; omega

/-- Specification of a Stage-1 maximum tournament on `[off, off + B.leaves)`. -/
def IsMaxTour {n : Nat} (B : BTree) (off : Nat) (net : Net n) (los : List (Fin n × Nat)) : Prop :=
  (∀ c ∈ net, off ≤ c.lo.val ∧ c.lo.val < c.hi.val ∧ c.hi.val < off + B.leaves) ∧
  (los.map Prod.fst).Nodup ∧
  (∀ p ∈ los, off ≤ p.1.val ∧ p.1.val < off + B.leaves - 1) ∧
  kraftSum los = B.vvSum ∧
  (∀ x : Fin n, off ≤ x.val → x.val < off + B.leaves →
    (runOne net x).val = off + B.leaves - 1 ∧ cost2 net x ≤ B.height) ∧
  (∀ x y : Fin n, x ≠ y → off ≤ x.val → x.val < off + B.leaves →
    off ≤ y.val → y.val < off + B.leaves →
    ∃ e, ((runPair net x y).2, e) ∈ los ∧ cost2 net x + cost1Away net x y ≤ e)

private theorem maxTour_node_pair {n off : Nat} {A C : BTree}
    {netA netC : Net n} {losA losC : List (Fin n × Nat)}
    (hle : off + (A.leaves + C.leaves) ≤ n)
    (hA : IsMaxTour A off netA losA) (hC : IsMaxTour C (off + A.leaves) netC losC) :
    let wA : Fin n := ⟨off + A.leaves - 1, by have := A.leaves_pos; omega⟩
    let wC : Fin n := ⟨off + A.leaves + C.leaves - 1, by have := C.leaves_pos; omega⟩
    let net := netA ++ netC ++ [⟨wA, wC⟩]
    let los := (losA.map fun p => (p.1, p.2 + 1)) ++ (losC.map fun p => (p.1, p.2 + 1)) ++ [(wA, 1 + A.height + C.height)]
    ∀ x y : Fin n, x ≠ y → off ≤ x.val → x.val < off + (A.leaves + C.leaves) →
      off ≤ y.val → y.val < off + (A.leaves + C.leaves) →
      ∃ e, ((runPair net x y).2, e) ∈ los ∧ cost2 net x + cost1Away net x y ≤ e := by
  intro wA wC net los x y hxy hx1 hx2 hy1 hy2
  have hAl := A.leaves_pos; have hCl := C.leaves_pos
  rcases hA with ⟨hgA, _, hlosA, _, honeA, hpairA⟩
  rcases hC with ⟨hgC, _, hlosC, _, honeC, hpairC⟩
  have hneqA : ∀ c ∈ netA, c.lo ≠ c.hi := fun c hc e => by have := hgA c hc; rw [e] at this; omega
  have hneqC : ∀ c ∈ netC, c.lo ≠ c.hi := fun c hc e => by have := hgC c hc; rw [e] at this; omega
  have hnotC : ∀ p : Fin n, p.val < off + A.leaves → ∀ c ∈ netC, p ≠ c.lo ∧ p ≠ c.hi := fun p hp c hc =>
    have := hgC c hc; ⟨fun e => by rw [e] at hp; omega, fun e => by rw [e] at hp; omega⟩
  have hnotA : ∀ p : Fin n, off + A.leaves ≤ p.val → ∀ c ∈ netA, p ≠ c.lo ∧ p ≠ c.hi := fun p hp c hc =>
    have := hgA c hc; ⟨fun e => by rw [e] at hp; omega, fun e => by rw [e] at hp; omega⟩
  simp only [net, runPair_append, runOne_append, cost2_append, cost1Away_append]
  by_cases hxA : x.val < off + A.leaves <;> by_cases hyA : y.val < off + A.leaves
  · have ⟨_, _, hr1A⟩ := applyNetNat_probe2 netA hneqA hxy
    have h1A : runOne netA x = wA := Fin.ext (honeA x hx1 hxA).1
    have ⟨e, he_in, hcostA⟩ := hpairA x y hxy hx1 hxA hy1 hyA
    have hw1 : (runPair netA x y).1 = wA := hr1A.trans h1A
    have hw2_lt : (runPair netA x y).2.val < off + A.leaves - 1 := (hlosA _ he_in).2
    have hC_p := runOne_untouched netC (hnotC wA (by dsimp [wA]; omega))
    have hC_pair := runPair_untouched_q netC (p := wA) (hnotC (runPair netA x y).2 (by omega))
    have hneA : (runPair netA x y).2 ≠ wA := fun eq => by rw [eq] at hw2_lt; dsimp [wA] at hw2_lt; omega
    have hneC : (runPair netA x y).2 ≠ wC := fun eq => by rw [eq] at hw2_lt; dsimp [wC] at hw2_lt; omega
    have htop := runPair_untouched_q [⟨wA, wC⟩] (p := wA) (q := (runPair netA x y).2) (by intro c hc; simp at hc; subst hc; exact ⟨hneA, hneC⟩)
    rw [hw1, h1A, hC_pair.1, hC_pair.2, hC_p.1, hC_p.2, htop.1, htop.2]
    refine ⟨e + 1, ?_, ?_⟩
    · simp only [los, List.mem_append, List.mem_map]; left; left; exact ⟨((runPair netA x y).2, e), he_in, rfl⟩
    · simp [cost2, touched2]; omega
  · have hA_x := honeA x hx1 hxA; have h1A : runOne netA x = wA := Fin.ext hA_x.1
    have hA_p := runPair_untouched_q netA (p := x) (hnotA y (by omega))
    have hC_x := runOne_untouched netC (hnotC wA (by dsimp [wA]; omega))
    have hC_p := runPair_untouched_p netC (q := y) (hnotC wA (by dsimp [wA]; omega))
    have hC_y := honeC y (by omega) (by omega); have h1C : runOne netC y = wC := Fin.ext hC_y.1
    rw [hA_p.1, hA_p.2, h1A, hC_p.1, hC_p.2, h1C, hC_x.1, hC_x.2]
    refine ⟨1 + A.height + C.height, ?_, ?_⟩
    · simp [los, runPair, stepPair, stepOne]
    · simp [cost2, cost1Away, touched2, touched1Away]; omega
  · have hA_x := runOne_untouched netA (hnotA x (by omega))
    have hA_p := runPair_untouched_p netA (q := y) (hnotA x (by omega))
    have hA_y := honeA y hy1 hyA; have h1A : runOne netA y = wA := Fin.ext hA_y.1
    have hC_x := honeC x (by omega) (by omega); have h1C : runOne netC x = wC := Fin.ext hC_x.1
    have hC_p := runPair_untouched_q netC (p := x) (hnotC wA (by dsimp [wA]; omega))
    have hne : wC ≠ wA := fun eq => by have := congrArg Fin.val eq; dsimp [wA, wC] at this; omega
    rw [hA_p.1, hA_p.2, h1A, hA_x.1, hA_x.2, hC_p.1, hC_p.2, h1C]
    refine ⟨1 + A.height + C.height, ?_, ?_⟩
    · simp [los, runPair, stepPair, stepOne, hne]
    · simp [cost2, cost1Away, touched2, touched1Away, hne]; omega
  · have hA_x := runOne_untouched netA (hnotA x (by omega))
    have hA_p := runPair_untouched_q netA (p := x) (hnotA y (by omega))
    have ⟨_, _, hr1C⟩ := applyNetNat_probe2 netC hneqC hxy
    have h1C : runOne netC x = wC := Fin.ext (honeC x (by omega) (by omega)).1
    have ⟨e, he_in, hcostC⟩ := hpairC x y hxy (by omega) (by omega) (by omega) (by omega)
    have hw1 : (runPair netC x y).1 = wC := hr1C.trans h1C
    have hw2_rng := hlosC _ he_in
    have hneA : (runPair netC x y).2 ≠ wA := fun eq => by rw [eq] at hw2_rng; dsimp [wA] at hw2_rng; omega
    have hneC : (runPair netC x y).2 ≠ wC := fun eq => by rw [eq] at hw2_rng; dsimp [wC] at hw2_rng; omega
    have htop := runPair_untouched_q [⟨wA, wC⟩] (p := wC) (q := (runPair netC x y).2) (by intro c hc; simp at hc; subst hc; exact ⟨hneA, hneC⟩)
    rw [hA_p.1, hA_p.2, hA_x.1, hA_x.2, hw1, h1C, htop.1, htop.2]
    refine ⟨e + 1, ?_, ?_⟩
    · simp only [los, List.mem_append, List.mem_map]; left; right; exact ⟨((runPair netC x y).2, e), he_in, rfl⟩
    · simp [cost2, touched2]; omega

/-- Stage 1: Every full binary tree `B` admits a maximum tournament on `[off, off + B.leaves)`. -/
theorem maxTour_exists (B : BTree) :
    ∀ {n off : Nat}, off + B.leaves ≤ n →
      ∃ (net : Net n) (los : List (Fin n × Nat)), IsMaxTour B off net los := by
  induction B with
  | leaf =>
    intro n off _
    refine ⟨[], [], (fun _ hm => nomatch hm), List.nodup_nil, (fun _ hm => nomatch hm), rfl, ?_, ?_⟩
    · intro x h1 h2; simp only [BTree.leaves, BTree.height, runOne, cost2] at h2 ⊢; omega
    · intro x y hxy h1 h2 h3 h4; simp only [BTree.leaves] at h2 h4; exact absurd (Fin.ext (by omega)) hxy
  | node A C ihA ihC =>
    intro n off hle
    have hAl := A.leaves_pos; have hCl := C.leaves_pos
    rcases ihA (n := n) (off := off) (by simp [BTree.leaves] at hle; omega) with ⟨netA, losA, hA⟩
    rcases ihC (n := n) (off := off + A.leaves) (by simp [BTree.leaves] at hle; omega) with ⟨netC, losC, hC⟩
    let wA : Fin n := ⟨off + A.leaves - 1, by simp [BTree.leaves] at hle; omega⟩
    let wC : Fin n := ⟨off + A.leaves + C.leaves - 1, by simp [BTree.leaves] at hle; omega⟩
    let net := netA ++ netC ++ [⟨wA, wC⟩]
    let los := (losA.map fun p => (p.1, p.2 + 1)) ++ (losC.map fun p => (p.1, p.2 + 1)) ++ [(wA, 1 + A.height + C.height)]
    rcases hA with ⟨hgA, hndA, hlosA, hksA, honeA, hpairA⟩
    rcases hC with ⟨hgC, hndC, hlosC, hksC, honeC, hpairC⟩
    have hnotC : ∀ p : Fin n, p.val < off + A.leaves → ∀ c ∈ netC, p ≠ c.lo ∧ p ≠ c.hi := fun p hp c hc =>
      have := hgC c hc; ⟨fun e => by rw [e] at hp; omega, fun e => by rw [e] at hp; omega⟩
    have hnotA : ∀ p : Fin n, off + A.leaves ≤ p.val → ∀ c ∈ netA, p ≠ c.lo ∧ p ≠ c.hi := fun p hp c hc =>
      have := hgA c hc; ⟨fun e => by rw [e] at hp; omega, fun e => by rw [e] at hp; omega⟩
    refine ⟨net, los, ?_, ?_, ?_, ?_, ?_, maxTour_node_pair hle ⟨hgA, hndA, hlosA, hksA, honeA, hpairA⟩ ⟨hgC, hndC, hlosC, hksC, honeC, hpairC⟩⟩
    · intro c hc; simp only [net, List.mem_append, List.mem_singleton] at hc
      rcases hc with (hcA | hcC) | rfl
      · have := hgA c hcA; simp only [BTree.leaves]; omega
      · have := hgC c hcC; simp only [BTree.leaves]; omega
      · dsimp [wA, wC]; simp only [BTree.leaves]; omega
    · have hmA : ((losA.map fun p => (p.1, p.2 + 1)).map Prod.fst) = losA.map Prod.fst := by rw [List.map_map]; rfl
      have hmC : ((losC.map fun p => (p.1, p.2 + 1)).map Prod.fst) = losC.map Prod.fst := by rw [List.map_map]; rfl
      simp only [los, List.map_append, List.map_cons, List.map_nil, hmA, hmC]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hndA, hndC, fun w hwA u hwC heq => ?_⟩, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun w hw u hu heq => ?_⟩
      · rcases List.mem_map.mp hwA with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hwC with ⟨b, hb, rfl⟩
        have := hlosA a ha; have := hlosC b hb; rw [← heq] at this; omega
      · simp only [List.mem_singleton] at hu; subst hu; subst heq
        rcases List.mem_append.mp hw with hwA | hwC
        · rcases List.mem_map.mp hwA with ⟨a, ha, hae⟩; have := hlosA a ha; rw [hae] at this; dsimp [wA] at this; omega
        · rcases List.mem_map.mp hwC with ⟨b, hb, hbe⟩; have := hlosC b hb; rw [hbe] at this; dsimp [wA] at this; omega
    · intro p hp; simp only [los, List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | rfl
      · have := hlosA a ha; simp only [BTree.leaves]; omega
      · have := hlosC b hb; simp only [BTree.leaves]; omega
      · dsimp [wA]; simp only [BTree.leaves]; omega
    · simp only [los, kraftSum_append, kraftSum_map_succ, kraftSum, hksA, hksC, BTree.vvSum]
      have : 2 ^ (1 + A.height + C.height) = 2 * 2 ^ (A.height + C.height) := by
        rw [show 1 + A.height + C.height = (A.height + C.height) + 1 by omega, Nat.pow_succ]; omega
      omega
    · intro x hx1 hx2; simp only [net, runOne_append, cost2_append, BTree.height, BTree.leaves] at hx2 ⊢
      by_cases hxA : x.val < off + A.leaves
      · have ⟨hrA, hcA⟩ := honeA x hx1 hxA; have hrA' : runOne netA x = wA := Fin.ext hrA
        have ⟨hrC, hcC⟩ := runOne_untouched netC (hnotC wA (by dsimp [wA]; omega))
        rw [hrA', hrC, hcC]; simp [runOne, cost2, stepOne, touched2, wC]; omega
      · have ⟨hrA, hcA⟩ := runOne_untouched netA (hnotA x (by omega))
        have ⟨hrC, hcC⟩ := honeC x (by omega) (by omega); have hrC' : runOne netC x = wC := Fin.ext hrC
        rw [hrA, hcA, hrC']; simp [runOne, cost2, stepOne, touched2, wC]; omega

end TwoValue
