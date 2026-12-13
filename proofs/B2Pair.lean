module

public import PeriodicMerge
public import YoungCornerSort
public import PGateDisjoint

/-!
# Exact `B_2` Preimage Criterion (`b2_pair_iff`)

Pure-core Lean 4.35 characterization of preimages of a sorted word under `B_2 = f4_2`
when one slice is fixed to a sorted partner with `j ± 2` zeros (`j` even).
-/

@[expose] public section

namespace B2Pair

open PeriodicMerge
open PGateDisjoint

def IsNearSorted (N j : Nat) (v : Nat → Bool) : Prop :=
  (∀ w, w < N → v w = decide (j ≤ w)) ∨
  (0 < j ∧ j < N ∧ ∀ w, w < N →
    v w = if w = j - 1 then true else if w = j then false else decide (j ≤ w))

def interleave2 (v0 v1 : Nat → Bool) (w : Nat) : Bool :=
  if (w / 4) % 2 = 0 then v0 (4 * (w / 8) + w % 4) else v1 (4 * (w / 8) + w % 4)

theorem applyPGate_2_2 (M : Nat) (v : Nat → Bool) (w : Nat) :
    applyPGate 4 M { u := 2, s := 2 } v w =
      if w % 4 = 2 ∧ w + 2 < 4 * M then v w && v (w + 2)
      else if w % 4 = 0 ∧ 2 ≤ w ∧ w < 4 * M then v (w - 2) || v w else v w := by
  simpa using applyPGate_disjoint 4 M (by omega) { u := 2, s := 2 } ⟨by decide, by decide⟩ (by decide) v w

theorem applyPGate_3_2 (M : Nat) (v : Nat → Bool) (w : Nat) :
    applyPGate 4 M { u := 3, s := 2 } v w =
      if w % 4 = 3 ∧ w + 2 < 4 * M then v w && v (w + 2)
      else if w % 4 = 1 ∧ 2 ≤ w ∧ w < 4 * M then v (w - 2) || v w else v w := by
  simpa using applyPGate_disjoint 4 M (by omega) { u := 3, s := 2 } ⟨by decide, by decide⟩ (by decide) v w

theorem applyPGate_1_1 (M : Nat) (v : Nat → Bool) (w : Nat) :
    applyPGate 4 M { u := 1, s := 1 } v w =
      if w % 4 = 1 ∧ w + 1 < 4 * M then v w && v (w + 1)
      else if w % 4 = 2 ∧ 1 ≤ w ∧ w < 4 * M then v (w - 1) || v w else v w := by
  simpa using applyPGate_disjoint 4 M (by omega) { u := 1, s := 1 } ⟨by decide, by decide⟩ (by decide) v w

theorem applyPGate_3_1 (M : Nat) (v : Nat → Bool) (w : Nat) :
    applyPGate 4 M { u := 3, s := 1 } v w =
      if w % 4 = 3 ∧ w + 1 < 4 * M then v w && v (w + 1)
      else if w % 4 = 0 ∧ 1 ≤ w ∧ w < 4 * M then v (w - 1) || v w else v w := by
  simpa using applyPGate_disjoint 4 M (by omega) { u := 3, s := 1 } ⟨by decide, by decide⟩ (by decide) v w

theorem applyPNet_f4_2 (M : Nat) (v : Nat → Bool) :
    applyPNet 4 M f4_2 v =
      applyPGate 4 M { u := 3, s := 1 }
        (applyPGate 4 M { u := 1, s := 1 }
          (applyPGate 4 M { u := 3, s := 2 }
            (applyPGate 4 M { u := 2, s := 2 } v))) := by
  unfold applyPNet f4_2 instantiate applyPGate
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, PeriodicMerge.applyCEs_append]

private theorem b2_step_forward (M k : Nat) (hk : 1 ≤ k) (hkhi : 4 * k + 4 < 4 * M)
    (orient : Bool) (v : Nat → Bool)
    (hv : ∀ w, w < 4 * M → v w =
      if orient then
        if w = 4 * k + 1 then true else if w = 4 * k + 2 then false else decide (4 * k + 2 ≤ w)
      else
        if w = 4 * k - 1 then true else if w = 4 * k + 4 then false else decide (4 * k + 2 ≤ w)) :
    ∀ w, w < 4 * M → applyPNet 4 M f4_2 v w = decide (4 * k + 2 ≤ w) := by
  let v1 := applyPGate 4 M { u := 2, s := 2 } v
  let v2 := applyPGate 4 M { u := 3, s := 2 } v1
  let v3 := applyPGate 4 M { u := 1, s := 1 } v2
  let v4 := applyPGate 4 M { u := 3, s := 1 } v3
  have h1 : ∀ w, w < 4 * M → v1 w =
      if orient then if w = 4 * k + 1 then true else if w = 4 * k + 2 then false else decide (4 * k + 2 ≤ w)
      else if w = 4 * k - 1 then true else if w = 4 * k + 2 then false else decide (4 * k + 2 ≤ w) := by
    intro w hw; change applyPGate 4 M { u := 2, s := 2 } v w = _; rw [applyPGate_2_2]
    split
    · next h => rw [hv w hw, hv (w + 2) h.2]; cases orient <;> grind
    · split
      · next h => rw [hv (w - 2) (by omega), hv w hw]; cases orient <;> grind
      · rw [hv w hw]; cases orient <;> grind
  have h2 : ∀ w, w < 4 * M → v2 w =
      if w = 4 * k + 1 then true else if w = 4 * k + 2 then false else decide (4 * k + 2 ≤ w) := by
    intro w hw; change applyPGate 4 M { u := 3, s := 2 } v1 w = _; rw [applyPGate_3_2]
    split
    · next h => rw [h1 w hw, h1 (w + 2) h.2]; cases orient <;> grind
    · split
      · next h => rw [h1 (w - 2) (by omega), h1 w hw]; cases orient <;> grind
      · rw [h1 w hw]; cases orient <;> grind
  have h3 : ∀ w, w < 4 * M → v3 w = decide (4 * k + 2 ≤ w) := by
    intro w hw; change applyPGate 4 M { u := 1, s := 1 } v2 w = _; rw [applyPGate_1_1]
    split
    · next h => rw [h2 w hw, h2 (w + 1) h.2]; grind
    · split
      · next h => rw [h2 (w - 1) (by omega), h2 w hw]; grind
      · rw [h2 w hw]; grind
  intro w hw
  rw [applyPNet_f4_2]; change applyPGate 4 M { u := 3, s := 1 } v3 w = _; rw [applyPGate_3_1]
  split
  · next h => rw [h3 w hw, h3 (w + 1) h.2]; grind
  · split
    · next h => rw [h3 (w - 1) (by omega), h3 w hw]; grind
    · exact h3 w hw

private theorem b2_backward_preimage (M k : Nat) (hk : 1 ≤ k) (hkhi : 4 * k + 4 < 4 * M)
    (v : Nat → Bool) (hsort : ∀ w, w < 4 * M → applyPNet 4 M f4_2 v w = decide (4 * k + 2 ≤ w)) :
    (∀ w, w < 4 * M → v w = decide (4 * k + 2 ≤ w)) ∨
    ((∀ w, w < 4 * M → w ≠ 4 * k - 1 → w ≠ 4 * k + 1 → w ≠ 4 * k + 2 → w ≠ 4 * k + 4 →
        v w = decide (4 * k + 2 ≤ w)) ∧
     ((v (4 * k - 1) = false ∧ v (4 * k + 1) = true) ∨ (v (4 * k - 1) = true ∧ v (4 * k + 1) = false)) ∧
     ((v (4 * k + 2) = false ∧ v (4 * k + 4) = true) ∨ (v (4 * k + 2) = true ∧ v (4 * k + 4) = false))) := by
  let v1 := applyPGate 4 M { u := 2, s := 2 } v
  let v2 := applyPGate 4 M { u := 3, s := 2 } v1
  let v3 := applyPGate 4 M { u := 1, s := 1 } v2
  have hv4 : ∀ w, w < 4 * M → applyPGate 4 M { u := 3, s := 1 } v3 w = decide (4 * k + 2 ≤ w) := fun w hw => by
    have := hsort w hw; rwa [applyPNet_f4_2] at this
  have hv3 : ∀ w, w < 4 * M → v3 w = decide (4 * k + 2 ≤ w) := fun w hw =>
    invert_disjoint_pgate M { u := 3, s := 1 } ⟨by decide, by decide⟩ (by decide) v3 (fun z => decide (4 * k + 2 ≤ z)) w hw (hv4 w hw)
      (fun hm hl => (hv4 (w + 1) hl).trans (decide_eq_decide.mpr (by dsimp at hm; omega)))
      (fun hm hs => (hv4 (w - 1) (by dsimp at hs; omega)).trans (decide_eq_decide.mpr (by dsimp at hm hs; omega)))
  have hv2_out : ∀ w, w < 4 * M → w ≠ 4 * k + 1 → w ≠ 4 * k + 2 → v2 w = decide (4 * k + 2 ≤ w) :=
    fun w hw h1 h2 => invert_disjoint_pgate M { u := 1, s := 1 } ⟨by decide, by decide⟩ (by decide) v2 (fun z => decide (4 * k + 2 ≤ z)) w hw (hv3 w hw)
      (fun hm hl => (hv3 (w + 1) hl).trans (decide_eq_decide.mpr (by dsimp at hm; omega)))
      (fun hm hs => (hv3 (w - 1) (by dsimp at hs; omega)).trans (decide_eq_decide.mpr (by dsimp at hm hs; omega)))
  have hv2_mid : (v2 (4 * k + 1) = false ∧ v2 (4 * k + 2) = true) ∨ (v2 (4 * k + 1) = true ∧ v2 (4 * k + 2) = false) := by
    have ha := hv3 (4 * k + 1) (by omega); have hb := hv3 (4 * k + 2) (by omega)
    change applyPGate 4 M { u := 1, s := 1 } v2 (4 * k + 1) = _ at ha
    change applyPGate 4 M { u := 1, s := 1 } v2 (4 * k + 2) = _ at hb
    rw [applyPGate_1_1] at ha hb; grind
  rcases hv2_mid with ⟨hmF, hmT⟩ | ⟨hmT, hmF⟩
  · left
    have hv2 : ∀ w, w < 4 * M → v2 w = decide (4 * k + 2 ≤ w) := fun w hw => by
      by_cases h1 : w = 4 * k + 1; · subst h1; simp [hmF]
      · by_cases h2 : w = 4 * k + 2; · subst h2; simp [hmT]
        · exact hv2_out w hw h1 h2
    have hv1 : ∀ w, w < 4 * M → v1 w = decide (4 * k + 2 ≤ w) := fun w hw =>
      invert_disjoint_pgate M { u := 3, s := 2 } ⟨by decide, by decide⟩ (by decide) v1 (fun z => decide (4 * k + 2 ≤ z)) w hw (hv2 w hw)
        (fun hm hl => (hv2 (w + 2) hl).trans (decide_eq_decide.mpr (by dsimp at hm; omega)))
        (fun hm hs => (hv2 (w - 2) (by dsimp at hs; omega)).trans (decide_eq_decide.mpr (by dsimp at hm hs; omega)))
    exact fun w hw => invert_disjoint_pgate M { u := 2, s := 2 } ⟨by decide, by decide⟩ (by decide) v (fun z => decide (4 * k + 2 ≤ z)) w hw (hv1 w hw)
      (fun hm hl => (hv1 (w + 2) hl).trans (decide_eq_decide.mpr (by dsimp at hm; omega)))
      (fun hm hs => (hv1 (w - 2) (by dsimp at hs; omega)).trans (decide_eq_decide.mpr (by dsimp at hm hs; omega)))
  · right
    have hv1_out : ∀ w, w < 4 * M → w ≠ 4 * k - 1 → w ≠ 4 * k + 1 → w ≠ 4 * k + 2 → v1 w = decide (4 * k + 2 ≤ w) :=
      fun w hw ha hb hc => invert_disjoint_pgate M { u := 3, s := 2 } ⟨by decide, by decide⟩ (by decide) v1 (fun z => decide (4 * k + 2 ≤ z)) w hw
        (hv2_out w hw hb hc)
        (fun hm hl => (hv2_out (w + 2) hl (by dsimp at hm; omega) (by dsimp at hm; omega)).trans (decide_eq_decide.mpr (by dsimp at hm; omega)))
        (fun hm hs => (hv2_out (w - 2) (by dsimp at hs; omega) (by dsimp at hm hs; omega) (by dsimp at hm hs; omega)).trans (decide_eq_decide.mpr (by dsimp at hm hs; omega)))
    have hv1_2 : v1 (4 * k + 2) = false := by
      have := hmF; change applyPGate 4 M { u := 3, s := 2 } v1 (4 * k + 2) = false at this
      rw [applyPGate_3_2] at this; grind
    have hv1_p2 : (v1 (4 * k - 1) = false ∧ v1 (4 * k + 1) = true) ∨ (v1 (4 * k - 1) = true ∧ v1 (4 * k + 1) = false) := by
      have ha := hv2_out (4 * k - 1) (by omega) (by omega) (by omega); have hb := hmT
      change applyPGate 4 M { u := 3, s := 2 } v1 (4 * k - 1) = _ at ha
      change applyPGate 4 M { u := 3, s := 2 } v1 (4 * k + 1) = _ at hb
      rw [applyPGate_3_2] at ha hb; grind
    have hv_m1 : v (4 * k - 1) = v1 (4 * k - 1) := by
      change v (4 * k - 1) = applyPGate 4 M { u := 2, s := 2 } v (4 * k - 1); rw [applyPGate_2_2]; grind
    have hv_p1 : v (4 * k + 1) = v1 (4 * k + 1) := by
      change v (4 * k + 1) = applyPGate 4 M { u := 2, s := 2 } v (4 * k + 1); rw [applyPGate_2_2]; grind
    refine ⟨fun w hw ha hb hc hd => invert_disjoint_pgate M { u := 2, s := 2 } ⟨by decide, by decide⟩ (by decide) v (fun z => decide (4 * k + 2 ≤ z)) w hw
        (hv1_out w hw ha hb hc)
        (fun hm hl => (hv1_out (w + 2) hl (by dsimp at hm; omega) (by dsimp at hm; omega) (by dsimp at hm; omega)).trans (decide_eq_decide.mpr (by dsimp at hm; omega)))
        (fun hm hs => (hv1_out (w - 2) (by dsimp at hs; omega) (by dsimp at hm hs; omega) (by dsimp at hm hs; omega) (by dsimp at hm hs; omega)).trans (decide_eq_decide.mpr (by dsimp at hm hs; omega))),
      by rw [hv_m1, hv_p1]; exact hv1_p2, ?_⟩
    have ha := hv1_2; have hb := hv1_out (4 * k + 4) (by omega) (by omega) (by omega) (by omega)
    change applyPGate 4 M { u := 2, s := 2 } v (4 * k + 2) = _ at ha
    change applyPGate 4 M { u := 2, s := 2 } v (4 * k + 4) = _ at hb
    rw [applyPGate_2_2] at ha hb; grind

private theorem b2_sorted_fixed (M Z : Nat) (v : Nat → Bool)
    (hv : ∀ w, w < 4 * M → v w = decide (Z ≤ w)) :
    ∀ w, w < 4 * M → applyPNet 4 M f4_2 v w = decide (Z ≤ w) := by
  have hfix : ∀ (gt : PGate), gt.WellFormed 4 → gt.u ≠ (gt.u + gt.s) % 4 →
      ∀ u', (∀ w, w < 4 * M → u' w = decide (Z ≤ w)) →
      ∀ w, w < 4 * M → applyPGate 4 M gt u' w = decide (Z ≤ w) := by
    intro gt hgt hdisj u' hu' w hw
    rw [applyPGate_disjoint 4 M (by omega) gt hgt hdisj u' w]
    split
    · next h => rw [hu' w hw, hu' (w + gt.s) h.2]; have := hgt.2; grind
    · split
      · next h => rw [hu' (w - gt.s) (by omega), hu' w hw]; have := hgt.2; grind
      · exact hu' w hw
  have h1 := hfix { u := 2, s := 2 } ⟨by decide, by decide⟩ (by decide) v hv
  have h2 := hfix { u := 3, s := 2 } ⟨by decide, by decide⟩ (by decide) _ h1
  have h3 := hfix { u := 1, s := 1 } ⟨by decide, by decide⟩ (by decide) _ h2
  have h4 := hfix { u := 3, s := 1 } ⟨by decide, by decide⟩ (by decide) _ h3
  intro w hw; rw [applyPNet_f4_2]; exact h4 w hw

private theorem b2_pair_core (L k : Nat) (hk : 1 ≤ k) (hkhi : 4 * k + 4 < 8 * L)
    (bad : Bool) (j jp : Nat) (hjk : j + jp = 4 * k + 2)
    (hdiff : if bad then jp = j + 2 else j = jp + 2) (u : Nat → Bool) :
    let v := if bad then interleave2 (fun x => decide (jp ≤ x)) u else interleave2 u (fun x => decide (jp ≤ x))
    (∀ w, w < 8 * L → applyPNet 4 (2 * L) f4_2 v w = decide (4 * k + 2 ≤ w)) ↔
    IsNearSorted (4 * L) j u := by
  cases bad
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
    have hwx : ∀ x, interleave2 u (fun y => decide (jp ≤ y)) (8 * (x / 4) + x % 4) = u x := fun x => by
      unfold interleave2; grind
    constructor
    · intro hsort
      rcases b2_backward_preimage (2 * L) k hk (by omega) _ (fun w hw => hsort w (by omega)) with hall | ⟨hout, hp1, hp2⟩
      · left; intro x hx; rw [← hwx x, hall _ (by omega)]; grind
      · right; refine ⟨by omega, by omega, fun x hx => ?_⟩; rw [← hwx x]
        by_cases hk0 : k % 2 = 0
        · have hpm1 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k - 1) = false := by unfold interleave2; grind
          have hpp4 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k + 4) = true := by unfold interleave2; grind
          have hvp1 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k + 1) = true := by grind
          have hvp2 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k + 2) = false := by grind
          have h := hout (8 * (x / 4) + x % 4) (by omega); grind
        · have hpp1 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k + 1) = false := by unfold interleave2; grind
          have hpp2 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k + 2) = true := by unfold interleave2; grind
          have hvm1 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k - 1) = true := by grind
          have hvp4 : interleave2 u (fun y => decide (jp ≤ y)) (4 * k + 4) = false := by grind
          have h := hout (8 * (x / 4) + x % 4) (by omega); grind
    · rintro (hsorted | ⟨_, _, htrans⟩)
      · refine fun w hw => b2_sorted_fixed (2 * L) (4 * k + 2) _ (fun x hx => ?_) w (by omega)
        unfold interleave2; have := hsorted (4 * (x / 8) + x % 4) (by omega); grind
      · refine fun w hw => b2_step_forward (2 * L) k hk (by omega) (decide (k % 2 = 0)) _ (fun x hx => ?_) w (by omega)
        unfold interleave2; by_cases hr : (x / 4) % 2 = 0
        · simp only [hr, ↓reduceIte]; rw [htrans _ (by omega)]
          by_cases hk0 : k % 2 = 0 <;> simp only [hk0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
            (split <;> split <;> (try split) <;> (try split) <;> (try rw [decide_eq_decide]) <;> first | rfl | omega)
        · simp only [hr, ↓reduceIte]
          by_cases hk0 : k % 2 = 0 <;> simp only [hk0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
            (split <;> (try split) <;> (try rw [decide_eq_decide]) <;> first | rfl | omega)
  · simp only [↓reduceIte] at hdiff ⊢
    have hwx : ∀ x, interleave2 (fun y => decide (jp ≤ y)) u (8 * (x / 4) + 4 + x % 4) = u x := fun x => by
      unfold interleave2; grind
    constructor
    · intro hsort
      rcases b2_backward_preimage (2 * L) k hk (by omega) _ (fun w hw => hsort w (by omega)) with hall | ⟨hout, hp1, hp2⟩
      · left; intro x hx; rw [← hwx x, hall _ (by omega)]; grind
      · right; refine ⟨by omega, by omega, fun x hx => ?_⟩; rw [← hwx x]
        by_cases hk1 : k % 2 = 1
        · have hpm1 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k - 1) = false := by unfold interleave2; grind
          have hpp4 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k + 4) = true := by unfold interleave2; grind
          have hvp1 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k + 1) = true := by grind
          have hvp2 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k + 2) = false := by grind
          have h := hout (8 * (x / 4) + 4 + x % 4) (by omega); grind
        · have hpp1 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k + 1) = false := by unfold interleave2; grind
          have hpp2 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k + 2) = true := by unfold interleave2; grind
          have hvm1 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k - 1) = true := by grind
          have hvp4 : interleave2 (fun y => decide (jp ≤ y)) u (4 * k + 4) = false := by grind
          have h := hout (8 * (x / 4) + 4 + x % 4) (by omega); grind
    · rintro (hsorted | ⟨_, _, htrans⟩)
      · refine fun w hw => b2_sorted_fixed (2 * L) (4 * k + 2) _ (fun x hx => ?_) w (by omega)
        unfold interleave2; have := hsorted (4 * (x / 8) + x % 4) (by omega); grind
      · refine fun w hw => b2_step_forward (2 * L) k hk (by omega) (decide (k % 2 = 1)) _ (fun x hx => ?_) w (by omega)
        unfold interleave2; by_cases hr : (x / 4) % 2 = 0
        · simp only [hr, ↓reduceIte]
          by_cases hk1 : k % 2 = 1 <;> simp only [hk1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
            (split <;> (try split) <;> (try rw [decide_eq_decide]) <;> first | rfl | omega)
        · simp only [hr, ↓reduceIte]; rw [htrans _ (by omega)]
          by_cases hk1 : k % 2 = 1 <;> simp only [hk1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
            (split <;> split <;> (try split) <;> (try split) <;> (try rw [decide_eq_decide]) <;> first | rfl | omega)

/-- **Exact `B_2` Preimage Criterion (`b2_pair_iff`):** -/
theorem b2_pair_iff (L j : Nat) (_hL : 3 ≤ L) (heven : j % 2 = 0)
    (hjlo : 4 ≤ j) (hjhi : j + 4 ≤ 4 * L) (bad : Bool) (u : Nat → Bool) :
    let jp := if bad then j + 2 else j - 2
    let v := if bad then interleave2 (fun x => decide (jp ≤ x)) u else interleave2 u (fun x => decide (jp ≤ x))
    (∀ w, w < 8 * L → applyPNet 4 (2 * L) f4_2 v w = decide (j + jp ≤ w)) ↔
    IsNearSorted (4 * L) j u := by
  cases bad
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := b2_pair_core L ((2 * j - 4) / 4) (by omega) (by omega) false j (j - 2) (by omega) (by simp; omega) u
    simpa [show 4 * ((2 * j - 4) / 4) + 2 = j + (j - 2) by omega] using h
  · simp only [↓reduceIte]
    have h := b2_pair_core L ((2 * j) / 4) (by omega) (by omega) true j (j + 2) (by omega) (by simp) u
    simpa [show 4 * (2 * j / 4) + 2 = j + (j + 2) by omega] using h

end B2Pair
