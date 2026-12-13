module

/-
  TerminalCapsOuterHelper.lean — Generic filter-distribution lemmas and the
  reusable single-shot Lemma 2 outer-cap theorem `outerStep_sorts`, powering
  all six ends of `outer8` (`25,909`), `outer16` (`59,987`), and `outer32` (`136,347`).
-/

public import BinaryMerge
public import CornerLiftCore
public import GridSort
public import NetAlgebra
public import PeriodicMerge
public import PGateDisjoint
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsOuter

open BinaryMerge CornerLift GridSort NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsAlgebra TerminalCapsCert TerminalCapsRect YoungCornerSort

/-! ### 1. Generic `insertBefore`, `dropTwo`, and `filter` Lemmas -/

theorem insertBefore_mem (a ng : Nat × Nat) :
    ∀ l : List (Nat × Nat), ∀ g ∈ insertBefore a ng l, g = ng ∨ g ∈ l := by
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
    intro g hg; unfold insertBefore at hg
    split at hg
    · rcases List.mem_cons.mp hg with rfl | h2; exact Or.inl rfl; exact Or.inr h2
    · rcases List.mem_cons.mp hg with rfl | h2
      · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
      · rcases ih g h2 with rfl | hr; exact Or.inl rfl; exact Or.inr (List.mem_cons.mpr (Or.inr hr))

theorem insertBefore_length (a ng : Nat × Nat) :
    ∀ l : List (Nat × Nat), a ∈ l → (insertBefore a ng l).length = l.length + 1 := by
  intro l; induction l with
  | nil => intro h; cases h
  | cons hd rest ih =>
    intro ha; unfold insertBefore
    by_cases heq : hd = a
    · subst heq; simp
    · simp only [beq_iff_eq, heq, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hr
      · exact False.elim (heq rfl)
      · rw [ih hr]

theorem insertBefore_filter_ne (a ng : Nat × Nat) (p : Nat × Nat → Bool) (hng : p ng = false) :
    ∀ l : List (Nat × Nat), (insertBefore a ng l).filter p = l.filter p := by
  intro l; induction l with
  | nil => rfl
  | cons hd rest ih =>
    unfold insertBefore; split
    · simp only [List.filter_cons, hng, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.filter_cons]; cases p hd
      · exact ih
      · exact congrArg (hd :: ·) ih

theorem insertBefore_filter_keep (a ng : Nat × Nat) (p : Nat × Nat → Bool) (ha : p a = true) (hng : p ng = true) :
    ∀ l : List (Nat × Nat), (insertBefore a ng l).filter p = insertBefore a ng (l.filter p) := by
  intro l; induction l with
  | nil => rfl
  | cons hd rest ih =>
    unfold insertBefore; by_cases heq : hd = a
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons, hng, ha]
    · simp only [beq_iff_eq, heq, ↓reduceIte, List.filter_cons]
      cases hp : p hd
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih]; cases List.filter p rest <;> simp [insertBefore]
      · simp only [↓reduceIte, ih]; unfold insertBefore; simp [heq]

theorem dropTwo_filter_ne1 (g1 g2 : Nat × Nat) (h1 : g1.1 = 1) (h2 : g2.1 = 1) :
    ∀ l : List (Nat × Nat), (dropTwo g1 g2 l).filter (fun g => decide (g.1 ≠ 1)) = l.filter (fun g => decide (g.1 ≠ 1)) := by
  intro l; induction l with
  | nil => rfl
  | cons hd rest ih =>
    unfold dropTwo at ih ⊢; simp only [List.filter_cons]
    by_cases hne : hd ≠ g1 ∧ hd ≠ g2
    · rw [decide_eq_true hne]; simp only [↓reduceIte, List.filter_cons]
      cases decide (hd.1 ≠ 1)
      · exact ih
      · exact congrArg (hd :: ·) ih
    · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hd1 : hd.1 = 1 := by
        by_cases h : hd = g1
        · rw [h, h1]
        · have : hd = g2 := by
            by_cases h' : hd = g2
            · exact h'
            · exact False.elim (hne ⟨h, h'⟩)
          rw [this, h2]
      simp only [hd1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem dropTwo_filter_comm (g1 g2 : Nat × Nat) (p : Nat × Nat → Bool) :
    ∀ l : List (Nat × Nat), (dropTwo g1 g2 l).filter p = dropTwo g1 g2 (l.filter p) := fun l => by
  unfold dropTwo; rw [List.filter_filter, List.filter_filter]; congr 1; funext g; exact Bool.and_comm _ _

theorem dropTwo_length_unique (g1 g2 : Nat × Nat) (hne : g1 ≠ g2) :
    ∀ l : List (Nat × Nat), l.count g1 = 1 → l.count g2 = 1 → (dropTwo g1 g2 l).length + 2 = l.length := by
  have haux : ∀ l : List (Nat × Nat), (dropTwo g1 g2 l).length + l.count g1 + l.count g2 = l.length := by
    intro l; induction l with
    | nil => simp [dropTwo]
    | cons hd rest ih =>
      unfold dropTwo at ih ⊢; simp only [List.filter_cons, List.count_cons, List.length_cons]
      by_cases h1 : hd = g1
      · subst h1; simp [hne] at ih ⊢; omega
      · by_cases h2 : hd = g2
        · subst h2; simp [Ne.symm hne] at ih ⊢; omega
        · simp [h1, h2] at ih ⊢; omega
  intro l hc1 hc2; have := haux l; omega

theorem filter_relabelNet_mul (m hi : Nat) (hm : 0 < m) (hdiv : m ∣ hi) (net : List (Nat × Nat)) :
    (relabelNet (fun a => m * a) net).filter (fun g => decide (g.2 < hi)) =
      relabelNet (fun a => m * a) (net.filter fun g => decide (g.2 < hi / m)) := by
  rcases hdiv with ⟨q, rfl⟩
  have hq : m * q / m = q := Nat.mul_div_cancel_left q hm
  rw [hq]; unfold relabelNet
  induction net with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, List.filter_cons]
    have hiff : m * g.2 < m * q ↔ g.2 < q :=
      ⟨fun h => Nat.lt_of_mul_lt_mul_left h, fun h => Nat.mul_lt_mul_of_pos_left h hm⟩
    by_cases hlt : g.2 < q
    · simp only [hlt, hiff.mpr hlt, decide_true, ↓reduceIte, List.map_cons, ih]
    · simp only [hlt, show ¬ (m * g.2 < m * q) from fun h => hlt (hiff.mp h), decide_false, Bool.false_eq_true, ↓reduceIte, ih]

theorem filter_reflectNet_dropHigh (N hi : Nat) (net : List (Nat × Nat))
    (hnet : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) :
    (reflectNet N net).filter (fun g => decide (g.2 < hi)) =
      reflectNet N (net.filter fun g => decide (N - hi ≤ g.1)) := by
  unfold reflectNet
  induction net with
  | nil => rfl
  | cons g rest ih =>
    have hg := hnet g (List.mem_cons.mpr (Or.inl rfl))
    have hr := fun e he => hnet e (List.mem_cons.mpr (Or.inr he))
    simp only [List.map_cons, List.filter_cons]
    have hiff : N - 1 - g.1 < hi ↔ N - hi ≤ g.1 := by omega
    by_cases h : N - hi ≤ g.1
    · simp only [h, hiff.mpr h, decide_true, ↓reduceIte, List.map_cons, ih hr]
    · simp only [h, show ¬ (N - 1 - g.1 < hi) from fun h' => h (hiff.mp h'), decide_false, Bool.false_eq_true, ↓reduceIte, ih hr]

/-! ### 2. Skipping No-Op Gates on All-True Wires -/

theorem applyCEs_skip_all_true (P : Nat → Bool) :
    ∀ net : List (Nat × Nat), (∀ g ∈ net, P g.1 = true ∧ P g.2 = true) →
      ∀ v : Nat → Bool, (∀ w, P w = true → v w = true) → YoungCornerSort.applyCEs net v = v := by
  intro net; induction net with
  | nil => intro _ _ _; rfl
  | cons g rest ih =>
    intro hp v hv
    have hg := hp g (List.mem_cons.mpr (Or.inl rfl))
    have hnoop : YoungCornerSort.applyCE g.1 g.2 v = v := by
      funext w; unfold YoungCornerSort.applyCE; split
      · next h => subst h; rw [hv g.1 hg.1, hv g.2 hg.2]; rfl
      · split
        · next h => subst h; rw [hv g.1 hg.1, hv g.2 hg.2]; rfl
        · rfl
    simp only [YoungCornerSort.applyCEs, hnoop]; exact ih (fun e he => hp e (List.mem_cons.mpr (Or.inr he))) v hv

/-! ### 3. Generic Single-Shot Lemma 2 Outer Step (`outerStep_sorts`) -/

theorem outerStep_sorts (d k m hi : Nat) (hk : 2 ≤ k) (_hm : 0 < m) (hkm : m ∣ k)
    (hhi_lo : 32 * k ≤ hi) (hhi_N : hi ≤ 256 * k) (hhi_d : hi ≤ 2 ^ d)
    (copy0 rest cl copy0Hi clHi : List (Nat × Nat))
    (anchor newGate g1 g2 : Nat × Nat)
    (hY : IsYoungMerger (16 * k) 16 (rectCell k) (copy0 ++ rest ++ cl))
    (hng : newGate.1 = 1 ∧ newGate.1 < newGate.2 ∧ newGate.2 < hi ∧ newGate.2 % m = 0)
    (hanc : anchor.1 < anchor.2 ∧ anchor.2 < hi ∧ anchor ∈ copy0)
    (hg12 : g1.1 = 1 ∧ g2.1 = 1 ∧ g1 ≠ g2 ∧ cl.count g1 = 1 ∧ cl.count g2 = 1)
    (hcopy0 : ∀ g ∈ copy0, g.1 < g.2 ∧ g.2 < 256 * k ∧ g.1 % m = 0 ∧ g.2 % m = 0 ∧ 0 < g.1)
    (hrest : ∀ g ∈ rest, g.1 < g.2 ∧ g.2 < 256 * k ∧ g.1 ≠ 1 ∧ g.2 ≠ 1 ∧ (g.2 < hi → g.1 % m ≠ 0 ∧ g.2 % m ≠ 0))
    (hcl : ∀ g ∈ cl, g.1 < g.2 ∧ g.2 < 256 * k ∧ g.2 ≠ 1)
    (hcopy0Hi : copy0.filter (fun g => decide (g.2 < hi)) = copy0Hi)
    (hclHi : cl.filter (fun g => decide (g.2 < hi)) = clHi)
    (hcert : checkOuterPair d hi k (copy0Hi ++ clHi) (insertBefore anchor newGate copy0Hi ++ dropTwo g1 g2 clHi) = true) :
    let outerNet := insertBefore anchor newGate copy0 ++ rest ++ dropTwo g1 g2 cl
    IsYoungMerger (16 * k) 16 (rectCell k) outerNet ∧
    outerNet.length + 1 = (copy0 ++ rest ++ cl).length := by
  let oldNet := copy0 ++ rest ++ cl
  let newNet := insertBefore anchor newGate copy0 ++ rest ++ dropTwo g1 g2 cl
  have h10 : rectCell k 1 0 = 1 := by
    unfold rectCell; rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
  have hnew_wf : ∀ g ∈ newNet, g.1 < g.2 ∧ g.2 < 16 * k * 16 := fun g hg => by
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases insertBefore_mem anchor newGate copy0 g h1 with rfl | hmem
        · exact ⟨hng.2.1, by omega⟩
        · have := hcopy0 g hmem; exact ⟨this.1, by omega⟩
      · have := hrest g h2; exact ⟨this.1, by omega⟩
    · have := hcl g (List.mem_filter.mp h3).1; exact ⟨this.1, by omega⟩
  have hne1_old : ∀ g ∈ oldNet, g.2 ≠ 1 := fun g hg => by
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have := hcopy0 g h1; omega
      · exact (hrest g h2).2.2.2.1
    · exact (hcl g h3).2.2
  have hne1_new : ∀ g ∈ newNet, g.2 ≠ 1 := fun g hg => by
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases insertBefore_mem anchor newGate copy0 g h1 with rfl | hmem; omega; have := hcopy0 g hmem; omega
      · exact (hrest g h2).2.2.2.1
    · exact (hcl g (List.mem_filter.mp h3).1).2.2
  have hfilt_eq : oldNet.filter (fun g => decide (g.1 ≠ 1)) = newNet.filter (fun g => decide (g.1 ≠ 1)) := by
    simp only [oldNet, newNet, List.filter_append]
    rw [insertBefore_filter_ne anchor newGate (fun g => decide (g.1 ≠ 1)) (by simp [hng.1]),
        dropTwo_filter_ne1 g1 g2 hg12.1 hg12.2.1]
  have hrow0_eq : ∀ v : Nat → Bool, IsYoung (16 * k) 16 (rectCell k) v →
      (∀ i j, 1 ≤ i → i < 16 * k → j < 16 → v (rectCell k i j) = true) →
      ∀ w, w < 256 * k → YoungCornerSort.applyCEs newNet v w = YoungCornerSort.applyCEs oldNet v w := by
    intro v hv hrow0 w hw
    rcases row0_young_eq_row0InitWord k (by omega) v hv hrow0 with ⟨c, hcle, hvc⟩
    let v' : Nat → Bool := fun x => if x < hi then Nat.testBit (row0InitWord k x) c else true
    have hv_eq : ∀ x, x < 256 * k → v x = v' x := fun x hx => by
      rw [hvc x hx]; dsimp only [v']
      by_cases hlt : x < hi
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]; rw [testBit_row0InitWord k c x (by omega) hcle]
        have hno : ¬ ∃ j ∈ List.range 16, x = rectCell k 0 j := by
          rintro ⟨j, hj, rfl⟩; unfold rectCell at hlt; simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero] at hlt
          have hcell0 : ∀ j, j < 16 → cell 4 0 j < 32 := by decide
          have := Nat.mul_le_mul_left k (show cell 4 0 j + 1 ≤ 32 by have := hcell0 j (List.mem_range.mp hj); omega)
          rw [Nat.mul_succ, Nat.mul_comm k 32] at this; omega
        simp only [hno, ↓reduceIte]
    have hv'_hi : ∀ x, hi ≤ x → v' x = true := fun x hx => by simp [v', show ¬ (x < hi) by omega]
    have hold_lt : ∀ g ∈ oldNet, g.1 < g.2 := fun g hg => (hY.1 g hg).1
    have hnew_lt : ∀ g ∈ newNet, g.1 < g.2 := fun g hg => (hnew_wf g hg).1
    rw [YoungCornerSort.applyCEs_congr (256 * k) newNet v v' (fun g hg => by have := hnew_wf g hg; omega) hv_eq w hw,
        YoungCornerSort.applyCEs_congr (256 * k) oldNet v v' (fun g hg => by have := hY.1 g hg; omega) hv_eq w hw]
    by_cases hw_hi : w < hi
    · rw [(applyCEs_dropHigh hi newNet hnew_lt v' hv'_hi).2, (applyCEs_dropHigh hi oldNet hold_lt v' hv'_hi).2]
      have hdrop_old : oldNet.filter (fun g => decide (g.2 < hi)) = copy0Hi ++ rest.filter (fun g => decide (g.2 < hi)) ++ clHi := by
        simp only [oldNet, List.filter_append, hcopy0Hi, hclHi]
      have hdrop_new : newNet.filter (fun g => decide (g.2 < hi)) =
          insertBefore anchor newGate copy0Hi ++ rest.filter (fun g => decide (g.2 < hi)) ++ dropTwo g1 g2 clHi := by
        simp only [newNet, List.filter_append, hclHi,
          insertBefore_filter_keep anchor newGate (fun g => decide (g.2 < hi)) (decide_eq_true hanc.2.1) (decide_eq_true hng.2.2.1),
          dropTwo_filter_comm, hcopy0Hi]
      rw [hdrop_old, hdrop_new]; simp only [YoungCornerSort.applyCEs_append]
      let P : Nat → Bool := fun x => decide (x % m ≠ 0 ∧ x ≠ 1)
      have hv'_P : ∀ x, P x = true → v' x = true := fun x hx => by
        have hpx := of_decide_eq_true hx; dsimp only [v']
        by_cases hlt : x < hi
        · simp only [hlt, ↓reduceIte]; rw [testBit_row0InitWord k c x (by omega) hcle]
          have hno : ¬ ∃ j ∈ List.range 16, x = rectCell k 0 j := by
            rintro ⟨j, _, rfl⟩; unfold rectCell at hpx; simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero] at hpx
            rcases hkm with ⟨q, rfl⟩; rw [Nat.mul_assoc, Nat.mul_mod_right] at hpx; exact hpx.1 rfl
          simp only [hno, ↓reduceIte]
        · simp [hlt]
      have hpres : ∀ net : List (Nat × Nat), (∀ g ∈ net, P g.1 = false ∧ P g.2 = false) →
          ∀ u : Nat → Bool, (∀ x, P x = true → u x = true) → ∀ x, P x = true → YoungCornerSort.applyCEs net u x = true := by
        intro net; induction net with
        | nil => intro _ u hu x hx; exact hu x hx
        | cons g rest ih =>
          intro hP u hu x hx
          have hg := hP g (List.mem_cons.mpr (Or.inl rfl))
          exact ih (fun e he => hP e (List.mem_cons.mpr (Or.inr he))) (YoungCornerSort.applyCE g.1 g.2 u)
            (fun y hy => by
              unfold YoungCornerSort.applyCE
              have hne1 : y ≠ g.1 := fun h => by rw [← h, hy] at hg; cases hg.1
              have hne2 : y ≠ g.2 := fun h => by rw [← h, hy] at hg; cases hg.2
              simp [hne1, hne2, hu y hy]) x hx
      have hrest_P : ∀ g ∈ rest.filter (fun g => decide (g.2 < hi)), P g.1 = true ∧ P g.2 = true := fun g hg => by
        have hm1 := (List.mem_filter.mp hg).1; have hlt := of_decide_eq_true (List.mem_filter.mp hg).2
        have hr := hrest g hm1; have hmod := hr.2.2.2.2 hlt
        exact ⟨decide_eq_true ⟨hmod.1, hr.2.2.1⟩, decide_eq_true ⟨hmod.2, hr.2.2.2.1⟩⟩
      have hcopy0Hi_P : ∀ g ∈ copy0Hi, P g.1 = false ∧ P g.2 = false := fun g hg => by
        rw [← hcopy0Hi] at hg; have hc := hcopy0 g (List.mem_filter.mp hg).1
        exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
      have hcopy0New_P : ∀ g ∈ insertBefore anchor newGate copy0Hi, P g.1 = false ∧ P g.2 = false := fun g hg => by
        rcases insertBefore_mem anchor newGate copy0Hi g hg with rfl | hmem
        · exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
        · exact hcopy0Hi_P g hmem
      rw [applyCEs_skip_all_true P _ hrest_P _ (hpres _ hcopy0Hi_P v' hv'_P),
          applyCEs_skip_all_true P _ hrest_P _ (hpres _ hcopy0New_P v' hv'_P),
          ← YoungCornerSort.applyCEs_append, ← YoungCornerSort.applyCEs_append]
      exact checkOuterPair_sound d hi k (copy0Hi ++ clHi) (insertBefore anchor newGate copy0Hi ++ dropTwo g1 g2 clHi)
        hhi_d hcert
        (fun g hg => by rcases List.mem_append.mp hg with h1 | h2
                        · rw [← hcopy0Hi] at h1; exact ⟨(hcopy0 g (List.mem_filter.mp h1).1).1, of_decide_eq_true (List.mem_filter.mp h1).2⟩
                        · rw [← hclHi] at h2; exact ⟨(hcl g (List.mem_filter.mp h2).1).1, of_decide_eq_true (List.mem_filter.mp h2).2⟩)
        (fun g hg => by rcases List.mem_append.mp hg with h1 | h2
                        · rcases insertBefore_mem anchor newGate copy0Hi g h1 with rfl | hmem; exact ⟨hng.2.1, hng.2.2.1⟩
                          rw [← hcopy0Hi] at hmem; exact ⟨(hcopy0 g (List.mem_filter.mp hmem).1).1, of_decide_eq_true (List.mem_filter.mp hmem).2⟩
                        · have h2' := (List.mem_filter.mp h2).1; rw [← hclHi] at h2'
                          exact ⟨(hcl g (List.mem_filter.mp h2').1).1, of_decide_eq_true (List.mem_filter.mp h2').2⟩)
        c w hw_hi
    · rw [(applyCEs_dropHigh hi newNet hnew_lt v' hv'_hi).1 w (by omega),
          (applyCEs_dropHigh hi oldNet hold_lt v' hv'_hi).1 w (by omega)]
  have hmain := lemma2_second_row_min (16 * k) 16 (256 * k) (rectCell k) h10 (by omega) (by omega)
    oldNet newNet hne1_old hne1_new hfilt_eq hrow0_eq
  refine ⟨⟨hnew_wf, fun v hv i j hij hj hi_t => ?_⟩, ?_⟩
  · have hN : 16 * k * 16 = 256 * k := by omega
    rw [hN] at hj
    rw [hmain v hv i (by omega)] at hi_t; rw [hmain v hv j hj]
    have hs := hY.2 v hv; rw [hN] at hs; exact hs i j hij hj hi_t
  · simp only [List.length_append]
    have h1 := insertBefore_length anchor newGate copy0 hanc.2.2
    have h2 := dropTwo_length_unique g1 g2 hg12.2.2.1 cl hg12.2.2.2.1 hg12.2.2.2.2
    omega

end TerminalCapsOuter
