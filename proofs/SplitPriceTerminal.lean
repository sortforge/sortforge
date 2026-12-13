module

public import SplitPriceRules

/-!
# `SplitPriceTerminal`: Terminal Completion and `≤ 2` Unresolved Wires Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves that the terminal completion `terminalBit` is admissible and monotone,
and that every non-pool wire at the end of a sorting network sits at position
`0` or `n - 1` (0-1-principle `CanCarryMax` / `CanCarryMin`), yielding the
O(1) terminal credit/unbooked bound `≤ 74`.
-/

@[expose] public section

namespace SplitPriceRules

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore

def terminalBit {n S : Nat} (st : Fin n → WireState n S) (w : Fin n) : Obs S :=
  match st w with
  | .Pool b => b
  | .A g | .Abar g => g
  | .H1 s | .H1p s | .H2 s | .L1 s | .L1p s | .L2 s => fairBit s
  | .F | .Pl _ | .Pu _ => fun _ => false

theorem terminalBit_admissible {n S : Nat} {k : Nat} {st : Fin n → WireState n S}
    (hval : StateValid k st) (ω : Fin S → Fin 1000) :
    Admissible st ω (fun w => terminalBit st w ω) := by
  intro w; unfold WireAdmissible
  cases hw : st w with
  | F => trivial
  | Pl p =>
    dsimp only; unfold terminalBit; rw [hw, (hval.pair_l w p hw).2]; intro h; cases h
  | Pu p =>
    dsimp only; unfold terminalBit; rw [hw, (hval.pair_u w p hw).2]; intro h; cases h
  | H1 _ | H1p _ | H2 _ | L1 _ | L1p _ | L2 _ | A _ | Abar _ =>
    dsimp only; unfold terminalBit; rw [hw]; exact id
  | Pool _ =>
    dsimp only; unfold terminalBit; rw [hw]

theorem terminalBit_mono {n S : Nat} {k : Nat} {st : Fin n → WireState n S}
    (hval : StateValid k st) (w : Fin n) : MonoObs (terminalBit st w) := by
  have ho := hval.obs_ok w; unfold terminalBit
  cases hw : st w with
  | F | Pl _ | Pu _ => exact monoObs_const false
  | H1 s | H1p s | H2 s | L1 s | L1p s | L2 s => exact monoObs_fairBit s
  | A g | Abar g | Pool g => rw [hw] at ho; exact ho.1

def CanCarryMax {n : Nat} (net : Net n) (w : Fin n) : Prop :=
  ∃ x : Fin n → Bool, countOnes x = 1 ∧ applyNet net x w = true

def CanCarryMin {n : Nat} (net : Net n) (w : Fin n) : Prop :=
  ∃ x : Fin n → Bool, countOnes x = n - 1 ∧ applyNet net x w = false

def ExtremeInv {n S : Nat} (net : Net n) (st : Fin n → WireState n S) : Prop :=
  ∀ w : Fin n, match st w with
    | .F => CanCarryMax net w ∧ CanCarryMin net w
    | .Pu _ | .H1 _ | .H1p _ | .H2 _ | .A _ => CanCarryMax net w
    | .Pl _ | .L1 _ | .L1p _ | .L2 _ | .Abar _ => CanCarryMin net w
    | .Pool _ => True

theorem applyNet_append {n : Nat} (net1 net2 : Net n) (x : Fin n → Bool) :
    applyNet (net1 ++ net2) x = applyNet net2 (applyNet net1 x) := by
  induction net1 generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyBool x)

theorem collisions_append {n : Nat} (net1 net2 : Net n) (x : Fin n → Bool) :
    collisions (net1 ++ net2) x = collisions net1 x + collisions net2 (applyNet net1 x) := by
  induction net1 generalizing x with
  | nil => simp [collisions, applyNet]
  | cons c cs ih => simp only [List.cons_append, collisions, applyNet, ih]; omega

theorem canCarryMax_step_hi {n : Nat} {net : Net n} {c : CE n}
    (h : CanCarryMax net c.lo ∨ CanCarryMax net c.hi) : CanCarryMax (net ++ [c]) c.hi := by
  rcases h with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · refine ⟨x, h1, ?_⟩; rw [applyNet_append]; simp only [applyNet, CE.applyBool]
    by_cases heq : c.hi = c.lo
    · simp [heq, h2]
    · simp [heq, h2]
  · refine ⟨x, h1, ?_⟩; rw [applyNet_append]; simp only [applyNet, CE.applyBool]
    by_cases heq : c.hi = c.lo
    · rw [heq] at h2; simp [heq, h2]
    · simp [heq, h2]

theorem canCarryMin_step_lo {n : Nat} {net : Net n} {c : CE n}
    (h : CanCarryMin net c.lo ∨ CanCarryMin net c.hi) : CanCarryMin (net ++ [c]) c.lo := by
  rcases h with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · refine ⟨x, h1, ?_⟩; rw [applyNet_append]; simp [applyNet, CE.applyBool, h2]
  · refine ⟨x, h1, ?_⟩; rw [applyNet_append]; simp [applyNet, CE.applyBool, h2]

theorem canCarry_step_other {n : Nat} {net : Net n} {c : CE n} {w : Fin n}
    (h1 : w ≠ c.lo) (h2 : w ≠ c.hi) :
    (CanCarryMax net w → CanCarryMax (net ++ [c]) w) ∧
    (CanCarryMin net w → CanCarryMin (net ++ [c]) w) := by
  refine ⟨fun ⟨x, hc, hv⟩ => ⟨x, hc, ?_⟩, fun ⟨x, hc, hv⟩ => ⟨x, hc, ?_⟩⟩
  · rw [applyNet_append]; simp [applyNet, CE.applyBool, h1, h2, hv]
  · rw [applyNet_append]; simp [applyNet, CE.applyBool, h1, h2, hv]

private theorem countOnes_eq_one_at {n : Nat} (w : Fin n) :
    countOnes (fun i : Fin n => decide (i = w)) = 1 := by
  have h1 : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun i acc => (if decide (i = w) then 1 else 0) + acc) 0 = if w ∈ l then 1 else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
      by_cases h : a = w
      · subst h; simp [hnd.1]
      · simp [h, Ne.symm h]
  unfold countOnes; rw [h1 _ (List.nodup_finRange n)]; simp [List.mem_finRange]

private theorem countOnes_ne_one_at {n : Nat} (w : Fin n) :
    countOnes (fun i : Fin n => decide (i ≠ w)) = n - 1 := by
  have h1 : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun i acc => (if decide (i ≠ w) then 1 else 0) + acc) 0 =
        if w ∈ l then l.length - 1 else l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2, List.mem_cons, List.length_cons]
      by_cases h : a = w
      · subst h; simp [hnd.1]
      · by_cases hm : w ∈ as
        · have : 0 < as.length := List.length_pos_of_mem hm; simp [h, Ne.symm h, hm]; omega
        · simp [h, Ne.symm h, hm]; omega
  unfold countOnes; rw [h1 _ (List.nodup_finRange n), List.length_finRange]; simp [List.mem_finRange]

theorem extremeInv_init {n S : Nat} : ExtremeInv (n := n) (S := S) [] (fun _ => .F) := by
  intro w; refine ⟨⟨fun i => decide (i = w), countOnes_eq_one_at w, by simp [applyNet]⟩,
    ⟨fun i => decide (i ≠ w), countOnes_ne_one_at w, by simp [applyNet]⟩⟩

theorem unresolved_at_extremes {n S : Nat} {net : Net n} (hsort : Sorts n net)
    {st : Fin n → WireState n S} (hext : ExtremeInv net st) (w : Fin n) (hnp : (st w).isPool = false) :
    w.val = 0 ∨ w.val = n - 1 := by
  have hw := hext w
  have hmax : CanCarryMax net w → w.val = n - 1 := by
    intro ⟨x, hc, hv⟩
    have hiff := sorted_iff_countOnes (hsort x) w
    rw [countOnes_applyNet, hc] at hiff
    have hge := hiff.mp hv; have := w.isLt; omega
  have hmin : CanCarryMin net w → w.val = 0 := by
    intro ⟨x, hc, hv⟩
    have hiff := sorted_iff_countOnes (hsort x) w
    rw [countOnes_applyNet, hc] at hiff
    by_cases h0 : w.val = 0
    · exact h0
    · exfalso; have h1 : applyNet net x w = true := hiff.mpr (by have := w.isLt; omega)
      rw [hv] at h1; cases h1
  cases h : st w <;> rw [h] at hw hnp
  · exact Or.inl (hmin hw.2)
  · exact Or.inl (hmin hw)
  · exact Or.inr (hmax hw)
  · exact Or.inr (hmax hw)
  · exact Or.inr (hmax hw)
  · exact Or.inr (hmax hw)
  · exact Or.inl (hmin hw)
  · exact Or.inl (hmin hw)
  · exact Or.inl (hmin hw)
  · exact Or.inr (hmax hw)
  · exact Or.inl (hmin hw)
  · simp [WireState.isPool] at hnp

private theorem sumFin_single_le {n : Nat} (m : Nat) :
    sumFinRat (fun w : Fin n => if w.val = m then (37 : Rat) else 0) ≤ 37 := by
  unfold sumFinRat
  have hgo : ∀ (l : List (Fin n)), l.Nodup →
      sumListRat (fun w : Fin n => if w.val = m then (37 : Rat) else 0) l ≤ 37 := by
    intro l; induction l with
    | nil => intro _; simp [sumListRat]; decide
    | cons a as ih =>
      intro hnd; rw [List.nodup_cons] at hnd; simp only [sumListRat]
      by_cases ha : a.val = m
      · have hrest : sumListRat (fun w : Fin n => if w.val = m then (37 : Rat) else 0) as = 0 := by
          have h0 : ∀ b ∈ as, (if b.val = m then (37 : Rat) else 0) = 0 := fun b hb => by
            have hne : b.val ≠ m := fun heq => hnd.1 (by have : a = b := Fin.ext (by omega); subst this; exact hb)
            simp [hne]
          clear hnd ih ha; induction as with
          | nil => rfl
          | cons x xs ihx => simp only [sumListRat, h0 x (List.mem_cons_self ..), ihx (fun b hb => h0 b (List.mem_cons_of_mem _ hb))]; grind
        simp [ha, hrest]; grind
      · simp only [ha, ↓reduceIte]; have := ih hnd.2; grind
  exact hgo _ (List.nodup_finRange n)

theorem terminal_credit_bound {n S : Nat} {net : Net n} (hsort : Sorts n net)
    {st : Fin n → WireState n S} (hext : ExtremeInv net st)
    {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j)) :
    totalCredit law st - expProd law (fun ω => totalUnbooked st (fun w => terminalBit st w ω)) ≤
      sumFinRat (fun w => h (expProd law (fun ω => indBool (terminalBit st w ω)))) + 74 := by
  have hlin : expProd law (fun ω => totalUnbooked st (fun w => terminalBit st w ω)) =
      sumFinRat (fun w => expProd law (fun ω => wireUnbooked (st w) (terminalBit st w ω))) := by
    unfold totalUnbooked sumFinRat; generalize List.finRange n = l
    induction l with
    | nil => simp [sumListRat, expProd_zero]
    | cons a as ih => simp only [sumListRat, expProd_add, ih]
  rw [hlin]; unfold totalCredit
  have hdiff : sumFinRat (fun w => wireCredit law (st w)) -
      sumFinRat (fun w => expProd law (fun ω => wireUnbooked (st w) (terminalBit st w ω))) -
      sumFinRat (fun w => h (expProd law (fun ω => indBool (terminalBit st w ω)))) ≤
      sumFinRat (fun w : Fin n => if w.val = 0 ∨ w.val = n - 1 then (37 : Rat) else 0) := by
    rw [← sumFinRat_sub, ← sumFinRat_sub]
    refine sumListRat_mono _ _ (List.finRange n) fun w _ => ?_
    by_cases hp : (st w).isPool = true
    · cases hsw : st w <;> rw [hsw] at hp <;> simp [WireState.isPool] at hp
      · simp only [wireCredit, wireUnbooked, terminalBit, hsw, expProd_zero]; split <;> grind
    · have hex := unresolved_at_extremes hsort hext w (by cases h : (st w).isPool <;> simp_all)
      simp only [hex, ↓reduceIte]
      have hc := wireCredit_le_35 hprob (st w)
      have hb := expProd_indBool_bounds hprob (terminalBit st w)
      have hh := h_nonneg hb.1 hb.2
      have hu : -1 ≤ expProd law (fun ω => wireUnbooked (st w) (terminalBit st w ω)) := by
        have h1 := expProd_mono law (fun j => (hprob j).1) (fun _ => (-1 : Rat))
          (fun ω => wireUnbooked (st w) (terminalBit st w ω)) (fun ω => (wireUnbooked_bounds (st w) _).1)
        rwa [expProd_const law hprob (-1)] at h1
      grind
  have hsum74 : sumFinRat (fun w : Fin n => if w.val = 0 ∨ w.val = n - 1 then (37 : Rat) else 0) ≤ 74 := by
    have hsplit : ∀ w : Fin n, (if w.val = 0 ∨ w.val = n - 1 then (37 : Rat) else 0) ≤
        (if w.val = 0 then (37 : Rat) else 0) + (if w.val = n - 1 then (37 : Rat) else 0) := fun w => by
      by_cases h0 : w.val = 0 <;> by_cases h1 : w.val = n - 1 <;> simp [h0, h1] <;> grind
    have hle := sumListRat_mono _ _ (List.finRange n) (fun w _ => hsplit w)
    have ha := sumFin_single_le (n := n) 0; have hb := sumFin_single_le (n := n) (n - 1)
    unfold sumFinRat at hle ha hb ⊢; rw [sumListRat_add] at hle; grind
  grind

end SplitPriceRules
