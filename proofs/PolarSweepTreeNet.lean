module

public import PolarSweepTreeScore
public import PolarSweepBern
public import ReserveLiftCore

/-!
# `PolarSweepTreeNet`: Concrete `2^d`-Wire Stopped Tree Network & Exact Bernoulli Marginals

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Constructs the concrete `2^r`-wire stopped tree network `buildTreeNet K r F`, proves:
1. Exact gate count (`buildTreeNet_length`) and wire validity (`buildTreeNet_valid`).
2. Exact Bernoulli marginals (`buildTreeNet_marginal`) via `bernExpect_and_half`/`bernExpect_or_half`.
3. Martingale leaf-CDF identity (`sum_leafCDF_eq`) and unfinished leaf count (`sum_leafUnfinished_eq`).
-/

@[expose] public section

namespace PolarSweepTreeNet

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase PolarSweepTreeVar PolarSweepTreeQ PolarSweepTreeEnt PolarSweepTreeTail PolarSweepTreeScore PolarSweepBern

/-! ### Section 1: Concrete Stopped Tree Network & Gate Count -/

def halfLayer (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, m + i)

def buildTreeNet (K : Nat) : Nat → (Nat → Rat) → List (Nat × Nat)
  | 0, _ => []
  | r + 1, F =>
    if stopPred K F then []
    else halfLayer (2 ^ r) ++ buildTreeNet K r (childCDF false F) ++
      shiftNet (2 ^ r) (buildTreeNet K r (childCDF true F))

def extWord {n : Nat} (x : Fin n → Bool) : Nat → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

theorem applyCEs_outside {net : List (Nat × Nat)} {w : Nat}
    (hout : ∀ g ∈ net, g.1 ≠ w ∧ g.2 ≠ w) (u : Nat → Bool) : applyCEs net u w = u w := by
  induction net generalizing u with
  | nil => rfl
  | cons g rest ih =>
    have hg := hout g (List.Mem.head _)
    rw [applyCEs, ih (fun g' hg' => hout g' (List.Mem.tail _ hg'))]
    unfold applyCE; simp [Ne.symm hg.1, Ne.symm hg.2]

theorem applyCEs_congr_on {m : Nat} {net : List (Nat × Nat)} (hin : ∀ g ∈ net, g.1 < m ∧ g.2 < m)
    {u1 u2 : Nat → Bool} (h : ∀ i, i < m → u1 i = u2 i) :
    ∀ i, i < m → applyCEs net u1 i = applyCEs net u2 i := by
  induction net generalizing u1 u2 with
  | nil => exact h
  | cons g rest ih =>
    have hg := hin g (List.Mem.head _)
    exact ih (fun g' hg' => hin g' (List.Mem.tail _ hg')) fun i hi => by
      unfold applyCE; rw [h g.1 hg.1, h g.2 hg.2, h i hi]

theorem applyCEs_halfLayer (m : Nat) (u : Nat → Bool) :
    (∀ i, i < m → applyCEs (halfLayer m) u i = (u i && u (m + i))) ∧
    (∀ i, i < m → applyCEs (halfLayer m) u (m + i) = (u i || u (m + i))) := by
  suffices ∀ k, k ≤ m →
      (∀ i, i < k → applyCEs ((List.range k).map fun j => (j, m + j)) u i = (u i && u (m + i))) ∧
      (∀ i, i < k → applyCEs ((List.range k).map fun j => (j, m + j)) u (m + i) = (u i || u (m + i))) ∧
      (∀ i, k ≤ i → i < m → applyCEs ((List.range k).map fun j => (j, m + j)) u i = u i ∧
        applyCEs ((List.range k).map fun j => (j, m + j)) u (m + i) = u (m + i)) by
    have ⟨h1, h2, _⟩ := this m (Nat.le_refl m); exact ⟨h1, h2⟩
  intro k hk; induction k with
  | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ t ih =>
    have ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have hstep : ∀ w, applyCEs (((List.range t).map fun j => (j, m + j)) ++ [(t, m + t)]) u w =
        applyCE t (m + t) (applyCEs ((List.range t).map fun j => (j, m + j)) u) w := fun w => by
      rw [applyCEs_append]; rfl
    have ⟨ht0, ht1⟩ := h3 t (Nat.le_refl t) (by omega)
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
    · rw [hstep]; unfold applyCE
      by_cases hit : i = t
      · subst hit; simp [ht0, ht1]
      · simp [hit, show i ≠ m + t by omega, h1 i (by omega)]
    · rw [hstep]; unfold applyCE
      by_cases hit : i = t
      · subst hit; simp [show m ≠ 0 by omega, ht0, ht1]
      · simp [show m + i ≠ t by omega, hit, h2 i (by omega)]
    · have ⟨ha, hb⟩ := h3 i (by omega) hi2
      rw [hstep, hstep]; unfold applyCE
      simp [show i ≠ t by omega, show i ≠ m + t by omega, show m + i ≠ t by omega, ha, hb]

theorem buildTreeNet_valid (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat) (g : Nat × Nat), g ∈ buildTreeNet K r F → g.1 < g.2 ∧ g.2 < 2 ^ r
  | 0, _, _, h => by cases h
  | r + 1, F, g, hg => by
    unfold buildTreeNet at hg; split at hg
    · cases hg
    · rw [List.mem_append, List.mem_append] at hg
      have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      rcases hg with (hg | hg) | hg
      · rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
      · have := buildTreeNet_valid K r (childCDF false F) g hg; omega
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        have := buildTreeNet_valid K r (childCDF true F) g' hg'; omega

private theorem treeExpectStopped_active_of_stop {K : Nat} {F : Nat → Rat} (hstop : stopPred K F = true) :
    ∀ t : Nat, treeExpectStopped K t false F (fun st _ => if st then (0 : Rat) else 1) = 0
  | 0 => by simp [treeExpectStopped, hstop]
  | t + 1 => by
    have htr : ∀ (n : Nat) (G : Nat → Rat), treeExpectStopped K n true G (fun st _ => if st then (0 : Rat) else 1) = 0 := fun n => by
      induction n with | zero => intros; rfl | succ k ih => intro G; simp only [treeExpectStopped, Bool.true_or, ih]; grind
    simp only [treeExpectStopped, hstop, Bool.false_or, htr]; grind

theorem buildTreeNet_length (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat),
      ((buildTreeNet K r F).length : Rat) =
        ((2 ^ r : Nat) : Rat) * (sumRange r (fun t => treeExpectStopped K t false F (fun st _ => if st then (0 : Rat) else 1)) / 2)
  | 0, _ => by simp [buildTreeNet, sumRange]; grind
  | r + 1, F => by
    unfold buildTreeNet; cases hs : stopPred K F
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, halfLayer, List.length_map,
        List.length_range, shiftNet_length, Rat.natCast_add]
      rw [buildTreeNet_length K r (childCDF false F), buildTreeNet_length K r (childCDF true F)]
      have hshift : ∀ (n : Nat) (f : Nat → Rat), sumRange (n + 1) f = f 0 + sumRange n (fun t => f (t + 1)) := fun n f => by
        induction n with | zero => simp [sumRange]; grind | succ k ih => rw [sumRange, ih, sumRange]; grind
      rw [hshift r (fun t => treeExpectStopped K t false F (fun st _ => if st then (0 : Rat) else 1))]
      have h0 : treeExpectStopped K 0 false F (fun st _ => if st then (0 : Rat) else 1) = 1 := by simp [treeExpectStopped, hs]
      have hrec : sumRange r (fun t => treeExpectStopped K (t + 1) false F (fun st _ => if st then (0 : Rat) else 1)) =
          (sumRange r (fun t => treeExpectStopped K t false (childCDF false F) (fun st _ => if st then (0 : Rat) else 1)) +
           sumRange r (fun t => treeExpectStopped K t false (childCDF true F) (fun st _ => if st then (0 : Rat) else 1))) / 2 := by
        rw [← sumRange_add, Rat.div_def, Rat.mul_comm, ← sumRange_smul]
        exact sumRange_congr r _ _ fun t _ => by simp only [treeExpectStopped, hs, Bool.false_or]; rw [Rat.div_def, Rat.mul_comm]
      rw [h0, hrec, Nat.pow_succ, Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]; grind
    · simp only [↓reduceIte, List.length_nil, show ((0 : Nat) : Rat) = 0 from rfl]
      rw [sumRange_congr (r + 1) _ (fun _ => (0 : Rat)) (fun t _ => treeExpectStopped_active_of_stop hs t), sumRange_const]; grind

/-! ### Section 2: Leaf CDFs, Exact Bernoulli Marginals, & Martingale Identity -/

def leafCDF (K : Nat) : Nat → (Nat → Rat) → Nat → (Nat → Rat)
  | 0, F, _ => F
  | r + 1, F, w =>
    if stopPred K F then F
    else if w < 2 ^ r then leafCDF K r (childCDF false F) w
    else leafCDF K r (childCDF true F) (w - 2 ^ r)

def leafProb (K : Nat) : Nat → (Nat → Rat) → Nat → Rat → Rat
  | 0, _, _, p => p
  | r + 1, F, w, p =>
    if stopPred K F then p
    else if w < 2 ^ r then leafProb K r (childCDF false F) w (2 * p - p * p)
    else leafProb K r (childCDF true F) (w - 2 ^ r) (p * p)

theorem isCDF_leafCDF (K : Nat) :
    ∀ (r : Nat) {F : Nat → Rat}, IsCDF K F → ∀ w, IsCDF K (leafCDF K r F w)
  | 0, _, hF, _ => hF
  | r + 1, F, hF, w => by
    unfold leafCDF; split
    · exact hF
    · split
      · exact isCDF_leafCDF K r (isCDF_child hF false) w
      · exact isCDF_leafCDF K r (isCDF_child hF true) (w - 2 ^ r)

theorem leafProb_at_root (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat) (w i : Nat), leafProb K r F w (F i) = leafCDF K r F w i
  | 0, _, _, _ => rfl
  | r + 1, F, w, i => by
    unfold leafProb leafCDF; split
    · rfl
    · split
      · exact leafProb_at_root K r (childCDF false F) w i
      · exact leafProb_at_root K r (childCDF true F) (w - 2 ^ r) i

theorem leafProb_mono (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat) (w : Nat) {p1 p2 : Rat}, 0 ≤ p1 → p1 ≤ p2 → p2 ≤ 1 →
      leafProb K r F w p1 ≤ leafProb K r F w p2
  | 0, _, _, _, _, _, h12, _ => h12
  | r + 1, F, w, p1, p2, h0, h12, h1 => by
    unfold leafProb; split
    · exact h12
    · split
      · exact leafProb_mono K r (childCDF false F) w
          (by have := rat_mul_nonneg h0 (show 0 ≤ 2 - p1 by grind); grind)
          (by have := rat_mul_nonneg (show 0 ≤ p2 - p1 by grind) (show 0 ≤ 2 - p1 - p2 by grind); grind)
          (by have := rat_mul_nonneg (show 0 ≤ 1 - p2 by grind) (show 0 ≤ 1 - p2 by grind); grind)
      · exact leafProb_mono K r (childCDF true F) (w - 2 ^ r)
          (rat_mul_nonneg h0 h0)
          (by have := rat_mul_nonneg (show 0 ≤ p2 - p1 by grind) (show 0 ≤ p1 + p2 by grind); grind)
          (by have := rat_mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ p2); grind)

private theorem bernExpect_cast {a b : Nat} (h : a = b) (p : Rat) (g : (Fin a → Bool) → Rat) :
    bernExpect a p g = bernExpect b p (fun z => g (fun i => z ⟨i.val, h ▸ i.isLt⟩)) := by
  subst h; rfl

private theorem bernExpect_coord_zero : ∀ (n : Nat) (p : Rat) (w : Nat) (hw : w < n),
    bernExpect n p (fun x => if x ⟨w, hw⟩ then (0 : Rat) else 1) = p
  | 0, _, _, hw => by omega
  | n + 1, p, w, hw => by
    rw [bernExpect_succ]
    by_cases hwn : w < n
    · have h0 : bernExpect n p (fun x => if snocWord x false ⟨w, hw⟩ then (0 : Rat) else 1) = p :=
        (bernExpect_congr fun x => by simp [snocWord, hwn]).trans (bernExpect_coord_zero n p w hwn)
      have h1 : bernExpect n p (fun x => if snocWord x true ⟨w, hw⟩ then (0 : Rat) else 1) = p :=
        (bernExpect_congr fun x => by simp [snocWord, hwn]).trans (bernExpect_coord_zero n p w hwn)
      rw [h0, h1]; grind
    · have h0 : bernExpect n p (fun x => if snocWord x false ⟨w, hw⟩ then (0 : Rat) else 1) = 1 :=
        (bernExpect_congr fun x => by simp [snocWord, hwn]).trans (bernExpect_const n p 1)
      have h1 : bernExpect n p (fun x => if snocWord x true ⟨w, hw⟩ then (0 : Rat) else 1) = 0 :=
        (bernExpect_congr fun x => by simp [snocWord, hwn]).trans (bernExpect_const n p 0)
      rw [h0, h1]; grind

theorem buildTreeNet_marginal (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat) (w : Nat), w < 2 ^ r → ∀ p : Rat,
      bernExpect (2 ^ r) p (fun x => if applyCEs (buildTreeNet K r F) (extWord x) w then (0 : Rat) else 1) =
        leafProb K r F w p
  | 0, F, w, hw, p => by
    have hcon := bernExpect_congr (n := 1) (p := p)
      (f := fun x => if applyCEs (buildTreeNet K 0 F) (extWord x) w then (0 : Rat) else 1)
      (g := fun x => if x ⟨w, hw⟩ then (0 : Rat) else 1)
      fun x => by simp [buildTreeNet, applyCEs, extWord, hw]
    exact hcon.trans (bernExpect_coord_zero 1 p w hw)
  | r + 1, F, w, hw, p => by
    unfold buildTreeNet leafProb; cases hs : stopPred K F
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      let netL := buildTreeNet K r (childCDF false F); let netR := buildTreeNet K r (childCDF true F)
      by_cases hwl : w < 2 ^ r
      · simp only [hwl, ↓reduceIte]
        have heval : ∀ z : Fin (2 ^ r + 2 ^ r) → Bool,
            applyCEs (halfLayer (2 ^ r) ++ netL ++ shiftNet (2 ^ r) netR) (extWord (fun i : Fin (2 ^ (r + 1)) => z ⟨i.val, h2r ▸ i.isLt⟩)) w =
            applyCEs netL (extWord (fun i : Fin (2 ^ r) => z ⟨i.val, by omega⟩ && z ⟨2 ^ r + i.val, by omega⟩)) w := fun z => by
          rw [applyCEs_append, applyCEs_append]
          rw [applyCEs_outside (fun g hg => by rcases List.mem_map.mp hg with ⟨g', _, rfl⟩; omega)]
          refine applyCEs_congr_on (fun g hg => by have := buildTreeNet_valid K r (childCDF false F) g hg; omega) ?_ w hwl
          intro i hi; rw [(applyCEs_halfLayer (2 ^ r) _).1 i hi]; unfold extWord
          simp only [hi, show i < 2 ^ (r + 1) by omega, show 2 ^ r + i < 2 ^ (r + 1) by omega, ↓reduceDIte]
        rw [bernExpect_cast h2r p, bernExpect_congr fun z => by rw [heval z]]
        rw [bernExpect_and_half (2 ^ r) p (fun u => if applyCEs netL (extWord u) w then (0 : Rat) else 1)]
        exact buildTreeNet_marginal K r (childCDF false F) w hwl (2 * p - p * p)
      · simp only [hwl, ↓reduceIte]
        have hwr : w - 2 ^ r < 2 ^ r := by omega
        have heval : ∀ z : Fin (2 ^ r + 2 ^ r) → Bool,
            applyCEs (halfLayer (2 ^ r) ++ netL ++ shiftNet (2 ^ r) netR) (extWord (fun i : Fin (2 ^ (r + 1)) => z ⟨i.val, h2r ▸ i.isLt⟩)) w =
            applyCEs netR (extWord (fun i : Fin (2 ^ r) => z ⟨i.val, by omega⟩ || z ⟨2 ^ r + i.val, by omega⟩)) (w - 2 ^ r) := fun z => by
          rw [applyCEs_append, applyCEs_append]
          conv => lhs; rw [show w = 2 ^ r + (w - 2 ^ r) by omega, applyCEs_shiftNet]
          refine applyCEs_congr_on (fun g hg => by have := buildTreeNet_valid K r (childCDF true F) g hg; omega) ?_ (w - 2 ^ r) hwr
          intro i hi
          rw [applyCEs_outside (fun g hg => by have := buildTreeNet_valid K r (childCDF false F) g hg; omega)]
          rw [(applyCEs_halfLayer (2 ^ r) _).2 i hi]; unfold extWord
          simp only [hi, show i < 2 ^ (r + 1) by omega, show 2 ^ r + i < 2 ^ (r + 1) by omega, ↓reduceDIte]
        rw [bernExpect_cast h2r p, bernExpect_congr fun z => by rw [heval z]]
        rw [bernExpect_or_half (2 ^ r) p (fun u => if applyCEs netR (extWord u) (w - 2 ^ r) then (0 : Rat) else 1)]
        exact buildTreeNet_marginal K r (childCDF true F) (w - 2 ^ r) hwr (p * p)
    · simp only [↓reduceIte]
      exact (bernExpect_congr fun x => by simp [applyCEs, extWord, hw]).trans (bernExpect_coord_zero (2 ^ (r + 1)) p w hw)

theorem sum_leafCDF_eq (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat) (i : Nat),
      sumRange (2 ^ r) (fun w => leafCDF K r F w i) = ((2 ^ r : Nat) : Rat) * F i
  | 0, F, i => by simp [sumRange, leafCDF]; grind
  | r + 1, F, i => by
    unfold leafCDF; cases hs : stopPred K F
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [Nat.pow_succ]; omega, sumRange_split]
      have hL := sumRange_congr (2 ^ r)
        (fun w => (if w < 2 ^ r then leafCDF K r (childCDF false F) w else leafCDF K r (childCDF true F) (w - 2 ^ r)) i)
        (fun w => leafCDF K r (childCDF false F) w i) (fun w hw => by simp [hw])
      have hR := sumRange_congr (2 ^ r)
        (fun j => (if 2 ^ r + j < 2 ^ r then leafCDF K r (childCDF false F) (2 ^ r + j) else leafCDF K r (childCDF true F) (2 ^ r + j - 2 ^ r)) i)
        (fun j => leafCDF K r (childCDF true F) j i) (fun j _ => by simp [show ¬(2 ^ r + j < 2 ^ r) by omega])
      rw [hL, hR, sum_leafCDF_eq K r (childCDF false F) i, sum_leafCDF_eq K r (childCDF true F) i]
      unfold childCDF; simp only [Bool.false_eq_true, ↓reduceIte, Rat.natCast_add]; grind
    · simp only [↓reduceIte, sumRange_const]

theorem sum_leafUnfinished_eq (K : Nat) :
    ∀ (r : Nat) (F : Nat → Rat),
      sumRange (2 ^ r) (fun w => if stopPred K (leafCDF K r F w) then (0 : Rat) else 1) =
        ((2 ^ r : Nat) : Rat) * treeExpectStopped K r false F (fun st _ => if st then (0 : Rat) else 1)
  | 0, F => by simp [sumRange, leafCDF, treeExpectStopped]; grind
  | r + 1, F => by
    unfold leafCDF; cases hs : stopPred K F
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [Nat.pow_succ]; omega, sumRange_split]
      have hL := sumRange_congr (2 ^ r)
        (fun w => if stopPred K (if w < 2 ^ r then leafCDF K r (childCDF false F) w else leafCDF K r (childCDF true F) (w - 2 ^ r)) then (0 : Rat) else 1)
        (fun w => if stopPred K (leafCDF K r (childCDF false F) w) then (0 : Rat) else 1) (fun w hw => by simp [hw])
      have hR := sumRange_congr (2 ^ r)
        (fun j => if stopPred K (if 2 ^ r + j < 2 ^ r then leafCDF K r (childCDF false F) (2 ^ r + j) else leafCDF K r (childCDF true F) (2 ^ r + j - 2 ^ r)) then (0 : Rat) else 1)
        (fun j => if stopPred K (leafCDF K r (childCDF true F) j) then (0 : Rat) else 1)
        (fun j _ => by simp only [show ¬(2 ^ r + j < 2 ^ r) by omega, ↓reduceIte, Nat.add_sub_cancel_left])
      rw [hL, hR, sum_leafUnfinished_eq K r (childCDF false F), sum_leafUnfinished_eq K r (childCDF true F)]
      simp only [treeExpectStopped, hs, Bool.false_or, Rat.natCast_add]; grind
    · simp only [↓reduceIte, hs, sumRange_const, treeExpectStopped_active_of_stop hs]

end PolarSweepTreeNet

end
