module

public import TwoValueForest

/-!
# `TwoValueCap`: `MTree` Score Decomposition and Backward Blue-Wire Kraft Capacity

Defines `MTree.score`, proves its decomposition `score = sumSel - sumPass` and antitonicity
in inherited price `p`, and proves the backward blue-wire Kraft capacity inequality
`∑_{v < target_t, branch} cap target_t target_w (v + 1) lo_v ≤ 1` in pure `Rat`.
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Finite Sums in `Rat` -/

def sumListRat {α : Type} (g : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => g x + sumListRat g xs

def sumFinRat {n : Nat} (g : Fin n → Rat) : Rat := sumListRat g (List.finRange n)

theorem sumListRat_nonneg {α : Type} {g : α → Rat} {l : List α} (h : ∀ x ∈ l, 0 ≤ g x) :
    0 ≤ sumListRat g l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have := h x (List.mem_cons_self ..); have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [sumListRat]; grind

theorem sumListRat_mono {α : Type} {g1 g2 : α → Rat} {l : List α} (h : ∀ x ∈ l, g1 x ≤ g2 x) :
    sumListRat g1 l ≤ sumListRat g2 l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have := h x (List.mem_cons_self ..); have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [sumListRat]; grind

theorem sumListRat_add {α : Type} (g1 g2 : α → Rat) (l : List α) :
    sumListRat (fun x => g1 x + g2 x) l = sumListRat g1 l + sumListRat g2 l := by
  induction l with | nil => simp only [sumListRat]; grind | cons _ _ ih => simp only [sumListRat, ih]; grind

theorem sumListRat_mul_left {α : Type} (c : Rat) (g : α → Rat) (l : List α) :
    sumListRat (fun x => c * g x) l = c * sumListRat g l := by
  induction l with | nil => simp [sumListRat] | cons _ _ ih => simp only [sumListRat, ih]; grind

theorem sumListRat_append {α : Type} (g : α → Rat) (l1 l2 : List α) :
    sumListRat g (l1 ++ l2) = sumListRat g l1 + sumListRat g l2 := by
  induction l1 with | nil => simp only [List.nil_append, sumListRat]; grind | cons _ _ ih => simp only [List.cons_append, sumListRat, ih]; grind

theorem sumListRat_congr {α : Type} {g1 g2 : α → Rat} :
    ∀ {l : List α}, (∀ x ∈ l, g1 x = g2 x) → sumListRat g1 l = sumListRat g2 l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sumListRat]
    rw [h x (List.mem_cons_self ..), sumListRat_congr fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem sumFinRat_zero_of {n : Nat} {g : Fin n → Rat} (h : ∀ i, g i = 0) : sumFinRat g = 0 := by
  unfold sumFinRat; suffices ∀ l : List (Fin n), sumListRat g l = 0 from this _
  intro l; induction l with | nil => rfl | cons x xs ih => simp only [sumListRat, h x, ih]; grind

theorem sumFinRat_nonneg {n : Nat} {g : Fin n → Rat} (h : ∀ i, 0 ≤ g i) : 0 ≤ sumFinRat g :=
  sumListRat_nonneg fun x _ => h x

theorem sumFinRat_split_one {n : Nat} (a : Fin n) (g : Fin n → Rat) :
    sumFinRat g = g a + sumFinRat (fun i => if i = a then 0 else g i) := by
  unfold sumFinRat
  suffices ∀ l : List (Fin n), l.Nodup → a ∈ l →
      sumListRat g l = g a + sumListRat (fun i => if i = a then 0 else g i) l from
    this _ (List.nodup_finRange n) (List.mem_finRange a)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro hnd hmem; rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [sumListRat]
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte]
      have hrest : sumListRat g xs = sumListRat (fun i => if i = x then 0 else g i) xs :=
        sumListRat_congr fun y hy => (ite_eq_right (fun (h : y = x) => hxnot (h ▸ hy))).symm
      rw [hrest]; grind
    · simp only [hxa, ↓reduceIte]
      have := ih hxs ((List.mem_cons.mp hmem).resolve_left (Ne.symm hxa)); grind

theorem sumFinRat_split_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (g : Fin n → Rat) :
    sumFinRat g = g a + g b + sumFinRat (fun i => if i = a ∨ i = b then 0 else g i) := by
  rw [sumFinRat_split_one a g, sumFinRat_split_one b (fun i => if i = a then 0 else g i)]
  simp only [Ne.symm hab, ↓reduceIte]
  rw [show (fun i => if i = b then (0 : Rat) else if i = a then 0 else g i) =
           (fun i => if i = a ∨ i = b then 0 else g i) from funext fun i => by grind]
  grind

/-! ### Part 2: `MTree` Local Score (`score = sumSel - sumPass`) -/

def MTree.hasSelectedBranch {n : Nat} (sel : Nat → Bool) : MTree n → Bool
  | .leaf _ => false
  | .pass _ c => c.hasSelectedBranch sel
  | .branch idx l r => sel idx || l.hasSelectedBranch sel || r.hasSelectedBranch sel

def MTree.AncestorClosed {n : Nat} (sel : Nat → Bool) : MTree n → Prop
  | .leaf _ => True
  | .pass _ c => c.AncestorClosed sel
  | .branch idx l r =>
    (sel idx = true → l.AncestorClosed sel ∧ r.AncestorClosed sel) ∧
    (sel idx = false → l.hasSelectedBranch sel = false ∧ r.hasSelectedBranch sel = false)

def MTree.sumSel {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) : MTree n → Rat
  | .leaf _ => 0
  | .pass _ c => c.sumSel xVal sel
  | .branch idx l r =>
    if sel idx then xVal idx + l.sumSel xVal sel + r.sumSel xVal sel else 0

def MTree.sumPass {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) : Rat → MTree n → Rat
  | _, .leaf _ => 0
  | p, .pass _ c => p + c.sumPass xVal sel (p / 2)
  | p, .branch idx l r =>
    if sel idx then
      let pL := if r.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2
      let pR := if l.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2
      l.sumPass xVal sel pL + r.sumPass xVal sel pR
    else
      l.sumPass xVal sel (p / 2) + r.sumPass xVal sel (p / 2)

/-- Local score of ancestor-closed selection `sel` on `T` under inherited price `p`:
    `∑_{v ∈ I} x_v - ∑_{q pass} m_I(q)`. -/
def MTree.score {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) : Rat → MTree n → Rat
  | _, .leaf _ => 0
  | p, .pass _ c => c.score xVal sel (p / 2) - p
  | p, .branch idx l r =>
    if sel idx then
      let pL := if r.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2
      let pR := if l.hasSelectedBranch sel then max p (xVal idx) / 2 else p / 2
      xVal idx + l.score xVal sel pL + r.score xVal sel pR
    else
      l.score xVal sel (p / 2) + r.score xVal sel (p / 2)

theorem MTree.sumSel_eq_zero_of_no_branch {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool)
    (T : MTree n) (h : T.hasSelectedBranch sel = false) : T.sumSel xVal sel = 0 := by
  induction T with
  | leaf _ => rfl
  | pass _ c ih => exact ih h
  | branch idx l r _ _ =>
    simp only [MTree.hasSelectedBranch, Bool.or_eq_false_iff] at h
    simp [MTree.sumSel, h.1.1]

private theorem ancestorClosed_of_no_branch {n : Nat} {sel : Nat → Bool} (T : MTree n)
    (h : T.hasSelectedBranch sel = false) : T.AncestorClosed sel := by
  induction T with
  | leaf _ => trivial
  | pass _ c ih => exact ih h
  | branch i a b _ _ =>
    simp only [MTree.hasSelectedBranch, Bool.or_eq_false_iff] at h
    exact ⟨fun hs => by simp [h.1.1] at hs, fun _ => ⟨h.1.2, h.2⟩⟩

theorem MTree.score_eq_sub {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) (T : MTree n)
    (hAC : T.AncestorClosed sel) (p : Rat) :
    T.score xVal sel p = T.sumSel xVal sel - T.sumPass xVal sel p := by
  induction T generalizing p with
  | leaf _ => simp only [MTree.score, MTree.sumSel, MTree.sumPass]; grind
  | pass _ c ih => simp only [MTree.score, MTree.sumSel, MTree.sumPass, ih hAC]; grind
  | branch idx l r ihl ihr =>
    simp only [MTree.score, MTree.sumSel, MTree.sumPass]
    by_cases hs : sel idx = true
    · have ⟨hACl, hACr⟩ := hAC.1 hs
      simp only [hs, ↓reduceIte, ihl hACl, ihr hACr]; grind
    · have hf : sel idx = false := Bool.eq_false_iff.mpr hs
      have ⟨hnl, hnr⟩ := hAC.2 hf
      have hzl := l.sumSel_eq_zero_of_no_branch xVal sel hnl
      have hzr := r.sumSel_eq_zero_of_no_branch xVal sel hnr
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ihl (ancestorClosed_of_no_branch l hnl),
                 ihr (ancestorClosed_of_no_branch r hnr), hzl, hzr]; grind

theorem MTree.sumPass_mono_p {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) (T : MTree n) :
    ∀ {p1 p2 : Rat}, p1 ≤ p2 → T.sumPass xVal sel p1 ≤ T.sumPass xVal sel p2 := by
  induction T with
  | leaf _ => intro _ _ _; exact Rat.le_refl
  | pass _ c ih =>
    intro p1 p2 hle; simp only [MTree.sumPass]
    have := ih (show p1 / 2 ≤ p2 / 2 by grind); grind
  | branch idx l r ihl ihr =>
    intro p1 p2 hle; simp only [MTree.sumPass]
    by_cases hs : sel idx = true
    · simp only [hs, ↓reduceIte]
      have hmax : max p1 (xVal idx) ≤ max p2 (xVal idx) := by
        show (if p1 ≤ xVal idx then xVal idx else p1) ≤ (if p2 ≤ xVal idx then xVal idx else p2)
        split <;> split <;> grind
      have hL : (if r.hasSelectedBranch sel then max p1 (xVal idx) / 2 else p1 / 2) ≤
                (if r.hasSelectedBranch sel then max p2 (xVal idx) / 2 else p2 / 2) := by
        split <;> grind
      have hR : (if l.hasSelectedBranch sel then max p1 (xVal idx) / 2 else p1 / 2) ≤
                (if l.hasSelectedBranch sel then max p2 (xVal idx) / 2 else p2 / 2) := by
        split <;> grind
      have := ihl hL; have := ihr hR; grind
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have := ihl (show p1 / 2 ≤ p2 / 2 by grind); have := ihr (show p1 / 2 ≤ p2 / 2 by grind); grind

theorem MTree.score_antitone_p {n : Nat} (xVal : Nat → Rat) (sel : Nat → Bool) (T : MTree n)
    (hAC : T.AncestorClosed sel) {p1 p2 : Rat} (hle : p1 ≤ p2) :
    T.score xVal sel p2 ≤ T.score xVal sel p1 := by
  rw [MTree.score_eq_sub xVal sel T hAC, MTree.score_eq_sub xVal sel T hAC]
  have := T.sumPass_mono_p xVal sel hle; grind

/-! ### Part 3: Backward Blue-Wire Capacity and Sum Conservation (`≤ 1`) -/

def isBranch {n : Nat} (net : Net n) (t : Nat) : Bool :=
  match net[t]? with | none => false | some c => isRed net t c.lo && isRed net t c.hi
def isPass {n : Nat} (net : Net n) (t : Nat) : Bool :=
  match net[t]? with
  | none => false
  | some c => (isRed net t c.lo && !isRed net t c.hi) || (!isRed net t c.lo && isRed net t c.hi)
def isBlueBlue {n : Nat} (net : Net n) (t : Nat) : Bool :=
  match net[t]? with | none => false | some c => !isRed net t c.lo && !isRed net t c.hi
def blueIn {n : Nat} (net : Net n) (t : Nat) (c : CE n) : Fin n :=
  if isRed net t c.lo then c.hi else c.lo

def stepCapBack {n : Nat} (net : Net n) (t : Nat) (nxt : Fin n → Rat) : Fin n → Rat :=
  match net[t]? with
  | none => nxt
  | some c =>
    if isBlueBlue net t then
      fun w => if w = c.lo ∨ w = c.hi then nxt c.hi / 2 else nxt w
    else if isPass net t then
      fun w => if w = blueIn net t c then nxt c.lo else if w = c.lo ∨ w = c.hi then 0 else nxt w
    else
      fun w => if w = c.lo ∨ w = c.hi then 0 else nxt w

/-- Backward capacity `capBack net target_t target_w rem`: capacity at time `target_t - rem`. -/
def capBack {n : Nat} (net : Net n) (target_t : Nat) (target_w : Fin n) : Nat → Fin n → Rat
  | 0 => fun w => if w = target_w then 1 else 0
  | rem + 1 => stepCapBack net (target_t - (rem + 1)) (capBack net target_t target_w rem)

def capAt {n : Nat} (net : Net n) (target_t : Nat) (target_w : Fin n) (t : Nat) : Fin n → Rat :=
  capBack net target_t target_w (target_t - t)

theorem capAt_self {n : Nat} (net : Net n) (target_t : Nat) (target_w : Fin n) :
    capAt net target_t target_w target_t = fun w => if w = target_w then 1 else 0 := by
  simp [capAt, capBack]

theorem capAt_step {n : Nat} (net : Net n) (target_t : Nat) (target_w : Fin n) {t : Nat} (ht : t < target_t) :
    capAt net target_t target_w t = stepCapBack net t (capAt net target_t target_w (t + 1)) := by
  unfold capAt
  have heq : target_t - t = (target_t - (t + 1)) + 1 := by omega
  rw [heq]; simp only [capBack]
  have hsub : target_t - (target_t - (t + 1) + 1) = t := by omega
  rw [hsub]

theorem stepCapBack_nonneg {n : Nat} (net : Net n) (t : Nat) {nxt : Fin n → Rat}
    (h : ∀ w, 0 ≤ nxt w) : ∀ w, 0 ≤ stepCapBack net t nxt w := by
  intro w; unfold stepCapBack
  cases hget : net[t]? with
  | none => exact h w
  | some c =>
    dsimp only
    by_cases hbb : isBlueBlue net t = true
    · simp only [hbb, ↓reduceIte]; by_cases hw : w = c.lo ∨ w = c.hi
      · simp only [hw, ↓reduceIte]; have := h c.hi; grind
      · simp only [hw, ↓reduceIte]; exact h w
    · by_cases hp : isPass net t = true
      · simp only [hbb, hp, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : w = blueIn net t c
        · simp only [hb, ↓reduceIte]; exact h c.lo
        · simp only [hb, ↓reduceIte]; by_cases hw : w = c.lo ∨ w = c.hi
          · simp only [hw, ↓reduceIte]; exact Rat.le_refl
          · simp only [hw, ↓reduceIte]; exact h w
      · simp only [hbb, hp, Bool.false_eq_true, ↓reduceIte]; by_cases hw : w = c.lo ∨ w = c.hi
        · simp only [hw, ↓reduceIte]; exact Rat.le_refl
        · simp only [hw, ↓reduceIte]; exact h w

theorem capAt_nonneg {n : Nat} (net : Net n) (target_t : Nat) (target_w : Fin n) (t : Nat) :
    ∀ w, 0 ≤ capAt net target_t target_w t w := by
  unfold capAt; generalize target_t - t = rem
  induction rem with
  | zero => intro w; simp only [capBack]; split <;> grind
  | succ k ih => exact stepCapBack_nonneg net _ ih

private theorem stepCapBack_sum_le {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {t : Nat} (ht : t < net.length) {nxt : Fin n → Rat} (hnn : ∀ w, 0 ≤ nxt w) :
    sumFinRat (stepCapBack net t nxt) +
      (if isBranch net t then nxt net[t].lo else 0) ≤ sumFinRat nxt := by
  let c := net[t]
  have hc : c.lo ≠ c.hi := hneq c (List.getElem_mem ht)
  have hget : net[t]? = some c := List.getElem?_eq_getElem ht
  rw [sumFinRat_split_two c.lo c.hi hc (stepCapBack net t nxt), sumFinRat_split_two c.lo c.hi hc nxt]
  have hrest : sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else stepCapBack net t nxt i) =
      sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else nxt i) := by
    congr 1; funext i; by_cases h : i = c.lo ∨ i = c.hi
    · simp [h]
    · have h1 : i ≠ c.lo := fun e => h (Or.inl e)
      have h2 : i ≠ c.hi := fun e => h (Or.inr e)
      have h3 : i ≠ blueIn net t c := by unfold blueIn; split <;> assumption
      simp only [h, ↓reduceIte, stepCapBack, hget]
      by_cases hbb : isBlueBlue net t = true
      · simp [hbb, h1, h2]
      · by_cases hp : isPass net t = true
        · simp [hbb, hp, h3, h1, h2]
        · simp [hbb, hp, h1, h2]
  rw [hrest]
  have hlo0 := hnn c.lo; have hhi0 := hnn c.hi
  unfold stepCapBack; rw [hget]
  by_cases hbb : isBlueBlue net t = true
  · have hnb : isBranch net t = false := by
      unfold isBlueBlue at hbb; unfold isBranch; rw [hget] at hbb ⊢; grind
    simp only [hbb, hnb, ↓reduceIte, true_or, or_true, Bool.false_eq_true]; grind
  · by_cases hp : isPass net t = true
    · have hnb : isBranch net t = false := by
        unfold isPass at hp; unfold isBranch; rw [hget] at hp ⊢; grind
      simp only [hbb, hp, hnb, ↓reduceIte, Bool.false_eq_true]
      unfold blueIn; by_cases hr : isRed net t c.lo = true
      · simp only [hr, ↓reduceIte, hc, true_or]; grind
      · simp only [hr, ↓reduceIte, Ne.symm hc, or_true]; grind
    · simp only [hbb, hp, Bool.false_eq_true, ↓reduceIte, true_or, or_true]
      by_cases hb : isBranch net t = true <;> simp only [hb, ↓reduceIte] <;> grind

/-- **Backward Capacity Conservation:** For every terminal `(target_t, target_w)`, the sum of
    branch-start capacities `capAt (v + 1) lo_v` over all branches `v < target_t` is `≤ 1`. -/
theorem capAt_sum_branches_le_one {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    {target_t : Nat} (ht : target_t ≤ net.length) (target_w : Fin n) :
    sumListRat (fun v => match net[v]? with
      | none => 0
      | some c => if isBranch net v then capAt net target_t target_w (v + 1) c.lo else 0)
      (List.range target_t) ≤ 1 := by
  suffices ∀ k ≤ target_t,
      sumFinRat (capAt net target_t target_w 0) +
      sumListRat (fun v => match net[v]? with
        | none => 0
        | some c => if isBranch net v then capAt net target_t target_w (v + 1) c.lo else 0)
        (List.range k) ≤ sumFinRat (capAt net target_t target_w k) by
    have h1 := this target_t (Nat.le_refl _)
    have h0 : 0 ≤ sumFinRat (capAt net target_t target_w 0) := sumFinRat_nonneg (capAt_nonneg net target_t target_w 0)
    have ht1 : sumFinRat (capAt net target_t target_w target_t) = 1 := by
      rw [capAt_self, sumFinRat_split_one target_w, sumFinRat_zero_of fun i => by split <;> simp_all]
      simp only [↓reduceIte]; grind
    grind
  intro k hk; induction k with
  | zero => simp only [List.range_zero, sumListRat]; grind
  | succ m ih =>
    have hm : m < target_t := by omega
    have hml : m < net.length := by omega
    rw [List.range_succ, sumListRat_append]
    simp only [sumListRat, List.getElem?_eq_getElem hml]
    have hih := ih (Nat.le_of_lt hm)
    have hstep := stepCapBack_sum_le net hneq hml (capAt_nonneg net target_t target_w (m + 1))
    rw [← capAt_step net target_t target_w hm] at hstep
    grind

end TwoValue
