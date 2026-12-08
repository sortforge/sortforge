/-
  Machine-checked Lean 4 formalization of the Three Structural Theorems of Pillar 5
  (Window-Forge: Precondition-Aware 1D, 2D, 3D & Joint Multi-Pixel Sliding-Window Medians):

    1. Wire-Conservation Law of Half-CEs (`wire_conservation_law`, `pruned_eval_eq_full_eval`,
         `ops_2D_3x3_exact`):
         Formalizes exact backward dead-output liveness pruning (`analyzeAndPrune`, matching
         `src/forge/window.rs`) on ANY comparator network over `N` wires with live output
         mask `liveOut` (`|O|` live outputs) using `N_used` live input wires:
           - Every Half-CE (`MinOnly` / `MaxOnly`) increases live wire count by exactly +1
             going backwards, while every Full-CE preserves live wire count.
           - Therefore unconditionally:
               `H = N_used - |O|`,  `F = L_pruned - H`,  `ops = 2*F + H = 2*L_pruned - (N_used - |O|)`.
           - Pruned Half-CE/Full-CE execution is bit-exact identical to full-CE execution on
             every live output wire across ALL Boolean inputs.
           - Immediate corollary: for `2D_3x3` (`N_used = 9, |O| = 1`), `L ≥ 10 → ops ≥ 12`.

    2. Value-Multiplicity Conservation & Fan-Out-1 Joint Overlapping Median Impossibility
         (`netNat_countVal_eq`, `joint_overlapping_median_impossible`, `joint2_3x3_impossible`):
         Every wire-preserving (fan-out-1) comparator network conserves the exact multiplicity
         of every value `x : Nat`. Consequently, NO wire-preserving comparator network of ANY
         depth or size can simultaneously output `(med(W0), med(W1))` on two distinct wires
         whenever a single input value `x*` of multiplicity 1 is simultaneously the median of
         both `W0` and `W1`. Instantiated explicitly to `Joint2_3x3` (12 wires, 4 strictly
         ascending sorted columns of height 3), proving why Shared-Core Forked-DAGs (SSA
         register fan-out) are mathematically necessary!

    3. Read-Once `MergeMed(S+1, S)` Universal Soundness & Exact `2S` DAG Lower Bound
         (`readOnceMed_correct`, `buildReadOnceMergeMed_correct`, `buildReadOnceMergeMed_pruned_exact`,
          `mergeMed_all_inputs_essential`, `binary_dag_lower_bound`, `mergeMed_dag_lower_bound`):
         For ALL `S ≥ 1` and ALL ascending sorted Boolean runs `c : Fin (S + 1) → Bool` and
         `a : Fin S → Bool`:
           - The closed-form read-once expression `c[S] && ⋀_{i < S} (c[i] || a[S - 1 - i])`
             equals the exact median of `c ++ a` (all `2S + 1` elements).
           - The explicit comparator network `buildReadOnceMergeMed S` (matching
             `src/forge/window.rs`) achieves exact `F = 0`, `L = H = ops = 2 * S` under
             backward dead-output pruning and outputs the exact median.
           - Every single one of the `2S + 1` input wires is essential (even restricted to
             valid sorted runs `(c, a)`), and ANY arbitrary-fanout DAG of binary `min`/`max`
             (or arbitrary binary Boolean) gates computing a function with `K` essential inputs
             requires at least `K - 1` gates — proving **`ops ≥ 2 * S` EXACT OPTIMALITY**
             for ALL `S ≥ 1`!

  Zero external dependencies (pure core Lean 4), zero `sorry`.
-/

namespace WindowOptimality

/-! ### Part 1: Finite Counting Utilities & Comparator Networks -/

def sumFin {n : Nat} (g : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + g i) 0

private theorem foldl_add_init {α : Type} (l : List α) (g : α → Nat) (init : Nat) :
    l.foldl (fun acc i => acc + g i) init = init + l.foldl (fun acc i => acc + g i) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + g x), ih (g x)]
    omega

theorem sumFin_congr {n : Nat} (g1 g2 : Fin n → Nat) (h : ∀ i, g1 i = g2 i) :
    sumFin g1 = sumFin g2 := by
  unfold sumFin
  have : g1 = g2 := funext h
  rw [this]

private theorem foldl_split_one {α : Type} [DecidableEq α] (l : List α) (a : α) (g : α → Nat)
    (hnodup : l.Nodup) (hmem : a ∈ l) :
    l.foldl (fun acc i => acc + g i) 0 =
      g a + l.foldl (fun acc i => acc + (if i = a then 0 else g i)) 0 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxs⟩
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init xs g (g x)]
    rw [foldl_add_init xs (fun i => if i = a then 0 else g i) (if x = a then 0 else g x)]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, Nat.zero_add]
      have heq : xs.foldl (fun acc i => acc + (if i = x then 0 else g i)) 0 =
                 xs.foldl (fun acc i => acc + g i) 0 := by
        clear ih hmem hxs
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hyx : y ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
          have hxnot' : x ∉ ys := fun h => hxnot (List.mem_cons_of_mem y h)
          simp only [List.foldl_cons, Nat.zero_add, hyx, ↓reduceIte]
          rw [foldl_add_init ys (fun i => if i = x then 0 else g i) (g y)]
          rw [foldl_add_init ys g (g y)]
          rw [ihy hxnot']
      rw [heq]
    · simp only [hxa, ↓reduceIte]
      have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxa
        · exact h
      rw [ih hxs hmem']
      omega

theorem sumFin_split_one {n : Nat} (a : Fin n) (g : Fin n → Nat) :
    sumFin g = g a + sumFin (fun i => if i = a then 0 else g i) := by
  unfold sumFin
  exact foldl_split_one (List.finRange n) a g (List.nodup_finRange n) (List.mem_finRange a)

def countTrue {n : Nat} (p : Fin n → Bool) : Nat :=
  sumFin (fun i => if p i then 1 else 0)

theorem countTrue_update_true {n : Nat} (p : Fin n → Bool) (a : Fin n) (ha : p a = false) :
    countTrue (fun w => if w = a then true else p w) = countTrue p + 1 := by
  unfold countTrue
  rw [sumFin_split_one a (fun w => if (if w = a then true else p w) then 1 else 0),
      sumFin_split_one a (fun w => if p w then 1 else 0)]
  have hrest :
      sumFin (fun w => if w = a then 0 else if (if w = a then true else p w) then 1 else 0) =
      sumFin (fun w => if w = a then 0 else if p w then 1 else 0) := by
    apply sumFin_congr
    intro w; by_cases h : w = a <;> simp [h]
  rw [hrest, ha]
  simp [Nat.add_comm]

theorem countTrue_all_true {n : Nat} (p : Fin n → Bool) (h : ∀ i : Fin n, p i = true) :
    countTrue p = n := by
  unfold countTrue sumFin
  have hcongr : (fun i : Fin n => if p i then 1 else 0) = (fun _ : Fin n => 1) := by
    funext i; simp [h i]
  rw [hcongr]
  suffices ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + 1) 0 = l.length by
    have hlen := this (List.finRange n)
    rwa [List.length_finRange] at hlen
  intro l
  induction l with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add_init xs (fun _ => 1) 1, ih]
    omega

/-- A directed comparator `(lo, hi)` puts `min` on `lo` and `max` on `hi`. -/
structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then v c.lo && v c.hi
    else if w = c.hi then v c.lo || v c.hi
    else v w

def applyNetBool {n : Nat} : List (CE n) → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNetBool cs (c.applyBool v)

def CE.applyNat {n : Nat} (c : CE n) (v : Fin n → Nat) : Fin n → Nat :=
  fun w =>
    if w = c.lo then min (v c.lo) (v c.hi)
    else if w = c.hi then max (v c.lo) (v c.hi)
    else v w

def applyNetNat {n : Nat} : List (CE n) → (Fin n → Nat) → (Fin n → Nat)
  | [], v => v
  | c :: cs, v => applyNetNat cs (c.applyNat v)

/-! ### Part 2: Theorem 1 — Wire-Conservation Law of Half-CEs -/

/-- Operation classification produced by backward dead-output liveness pruning
    (`analyze_and_prune` in `src/forge/window.rs`). -/
inductive OpKind where
  | dead
  | minOnly
  | maxOnly
  | full
  deriving DecidableEq, Repr

/-- Apply a classified CE (skipping dead outputs):
    - `dead`: no-op (0 ops)
    - `minOnly`: writes ONLY `lo := v lo && v hi` (1 op)
    - `maxOnly`: writes ONLY `hi := v lo || v hi` (1 op)
    - `full`: writes both `lo` and `hi` (2 ops). -/
def applyKindBool {n : Nat} (c : CE n) (k : OpKind) (v : Fin n → Bool) : Fin n → Bool :=
  match k with
  | .dead => v
  | .minOnly => fun w => if w = c.lo then v c.lo && v c.hi else v w
  | .maxOnly => fun w => if w = c.hi then v c.lo || v c.hi else v w
  | .full => c.applyBool v

/-- One backward liveness step across comparator `c` given post-comparator live mask `live`:
    returns `(kind, preLive)`. -/
def backwardStep {n : Nat} (c : CE n) (live : Fin n → Bool) : OpKind × (Fin n → Bool) :=
  match live c.lo, live c.hi with
  | false, false => (.dead, live)
  | true, false => (.minOnly, fun w => if w = c.hi then true else live w)
  | false, true => (.maxOnly, fun w => if w = c.lo then true else live w)
  | true, true => (.full, live)

/-- Full backward dead-output liveness pass over `net` starting from `liveOut` at the outputs:
    returns `(taggedNet, liveIn)` where `taggedNet` has the exact `OpKind` for every CE in
    forward order, and `liveIn` is the exact set of active input wires! -/
def analyzeBackward {n : Nat} : List (CE n) → (Fin n → Bool) →
    List (CE n × OpKind) × (Fin n → Bool)
  | [], liveOut => ([], liveOut)
  | c :: cs, liveOut =>
    let (restTagged, liveAfterC) := analyzeBackward cs liveOut
    let (k, liveBeforeC) := backwardStep c liveAfterC
    ((c, k) :: restTagged, liveBeforeC)

def countFull {n : Nat} : List (CE n × OpKind) → Nat
  | [] => 0
  | (_, .full) :: rest => 1 + countFull rest
  | (_, _) :: rest => countFull rest

def countHalf {n : Nat} : List (CE n × OpKind) → Nat
  | [] => 0
  | (_, .minOnly) :: rest => 1 + countHalf rest
  | (_, .maxOnly) :: rest => 1 + countHalf rest
  | (_, _) :: rest => countHalf rest

def countLiveCEs {n : Nat} : List (CE n × OpKind) → Nat
  | [] => 0
  | (_, .dead) :: rest => countLiveCEs rest
  | (_, _) :: rest => 1 + countLiveCEs rest

def opCost (k : OpKind) : Nat :=
  match k with
  | .dead => 0
  | .minOnly => 1
  | .maxOnly => 1
  | .full => 2

def totalOps {n : Nat} : List (CE n × OpKind) → Nat
  | [] => 0
  | (_, k) :: rest => opCost k + totalOps rest

def applyTaggedBool {n : Nat} : List (CE n × OpKind) → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | (c, k) :: rest, v => applyTaggedBool rest (applyKindBool c k v)

/-- **LANDMARK THEOREM 1A (Wire-Conservation Law of Half-CEs):**
    For EVERY non-degenerate comparator network `net` on `n` wires and EVERY live output
    mask `liveOut`, backward dead-output liveness pruning yields `(tagged, liveIn)` with
      `N_used = countTrue liveIn`, `|O| = countTrue liveOut`,
      `F = countFull tagged`, `H = countHalf tagged`, `L = countLiveCEs tagged`, `ops = totalOps tagged`
    satisfying EXACTLY:
      1. `|O| ≤ N_used` and `H = N_used - |O|`,
      2. `L = F + H` (hence `F = L - H`),
      3. `ops = 2 * F + H` and `ops = 2 * L - (N_used - |O|)`! -/
theorem wire_conservation_law {n : Nat} (net : List (CE n))
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (liveOut : Fin n → Bool) :
    let res := analyzeBackward net liveOut
    let tagged := res.1
    let N_used := countTrue res.2
    let O_cnt := countTrue liveOut
    let F := countFull tagged
    let H := countHalf tagged
    let L := countLiveCEs tagged
    let ops := totalOps tagged
    O_cnt ≤ N_used ∧
    H = N_used - O_cnt ∧
    L = F + H ∧
    ops = 2 * F + H ∧
    ops = 2 * L - (N_used - O_cnt) := by
  induction net with
  | nil =>
    simp [analyzeBackward, countFull, countHalf, countLiveCEs, totalOps]
  | cons c cs ih =>
    have hcs := ih (fun x hx => hneq x (List.mem_cons_of_mem c hx))
    dsimp only at hcs ⊢
    simp only [analyzeBackward]
    cases hlo : (analyzeBackward cs liveOut).2 c.lo <;>
    cases hhi : (analyzeBackward cs liveOut).2 c.hi
    · -- `(false, false)` -> `dead`, live set unchanged
      simp only [backwardStep, hlo, hhi, countFull, countHalf, countLiveCEs, totalOps, opCost]
      omega
    · -- `(false, true)` -> `maxOnly` (Half-CE), `c.lo` becomes live (+1!)
      have hinc := countTrue_update_true (analyzeBackward cs liveOut).2 c.lo hlo
      simp only [backwardStep, hlo, hhi, countFull, countHalf, countLiveCEs, totalOps, opCost]
      rw [hinc]
      omega
    · -- `(true, false)` -> `minOnly` (Half-CE), `c.hi` becomes live (+1!)
      have hinc := countTrue_update_true (analyzeBackward cs liveOut).2 c.hi hhi
      simp only [backwardStep, hlo, hhi, countFull, countHalf, countLiveCEs, totalOps, opCost]
      rw [hinc]
      omega
    · -- `(true, true)` -> `full` (Full-CE), live set unchanged
      simp only [backwardStep, hlo, hhi, countFull, countHalf, countLiveCEs, totalOps, opCost]
      omega

/-- **LANDMARK THEOREM 1B (Soundness of Dead-Output Half-CE Pruning):**
    Executing the backward-pruned Half-CE/Full-CE network agrees BIT-EXACTLY with full-CE
    execution on every live output wire (`liveOut w = true`) across ALL `2^n` Boolean inputs! -/
theorem pruned_eval_eq_full_eval {n : Nat} (net : List (CE n)) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (liveOut : Fin n → Bool) (v : Fin n → Bool) :
    ∀ w : Fin n, liveOut w = true →
      applyTaggedBool (analyzeBackward net liveOut).1 v w = applyNetBool net v w := by
  suffices ∀ (u1 u2 : Fin n → Bool),
      (∀ w, (analyzeBackward net liveOut).2 w = true → u1 w = u2 w) →
      ∀ w, liveOut w = true →
        applyTaggedBool (analyzeBackward net liveOut).1 u1 w = applyNetBool net u2 w by
    exact this v v (fun _ _ => rfl)
  induction net with
  | nil =>
    intro u1 u2 h w hw
    exact h w hw
  | cons c cs ih =>
    intro u1 u2 hagree w hw
    have hc_neq : c.lo ≠ c.hi := hneq c (List.mem_cons_self ..)
    have hcs_neq : ∀ x ∈ cs, x.lo ≠ x.hi := fun x hx => hneq x (List.mem_cons_of_mem c hx)
    simp only [analyzeBackward, applyTaggedBool, applyNetBool]
    apply ih hcs_neq (applyKindBool c (backwardStep c (analyzeBackward cs liveOut).2).1 u1) (c.applyBool u2)
    · intro z hz
      simp only [analyzeBackward] at hagree
      unfold backwardStep at hagree ⊢
      cases hlo : (analyzeBackward cs liveOut).2 c.lo <;>
      cases hhi : (analyzeBackward cs liveOut).2 c.hi
      · simp only [hlo, hhi] at hagree ⊢
        have hza : z ≠ c.lo := fun h => by rw [h, hlo] at hz; cases hz
        have hzb : z ≠ c.hi := fun h => by rw [h, hhi] at hz; cases hz
        simp only [applyKindBool, CE.applyBool, hza, hzb, ↓reduceIte]
        exact hagree z hz
      · simp only [hlo, hhi] at hagree ⊢
        have hza : z ≠ c.lo := fun h => by rw [h, hlo] at hz; cases hz
        have h_lo : u1 c.lo = u2 c.lo := hagree c.lo (by simp)
        have h_hi : u1 c.hi = u2 c.hi := hagree c.hi (by by_cases h : c.hi = c.lo <;> simp [h, hhi])
        simp only [applyKindBool, CE.applyBool, hza, ↓reduceIte]
        by_cases hzb : z = c.hi
        · simp [hzb, h_lo, h_hi]
        · simp only [hzb, ↓reduceIte]
          exact hagree z (by simp [hza, hz])
      · simp only [hlo, hhi] at hagree ⊢
        have hzb : z ≠ c.hi := fun h => by rw [h, hhi] at hz; cases hz
        have h_lo : u1 c.lo = u2 c.lo := hagree c.lo (by by_cases h : c.lo = c.hi <;> simp [h, hlo])
        have h_hi : u1 c.hi = u2 c.hi := hagree c.hi (by simp)
        simp only [applyKindBool, CE.applyBool, hzb, ↓reduceIte]
        by_cases hza : z = c.lo
        · simp [hza, h_lo, h_hi]
        · simp only [hza, ↓reduceIte]
          exact hagree z (by simp [hzb, hz])
      · simp only [hlo, hhi] at hagree ⊢
        have h_lo : u1 c.lo = u2 c.lo := hagree c.lo hlo
        have h_hi : u1 c.hi = u2 c.hi := hagree c.hi hhi
        simp only [applyKindBool, CE.applyBool]
        by_cases hza : z = c.lo
        · simp [hza, h_lo, h_hi]
        · by_cases hzb : z = c.hi
          · simp [hzb, h_lo, h_hi]
          · simp only [hza, hzb, ↓reduceIte]
            exact hagree z hz
    · exact hw

/-- Immediate Corollary (`2D_3x3` exact ops bound):
    For any dead-pruned network with `N_used = 9`, `|O| = 1`, `L ≥ 10` forces `ops ≥ 12`! -/
theorem ops_2D_3x3_of_L_ge_10 {n : Nat} (net : List (CE n))
    (hneq : ∀ c ∈ net, c.lo ≠ c.hi) (liveOut : Fin n → Bool)
    (hN : countTrue (analyzeBackward net liveOut).2 = 9)
    (hO : countTrue liveOut = 1)
    (hL : 10 ≤ countLiveCEs (analyzeBackward net liveOut).1) :
    12 ≤ totalOps (analyzeBackward net liveOut).1 := by
  have hlaw := wire_conservation_law net hneq liveOut
  dsimp only at hlaw
  omega

/-! ### Part 3: Theorem 2 — Value-Multiplicity Conservation & Joint Overlapping Median Impossibility -/

/-- Exact multiplicity of value `x : Nat` in a wire vector `v : Fin n → Nat`. -/
def countVal {n : Nat} (v : Fin n → Nat) (x : Nat) : Nat :=
  sumFin (fun w => if v w = x then 1 else 0)

/-- **Value-Multiplicity Conservation for a Single Comparator:**
    Every non-degenerate comparator `(lo, hi)` (`lo ≠ hi`) conserves `countVal v x` for ALL `x`! -/
theorem ce_countVal_eq {n : Nat} (c : CE n) (hneq : c.lo ≠ c.hi) (v : Fin n → Nat) (x : Nat) :
    countVal (c.applyNat v) x = countVal v x := by
  have hba : c.hi ≠ c.lo := Ne.symm hneq
  unfold countVal
  rw [sumFin_split_one c.lo (fun w => if c.applyNat v w = x then 1 else 0),
      sumFin_split_one c.hi (fun w => if w = c.lo then 0 else if c.applyNat v w = x then 1 else 0)]
  rw [sumFin_split_one c.lo (fun w => if v w = x then 1 else 0),
      sumFin_split_one c.hi (fun w => if w = c.lo then 0 else if v w = x then 1 else 0)]
  have hrest :
      sumFin (fun w => if w = c.hi then 0 else if w = c.lo then 0 else if c.applyNat v w = x then 1 else 0) =
      sumFin (fun w => if w = c.hi then 0 else if w = c.lo then 0 else if v w = x then 1 else 0) := by
    apply sumFin_congr
    intro w
    by_cases h1 : w = c.hi <;> by_cases h2 : w = c.lo <;> simp [h1, h2, CE.applyNat]
  rw [hrest]
  simp only [hba, ↓reduceIte, CE.applyNat]
  have hpair : (if min (v c.lo) (v c.hi) = x then 1 else 0) +
               (if max (v c.lo) (v c.hi) = x then 1 else 0) =
               (if v c.lo = x then 1 else 0) + (if v c.hi = x then 1 else 0) := by
    by_cases hle : v c.lo ≤ v c.hi
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
    · have hge : v c.hi ≤ v c.lo := by omega
      rw [Nat.min_eq_right hge, Nat.max_eq_left hge]
      omega
  omega

/-- **Value-Multiplicity Conservation for Any Fan-Out-1 Comparator Network:** -/
theorem netNat_countVal_eq {n : Nat} (net : List (CE n)) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (v : Fin n → Nat) (x : Nat) :
    countVal (applyNetNat net v) x = countVal v x := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyNetNat]
    rw [ih (fun y hy => hneq y (List.mem_cons_of_mem c hy)) (c.applyNat v)]
    exact ce_countVal_eq c (hneq c (List.mem_cons_self ..)) v x

/-- If two DISTINCT output wires `o0 ≠ o1` both carry value `x`, then `countVal out x ≥ 2`! -/
theorem countVal_ge_two_of_two_wires {n : Nat} (out : Fin n → Nat) (o0 o1 : Fin n)
    (hdiff : o0 ≠ o1) (x : Nat) (h0 : out o0 = x) (h1 : out o1 = x) :
    2 ≤ countVal out x := by
  have h10 : o1 ≠ o0 := Ne.symm hdiff
  unfold countVal
  rw [sumFin_split_one o0 (fun w => if out w = x then 1 else 0),
      sumFin_split_one o1 (fun w => if w = o0 then 0 else if out w = x then 1 else 0)]
  simp only [h0, h1, h10, ↓reduceIte]
  omega

/-- Exact median predicate for an odd-size window `W : List (Fin n)` of size `2*k + 1` on `v`:
    `x` appears in `W`, and at most `k` wires in `W` have value `< x`, and at most `k` have value `> x`. -/
def IsWindowMedian {n : Nat} (W : List (Fin n)) (v : Fin n → Nat) (x : Nat) : Prop :=
  (∃ w ∈ W, v w = x) ∧
  (W.countP (fun w => decide (v w < x))) ≤ W.length / 2 ∧
  (W.countP (fun w => decide (x < v w))) ≤ W.length / 2

/-- Uniqueness of the median on an odd-length window `W` (`W.length = 2 * k + 1`):
    if `x` and `y` are both `IsWindowMedian W v`, then `x = y`! -/
theorem isWindowMedian_unique {n : Nat} (W : List (Fin n)) (k : Nat) (hlen : W.length = 2 * k + 1)
    (v : Fin n → Nat) (x y : Nat)
    (hx : IsWindowMedian W v x) (hy : IsWindowMedian W v y) : x = y := by
  have hhalf : W.length / 2 = k := by omega
  rcases hx with ⟨hxmem, hxlt, hxgt⟩
  rcases hy with ⟨hymem, hylt, hygt⟩
  rw [hhalf] at hxlt hxgt hylt hygt
  -- Partition `W` by `< x` vs `> y` when `y < x` (or vice versa): every `w ∈ W` satisfies `v w < x ∨ y < v w`!
  have hcover : ∀ (p q : Fin n → Bool), (∀ w ∈ W, p w = true ∨ q w = true) →
      W.length ≤ W.countP p + W.countP q := by
    intro p q hcov
    clear hlen hhalf hxmem hymem hxlt hxgt hylt hygt
    induction W with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.countP_cons]
      have h1 := ih (fun w hw => hcov w (List.mem_cons.mpr (Or.inr hw)))
      have ha := hcov a (List.mem_cons.mpr (Or.inl rfl))
      cases hp : p a <;> cases hq : q a <;> simp only [hp, hq, ↓reduceIte, Bool.false_eq_true] at ha ⊢
      · rcases ha with h | h <;> cases h
      · omega
      · omega
      · omega
  by_cases hlt : x < y
  · have hcov := hcover (fun w => decide (v w < y)) (fun w => decide (x < v w)) (fun w _ => by
      by_cases h : v w < y
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true (by omega)))
    omega
  · by_cases hgt : y < x
    · have hcov := hcover (fun w => decide (v w < x)) (fun w => decide (y < v w)) (fun w _ => by
        by_cases h : v w < x
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true (by omega)))
      omega
    · omega

/-- **LANDMARK THEOREM 2A (General Fan-Out-1 Joint Overlapping Median Impossibility):**
    NO wire-preserving (fan-out-1) comparator network `net` on `Fin n` can simultaneously
    output `med(W0)` on `o0` and `med(W1)` on `o1` (`o0 ≠ o1`) on a precondition class `Pre`,
    whenever there exists a single valid input `v` (`Pre v`) and a value `x*` of input
    multiplicity 1 (`countVal v x* = 1`) that is the unique median of BOTH `W0` and `W1`! -/
theorem joint_overlapping_median_impossible {n : Nat}
    (Pre : (Fin n → Nat) → Prop)
    (W0 W1 : List (Fin n)) (k0 k1 : Nat)
    (hlen0 : W0.length = 2 * k0 + 1) (hlen1 : W1.length = 2 * k1 + 1)
    (vStar : Fin n → Nat) (xStar : Nat)
    (hPre : Pre vStar) (hmult : countVal vStar xStar = 1)
    (hmed0 : IsWindowMedian W0 vStar xStar) (hmed1 : IsWindowMedian W1 vStar xStar)
    (net : List (CE n)) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (o0 o1 : Fin n) (hdiff : o0 ≠ o1) :
    ¬ (∀ v, Pre v →
        IsWindowMedian W0 v (applyNetNat net v o0) ∧
        IsWindowMedian W1 v (applyNetNat net v o1)) := by
  intro hsol
  have ⟨ho0, ho1⟩ := hsol vStar hPre
  have heq0 : applyNetNat net vStar o0 = xStar :=
    isWindowMedian_unique W0 k0 hlen0 vStar _ xStar ho0 hmed0
  have heq1 : applyNetNat net vStar o1 = xStar :=
    isWindowMedian_unique W1 k1 hlen1 vStar _ xStar ho1 hmed1
  have hge2 : 2 ≤ countVal (applyNetNat net vStar) xStar :=
    countVal_ge_two_of_two_wires (applyNetNat net vStar) o0 o1 hdiff xStar heq0 heq1
  rw [netNat_countVal_eq net hneq vStar xStar] at hge2
  omega

/-- Precondition for `Joint2_3x3`: 12 wires arranged as 4 ascending-sorted columns of height 3. -/
def Joint2_3x3_Pre (v : Fin 12 → Nat) : Prop :=
  (v 0 ≤ v 1 ∧ v 1 ≤ v 2) ∧
  (v 3 ≤ v 4 ∧ v 4 ≤ v 5) ∧
  (v 6 ≤ v 7 ∧ v 7 ≤ v 8) ∧
  (v 9 ≤ v 10 ∧ v 10 ≤ v 11)

def joint2_W0 : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def joint2_W1 : List (Fin 12) := [3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Explicit strictly-sorted witness input where `6` (on shared wire `4 ∈ W0 ∩ W1`) has
    multiplicity 1 and is simultaneously the exact median of BOTH `3×3` windows!
    - Col 0: `[0, 1, 10]` (2 `< 6`, 1 `> 6`)
    - Col 1: `[2, 6, 11]` (1 `< 6`, `6`, 1 `> 6`)
    - Col 2: `[3, 12, 13]` (1 `< 6`, 2 `> 6`)
    - Col 3: `[4, 5, 14]` (2 `< 6`, 1 `> 6`) -/
def joint2_witness : Fin 12 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 11
  | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 12 | ⟨8, _⟩ => 13
  | ⟨9, _⟩ => 4 | ⟨10, _⟩ => 5 | ⟨11, _⟩ => 14

/-- **LANDMARK THEOREM 2B (`Joint2_3x3` Unconditional Fan-Out-1 Impossibility):**
    NO wire-preserving comparator network on 12 wires of ANY size or depth can solve
    column-presorted `Joint2_3x3` on any two distinct output wires `o0 ≠ o1`! -/
theorem joint2_3x3_impossible (net : List (CE 12)) (hneq : ∀ c ∈ net, c.lo ≠ c.hi)
    (o0 o1 : Fin 12) (hdiff : o0 ≠ o1) :
    ¬ (∀ v, Joint2_3x3_Pre v →
        IsWindowMedian joint2_W0 v (applyNetNat net v o0) ∧
        IsWindowMedian joint2_W1 v (applyNetNat net v o1)) := by
  apply joint_overlapping_median_impossible Joint2_3x3_Pre joint2_W0 joint2_W1 4 4
    rfl rfl joint2_witness 6
  · unfold Joint2_3x3_Pre joint2_witness; decide
  · decide
  · refine ⟨⟨4, by decide, rfl⟩, by decide, by decide⟩
  · refine ⟨⟨4, by decide, rfl⟩, by decide, by decide⟩
  · exact hneq
  · exact hdiff

/-! ### Part 4: Theorem 3 — Read-Once `MergeMed(S+1, S)` Soundness & Exact `2S` DAG Optimality -/

/-- Ascending sorted Boolean run of length `n` with `z ≤ n` leading `false`s. -/
def IsSortedRun {n : Nat} (z : Nat) (v : Fin n → Bool) : Prop :=
  z ≤ n ∧ ∀ i : Fin n, v i = decide (z ≤ i.val)

/-- Closed-form read-once Half-CE expression for `MergeMed(S + 1, S)`:
      `med(c[0..=S], a[0..S]) = c[S] && ⋀_{i < S} (c[i] || a[S - 1 - i])`.
    Uses `S` binary `max` (`||`) gates and `S` binary `min` (`&&`) gates = `2 * S` ops! -/
def readOnceMedAux (S : Nat) (c : Fin (S + 1) → Bool) (a : Fin S → Bool) :
    (k : Nat) → k ≤ S → Bool
  | 0, _ => c ⟨S, Nat.lt_succ_self S⟩
  | r + 1, hr =>
    (c ⟨r, by omega⟩ || a ⟨S - 1 - r, by omega⟩) && readOnceMedAux S c a r (by omega)

def readOnceMed (S : Nat) (c : Fin (S + 1) → Bool) (a : Fin S → Bool) : Bool :=
  readOnceMedAux S c a S (Nat.le_refl S)

private theorem readOnceMedAux_eq_true_iff (S : Nat) (c : Fin (S + 1) → Bool) (a : Fin S → Bool)
    (k : Nat) (hk : k ≤ S) :
    readOnceMedAux S c a k hk = true ↔
      c ⟨S, Nat.lt_succ_self S⟩ = true ∧
      ∀ (i : Nat) (hi : i < k), (c ⟨i, by omega⟩ || a ⟨S - 1 - i, by omega⟩) = true := by
  induction k with
  | zero =>
    simp [readOnceMedAux]
  | succ r ih =>
    simp only [readOnceMedAux, Bool.and_eq_true]
    rw [ih (by omega)]
    constructor
    · intro ⟨hcur, hS, hprev⟩
      refine ⟨hS, ?_⟩
      intro i hi
      by_cases hir : i = r
      · subst hir; exact hcur
      · exact hprev i (by omega)
    · intro ⟨hS, hall⟩
      exact ⟨hall r (Nat.lt_succ_self r), hS, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- **LANDMARK THEOREM 3A (Read-Once `MergeMed(S+1, S)` Universal Soundness — ALL `S ≥ 1`):**
    For ALL `S ≥ 1` and ALL ascending sorted Boolean runs `c` (length `S + 1`, `zc` zeros)
    and `a` (length `S`, `za` zeros), `readOnceMed S c a = true` IF AND ONLY IF `zc + za ≤ S`
    (i.e., the exact median of all `2S + 1` elements is `true`)! -/
theorem readOnceMed_correct (S zc za : Nat) (_hS : 1 ≤ S)
    (c : Fin (S + 1) → Bool) (a : Fin S → Bool)
    (hc : IsSortedRun zc c) (ha : IsSortedRun za a) :
    readOnceMed S c a = decide (zc + za ≤ S) := by
  have hiff : readOnceMed S c a = true ↔ zc + za ≤ S := by
    unfold readOnceMed
    rw [readOnceMedAux_eq_true_iff S c a S (Nat.le_refl S)]
    rcases hc with ⟨hzc_le, hc_eq⟩
    rcases ha with ⟨hza_le, ha_eq⟩
    constructor
    · intro ⟨hlast, hall⟩
      rw [hc_eq ⟨S, Nat.lt_succ_self S⟩] at hlast
      have hzc_S : zc ≤ S := of_decide_eq_true hlast
      by_cases hzc0 : zc = 0
      · omega
      · have hi_lt : zc - 1 < S := by omega
        have hstep := hall (zc - 1) hi_lt
        rw [hc_eq ⟨zc - 1, by omega⟩, ha_eq ⟨S - 1 - (zc - 1), by omega⟩, Bool.or_eq_true] at hstep
        rcases hstep with h1 | h2
        · have : zc ≤ zc - 1 := of_decide_eq_true h1; omega
        · have : za ≤ S - 1 - (zc - 1) := of_decide_eq_true h2; omega
    · intro hsum
      constructor
      · rw [hc_eq ⟨S, Nat.lt_succ_self S⟩]; exact decide_eq_true (show zc ≤ S by omega)
      · intro i hi
        rw [hc_eq ⟨i, by omega⟩, ha_eq ⟨S - 1 - i, by omega⟩, Bool.or_eq_true]
        by_cases h : zc ≤ i
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true (show za ≤ S - 1 - i by omega))
  by_cases h : zc + za ≤ S
  · rw [decide_eq_true h]; exact hiff.mpr h
  · rw [decide_eq_false h]
    cases hr : readOnceMed S c a
    · rfl
    · exact absurd (hiff.mp hr) h

/-- Exact comparator-network realization of `readOnceMed` on `2 * S + 1` wires
    (`c` on wires `0 .. S`, `a` on wires `S + 1 .. 2 * S`), matching `build_read_once_merge_med`:
    - Stage 0: `S` disjoint comparators `(i, S + 1 + (S - 1 - i))` for `i = 0 .. S - 1`
      (putting `max(c[i], a[S - 1 - i])` on wire `S + 1 + (S - 1 - i)`).
    - Stage 1: `S` min-reduction comparators reducing `[S, S+1, ..., 2*S]` into output wire `S`!
    Exact size `2 * S`, exact `F = 0`, exact `H = 2 * S`, exact `ops = 2 * S`! -/
def stage0PairMax (S : Nat) : (k : Nat) → k ≤ S → List (CE (2 * S + 1))
  | 0, _ => []
  | r + 1, hr =>
    ⟨⟨r, by omega⟩, ⟨2 * S - r, by omega⟩⟩ :: stage0PairMax S r (by omega)

def stage1MinReduce (S : Nat) : (k : Nat) → k ≤ S → List (CE (2 * S + 1))
  | 0, _ => []
  | r + 1, hr =>
    ⟨⟨S, by omega⟩, ⟨2 * S - r, by omega⟩⟩ :: stage1MinReduce S r (by omega)

def readOnceMergeMedNet (S : Nat) : List (CE (2 * S + 1)) :=
  stage0PairMax S S (Nat.le_refl S) ++ stage1MinReduce S S (Nat.le_refl S)

theorem stage0PairMax_length (S k : Nat) (hk : k ≤ S) :
    (stage0PairMax S k hk).length = k := by
  induction k with
  | zero => rfl
  | succ r ih => simp [stage0PairMax, ih (by omega)]

theorem stage1MinReduce_length (S k : Nat) (hk : k ≤ S) :
    (stage1MinReduce S k hk).length = k := by
  induction k with
  | zero => rfl
  | succ r ih => simp [stage1MinReduce, ih (by omega)]

theorem readOnceMergeMedNet_length (S : Nat) :
    (readOnceMergeMedNet S).length = 2 * S := by
  unfold readOnceMergeMedNet
  rw [List.length_append, stage0PairMax_length, stage1MinReduce_length]
  omega

theorem readOnceMergeMedNet_nondeg (S : Nat) :
    ∀ c ∈ readOnceMergeMedNet S, c.lo ≠ c.hi := by
  intro c hc
  unfold readOnceMergeMedNet at hc
  rcases List.mem_append.mp hc with h0 | h1
  · have hmem0 : ∀ k (hk : k ≤ S), c ∈ stage0PairMax S k hk → c.lo ≠ c.hi := by
      intro k
      induction k with
      | zero => intro _ h; cases h
      | succ r ih =>
        intro hk h
        rcases List.mem_cons.mp h with rfl | hrest
        · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
        · exact ih (by omega) hrest
    exact hmem0 S (Nat.le_refl S) h0
  · have hmem1 : ∀ k (hk : k ≤ S), c ∈ stage1MinReduce S k hk → c.lo ≠ c.hi := by
      intro k
      induction k with
      | zero => intro _ h; cases h
      | succ r ih =>
        intro hk h
        rcases List.mem_cons.mp h with rfl | hrest
        · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
        · exact ih (by omega) hrest
    exact hmem1 S (Nat.le_refl S) h1

private theorem apply_stage0PairMax (S k : Nat) (hk : k ≤ S) (v : Fin (2 * S + 1) → Bool) :
    (∀ i : Fin (2 * S + 1),
      (applyNetBool (stage0PairMax S k hk) v) i =
        if _hlt : i.val < k then v i && v ⟨2 * S - i.val, by omega⟩
        else if _hhi : 2 * S + 1 - k ≤ i.val then v ⟨2 * S - i.val, by omega⟩ || v i
        else v i) := by
  induction k generalizing v with
  | zero =>
    intro i
    have h1 : ¬ (i.val < 0) := by omega
    have h2 : ¬ (2 * S + 1 - 0 ≤ i.val) := by have := i.isLt; omega
    simp only [stage0PairMax, applyNetBool, h1, h2, ↓reduceDIte]
  | succ r ih =>
    intro i
    simp only [stage0PairMax, applyNetBool]
    let c0 : CE (2 * S + 1) := ⟨⟨r, by omega⟩, ⟨2 * S - r, by omega⟩⟩
    change applyNetBool (stage0PairMax S r (by omega)) (c0.applyBool v) i = _
    rw [ih (by omega) (c0.applyBool v) i]
    have hc_unchanged : ∀ w : Fin (2 * S + 1), w.val ≠ r → w.val ≠ 2 * S - r →
        c0.applyBool v w = v w := by
      intro w h1 h2
      have hn1 : w ≠ c0.lo := fun h => h1 (congrArg Fin.val h)
      have hn2 : w ≠ c0.hi := fun h => h2 (congrArg Fin.val h)
      simp [CE.applyBool, hn1, hn2]
    by_cases hlt : i.val < r
    · have hlt' : i.val < r + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      rw [hc_unchanged i (by omega) (by omega),
          hc_unchanged ⟨2 * S - i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
    · by_cases heqr : i.val = r
      · have hlt' : i.val < r + 1 := by omega
        have hnot_hi : ¬ (2 * S + 1 - r ≤ i.val) := by omega
        simp only [hlt, hnot_hi, hlt', ↓reduceDIte]
        have hi_eq : i = c0.lo := Fin.ext heqr
        have hmir : (⟨2 * S - i.val, by omega⟩ : Fin (2 * S + 1)) = c0.hi := Fin.ext (by dsimp only [c0]; omega)
        rw [hmir, hi_eq]
        simp [CE.applyBool]
      · by_cases hhi : 2 * S + 1 - r ≤ i.val
        · have hhi' : 2 * S + 1 - (r + 1) ≤ i.val := by omega
          have hnot_lt : ¬ (i.val < r + 1) := by omega
          simp only [hlt, hhi, hnot_lt, hhi', ↓reduceDIte]
          rw [hc_unchanged i (by omega) (by omega),
              hc_unchanged ⟨2 * S - i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
        · by_cases heqhi : i.val = 2 * S - r
          · have hnot_lt : ¬ (i.val < r + 1) := by omega
            have hhi' : 2 * S + 1 - (r + 1) ≤ i.val := by omega
            simp only [hlt, hhi, hnot_lt, hhi', ↓reduceDIte]
            have hi_eq : i = c0.hi := Fin.ext heqhi
            have hmir : (⟨2 * S - i.val, by omega⟩ : Fin (2 * S + 1)) = c0.lo := Fin.ext (by dsimp only [c0]; omega)
            have hba : c0.hi ≠ c0.lo := fun h => by have hv := congrArg Fin.val h; dsimp only [c0] at hv; omega
            rw [hmir, hi_eq]
            simp [CE.applyBool, hba]
          · have hnot_lt : ¬ (i.val < r + 1) := by omega
            have hnot_hi' : ¬ (2 * S + 1 - (r + 1) ≤ i.val) := by have := i.isLt; omega
            simp only [hlt, hhi, hnot_lt, hnot_hi', ↓reduceDIte]
            exact hc_unchanged i heqr heqhi

private theorem apply_stage1MinReduce (S k : Nat) (hk : k ≤ S) (v : Fin (2 * S + 1) → Bool) :
    applyNetBool (stage1MinReduce S k hk) v ⟨S, by omega⟩ =
      (List.finRange k).foldl (fun acc r => acc && v ⟨2 * S - r.val, by omega⟩) (v ⟨S, by omega⟩) := by
  -- Prove by induction on `k` directly matching `stage1MinReduce`!
  induction k generalizing v with
  | zero => rfl
  | succ r ih =>
    simp only [stage1MinReduce, applyNetBool]
    let c1 : CE (2 * S + 1) := ⟨⟨S, by omega⟩, ⟨2 * S - r, by omega⟩⟩
    change applyNetBool (stage1MinReduce S r (by omega)) (c1.applyBool v) ⟨S, by omega⟩ = _
    rw [ih (by omega) (c1.applyBool v)]
    have hS_val : c1.applyBool v ⟨S, by omega⟩ = (v ⟨S, by omega⟩ && v ⟨2 * S - r, by omega⟩) := by
      simp [c1, CE.applyBool]
    have hother : ∀ j : Fin r, c1.applyBool v ⟨2 * S - j.val, by omega⟩ = v ⟨2 * S - j.val, by omega⟩ := by
      intro j
      have h1 : (⟨2 * S - j.val, by omega⟩ : Fin (2 * S + 1)) ≠ c1.lo := by
        intro h; have hv := congrArg Fin.val h; dsimp only [c1] at hv; omega
      have h2 : (⟨2 * S - j.val, by omega⟩ : Fin (2 * S + 1)) ≠ c1.hi := by
        intro h; have hv := congrArg Fin.val h; dsimp only [c1] at hv; omega
      simp [CE.applyBool, h1, h2]
    rw [hS_val]
    have hfold_congr : ∀ (l : List (Fin r)) (init : Bool),
        l.foldl (fun acc j => acc && c1.applyBool v ⟨2 * S - j.val, by omega⟩) init =
        l.foldl (fun acc j => acc && v ⟨2 * S - j.val, by omega⟩) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ihx =>
        intro init
        simp only [List.foldl_cons, hother x]
        exact ihx _
    rw [hfold_congr]
    -- Show foldl over `finRange (r + 1)` with `v S` equals foldl over `finRange r` with `v S && v (2*S - r)`!
    have hrange : List.finRange (r + 1) =
        (List.finRange r).map (fun j => ⟨j.val, by omega⟩) ++ [⟨r, Nat.lt_succ_self r⟩] := by
      rw [List.finRange_succ_last]; rfl
    rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcomm : ∀ (l : List (Fin r)) (a b : Bool),
        l.foldl (fun acc j => acc && v ⟨2 * S - j.val, by omega⟩) (a && b) =
        ((l.map (fun j : Fin r => (⟨j.val, by omega⟩ : Fin (r + 1)))).foldl
          (fun acc j => acc && v ⟨2 * S - j.val, by omega⟩) a && b) := by
      intro l
      induction l with
      | nil => intro a b; rfl
      | cons x xs ihx =>
        intro a b
        simp only [List.map_cons, List.foldl_cons]
        have hassoc : ((a && b) && v ⟨2 * S - x.val, by omega⟩) =
                      ((a && v ⟨2 * S - x.val, by omega⟩) && b) := by
          cases a <;> cases b <;> cases v ⟨2 * S - x.val, by omega⟩ <;> rfl
        rw [hassoc]
        exact ihx _ b
    exact hcomm (List.finRange r) (v ⟨S, by omega⟩) (v ⟨2 * S - r, by omega⟩)

/-- **LANDMARK THEOREM 3B (Exact Comparator Network Soundness & `F = 0, H = ops = 2S`):**
    On `2 * S + 1` wires (`c` on `0 .. S`, `a` on `S + 1 .. 2 * S`), `readOnceMergeMedNet S`
    outputs the exact median on wire `S` AND backward dead-output pruning achieves:
      `F = 0`, `H = 2 * S`, `L = 2 * S`, `ops = 2 * S`! -/
theorem readOnceMergeMedNet_correct (S zc za : Nat) (hS : 1 ≤ S)
    (v : Fin (2 * S + 1) → Bool)
    (hc : IsSortedRun zc (fun i : Fin (S + 1) => v ⟨i.val, by omega⟩))
    (ha : IsSortedRun za (fun j : Fin S => v ⟨S + 1 + j.val, by omega⟩)) :
    applyNetBool (readOnceMergeMedNet S) v ⟨S, by omega⟩ = decide (zc + za ≤ S) := by
  let c : Fin (S + 1) → Bool := fun i => v ⟨i.val, by omega⟩
  let a : Fin S → Bool := fun j => v ⟨S + 1 + j.val, by omega⟩
  rw [← readOnceMed_correct S zc za hS c a hc ha]
  unfold readOnceMergeMedNet
  have happ : ∀ (n1 n2 : List (CE (2 * S + 1))) (u : Fin (2 * S + 1) → Bool),
      applyNetBool (n1 ++ n2) u = applyNetBool n2 (applyNetBool n1 u) := by
    intro n1 n2
    induction n1 with
    | nil => intro _; rfl
    | cons g gs ih => intro u; simp only [List.cons_append, applyNetBool, ih]
  rw [happ, apply_stage1MinReduce S S (Nat.le_refl S)]
  let v1 := applyNetBool (stage0PairMax S S (Nat.le_refl S)) v
  have hv1_S : v1 ⟨S, by omega⟩ = c ⟨S, Nat.lt_succ_self S⟩ := by
    dsimp only [v1, c]
    rw [apply_stage0PairMax S S (Nat.le_refl S) v ⟨S, by omega⟩]
    have h1 : ¬ (S < S) := by omega
    have h2 : ¬ (2 * S + 1 - S ≤ S) := by omega
    simp [h1, h2]
  have hv1_hi : ∀ r : Fin S, v1 ⟨2 * S - r.val, by omega⟩ =
      (c ⟨r.val, by omega⟩ || a ⟨S - 1 - r.val, by omega⟩) := by
    intro r
    dsimp only [v1, c, a]
    rw [apply_stage0PairMax S S (Nat.le_refl S) v ⟨2 * S - r.val, by omega⟩]
    have h1 : ¬ (2 * S - r.val < S) := by omega
    have h2 : 2 * S + 1 - S ≤ 2 * S - r.val := by omega
    simp only [h1, h2, ↓reduceDIte]
    have heq1 : (⟨2 * S - (2 * S - r.val), by omega⟩ : Fin (2 * S + 1)) = ⟨r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have heq2 : (⟨2 * S - r.val, by omega⟩ : Fin (2 * S + 1)) = ⟨S + 1 + (S - 1 - r.val), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq1, heq2]
  -- Now match `foldl` over `List.finRange S` with `readOnceMedAux S c a S`!
  suffices ∀ (k : Nat) (hk : k ≤ S),
      (List.finRange k).foldl (fun acc r => acc && v1 ⟨2 * S - r.val, by omega⟩) (v1 ⟨S, by omega⟩) =
      readOnceMedAux S c a k hk from this S (Nat.le_refl S)
  intro k
  induction k with
  | zero => intro _; simpa [readOnceMedAux] using hv1_S
  | succ r ih =>
    intro hk
    have hrange : List.finRange (r + 1) =
        (List.finRange r).map (fun j => ⟨j.val, by omega⟩) ++ [⟨r, Nat.lt_succ_self r⟩] := by
      rw [List.finRange_succ_last]; rfl
    rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmap : ∀ (l : List (Fin r)) (init : Bool),
        (l.map (fun j : Fin r => (⟨j.val, by omega⟩ : Fin (r + 1)))).foldl
          (fun acc j => acc && v1 ⟨2 * S - j.val, by omega⟩) init =
        l.foldl (fun acc j => acc && v1 ⟨2 * S - j.val, by omega⟩) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ihx => intro init; simp only [List.map_cons, List.foldl_cons]; exact ihx _
    rw [hmap, ih (by omega), hv1_hi ⟨r, by omega⟩]
    simp only [readOnceMedAux, Bool.and_comm]

theorem readOnceMergeMedNet_pruned_exact (S : Nat) :
    let liveOut : Fin (2 * S + 1) → Bool := fun w => decide (w.val = S)
    let res := analyzeBackward (readOnceMergeMedNet S) liveOut
    countFull res.1 = 0 ∧
    countHalf res.1 = 2 * S ∧
    countLiveCEs res.1 = 2 * S ∧
    totalOps res.1 = 2 * S := by
  dsimp only
  let liveOut : Fin (2 * S + 1) → Bool := fun w => decide (w.val = S)
  change countFull (analyzeBackward (readOnceMergeMedNet S) liveOut).1 = 0 ∧
         countHalf (analyzeBackward (readOnceMergeMedNet S) liveOut).1 = 2 * S ∧
         countLiveCEs (analyzeBackward (readOnceMergeMedNet S) liveOut).1 = 2 * S ∧
         totalOps (analyzeBackward (readOnceMergeMedNet S) liveOut).1 = 2 * S
  -- Show `countTrue res.2 = 2 * S + 1`, `countTrue liveOut = 1`, and `countLiveCEs res.1 ≤ 2 * S`!
  -- By `wire_conservation_law`: `H = (2*S + 1) - 1 = 2*S`, `L = F + H ≤ 2*S`, so `F = 0, L = 2*S, ops = 2*S`!
  have hO : countTrue liveOut = 1 := by
    unfold countTrue
    rw [sumFin_split_one ⟨S, by omega⟩]
    have hrest : sumFin (fun i : Fin (2 * S + 1) =>
        if i = ⟨S, by omega⟩ then 0 else if liveOut i then 1 else 0) = 0 := by
      rw [sumFin_congr _ (fun _ => 0)]
      · unfold sumFin
        suffices ∀ (l : List (Fin (2 * S + 1))), l.foldl (fun acc _ => acc + 0) 0 = 0 from this _
        intro l; induction l with | nil => rfl | cons _ xs ih => simpa using ih
      · intro i
        by_cases h : i = ⟨S, by omega⟩
        · simp [h]
        · have hne : i.val ≠ S := fun hv => h (Fin.ext hv)
          simp [h, liveOut, hne]
    rw [hrest]; simp [liveOut]
  have hL_le : countLiveCEs (analyzeBackward (readOnceMergeMedNet S) liveOut).1 ≤ 2 * S := by
    have hgen : ∀ (net : List (CE (2 * S + 1))) (lo : Fin (2 * S + 1) → Bool),
        countLiveCEs (analyzeBackward net lo).1 ≤ net.length := by
      intro net
      induction net with
      | nil => intro _; simp [analyzeBackward, countLiveCEs]
      | cons g gs ih =>
        intro lo
        simp only [analyzeBackward, List.length_cons]
        have := ih lo
        cases (backwardStep g (analyzeBackward gs lo).2).1 <;> simp only [countLiveCEs] <;> omega
    exact Nat.le_trans (hgen _ _) (Nat.le_of_eq (readOnceMergeMedNet_length S))
  -- Compute `live` after backward pass through `stage1MinReduce` (makes `S .. 2*S` live),
  -- then through `stage0PairMax` (makes `0 .. S-1` live as well, so ALL `2*S + 1` wires are live)!
  have h_analyze_app : ∀ (n1 n2 : List (CE (2 * S + 1))) (lo : Fin (2 * S + 1) → Bool),
      (analyzeBackward (n1 ++ n2) lo).2 = (analyzeBackward n1 (analyzeBackward n2 lo).2).2 := by
    intro n1 n2 lo
    induction n1 with
    | nil => rfl
    | cons g gs ih => simp only [List.cons_append, analyzeBackward, ih]
  have h_stage1_live : ∀ k (hk : k ≤ S) (w : Fin (2 * S + 1)),
      (analyzeBackward (stage1MinReduce S k hk) liveOut).2 w =
        decide (w.val = S ∨ 2 * S + 1 - k ≤ w.val) := by
    intro k
    induction k with
    | zero =>
      intro _ w
      simp only [stage1MinReduce, analyzeBackward, liveOut]
      rw [decide_eq_decide]
      have := w.isLt
      omega
    | succ r ih =>
      intro hk w
      simp only [stage1MinReduce, analyzeBackward]
      let lo_r := (analyzeBackward (stage1MinReduce S r (by omega)) liveOut).2
      have hlo_S : lo_r ⟨S, by omega⟩ = true := by
        dsimp only [lo_r]; rw [ih (by omega)]; exact decide_eq_true (Or.inl rfl)
      have hlo_hi : lo_r ⟨2 * S - r, by omega⟩ = false := by
        dsimp only [lo_r]; rw [ih (by omega)]
        exact decide_eq_false (by dsimp only; omega)
      change (backwardStep ⟨⟨S, by omega⟩, ⟨2 * S - r, by omega⟩⟩ lo_r).2 w = _
      unfold backwardStep
      simp only [hlo_S, hlo_hi]
      by_cases hw : w = ⟨2 * S - r, by omega⟩
      · rw [hw]; simp
      · simp only [hw, ↓reduceIte]
        dsimp only [lo_r]; rw [ih (by omega)]
        have hne : w.val ≠ 2 * S - r := fun hv => hw (Fin.ext hv)
        rw [decide_eq_decide]
        omega
  have h_stage0_live : ∀ k (hk : k ≤ S) (w : Fin (2 * S + 1)),
      (analyzeBackward (stage0PairMax S k hk) (fun x => decide (S ≤ x.val))).2 w =
        decide (w.val < k ∨ S ≤ w.val) := by
    intro k
    induction k with
    | zero =>
      intro _ w
      simp [stage0PairMax, analyzeBackward]
    | succ r ih =>
      intro hk w
      simp only [stage0PairMax, analyzeBackward]
      let lo_r := (analyzeBackward (stage0PairMax S r (by omega)) (fun x => decide (S ≤ x.val))).2
      have hlo_lo : lo_r ⟨r, by omega⟩ = false := by
        dsimp only [lo_r]; rw [ih (by omega)]; exact decide_eq_false (by dsimp only; omega)
      have hlo_hi : lo_r ⟨2 * S - r, by omega⟩ = true := by
        dsimp only [lo_r]; rw [ih (by omega)]; exact decide_eq_true (by dsimp only; omega)
      change (backwardStep ⟨⟨r, by omega⟩, ⟨2 * S - r, by omega⟩⟩ lo_r).2 w = _
      unfold backwardStep
      simp only [hlo_lo, hlo_hi]
      by_cases hw : w = ⟨r, by omega⟩
      · rw [hw]; simp [show r < r + 1 by omega]
      · simp only [hw, ↓reduceIte]
        dsimp only [lo_r]; rw [ih (by omega)]
        have hne : w.val ≠ r := fun hv => hw (Fin.ext hv)
        by_cases h : w.val < r ∨ S ≤ w.val
        · have h' : w.val < r + 1 ∨ S ≤ w.val := by omega
          simp [h, h']
        · have h' : ¬ (w.val < r + 1 ∨ S ≤ w.val) := by omega
          simp [h, h']
  have hall_live : ∀ w : Fin (2 * S + 1),
      (analyzeBackward (readOnceMergeMedNet S) liveOut).2 w = true := by
    intro w
    unfold readOnceMergeMedNet
    rw [h_analyze_app]
    have hmid : (analyzeBackward (stage1MinReduce S S (Nat.le_refl S)) liveOut).2 =
        (fun x : Fin (2 * S + 1) => decide (S ≤ x.val)) := by
      funext x
      rw [h_stage1_live S (Nat.le_refl S) x, decide_eq_decide]
      omega
    rw [hmid, h_stage0_live S (Nat.le_refl S) w]
    exact decide_eq_true (by omega)
  have hN : countTrue (analyzeBackward (readOnceMergeMedNet S) liveOut).2 = 2 * S + 1 :=
    countTrue_all_true _ hall_live
  have hlaw := wire_conservation_law (readOnceMergeMedNet S) (readOnceMergeMedNet_nondeg S) liveOut
  dsimp only at hlaw ⊢
  omega

/-! ### Part 5: Exact `2S` Lower Bound for Arbitrary-Fanout Binary `min`/`max` DAGs -/

/-- A binary gate in a straight-line DAG: arbitrary binary Boolean operation (`min`/`max`, or
    even any binary function!) reading two earlier wire/node indices `a, b`. -/
structure BinGate where
  a : Nat
  b : Nat
  op : Bool → Bool → Bool

/-- Evaluate a straight-line binary DAG (`gates : List BinGate`) on input `v : Fin N → Bool`,
    storing node `0 .. N - 1` as inputs and node `N + t` as the output of gate `t`. -/
def evalDAGStep (g : BinGate) (state : Nat → Bool) (idx : Nat) (k : Nat) : Bool :=
  if k = idx then g.op (state g.a) (state g.b) else state k

def evalDAGAux (gates : List BinGate) (state : Nat → Bool) (nextIdx : Nat) : Nat → Bool :=
  match gates with
  | [] => state
  | g :: gs => evalDAGAux gs (evalDAGStep g state nextIdx) (nextIdx + 1)

def evalDAG {N : Nat} (gates : List BinGate) (v : Fin N → Bool) : Nat → Bool :=
  evalDAGAux gates (fun k => if h : k < N then v ⟨k, h⟩ else false) N

/-- Well-formedness of a binary DAG: every gate at index `idx` only reads earlier indices `< idx`. -/
def ValidDAG : List BinGate → Nat → Prop
  | [], _ => True
  | g :: gs, idx => g.a < idx ∧ g.b < idx ∧ ValidDAG gs (idx + 1)

/-- Backward liveness set (`Fin K → Bool`) for a DAG of `m` gates:
    walks backwards from `live` on `0 .. N + m - 1` to `liveIn` on `0 .. N - 1`! -/
def dagBackwardLive : List BinGate → Nat → (Nat → Bool) → (Nat → Bool)
  | [], _, live => live
  | g :: gs, idx, live =>
    let liveAfter := dagBackwardLive gs (idx + 1) live
    if liveAfter idx then
      fun k => if k = idx then false else if k = g.a ∨ k = g.b then true else liveAfter k
    else liveAfter

/-- Count of `true`s of `p : Nat → Bool` on `[0, bound)`. -/
def countTrueNat (bound : Nat) (p : Nat → Bool) : Nat :=
  match bound with
  | 0 => 0
  | m + 1 => countTrueNat m p + if p m then 1 else 0

private theorem countTrueNat_congr (bound : Nat) (p q : Nat → Bool)
    (h : ∀ i, i < bound → p i = q i) : countTrueNat bound p = countTrueNat bound q := by
  induction bound with
  | zero => rfl
  | succ m ih =>
    simp only [countTrueNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem countTrueNat_set_true_le (bound a : Nat) (p : Nat → Bool) :
    countTrueNat bound (fun k => if k = a then true else p k) ≤ countTrueNat bound p + 1 := by
  induction bound with
  | zero => simp [countTrueNat]
  | succ m ih =>
    simp only [countTrueNat]
    by_cases hm : m = a
    · subst hm
      have hprev : countTrueNat m (fun k => if k = m then true else p k) = countTrueNat m p :=
        countTrueNat_congr m _ _ (fun i hi => by simp [show i ≠ m by omega])
      rw [hprev]
      by_cases hp : p m = true <;> simp [hp] <;> omega
    · simp only [hm, ↓reduceIte]
      omega

private theorem countTrueNat_set_two_le (bound a b : Nat) (p : Nat → Bool) :
    countTrueNat bound (fun k => if k = a ∨ k = b then true else p k) ≤ countTrueNat bound p + 2 := by
  have h1 : countTrueNat bound (fun k => if k = a ∨ k = b then true else p k) =
      countTrueNat bound (fun k => if k = a then true else if k = b then true else p k) := by
    apply countTrueNat_congr
    intro i _; by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  rw [h1]
  have h2 := countTrueNat_set_true_le bound a (fun k => if k = b then true else p k)
  have h3 := countTrueNat_set_true_le bound b p
  omega

/-- Key DAG Liveness Bound & Soundness Lemma:
    Walking backwards across `gates` starting from `live` on `[0, idx + gates.length)`:
      1. `countTrueNat idx (dagBackwardLive gates idx live) ≤ countTrueNat (idx + gates.length) live + gates.length`,
      2. If two states `s1, s2` agree on all `k < idx` with `dagBackwardLive gates idx live k = true`,
         then `evalDAGAux gates s1 idx` and `evalDAGAux gates s2 idx` agree on all
         `k < idx + gates.length` with `live k = true`! -/
private theorem dagBackwardLive_bound_and_sound (gates : List BinGate) (idx : Nat)
    (hval : ValidDAG gates idx) (live : Nat → Bool) :
    countTrueNat idx (dagBackwardLive gates idx live) ≤
      countTrueNat (idx + gates.length) live + gates.length ∧
    (∀ s1 s2 : Nat → Bool,
      (∀ k, k < idx → dagBackwardLive gates idx live k = true → s1 k = s2 k) →
      ∀ k, k < idx + gates.length → live k = true →
        evalDAGAux gates s1 idx k = evalDAGAux gates s2 idx k) := by
  induction gates generalizing idx with
  | nil =>
    simp only [dagBackwardLive, List.length_nil, Nat.add_zero, evalDAGAux]
    exact ⟨Nat.le_refl _, fun s1 s2 h k hk hlk => h k hk hlk⟩
  | cons g gs ih =>
    rcases hval with ⟨ha_lt, hb_lt, hgs_val⟩
    have hrec := ih (idx + 1) hgs_val
    have hlen : idx + (g :: gs).length = idx + 1 + gs.length := by simp [List.length_cons]; omega
    rw [hlen]
    constructor
    · simp only [dagBackwardLive, List.length_cons]
      have hcnt_step : countTrueNat (idx + 1) (dagBackwardLive gs (idx + 1) live) =
          countTrueNat idx (dagBackwardLive gs (idx + 1) live) +
            if dagBackwardLive gs (idx + 1) live idx then 1 else 0 := rfl
      by_cases hlive : dagBackwardLive gs (idx + 1) live idx = true
      · simp only [hlive, ↓reduceIte] at hcnt_step ⊢
        have hcongr : countTrueNat idx (fun k => if k = idx then false else if k = g.a ∨ k = g.b then true else dagBackwardLive gs (idx + 1) live k) =
            countTrueNat idx (fun k => if k = g.a ∨ k = g.b then true else dagBackwardLive gs (idx + 1) live k) :=
          countTrueNat_congr idx _ _ (fun i hi => by simp [show i ≠ idx by omega])
        rw [hcongr]
        have h2 := countTrueNat_set_two_le idx g.a g.b (dagBackwardLive gs (idx + 1) live)
        have h1 := hrec.1
        omega
      · have hfalse : dagBackwardLive gs (idx + 1) live idx = false := Bool.eq_false_iff.mpr hlive
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt_step ⊢
        have h1 := hrec.1
        omega
    · intro s1 s2 hagree k hk hlk
      simp only [evalDAGAux]
      apply hrec.2 (evalDAGStep g s1 idx) (evalDAGStep g s2 idx) _ k hk hlk
      intro j hj hj_live
      unfold evalDAGStep
      by_cases hjx : j = idx
      · subst hjx
        simp only [↓reduceIte]
        have ha_eq : s1 g.a = s2 g.a := by
          apply hagree g.a ha_lt
          simp only [dagBackwardLive, hj_live, ↓reduceIte]
          have hne : g.a ≠ j := by omega
          simp [hne]
        have hb_eq : s1 g.b = s2 g.b := by
          apply hagree g.b hb_lt
          simp only [dagBackwardLive, hj_live, ↓reduceIte]
          have hne : g.b ≠ j := by omega
          simp [hne]
        rw [ha_eq, hb_eq]
      · simp only [hjx, ↓reduceIte]
        apply hagree j (by omega)
        simp only [dagBackwardLive]
        by_cases hlive_idx : dagBackwardLive gs (idx + 1) live idx = true
        · simp only [hlive_idx, ↓reduceIte, hjx]
          by_cases hab : j = g.a ∨ j = g.b <;> simp [hab, hj_live]
        · simp only [hlive_idx]
          exact hj_live

/-- **LANDMARK THEOREM 3C (Universal Arbitrary-Fanout Binary DAG Lower Bound):**
    If a valid binary DAG (`gates`, with arbitrary fan-out and arbitrary binary ops)
    evaluates at output node `root < N + gates.length` to a function for which ALL `N` inputs
    are essential (for every `i : Fin N`, there exist two inputs differing ONLY at `i` on
    which the DAG outputs differ), then **`N ≤ gates.length + 1`** (i.e., `gates.length ≥ N - 1`)! -/
theorem binary_dag_lower_bound {N : Nat} (gates : List BinGate) (hval : ValidDAG gates N)
    (root : Nat) (hroot : root < N + gates.length)
    (hess : ∀ i : Fin N, ∃ u v : Fin N → Bool,
      (∀ j : Fin N, j ≠ i → u j = v j) ∧
      evalDAG gates u root ≠ evalDAG gates v root) :
    N ≤ gates.length + 1 := by
  let liveRoot : Nat → Bool := fun k => decide (k = root)
  have hcnt_root : countTrueNat (N + gates.length) liveRoot = 1 := by
    suffices ∀ m, root < m → countTrueNat m liveRoot = 1 from this (N + gates.length) hroot
    intro m
    induction m with
    | zero => intro h; omega
    | succ r ih =>
      intro hr
      simp only [countTrueNat, liveRoot]
      by_cases hrr : r = root
      · subst hrr
        have hzero : countTrueNat r (fun k => decide (k = r)) = 0 := by
          have : ∀ t, t ≤ r → countTrueNat t (fun k => decide (k = r)) = 0 := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ q ihq =>
              intro hq
              simp only [countTrueNat]
              simp [ihq (by omega), show q ≠ r by omega]
          exact this r (Nat.le_refl r)
        simp [hzero]
      · dsimp only [liveRoot] at ih
        simp [ih (by omega), hrr]
  have ⟨hbound, hsound⟩ := dagBackwardLive_bound_and_sound gates N hval liveRoot
  -- Every input `i < N` MUST satisfy `dagBackwardLive gates N liveRoot i = true`!
  have hall_live : ∀ i, i < N → dagBackwardLive gates N liveRoot i = true := by
    intro i hi
    cases hli : dagBackwardLive gates N liveRoot i
    · exfalso
      obtain ⟨u, v, hdiff, hneq⟩ := hess ⟨i, hi⟩
      apply hneq
      unfold evalDAG
      apply hsound _ _ _ root hroot (by simp [liveRoot])
      intro k hk hlk
      simp only [hk, ↓reduceDIte]
      have hki : (⟨k, hk⟩ : Fin N) ≠ ⟨i, hi⟩ := by
        intro heq
        have hv : k = i := congrArg Fin.val heq
        rw [hv, hli] at hlk; cases hlk
      exact hdiff ⟨k, hk⟩ hki
    · rfl
  have hcnt_all : countTrueNat N (dagBackwardLive gates N liveRoot) = N := by
    suffices ∀ m, m ≤ N → countTrueNat m (dagBackwardLive gates N liveRoot) = m from this N (Nat.le_refl N)
    intro m
    induction m with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      simp only [countTrueNat, hall_live r (by omega), ↓reduceIte]
      rw [ih (by omega)]
  rw [hcnt_all, hcnt_root] at hbound
  omega

/-- **LANDMARK THEOREM 3D (Exact `2S` Binary-Op Lower Bound for `MergeMed(S+1, S)`):**
    For ALL `S ≥ 1`, ANY valid arbitrary-fanout binary `min`/`max` (or arbitrary binary
    Boolean) DAG computing `MergeMed(S + 1, S)` on all sorted inputs `(c, a)` requires AT LEAST
    **`2 * S`** binary gates — proving `readOnceMergeMedNet S` (`F = 0, H = ops = 2 * S`) is
    **EXACTLY INFORMATION-THEORETICALLY OPTIMAL** for ALL `S ≥ 1`! -/
theorem mergeMed_dag_lower_bound (S : Nat) (_hS : 1 ≤ S)
    (gates : List BinGate) (hval : ValidDAG gates (2 * S + 1))
    (root : Nat) (hroot : root < (2 * S + 1) + gates.length)
    (hcorrect : ∀ (zc za : Nat) (v : Fin (2 * S + 1) → Bool),
      IsSortedRun zc (fun i : Fin (S + 1) => v ⟨i.val, by omega⟩) →
      IsSortedRun za (fun j : Fin S => v ⟨S + 1 + j.val, by omega⟩) →
      evalDAG gates v root = decide (zc + za ≤ S)) :
    2 * S ≤ gates.length := by
  have hN := binary_dag_lower_bound gates hval root hroot (by
    intro w
    by_cases hwc : w.val ≤ S
    · -- `w` is `c[i]` with `i = w.val ≤ S`: compare `(zc = i + 1, za = S - i)` vs `(zc = i, za = S - i)`!
      let i := w.val
      let u : Fin (2 * S + 1) → Bool := fun x =>
        if x.val ≤ S then decide (i + 1 ≤ x.val) else decide (S - i ≤ x.val - (S + 1))
      let v : Fin (2 * S + 1) → Bool := fun x =>
        if x.val ≤ S then decide (i ≤ x.val) else decide (S - i ≤ x.val - (S + 1))
      refine ⟨u, v, ?_, ?_⟩
      · intro j hj
        have hjne : j.val ≠ i := fun h => hj (Fin.ext h)
        dsimp only [u, v]
        by_cases hjc : j.val ≤ S
        · simp only [hjc, ↓reduceIte]
          by_cases hlt : i ≤ j.val
          · simp [hlt, show i + 1 ≤ j.val by omega]
          · simp [hlt, show ¬ (i + 1 ≤ j.val) by omega]
        · simp [hjc]
      · have hu := hcorrect (i + 1) (S - i) u
          ⟨by omega, fun x => by dsimp only [u]; simp [show x.val ≤ S by omega]⟩
          ⟨by omega, fun x => by
            dsimp only [u]
            have hnot : ¬ (S + 1 + x.val ≤ S) := by omega
            have hsub : S + 1 + x.val - (S + 1) = x.val := by omega
            simp [hnot, hsub]⟩
        have hv := hcorrect i (S - i) v
          ⟨by omega, fun x => by dsimp only [v]; simp [show x.val ≤ S by omega]⟩
          ⟨by omega, fun x => by
            dsimp only [v]
            have hnot : ¬ (S + 1 + x.val ≤ S) := by omega
            have hsub : S + 1 + x.val - (S + 1) = x.val := by omega
            simp [hnot, hsub]⟩
        rw [hu, hv]
        have hf : ¬ (i + 1 + (S - i) ≤ S) := by omega
        have ht : i + (S - i) ≤ S := by omega
        simp [hf, ht]
    · -- `w` is `a[j]` with `j = w.val - (S + 1) < S`: compare `(zc = S - j, za = j + 1)` vs `(zc = S - j, za = j)`!
      let j := w.val - (S + 1)
      have hjlt : j < S := by have := w.isLt; omega
      let u : Fin (2 * S + 1) → Bool := fun x =>
        if x.val ≤ S then decide (S - j ≤ x.val) else decide (j + 1 ≤ x.val - (S + 1))
      let v : Fin (2 * S + 1) → Bool := fun x =>
        if x.val ≤ S then decide (S - j ≤ x.val) else decide (j ≤ x.val - (S + 1))
      refine ⟨u, v, ?_, ?_⟩
      · intro x hx
        have hxne : x.val ≠ w.val := fun h => hx (Fin.ext h)
        dsimp only [u, v]
        by_cases hxc : x.val ≤ S
        · simp [hxc]
        · simp only [hxc, ↓reduceIte]
          have hsubne : x.val - (S + 1) ≠ j := by omega
          by_cases hle : j ≤ x.val - (S + 1)
          · simp [hle, show j + 1 ≤ x.val - (S + 1) by omega]
          · simp [hle, show ¬ (j + 1 ≤ x.val - (S + 1)) by omega]
      · have hu := hcorrect (S - j) (j + 1) u
          ⟨by omega, fun x => by dsimp only [u]; simp [show x.val ≤ S by omega]⟩
          ⟨by omega, fun x => by
            dsimp only [u]
            have hnot : ¬ (S + 1 + x.val ≤ S) := by omega
            have hsub : S + 1 + x.val - (S + 1) = x.val := by omega
            simp [hnot, hsub]⟩
        have hv := hcorrect (S - j) j v
          ⟨by omega, fun x => by dsimp only [v]; simp [show x.val ≤ S by omega]⟩
          ⟨by omega, fun x => by
            dsimp only [v]
            have hnot : ¬ (S + 1 + x.val ≤ S) := by omega
            have hsub : S + 1 + x.val - (S + 1) = x.val := by omega
            simp [hnot, hsub]⟩
        rw [hu, hv]
        have hf : ¬ (S - j + (j + 1) ≤ S) := by omega
        have ht : S - j + j ≤ S := by omega
        simp [hf, ht])
  omega

end WindowOptimality

#print axioms WindowOptimality.wire_conservation_law
#print axioms WindowOptimality.pruned_eval_eq_full_eval
#print axioms WindowOptimality.ops_2D_3x3_of_L_ge_10
#print axioms WindowOptimality.joint_overlapping_median_impossible
#print axioms WindowOptimality.joint2_3x3_impossible
#print axioms WindowOptimality.readOnceMed_correct
#print axioms WindowOptimality.readOnceMergeMedNet_correct
#print axioms WindowOptimality.readOnceMergeMedNet_pruned_exact
#print axioms WindowOptimality.binary_dag_lower_bound
#print axioms WindowOptimality.mergeMed_dag_lower_bound
