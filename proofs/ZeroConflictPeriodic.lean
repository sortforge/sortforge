/-!
# Zero-Conflict Column-Major Periodic SIMD & Exact `+∞` Boundary-Pruning Theorems

Pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
standard axioms only) of the two structural theorems behind SortForge's Pillar 3
PQC / `djbsort`-killer kernels (`src/forge/pqc.rs` and `scripts/bench_pqc_djbsort.cpp`):

1. **Zero-Conflict Column-Major SIMD Execution Theorem (`zeroConflict_gate_simd_eq_scalar`,
   `zeroConflict_net_simd_eq_scalar`, `parallel_stage_disjoint_cols_commute`,
   `conflict_breaks_simd`, `promoted_pqc_kernels_zero_conflict`):**
   - For a periodic cleanup gate `(u, s)` on `g` columns × `R` rows (`u < g, 0 < s`),
     let `q = (u + s) / g` (row shift) and `v = (u + s) % g` (target column).
   - Whenever **`u % g ≠ (u + s) % g`** (zero column conflict, equivalently `u ≠ v`),
     `W`-wide column-major SIMD vector execution across chunks `[0, numChunks * W)`
     with `+∞` top-sentinel padding on rows `r ≥ R`:
     1. Produces the **bit-exact identical result** as sequential row-by-row scalar
        execution on every active row `r < R` and column `c < g`,
     2. Preserves the `+∞` top-sentinel invariant on every padding row `r ≥ R`,
     3. Has **zero intra-register or inter-chunk lane conflicts** (independent of SIMD
        width `W`, chunk alignment, or chunk order!).
   - Conversely, when `u = v` (`conflict_breaks_simd`), SIMD execution diverges from
     scalar row-by-row execution (explicit `q = 1, W = 2` counterexample).
   - Kernel-verified (`decide`) proof that EVERY gate in all four promoted PQC kernels
     `F(4, 4)`, `F(4, 8)`, `F(4, 16)`, and `F(8, 8)` satisfies `ZeroConflict`, and every
     fused `vgate2` / `vgate4` group has pairwise-disjoint columns!

2. **Exact `+∞` Boundary-Pruning Theorem (`applyNet_padTop_eq_prune`,
   `pruneTopPosInf_sorts`, `sort768_to_sort761_sound`):**
   - Formalizes `pruneTopPosInf M net := net.filter (fun c => decide (c.2 < M))`
     (matching `prune_top_pos_inf` in `src/forge/pqc.rs`).
   - Proves unconditionally for ALL `M ≤ N` over ANY bounded totally ordered carrier
     with top sentinel (`min x top = x`, `max x top = top` — instantiated for BOTH
     `Bool` and bounded fixed-width integers `Fin (K + 1)` such as `int32_t` with
     `INT32_MAX`) that if a standard comparator network `net` sorts all `N`-element
     inputs, then `pruneTopPosInf M net` is a standard comparator network on `M` wires
     (with `length ≤ net.length`) that sorts ALL `M`-element inputs!
   - Directly instantiated to `Sort_768 → Sort_761` (OpenSSH `sntrup761`).

Verify with:
```bash
lean proofs/ZeroConflictPeriodic.lean
```
-/

namespace ZeroConflictPeriodic

/-! ### Part 1: Bounded Totally Ordered Carrier with Top Sentinel (`+∞`) -/

/-- A totally ordered value carrier equipped with `min`, `max`, and a top sentinel `top` (`+∞`)
    satisfying `min x top = x` and `max x top = top`. Covers BOTH `Bool` (`top = true`,
    0-1 principle) AND bounded fixed-width integers such as `int32_t` (`top = INT32_MAX`)! -/
structure BoundedLinOrd (α : Type) where
  le : α → α → Prop
  min : α → α → α
  max : α → α → α
  top : α
  min_top : ∀ x, min x top = x
  max_top : ∀ x, max x top = top

/-- Boolean instance (`false ≤ true`, `min = &&`, `max = ||`, `top = true`). -/
def boolBoundedLinOrd : BoundedLinOrd Bool where
  le a b := a = false ∨ b = true
  min a b := a && b
  max a b := a || b
  top := true
  min_top x := by cases x <;> rfl
  max_top x := by cases x <;> rfl

/-- Bounded integer instance on `Fin (K + 1)` (modeling `int32_t` via offset `[0, 2^32 - 1]`
    with `top = K`, e.g., `INT32_MAX`). -/
def finBoundedLinOrd (K : Nat) : BoundedLinOrd (Fin (K + 1)) where
  le a b := a.val ≤ b.val
  min a b := if a.val ≤ b.val then a else b
  max a b := if a.val ≤ b.val then b else a
  top := ⟨K, Nat.lt_succ_self K⟩
  min_top x := by
    have h : x.val ≤ K := Nat.le_of_lt_succ x.isLt
    simp [h]
  max_top x := by
    have h : x.val ≤ K := Nat.le_of_lt_succ x.isLt
    simp [h]

/-! ### Part 2: Theorem 1 — Zero-Conflict Column-Major SIMD Execution Theorem -/

/-- A periodic cleanup gate `(u, s)` on a `g`-column grid:
    for each row `r`, compares logical wire `r * g + u` against `(r * g + u) + s`. -/
structure PGate where
  u : Nat
  s : Nat
  deriving DecidableEq, Repr

/-- Target column `v = (u + s) % g`. -/
def PGate.targetCol (g : Nat) (gt : PGate) : Nat := (gt.u + gt.s) % g

/-- Row shift `q = (u + s) / g`. -/
def PGate.rowShift (g : Nat) (gt : PGate) : Nat := (gt.u + gt.s) / g

/-- Well-formedness of a periodic gate on `g` columns: `u < g` and `0 < s`. -/
def PGate.WellFormed (g : Nat) (gt : PGate) : Prop := gt.u < g ∧ 0 < gt.s

/-- Exact arithmetic identity linking flat logical wire index `r * g + u` and column-major
    coordinates `(c, r)`: adding stride `s` lands at `(targetCol, r + rowShift)`. -/
theorem pgate_flat_index_eq (g r : Nat) (gt : PGate) :
    r * g + gt.u + gt.s = (r + gt.rowShift g) * g + gt.targetCol g := by
  unfold PGate.rowShift PGate.targetCol
  have hdiv := Nat.div_add_mod (gt.u + gt.s) g
  rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm ((gt.u + gt.s) / g) g]
  omega

/-- **Zero-Conflict Condition:** the source column `u % g` and target column `(u + s) % g`
    are distinct! -/
def ZeroConflict (g : Nat) (gt : PGate) : Prop :=
  gt.u % g ≠ (gt.u + gt.s) % g

instance (g : Nat) (gt : PGate) : Decidable (ZeroConflict g gt) :=
  inferInstanceAs (Decidable (gt.u % g ≠ (gt.u + gt.s) % g))

theorem zeroConflict_u_ne_v {g : Nat} {gt : PGate} (hwf : gt.WellFormed g)
    (hzc : ZeroConflict g gt) : gt.u ≠ gt.targetCol g := by
  unfold ZeroConflict at hzc
  unfold PGate.targetCol
  rw [Nat.mod_eq_of_lt hwf.1] at hzc
  exact hzc

/-- Column-major grid: `Grid α := Nat → Nat → α`, indexed as `grid col row`. -/
abbrev Grid (α : Type) := Nat → Nat → α

/-- Top-sentinel (`+∞`) padding invariant: every row `r ≥ R` in every column holds `top`. -/
def TopPadded {α : Type} (B : BoundedLinOrd α) (R : Nat) (grid : Grid α) : Prop :=
  ∀ c r, R ≤ r → grid c r = B.top

/-- Single scalar compare-exchange on row `r` of periodic gate `gt`:
    if `r + q < R`, replaces `(u, r)` with `min` and `(v, r + q)` with `max`. -/
def scalarRowStep {α : Type} (B : BoundedLinOrd α) (g R : Nat) (gt : PGate)
    (r : Nat) (grid : Grid α) : Grid α :=
  let u := gt.u
  let v := gt.targetCol g
  let q := gt.rowShift g
  if r + q < R then
    fun c row =>
      if c = u ∧ row = r then B.min (grid u r) (grid v (r + q))
      else if c = v ∧ row = r + q then B.max (grid u r) (grid v (r + q))
      else grid c row
  else grid

/-- Sequential scalar execution of periodic gate `gt` over rows `0, 1, ..., k - 1`
    in ascending row order (`r = 0, 1, ..., R - 1`). -/
def applyPGateScalarAux {α : Type} (B : BoundedLinOrd α) (g R : Nat) (gt : PGate) :
    Nat → Grid α → Grid α
  | 0, grid => grid
  | k + 1, grid => scalarRowStep B g R gt k (applyPGateScalarAux B g R gt k grid)

def applyPGateScalar {α : Type} (B : BoundedLinOrd α) (g R : Nat) (gt : PGate)
    (grid : Grid α) : Grid α :=
  applyPGateScalarAux B g R gt R grid

/-- All-rows-simultaneous parallel semantics of periodic gate `gt` across ALL rows `r`
    on a `+∞`-padded grid (no ordering or chunking assumptions at all!):
    - Column `u` at row `r` gets `min(grid u r, grid v (r + q))`
    - Column `v` at row `r` (when `q ≤ r`) gets `max(grid u (r - q), grid v r)`
    - Every other cell is unchanged. -/
def applyPGateSimultaneous {α : Type} (B : BoundedLinOrd α) (g : Nat) (gt : PGate)
    (grid : Grid α) : Grid α :=
  let u := gt.u
  let v := gt.targetCol g
  let q := gt.rowShift g
  fun c row =>
    if c = u then B.min (grid u row) (grid v (row + q))
    else if c = v ∧ q ≤ row then B.max (grid u (row - q)) (grid v row)
    else grid c row

/-- Single `W`-wide SIMD vector compare-exchange instruction on chunk `chunk`
    (covering lanes `base .. base + W - 1` where `base = chunk * W`, reading `grid u`
    at `[base, base + W)` and `grid v` at `[base + q, base + q + W)` simultaneously
    into two `W`-lane vector registers, computing `vmin`/`vmax`, and storing back!). -/
def simdChunkStep {α : Type} (B : BoundedLinOrd α) (g W : Nat) (gt : PGate)
    (chunk : Nat) (grid : Grid α) : Grid α :=
  let u := gt.u
  let v := gt.targetCol g
  let q := gt.rowShift g
  let base := chunk * W
  fun c row =>
    if c = u ∧ base ≤ row ∧ row < base + W then
      B.min (grid u row) (grid v (row + q))
    else if c = v ∧ base + q ≤ row ∧ row < base + q + W then
      B.max (grid u (row - q)) (grid v row)
    else grid c row

/-- Sequential loop of `numChunks` `W`-wide SIMD vector instructions (`chunk = 0 .. numChunks - 1`),
    matching the column-major AVX2/NEON vector loop `for (chunk = 0; chunk < numChunks; ++chunk)`. -/
def applyPGateSIMDAux {α : Type} (B : BoundedLinOrd α) (g W : Nat) (gt : PGate) :
    Nat → Grid α → Grid α
  | 0, grid => grid
  | k + 1, grid => simdChunkStep B g W gt k (applyPGateSIMDAux B g W gt k grid)

def applyPGateSIMD {α : Type} (B : BoundedLinOrd α) (g W numChunks : Nat) (gt : PGate)
    (grid : Grid α) : Grid α :=
  applyPGateSIMDAux B g W gt numChunks grid

/-- Key Helper 1: Under `u ≠ v`, `applyPGateScalarAux` over the first `k` rows updates
    ONLY `(u, r)` for `r < k ∧ r + q < R` and `(v, r + q)` for `r < k ∧ r + q < R`,
    reading strictly from the ORIGINAL `grid` (zero loop-carried dependencies!). -/
private theorem applyPGateScalarAux_eq {α : Type} (B : BoundedLinOrd α) (g R : Nat) (gt : PGate)
    (huv : gt.u ≠ gt.targetCol g) (k : Nat) (grid : Grid α) :
    ∀ c row,
      applyPGateScalarAux B g R gt k grid c row =
        let u := gt.u
        let v := gt.targetCol g
        let q := gt.rowShift g
        if c = u ∧ row < k ∧ row + q < R then
          B.min (grid u row) (grid v (row + q))
        else if c = v ∧ q ≤ row ∧ row - q < k ∧ row < R then
          B.max (grid u (row - q)) (grid v row)
        else grid c row := by
  induction k with
  | zero =>
    intro c row
    simp [applyPGateScalarAux]
  | succ m ih =>
    intro c row
    simp only [applyPGateScalarAux, scalarRowStep]
    -- Note that `(gt.u, m)` and `(gt.targetCol g, m + gt.rowShift g)` have NEVER been touched by rows `0 .. m - 1`!
    have hu_orig : applyPGateScalarAux B g R gt m grid gt.u m = grid gt.u m := by
      rw [ih gt.u m]
      have h1 : ¬ (m < m) := by omega
      simp [h1, huv]
    have hv_orig : applyPGateScalarAux B g R gt m grid (gt.targetCol g) (m + gt.rowShift g) =
        grid (gt.targetCol g) (m + gt.rowShift g) := by
      rw [ih (gt.targetCol g) (m + gt.rowShift g)]
      have h1 : gt.targetCol g ≠ gt.u := fun h => huv h.symm
      simp [h1]
    by_cases hmq : m + gt.rowShift g < R
    · simp only [hmq, ↓reduceIte, hu_orig, hv_orig]
      by_cases hcu : c = gt.u
      · subst hcu
        have hcv : ¬ (gt.u = gt.targetCol g) := huv
        simp only [hcv, false_and, ↓reduceIte, true_and]
        by_cases hrm : row = m
        · subst hrm
          simp [hmq]
        · simp only [hrm, ↓reduceIte]
          rw [ih gt.u row]
          simp only [hcv, false_and, ↓reduceIte, true_and]
          by_cases h1 : row < m ∧ row + gt.rowShift g < R
          · have h2 : row < m + 1 ∧ row + gt.rowShift g < R := by omega
            simp [h1, h2]
          · have h2 : ¬ (row < m + 1 ∧ row + gt.rowShift g < R) := by omega
            simp [h1, h2]
      · by_cases hcv : c = gt.targetCol g
        · subst hcv
          simp only [hcu, false_and, ↓reduceIte, true_and]
          by_cases hrm : row = m + gt.rowShift g
          · subst hrm
            have hcond : gt.rowShift g ≤ m + gt.rowShift g ∧
                m + gt.rowShift g - gt.rowShift g < m + 1 ∧ m + gt.rowShift g < R := by omega
            have hsub : m + gt.rowShift g - gt.rowShift g = m := by omega
            simp [hcond, hsub]
          · simp only [hrm, ↓reduceIte]
            rw [ih (gt.targetCol g) row]
            simp only [hcu, false_and, ↓reduceIte, true_and]
            by_cases h1 : gt.rowShift g ≤ row ∧ row - gt.rowShift g < m ∧ row < R
            · have h2 : gt.rowShift g ≤ row ∧ row - gt.rowShift g < m + 1 ∧ row < R := by omega
              simp [h1, h2]
            · have h2 : ¬ (gt.rowShift g ≤ row ∧ row - gt.rowShift g < m + 1 ∧ row < R) := by omega
              simp [h1, h2]
        · simp only [hcu, hcv, false_and, ↓reduceIte]
          rw [ih c row]
          simp [hcu, hcv]
    · simp only [hmq, ↓reduceIte]
      rw [ih c row]
      by_cases hcu : c = gt.u
      · subst hcu
        have hcv : ¬ (gt.u = gt.targetCol g) := huv
        simp only [hcv, false_and, ↓reduceIte, true_and]
        by_cases h1 : row < m ∧ row + gt.rowShift g < R
        · have h2 : row < m + 1 ∧ row + gt.rowShift g < R := by omega
          simp [h1, h2]
        · have h2 : ¬ (row < m + 1 ∧ row + gt.rowShift g < R) := by omega
          simp [h1, h2]
      · by_cases hcv : c = gt.targetCol g
        · subst hcv
          simp only [hcu, false_and, ↓reduceIte, true_and]
          by_cases h1 : gt.rowShift g ≤ row ∧ row - gt.rowShift g < m ∧ row < R
          · have h2 : gt.rowShift g ≤ row ∧ row - gt.rowShift g < m + 1 ∧ row < R := by omega
            simp [h1, h2]
          · have h2 : ¬ (gt.rowShift g ≤ row ∧ row - gt.rowShift g < m + 1 ∧ row < R) := by omega
            simp [h1, h2]
        · simp [hcu, hcv]

/-- Key Helper 2: Under `u ≠ v`, `applyPGateSIMDAux` over the first `k` chunks (`0 .. k - 1`)
    updates ONLY `(u, row)` for `row < k * W` and `(v, row)` for `q ≤ row ∧ row < k * W + q`,
    reading strictly from the ORIGINAL `grid` (zero intra-register OR inter-chunk conflicts!). -/
private theorem applyPGateSIMDAux_eq {α : Type} (B : BoundedLinOrd α) (g W : Nat) (gt : PGate)
    (huv : gt.u ≠ gt.targetCol g) (k : Nat) (grid : Grid α) :
    ∀ c row,
      applyPGateSIMDAux B g W gt k grid c row =
        let u := gt.u
        let v := gt.targetCol g
        let q := gt.rowShift g
        if c = u ∧ row < k * W then
          B.min (grid u row) (grid v (row + q))
        else if c = v ∧ q ≤ row ∧ row < k * W + q then
          B.max (grid u (row - q)) (grid v row)
        else grid c row := by
  induction k with
  | zero =>
    intro c row
    simp only [applyPGateSIMDAux, Nat.zero_mul, Nat.zero_add]
    have h2 : ¬ (c = gt.targetCol g ∧ gt.rowShift g ≤ row ∧ row < gt.rowShift g) := by omega
    simp [h2]
  | succ m ih =>
    intro c row
    simp only [applyPGateSIMDAux, simdChunkStep]
    have hmul : (m + 1) * W = m * W + W := Nat.succ_mul m W
    -- For every lane `r` in chunk `m` (`m * W ≤ r`), neither `(u, r)` nor `(v, r + q)` was
    -- modified by chunks `0 .. m - 1`!
    have hu_orig : ∀ r, m * W ≤ r → applyPGateSIMDAux B g W gt m grid gt.u r = grid gt.u r := by
      intro r hr
      rw [ih gt.u r]
      have h1 : ¬ (r < m * W) := by omega
      simp [h1, huv]
    have hv_orig : ∀ r, m * W + gt.rowShift g ≤ r →
        applyPGateSIMDAux B g W gt m grid (gt.targetCol g) r = grid (gt.targetCol g) r := by
      intro r hr
      rw [ih (gt.targetCol g) r]
      have h1 : gt.targetCol g ≠ gt.u := fun h => huv h.symm
      have h2 : ¬ (r < m * W + gt.rowShift g) := by omega
      simp [h1, h2]
    by_cases hcu : c = gt.u
    · subst hcu
      have hcv : ¬ (gt.u = gt.targetCol g) := huv
      simp only [hcv, false_and, ↓reduceIte, true_and]
      by_cases hchunk : m * W ≤ row ∧ row < m * W + W
      · simp only [hchunk, and_self, ↓reduceIte]
        have hlt : row < (m + 1) * W := by omega
        simp only [hlt, ↓reduceIte]
        rw [hu_orig row hchunk.1, hv_orig (row + gt.rowShift g) (by omega)]
      · simp only [hchunk, ↓reduceIte]
        rw [ih gt.u row]
        simp only [hcv, false_and, ↓reduceIte, true_and]
        by_cases h1 : row < m * W
        · have h2 : row < (m + 1) * W := by omega
          simp [h1, h2]
        · have h2 : ¬ (row < (m + 1) * W) := by omega
          simp [h1, h2]
    · by_cases hcv : c = gt.targetCol g
      · subst hcv
        simp only [hcu, false_and, ↓reduceIte, true_and]
        by_cases hchunk : m * W + gt.rowShift g ≤ row ∧ row < m * W + gt.rowShift g + W
        · simp only [hchunk, and_self, ↓reduceIte]
          have hcond : gt.rowShift g ≤ row ∧ row < (m + 1) * W + gt.rowShift g := by omega
          simp only [hcond, and_self, ↓reduceIte]
          rw [hu_orig (row - gt.rowShift g) (by omega), hv_orig row hchunk.1]
        · simp only [hchunk, ↓reduceIte]
          rw [ih (gt.targetCol g) row]
          simp only [hcu, false_and, ↓reduceIte, true_and]
          by_cases h1 : gt.rowShift g ≤ row ∧ row < m * W + gt.rowShift g
          · have h2 : gt.rowShift g ≤ row ∧ row < (m + 1) * W + gt.rowShift g := by omega
            simp [h1, h2]
          · have h2 : ¬ (gt.rowShift g ≤ row ∧ row < (m + 1) * W + gt.rowShift g) := by omega
            simp [h1, h2]
      · simp only [hcu, hcv, false_and, ↓reduceIte]
        rw [ih c row]
        simp [hcu, hcv]

/-- **LANDMARK THEOREM 1A (Zero-Conflict Column-Major SIMD Execution Theorem — Single Gate):**
    For EVERY `g`, `R`, SIMD width `W`, `numChunks` with `R ≤ numChunks * W`, EVERY well-formed
    zero-conflict periodic gate (`u % g ≠ (u + s) % g`), and EVERY `+∞`-padded column-major grid:
    1. **Bit-Exact Scalar Equivalence** on every active cell `(c, r)` with `r < R`:
       `applyPGateSIMD B g W numChunks gt grid c r = applyPGateScalar B g R gt grid c r`,
    2. **Width/Order-Independent Simultaneous Equivalence** on every cell `(c, r)` with `r < R`:
       `applyPGateSIMD B g W numChunks gt grid c r = applyPGateSimultaneous B g gt grid c r`,
    3. **`+∞` Top-Sentinel Invariant Preservation** on every padding row `r ≥ R`:
       `TopPadded B R (applyPGateSIMD B g W numChunks gt grid)`! -/
theorem zeroConflict_gate_simd_eq_scalar {α : Type} (B : BoundedLinOrd α)
    (g R W numChunks : Nat) (hcov : R ≤ numChunks * W)
    (gt : PGate) (hwf : gt.WellFormed g) (hzc : ZeroConflict g gt)
    (grid : Grid α) (hpad : TopPadded B R grid) :
    (∀ c row, row < R →
      applyPGateSIMD B g W numChunks gt grid c row = applyPGateScalar B g R gt grid c row) ∧
    (∀ c row, row < R →
      applyPGateSIMD B g W numChunks gt grid c row = applyPGateSimultaneous B g gt grid c row) ∧
    TopPadded B R (applyPGateSIMD B g W numChunks gt grid) := by
  have huv : gt.u ≠ gt.targetCol g := zeroConflict_u_ne_v hwf hzc
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: SIMD = Scalar on all active rows `row < R`
    intro c row hrow
    unfold applyPGateSIMD applyPGateScalar
    rw [applyPGateSIMDAux_eq B g W gt huv numChunks grid c row,
        applyPGateScalarAux_eq B g R gt huv R grid c row]
    by_cases hcu : c = gt.u
    · subst hcu
      have hcv : ¬ (gt.u = gt.targetCol g) := huv
      have hlt_simd : row < numChunks * W := by omega
      simp only [hcv, false_and, ↓reduceIte, true_and, hlt_simd, hrow]
      by_cases hrq : row + gt.rowShift g < R
      · simp [hrq]
      · simp only [hrq, ↓reduceIte]
        rw [hpad (gt.targetCol g) (row + gt.rowShift g) (by omega), B.min_top]
    · by_cases hcv : c = gt.targetCol g
      · subst hcv
        simp only [hcu, false_and, ↓reduceIte, true_and]
        by_cases hq : gt.rowShift g ≤ row
        · have h1 : row < numChunks * W + gt.rowShift g := by omega
          have h2 : row - gt.rowShift g < R := by omega
          simp [hq, h1, h2, hrow]
        · simp [hq]
      · simp [hcu, hcv]
  · -- Part 2: SIMD = Simultaneous on all active rows `row < R`
    intro c row hrow
    unfold applyPGateSIMD applyPGateSimultaneous
    rw [applyPGateSIMDAux_eq B g W gt huv numChunks grid c row]
    by_cases hcu : c = gt.u
    · subst hcu
      have hlt_simd : row < numChunks * W := by omega
      simp [hlt_simd]
    · by_cases hcv : c = gt.targetCol g
      · subst hcv
        have hlt_simd : row < numChunks * W + gt.rowShift g := by omega
        by_cases hq : gt.rowShift g ≤ row <;> simp [hcu, hq, hlt_simd]
      · simp [hcu, hcv]
  · -- Part 3: `+∞` top-sentinel invariant preserved on all `row ≥ R`
    intro c row hrow
    unfold applyPGateSIMD
    rw [applyPGateSIMDAux_eq B g W gt huv numChunks grid c row]
    by_cases hcu : c = gt.u
    · subst hcu
      have hcv : ¬ (gt.u = gt.targetCol g) := huv
      simp only [hcv, false_and, ↓reduceIte, true_and]
      by_cases hlt : row < numChunks * W
      · simp only [hlt, ↓reduceIte]
        rw [hpad gt.u row hrow, hpad (gt.targetCol g) (row + gt.rowShift g) (by omega), B.min_top]
      · simp only [hlt, ↓reduceIte]
        exact hpad gt.u row hrow
    · by_cases hcv : c = gt.targetCol g
      · subst hcv
        simp only [hcu, false_and, ↓reduceIte, true_and]
        by_cases hcond : gt.rowShift g ≤ row ∧ row < numChunks * W + gt.rowShift g
        · simp only [hcond, and_self, ↓reduceIte]
          rw [hpad (gt.targetCol g) row hrow, B.max_top]
        · simp only [hcond, ↓reduceIte]
          exact hpad (gt.targetCol g) row hrow
      · simp only [hcu, hcv, false_and, ↓reduceIte]
        exact hpad c row hrow

/-- Sequential execution of a periodic stage/network (list of periodic gates) under scalar vs SIMD. -/
def applyPNetScalar {α : Type} (B : BoundedLinOrd α) (g R : Nat) :
    List PGate → Grid α → Grid α
  | [], grid => grid
  | gt :: rest, grid => applyPNetScalar B g R rest (applyPGateScalar B g R gt grid)

def applyPNetSIMD {α : Type} (B : BoundedLinOrd α) (g W numChunks : Nat) :
    List PGate → Grid α → Grid α
  | [], grid => grid
  | gt :: rest, grid => applyPNetSIMD B g W numChunks rest (applyPGateSIMD B g W numChunks gt grid)

/-- Scalar execution only depends on active cells `row < R` (it never reads padding rows `≥ R`). -/
private theorem applyPGateScalar_congr_active {α : Type} (B : BoundedLinOrd α) (g R : Nat)
    (gt : PGate) (g1 g2 : Grid α) (h : ∀ c row, row < R → g1 c row = g2 c row) :
    ∀ c row, row < R → applyPGateScalar B g R gt g1 c row = applyPGateScalar B g R gt g2 c row := by
  suffices ∀ k, ∀ c row, row < R →
      applyPGateScalarAux B g R gt k g1 c row = applyPGateScalarAux B g R gt k g2 c row from
    this R
  intro k
  induction k with
  | zero => exact h
  | succ m ih =>
    intro c row hrow
    simp only [applyPGateScalarAux, scalarRowStep]
    by_cases hmq : m + gt.rowShift g < R
    · simp only [hmq, ↓reduceIte]
      have hu := ih gt.u m (by omega)
      have hv := ih (gt.targetCol g) (m + gt.rowShift g) hmq
      by_cases h1 : c = gt.u ∧ row = m
      · simp [h1, hu, hv]
      · by_cases h2 : c = gt.targetCol g ∧ row = m + gt.rowShift g
        · simp [h2, hu, hv]
        · simp [h1, h2, ih c row hrow]
    · simp only [hmq, ↓reduceIte]
      exact ih c row hrow

/-- **LANDMARK THEOREM 1B (Zero-Conflict Column-Major SIMD Execution Theorem — Full Network):**
    For EVERY periodic cleanup stage or full periodic network `net` where every gate is
    well-formed and zero-conflict (`∀ gt ∈ net, gt.WellFormed g ∧ ZeroConflict g gt`),
    `W`-wide `+∞`-padded column-major SIMD execution produces the **BIT-EXACT IDENTICAL RESULT**
    as scalar row-by-row execution on EVERY active cell `(c, row)` (`row < R`) AND preserves
    the `+∞` top-sentinel invariant across the entire network! -/
theorem zeroConflict_net_simd_eq_scalar {α : Type} (B : BoundedLinOrd α)
    (g R W numChunks : Nat) (hcov : R ≤ numChunks * W)
    (net : List PGate) (hnet : ∀ gt ∈ net, gt.WellFormed g ∧ ZeroConflict g gt)
    (grid : Grid α) (hpad : TopPadded B R grid) :
    (∀ c row, row < R →
      applyPNetSIMD B g W numChunks net grid c row = applyPNetScalar B g R net grid c row) ∧
    TopPadded B R (applyPNetSIMD B g W numChunks net grid) := by
  suffices ∀ (gSimd gScal : Grid α),
      (∀ c row, row < R → gSimd c row = gScal c row) →
      TopPadded B R gSimd →
      (∀ c row, row < R →
        applyPNetSIMD B g W numChunks net gSimd c row = applyPNetScalar B g R net gScal c row) ∧
      TopPadded B R (applyPNetSIMD B g W numChunks net gSimd) from
    this grid grid (fun _ _ _ => rfl) hpad
  induction net with
  | nil =>
    intro gSimd gScal hagree hpad'
    exact ⟨hagree, hpad'⟩
  | cons gt rest ih =>
    intro gSimd gScal hagree hpad'
    have ⟨hwf, hzc⟩ := hnet gt (List.mem_cons.mpr (Or.inl rfl))
    have hrest := fun x hx => hnet x (List.mem_cons.mpr (Or.inr hx))
    have ⟨hstep_eq, _, hstep_pad⟩ :=
      zeroConflict_gate_simd_eq_scalar B g R W numChunks hcov gt hwf hzc gSimd hpad'
    simp only [applyPNetSIMD, applyPNetScalar]
    apply ih hrest (applyPGateSIMD B g W numChunks gt gSimd) (applyPGateScalar B g R gt gScal)
    · intro c row hrow
      rw [hstep_eq c row hrow]
      exact applyPGateScalar_congr_active B g R gt gSimd gScal hagree c row hrow
    · exact hstep_pad

/-- **LANDMARK THEOREM 1C (Disjoint-Column Fused Parallel Stage Commutativity — `vgate2`/`vgate4`):**
    If two zero-conflict gates `g1, g2` touch disjoint pairs of columns
    (`{u1, v1} ∩ {u2, v2} = ∅`), then their `W`-wide SIMD executions COMMUTE identically —
    justifying fusing them into a single parallel loop (`vgate2` / `vgate4`) in any order! -/
theorem disjoint_cols_simd_commute {α : Type} (B : BoundedLinOrd α)
    (g W numChunks : Nat) (g1 g2 : PGate)
    (hwf1 : g1.WellFormed g) (hzc1 : ZeroConflict g g1)
    (hwf2 : g2.WellFormed g) (hzc2 : ZeroConflict g g2)
    (hdisj : g1.u ≠ g2.u ∧ g1.u ≠ g2.targetCol g ∧
             g1.targetCol g ≠ g2.u ∧ g1.targetCol g ≠ g2.targetCol g)
    (grid : Grid α) :
    applyPGateSIMD B g W numChunks g2 (applyPGateSIMD B g W numChunks g1 grid) =
    applyPGateSIMD B g W numChunks g1 (applyPGateSIMD B g W numChunks g2 grid) := by
  have huv1 : g1.u ≠ g1.targetCol g := zeroConflict_u_ne_v hwf1 hzc1
  have huv2 : g2.u ≠ g2.targetCol g := zeroConflict_u_ne_v hwf2 hzc2
  rcases hdisj with ⟨h11, h12, h21, h22⟩
  funext c row
  unfold applyPGateSIMD
  have hL := applyPGateSIMDAux_eq B g W g2 huv2 numChunks (applyPGateSIMDAux B g W g1 numChunks grid) c row
  have hR := applyPGateSIMDAux_eq B g W g1 huv1 numChunks (applyPGateSIMDAux B g W g2 numChunks grid) c row
  dsimp only at hL hR
  rw [hL, hR]
  -- Simplify reads of `g2`'s columns through `g1` and vice versa (disjoint columns are untouched!)
  have h1_u2 : ∀ r, applyPGateSIMDAux B g W g1 numChunks grid g2.u r = grid g2.u r := by
    intro r; rw [applyPGateSIMDAux_eq B g W g1 huv1 numChunks grid g2.u r]
    simp [Ne.symm h11, Ne.symm h21]
  have h1_v2 : ∀ r, applyPGateSIMDAux B g W g1 numChunks grid (g2.targetCol g) r = grid (g2.targetCol g) r := by
    intro r; rw [applyPGateSIMDAux_eq B g W g1 huv1 numChunks grid (g2.targetCol g) r]
    simp [Ne.symm h12, Ne.symm h22]
  have h2_u1 : ∀ r, applyPGateSIMDAux B g W g2 numChunks grid g1.u r = grid g1.u r := by
    intro r; rw [applyPGateSIMDAux_eq B g W g2 huv2 numChunks grid g1.u r]
    simp [h11, h12]
  have h2_v1 : ∀ r, applyPGateSIMDAux B g W g2 numChunks grid (g1.targetCol g) r = grid (g1.targetCol g) r := by
    intro r; rw [applyPGateSIMDAux_eq B g W g2 huv2 numChunks grid (g1.targetCol g) r]
    simp [h21, h22]
  rw [h1_u2, h1_v2, h2_u1, h2_v1]
  by_cases hc1u : c = g1.u
  · subst hc1u
    simp only [h11, h12, huv1, false_and, ↓reduceIte, true_and, h2_u1]
    rw [applyPGateSIMDAux_eq B g W g1 huv1 numChunks grid g1.u row]
    simp [huv1]
  · by_cases hc1v : c = g1.targetCol g
    · subst hc1v
      simp only [hc1u, h21, h22, false_and, ↓reduceIte, true_and, h2_u1, h2_v1]
      rw [applyPGateSIMDAux_eq B g W g1 huv1 numChunks grid (g1.targetCol g) row]
      simp [hc1u]
    · by_cases hc2u : c = g2.u
      · subst hc2u
        simp only [hc1u, hc1v, huv2, false_and, ↓reduceIte, true_and, h1_u2]
        rw [applyPGateSIMDAux_eq B g W g2 huv2 numChunks grid g2.u row]
        simp [huv2]
      · by_cases hc2v : c = g2.targetCol g
        · subst hc2v
          simp only [hc1u, hc1v, hc2u, false_and, ↓reduceIte, true_and, h1_u2, h1_v2]
          rw [applyPGateSIMDAux_eq B g W g2 huv2 numChunks grid (g2.targetCol g) row]
          simp [hc2u]
        · simp only [hc1u, hc1v, hc2u, hc2v, false_and, ↓reduceIte]
          rw [applyPGateSIMDAux_eq B g W g1 huv1 numChunks grid c row,
              applyPGateSIMDAux_eq B g W g2 huv2 numChunks grid c row]
          simp [hc1u, hc1v, hc2u, hc2v]

/-- **Necessity Lemma (`conflict_breaks_simd`):**
    When `ZeroConflict` FAILS (`u % g = (u + s) % g`, e.g., `g = 1, u = 0, s = 1, q = 1`),
    `W = 2` SIMD execution DIVERGES from scalar row-by-row execution on `R = 3` rows!
    Specifically, on `[true, false, false]`, scalar bubbles `true` to row `2` (`[false, false, true]`),
    whereas `W = 2` SIMD leaves row `2` as `false` (`[false, true, false]`)! -/
theorem conflict_breaks_simd :
    let gt : PGate := ⟨0, 1⟩
    let grid : Grid Bool := fun _ row =>
      if row = 0 then true
      else if row < 3 then false
      else true
    TopPadded boolBoundedLinOrd 3 grid ∧
    ¬ ZeroConflict 1 gt ∧
    applyPGateSIMD boolBoundedLinOrd 1 2 2 gt grid 0 2 ≠
      applyPGateScalar boolBoundedLinOrd 1 3 gt grid 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro c r hr
    have h1 : r ≠ 0 := by omega
    have h2 : ¬ (r < 3) := by omega
    simp [h1, h2, boolBoundedLinOrd]
  · decide
  · decide

/-! ### Part 2B: Kernel-Verified Zero-Conflict Check on ALL Promoted PQC Kernels! -/

/-- Exact promoted periodic cleanup kernels from `scripts/bench_pqc_djbsort.cpp`:
    each stage is a fused parallel group (`vgate1`/`vgate2`/`vgate4`) of `(u, s)` gates
    with `s = q * g + v - u`! -/
def stages_F4_4 : List (List PGate) := [
  [⟨2, 6⟩, ⟨3, 6⟩],           -- vgate2(2,0,2, 3,1,2)
  [⟨1, 3⟩, ⟨3, 3⟩],           -- vgate2(1,0,1, 3,2,1)
  [⟨3, 5⟩],                   -- vgate1(3,0,2)
  [⟨2, 2⟩, ⟨3, 2⟩],           -- vgate2(2,0,1, 3,1,1)
  [⟨3, 1⟩]                    -- vgate1(3,0,1)
]

def stages_F4_8 : List (List PGate) := [
  [⟨2, 14⟩, ⟨3, 14⟩],         -- vgate2(2,0,4, 3,1,4)
  [⟨1, 7⟩, ⟨3, 7⟩],           -- vgate2(1,0,2, 3,2,2)
  [⟨3, 13⟩],                  -- vgate1(3,0,4)
  [⟨2, 6⟩, ⟨3, 6⟩],           -- vgate2(2,0,2, 3,1,2)
  [⟨3, 5⟩],                   -- vgate1(3,0,2)
  [⟨2, 2⟩, ⟨3, 2⟩],           -- vgate2(2,0,1, 3,1,1)
  [⟨1, 1⟩],                   -- vgate1(1,2,0)
  [⟨3, 1⟩]                    -- vgate1(3,0,1)
]

def stages_F4_16 : List (List PGate) := [
  [⟨2, 30⟩, ⟨3, 30⟩],         -- vgate2(2,0,8, 3,1,8)
  [⟨1, 15⟩, ⟨3, 15⟩],         -- vgate2(1,0,4, 3,2,4)
  [⟨3, 29⟩],                  -- vgate1(3,0,8)
  [⟨2, 14⟩, ⟨3, 14⟩],         -- vgate2(2,0,4, 3,1,4)
  [⟨3, 13⟩],                  -- vgate1(3,0,4)
  [⟨2, 6⟩, ⟨3, 6⟩],           -- vgate2(2,0,2, 3,1,2)
  [⟨1, 3⟩, ⟨3, 3⟩],           -- vgate2(1,0,1, 3,2,1)
  [⟨3, 5⟩],                   -- vgate1(3,0,2)
  [⟨2, 2⟩, ⟨3, 2⟩],           -- vgate2(2,0,1, 3,1,1)
  [⟨3, 1⟩]                    -- vgate1(3,0,1)
]

def stages_F8_8 : List (List PGate) := [
  [⟨4, 28⟩, ⟨5, 28⟩, ⟨6, 28⟩, ⟨7, 28⟩],  -- vgate4<4,4,4,4>(4,0, 5,1, 6,2, 7,3)
  [⟨2, 14⟩, ⟨3, 14⟩, ⟨6, 14⟩, ⟨7, 14⟩],  -- vgate4<2,2,2,2>(2,0, 3,1, 6,4, 7,5)
  [⟨6, 26⟩, ⟨7, 26⟩],                     -- vgate2(6,0,4, 7,1,4)
  [⟨4, 12⟩, ⟨5, 12⟩, ⟨6, 12⟩, ⟨7, 12⟩],  -- vgate4<2,2,2,2>(4,0, 5,1, 6,2, 7,3)
  [⟨6, 10⟩, ⟨7, 10⟩],                     -- vgate2(6,0,2, 7,1,2)
  [⟨4, 4⟩, ⟨5, 4⟩, ⟨6, 4⟩, ⟨7, 4⟩],      -- vgate4<1,1,1,1>(4,0, 5,1, 6,2, 7,3)
  [⟨2, 2⟩, ⟨3, 2⟩, ⟨6, 2⟩, ⟨7, 2⟩],      -- vgate4<0,0,1,1>(2,4, 3,5, 6,0, 7,1)
  [⟨1, 7⟩, ⟨3, 7⟩, ⟨5, 7⟩, ⟨7, 7⟩],      -- vgate4<1,1,1,1>(1,0, 3,2, 5,4, 7,6)
  [⟨1, 3⟩, ⟨3, 3⟩, ⟨5, 3⟩, ⟨7, 3⟩],      -- vgate4<0,0,1,1>(1,4, 3,6, 5,0, 7,2)
  [⟨1, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩, ⟨7, 1⟩]       -- vgate4<0,0,0,1>(1,2, 3,4, 5,6, 7,0)
]

/-- Decidable check: every gate in a stage is well-formed, zero-conflict, AND all touched
    columns across the stage are pairwise distinct (no intra-stage column hazard!). -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

def stageZeroConflictAndDisjoint (g : Nat) (stage : List PGate) : Bool :=
  stage.all (fun gt => decide (gt.u < g ∧ 0 < gt.s ∧ gt.u % g ≠ (gt.u + gt.s) % g)) &&
  allDistinct (stage.flatMap (fun gt => [gt.u, gt.targetCol g]))

def kernelZeroConflict (g : Nat) (stages : List (List PGate)) : Bool :=
  stages.all (stageZeroConflictAndDisjoint g)

/-- **LANDMARK THEOREM 1D (Promoted PQC Kernels Verified Zero-Conflict & Stage-Disjoint):**
    ALL FOUR promoted PQC kernels (`F(4, 4)`, `F(4, 8)`, `F(4, 16)`, `F(8, 8)`) are
    kernel-verified well-formed, zero-conflict (`u % g ≠ (u + s) % g` on every gate),
    AND pairwise column-disjoint across every fused `vgate2` / `vgate4` stage! -/
theorem promoted_pqc_kernels_zero_conflict :
    kernelZeroConflict 4 stages_F4_4 = true ∧
    kernelZeroConflict 4 stages_F4_8 = true ∧
    kernelZeroConflict 4 stages_F4_16 = true ∧
    kernelZeroConflict 8 stages_F8_8 = true := by
  decide

/-! ### Part 3: Theorem 2 — Exact `+∞` Boundary-Pruning Theorem (`Sort_768 → Sort_761`) -/

/-- A standard comparator `(a, b)` on `N` wires satisfies `a < b < N`. -/
def StandardNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, c.1 < c.2 ∧ c.2 < N

/-- Apply a single comparator `(a, b)` to a wire state `v : Nat → α`. -/
def applyCE {α : Type} (B : BoundedLinOrd α) (c : Nat × Nat) (v : Nat → α) : Nat → α :=
  fun i =>
    if i = c.1 then B.min (v c.1) (v c.2)
    else if i = c.2 then B.max (v c.1) (v c.2)
    else v i

/-- Apply a comparator network `net` to `v : Nat → α`. -/
def applyNet {α : Type} (B : BoundedLinOrd α) : List (Nat × Nat) → (Nat → α) → (Nat → α)
  | [], v => v
  | c :: cs, v => applyNet B cs (applyCE B c v)

/-- Pad an `M`-element vector `v` with `+∞` (`top`) on all sentinel wires `i ≥ M`. -/
def padTop {α : Type} (B : BoundedLinOrd α) (M : Nat) (v : Nat → α) : Nat → α :=
  fun i => if i < M then v i else B.top

/-- Exact `+∞` top-boundary pruning (`prune_top_pos_inf` in `src/forge/pqc.rs`):
    drop every standard comparator touching any sentinel wire `≥ M` (i.e., keep `c.2 < M`). -/
def pruneTopPosInf (M : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter (fun c => decide (c.2 < M))

/-- Prefix sortedness: `v 0 ≤ v 1 ≤ ... ≤ v (K - 1)`. -/
def IsSortedPrefix {α : Type} (B : BoundedLinOrd α) (K : Nat) (v : Nat → α) : Prop :=
  ∀ i j, i < j → j < K → B.le (v i) (v j)

/-- **Core Simulation Lemma (`applyNet_padTop_eq_prune`):**
    For ALL `M ≤ N`, ANY standard comparator network `net` on `N` wires, and ANY input `v`:
    running the full `N`-wire network `net` on `padTop B M v` produces:
    1. On every active wire `i < M`: the EXACT same value as `applyNet B (pruneTopPosInf M net) v i`,
    2. On every sentinel wire `i ≥ M`: `B.top` (`+∞`) unchanged! -/
theorem applyNet_padTop_eq_prune {α : Type} (B : BoundedLinOrd α) (M N : Nat)
    (net : List (Nat × Nat)) (hstd : StandardNet N net) (v : Nat → α) :
    (∀ i, i < M → applyNet B net (padTop B M v) i = applyNet B (pruneTopPosInf M net) v i) ∧
    (∀ i, M ≤ i → applyNet B net (padTop B M v) i = B.top) := by
  suffices ∀ (uFull uPruned : Nat → α),
      (∀ i, i < M → uFull i = uPruned i) →
      (∀ i, M ≤ i → uFull i = B.top) →
      (∀ i, i < M → applyNet B net uFull i = applyNet B (pruneTopPosInf M net) uPruned i) ∧
      (∀ i, M ≤ i → applyNet B net uFull i = B.top) by
    exact this (padTop B M v) v
      (fun i hi => by simp [padTop, hi])
      (fun i hi => by
        have hnot : ¬ (i < M) := by omega
        simp [padTop, hnot])
  induction net with
  | nil =>
    intro uFull uPruned hagree htop
    exact ⟨hagree, htop⟩
  | cons c cs ih =>
    intro uFull uPruned hagree htop
    have ⟨hcab, _⟩ := hstd c (List.mem_cons.mpr (Or.inl rfl))
    have hcs_std : StandardNet N cs := fun x hx => hstd x (List.mem_cons.mpr (Or.inr hx))
    by_cases hkeep : c.2 < M
    · -- Comparator `(c.1, c.2)` lies strictly inside `[0, M)`: kept in `pruneTopPosInf M`!
      have hprune : pruneTopPosInf M (c :: cs) = c :: pruneTopPosInf M cs := by
        simp [pruneTopPosInf, hkeep]
      rw [hprune]
      simp only [applyNet]
      apply ih hcs_std (applyCE B c uFull) (applyCE B c uPruned)
      · intro i hi
        unfold applyCE
        have h1 := hagree c.1 (by omega)
        have h2 := hagree c.2 hkeep
        by_cases hi1 : i = c.1
        · simp [hi1, h1, h2]
        · by_cases hi2 : i = c.2
          · simp [hi2, h1, h2]
          · simp [hi1, hi2, hagree i hi]
      · intro i hi
        unfold applyCE
        have hne1 : i ≠ c.1 := by omega
        have hne2 : i ≠ c.2 := by omega
        simp [hne1, hne2, htop i hi]
    · -- Comparator `(c.1, c.2)` has `c.2 ≥ M`: `uFull c.2 = top`, so `applyCE B c uFull = uFull`!
      have hprune : pruneTopPosInf M (c :: cs) = pruneTopPosInf M cs := by
        simp [pruneTopPosInf, hkeep]
      rw [hprune]
      simp only [applyNet]
      have hnoop : applyCE B c uFull = uFull := by
        funext i
        unfold applyCE
        have hc2_top : uFull c.2 = B.top := htop c.2 (by omega)
        by_cases hi1 : i = c.1
        · subst hi1; simp [hc2_top, B.min_top]
        · by_cases hi2 : i = c.2
          · subst hi2; simp [hi1, hc2_top, B.max_top]
          · simp [hi1, hi2]
      rw [hnoop]
      exact ih hcs_std uFull uPruned hagree htop

theorem pruneTopPosInf_standard (M N : Nat) (net : List (Nat × Nat)) (hstd : StandardNet N net) :
    StandardNet M (pruneTopPosInf M net) := by
  intro c hc
  unfold pruneTopPosInf at hc
  have hmem := List.mem_filter.mp hc
  have ⟨hcab, _⟩ := hstd c hmem.1
  exact ⟨hcab, of_decide_eq_true hmem.2⟩

theorem pruneTopPosInf_length_le (M : Nat) (net : List (Nat × Nat)) :
    (pruneTopPosInf M net).length ≤ net.length := by
  unfold pruneTopPosInf
  exact List.length_filter_le _ _

/-- **LANDMARK THEOREM 2A (Exact `+∞` Boundary-Pruning Soundness — ALL `M ≤ N`):**
    For ALL `M ≤ N`, ANY bounded totally ordered carrier `B : BoundedLinOrd α`
    (covering BOTH `Bool` and bounded integers such as `int32_t` with `INT32_MAX`), and ANY
    standard sorting network `net` on `N` wires:
    1. `pruneTopPosInf M net` is a valid standard comparator network on `M` wires,
    2. `(pruneTopPosInf M net).length ≤ net.length`,
    3. `pruneTopPosInf M net` sorts EVERY `M`-element input! -/
theorem pruneTopPosInf_sorts {α : Type} (B : BoundedLinOrd α) (M N : Nat) (hMN : M ≤ N)
    (net : List (Nat × Nat)) (hstd : StandardNet N net)
    (hsorts : ∀ v : Nat → α, IsSortedPrefix B N (applyNet B net v)) :
    StandardNet M (pruneTopPosInf M net) ∧
    (pruneTopPosInf M net).length ≤ net.length ∧
    (∀ v : Nat → α, IsSortedPrefix B M (applyNet B (pruneTopPosInf M net) v)) := by
  refine ⟨pruneTopPosInf_standard M N net hstd, pruneTopPosInf_length_le M net, ?_⟩
  intro v i j hij hjM
  have ⟨heq, _⟩ := applyNet_padTop_eq_prune B M N net hstd v
  rw [← heq i (by omega), ← heq j hjM]
  exact hsorts (padTop B M v) i j hij (by omega)

/-- **LANDMARK THEOREM 2B (`Sort_768 → Sort_761` OpenSSH `sntrup761` Instantiation):**
    Any standard sorting network on `768` wires restricts via `pruneTopPosInf 761` to a
    verified standard sorting network on `761` wires over BOTH `Bool` (0-1 principle) AND
    `Fin (2^32)` (`int32_t` with `INT32_MAX` top sentinel)! -/
theorem sort768_to_sort761_sound {α : Type} (B : BoundedLinOrd α)
    (net : List (Nat × Nat)) (hstd : StandardNet 768 net)
    (hsorts : ∀ v : Nat → α, IsSortedPrefix B 768 (applyNet B net v)) :
    StandardNet 761 (pruneTopPosInf 761 net) ∧
    (pruneTopPosInf 761 net).length ≤ net.length ∧
    (∀ v : Nat → α, IsSortedPrefix B 761 (applyNet B (pruneTopPosInf 761 net) v)) :=
  pruneTopPosInf_sorts B 761 768 (by decide) net hstd hsorts

end ZeroConflictPeriodic

#print axioms ZeroConflictPeriodic.zeroConflict_gate_simd_eq_scalar
#print axioms ZeroConflictPeriodic.zeroConflict_net_simd_eq_scalar
#print axioms ZeroConflictPeriodic.disjoint_cols_simd_commute
#print axioms ZeroConflictPeriodic.conflict_breaks_simd
#print axioms ZeroConflictPeriodic.promoted_pqc_kernels_zero_conflict
#print axioms ZeroConflictPeriodic.applyNet_padTop_eq_prune
#print axioms ZeroConflictPeriodic.pruneTopPosInf_sorts
#print axioms ZeroConflictPeriodic.sort768_to_sort761_sound
