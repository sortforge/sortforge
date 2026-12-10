module

/-!
# Palomar Challenge: `QuantileAndRefVBarriers`

Trusted statement surface for `QuantileAndRefVBarriers` (Anton Totomanov, *SortForge*, 2026),
matching `proofs/QuantileAndRefVBarriers.lean`.

Zero external imports (pure core Lean 4.35.0). Covers three strategy-closing impossibility families:
1. **Barrier Family 1 — Narrow-Pipe Hot-Fringe Saturation & Ergodic `1/3` Non-Alignment
   (`QPyramid p_0 = 0` & `HotPer` Closure):**
   `hotFringe_narrowPipe_saturation_barrier`, `hotFringe_rightFringe_saturation_barrier`,
   `hotFringe_multiRound_saturation_barrier`, `dyadic_third_ergodic_nonalignment`, and
   `qpyramid_third_cut_fringe_overflow`.
2. **Barrier Family 2 — Oblivious `K`-Quantile Block-Merge `Ω(log₂ K)` Replication Tax
   (`FQ-OE` & `FQ-Bit` Closure):**
   `quantile_lift_gate_count_lower_bound`, `quantile_lift_finalLayer_unattenuated_barrier`,
   `quantile_lift_logK_replication_barrier`, `oddEven_quantile_lift_barrier`, and
   `bitonic_quantile_lift_barrier`.
3. **Barrier Family 3 — Multi-Cycle `r`-Pass Oracle `REF-V` / Iterated V-Cycle Horizon Barriers
   & Forward `QCONE-DP` Soundness:**
   `hasRightZeroLossLe_of_crossCutGateCount`, `hasRightZeroLossLe_of_touchesRightOnlyIn`,
   `oracle_rCycle_vcycle_capacity_barrier`, `oracle_rCycle_list_capacity_barrier`,
   `oracle_rCycle_vcycle_topGap_barrier`, `oracle_rCycle_vcycle_monotone_barrier`,
   `twoCycle_mirrorFold_oracle_sorts`, `qcone_dp_sound`, `qcone_dp_dirty_span_barrier`, and
   `multiCycle_qcone_depth_horizon`.
-/

@[expose] public section

namespace QuantileAndRefVBarriers

/-! ### Part 1: Shared Core Definitions (Zero-Import Palomar Surface) -/

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w => if w = a then (v a && v b) else if w = b then (v a || v b) else v w

/-- Sequential evaluation of a comparator list on a Boolean wire array. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- Sequential evaluation of a list of comparator layers on a Boolean wire array. -/
def applyLayers : List (List (Nat × Nat)) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | L :: Ls, v => applyLayers Ls (applyCEs L v)

/-- Sum `f 0 + f 1 + ⋯ + f (n - 1)` in `Nat`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Number of `true` wires of `v` in `[start, start + len)`. -/
def countOnesRange (start len : Nat) (v : Nat → Bool) : Nat :=
  sumFin len (fun i => if v (start + i) then 1 else 0)

/-- Number of `false` wires of `v` in `[start, start + len)`. -/
def countZerosRange (start len : Nat) (v : Nat → Bool) : Nat :=
  sumFin len (fun i => if v (start + i) then 0 else 1)

/-- Boolean sortedness on `[0, N)`: `false`s precede `true`s. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A Boolean array `v` on `[0, N)` exhibits an inverted pair spanning at least `width` wires. -/
def HasDirtySpan (N width : Nat) (v : Nat → Bool) : Prop :=
  ∃ i₁ i₀, i₁ < i₀ ∧ i₀ < N ∧ v i₁ = true ∧ v i₀ = false ∧ width ≤ i₀ - i₁ + 1

/-- Bijection predicate on `{0, …, m - 1}`. -/
def IsPerm (m : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < m → π i < m) ∧
  (∀ i j, i < m → j < m → π i = π j → i = j) ∧
  (∀ j, j < m → ∃ i, i < m ∧ π i = j)

/-- Every gate lies strictly inside `[0, n)`. -/
def InRange (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < n ∧ g.2 < n

/-- Every gate `(a, b)` is standard (`a < b`) and inside `[0, n)`. -/
def IsStandardNet (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < g.2 ∧ g.2 < n

/-- Disjoint matching layer of standard comparators (`a < b`, pairwise disjoint wires). -/
def DisjointLayer : List (Nat × Nat) → Prop
  | [] => True
  | g :: gs =>
      g.1 < g.2 ∧
      (∀ h ∈ gs, g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2) ∧
      DisjointLayer gs

/-- Pure bipartite `A → B` comparator network between `A = [0, m)` and `B = [m, 2 * m)`. -/
def IsBipartiteNet (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m

/-- Parallel bipartite perfect-matching layer `{(i, m + π i) | i < m}`. -/
def matchingLayer (m : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, m + π i)

/-- Pure bipartite `A → B` comparator network starting with a perfect matching layer. -/
def IsMatchingFirstBipartite (m : Nat) (net : List (Nat × Nat)) : Prop :=
  IsBipartiteNet m net ∧ ∃ π suff, IsPerm m π ∧ net = matchingLayer m π ++ suff

/-- Translate every gate wire by `+off`. -/
def shiftNet (off : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (g.1 + off, g.2 + off)

/-! ### Barrier Family 1 Definitions: Narrow-Pipe Hot-Fringe Networks -/

/-- Every gate in `net` stays strictly within `A = [0, m)` or strictly within `B = [m, 2 * m)`. -/
def IsBlockLocal (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, (g.1 < m ∧ g.2 < m) ∨ (m ≤ g.1 ∧ g.1 < 2 * m ∧ m ≤ g.2 ∧ g.2 < 2 * m)

/-- Cardinality of a Boolean mask `F` on `[0, m)`. -/
def maskCard (m : Nat) (F : Nat → Bool) : Nat :=
  sumFin m (fun i => if F i then 1 else 0)

/-- Every gate in `cross` lies in `[0, 2 * m)` and any endpoint inside `A = [0, m)` lies in `F_A`. -/
def TouchesLeftOnlyIn (m : Nat) (F_A : Nat → Bool) (cross : List (Nat × Nat)) : Prop :=
  InRange (2 * m) cross ∧
  ∀ g ∈ cross, (g.1 < m → F_A g.1 = true) ∧ (g.2 < m → F_A g.2 = true)

/-- Every gate in `cross` lies in `[0, 2 * m)` and any endpoint inside `B = [m, 2 * m)` lies in
    `m + j` with `F_B j = true`. -/
def TouchesRightOnlyIn (m : Nat) (F_B : Nat → Bool) (cross : List (Nat × Nat)) : Prop :=
  InRange (2 * m) cross ∧
  ∀ g ∈ cross, (m ≤ g.1 → F_B (g.1 - m) = true) ∧ (m ≤ g.2 → F_B (g.2 - m) = true)

/-- One round of block-local preprocessing, narrow-pipe cross network, and block-local postprocessing. -/
structure HotFringeRound where
  pre : List (Nat × Nat)
  cross : List (Nat × Nat)
  post : List (Nat × Nat)

/-- Flatten a single hot-fringe round into a comparator list. -/
def HotFringeRound.toNet (r : HotFringeRound) : List (Nat × Nat) :=
  r.pre ++ r.cross ++ r.post

/-- Flatten a sequence of iterated hot-fringe rounds. -/
def hotFringeMultiRoundNet : List HotFringeRound → List (Nat × Nat)
  | [] => []
  | r :: rs => r.toNet ++ hotFringeMultiRoundNet rs

/-! ### Barrier Family 2 Definitions: Oblivious `K`-Quantile Lifted Block-Mergers -/

/-- Canonical `{0,1}` merge input `0^{zA} 1^{A - zA} ++ 0^{zB} 1^{B - zB}` on `[0, A + B)`. -/
def mergeInput (A _B zA zB : Nat) : Nat → Bool :=
  fun w => if w < A then decide (zA ≤ w) else decide (A + zB ≤ w)

/-- Standard output-ordered `{0,1}` merging comparator network for sorted runs of sizes `A, B`. -/
def IsMergeNet (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
    applyCEs net (mergeInput A B zA zB) r = decide (zA + zB ≤ r)

/-- Generalized `{0,1}` merging comparator network allowing arbitrary fixed output permutation `π`. -/
def IsMergeNetPerm (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∃ π, IsPerm (A + B) π ∧
    ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
      applyCEs net (mergeInput A B zA zB) (π r) = decide (zA + zB ≤ r)

/-- Lift a bucket comparator `(u, v)` using a pure-bipartite sub-bucket halver `H` on `2 * b` wires. -/
def liftBucketGate (b u v : Nat) (H : List (Nat × Nat)) : List (Nat × Nat) :=
  H.map fun g => (u * b + g.1, v * b + (g.2 - b))

/-- Lift a sequence of `(bucketGate, subBucketHalver)` pairs to `2 * K * b` wires. -/
def liftQuantileNet (b : Nat) : List ((Nat × Nat) × List (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | (g, H) :: rest => liftBucketGate b g.1 g.2 H ++ liftQuantileNet b rest

/-- Extract the bucket-level comparator template from a lifted quantile network. -/
def templateOf (L : List ((Nat × Nat) × List (Nat × Nat))) : List (Nat × Nat) :=
  L.map Prod.fst

/-- A Boolean array `v` on `[0, K * b)` is `K`-quantile-graded: there exists a transition bucket
    `q < K` such that all buckets `< q` are all-`false` and all buckets `> q` are all-`true`. -/
def IsQuantileGraded (K b : Nat) (v : Nat → Bool) : Prop :=
  ∃ q < K, (∀ u < q, ∀ i < b, v (u * b + i) = false) ∧
           (∀ u, q < u → u < K → ∀ i < b, v (u * b + i) = true)

/-- Symbolic bucket state tracking two distinct mixed transition buckets `posA ≠ posB` amid
    monochromatic buckets given by `base`. -/
structure TwoTokenState where
  base : Nat → Bool
  posA : Nat
  posB : Nat

/-- Initial two-token symbolic state for transition buckets `zA < K` in `A` and `zB < K` in `B`. -/
def initTwoToken (K zA zB : Nat) : TwoTokenState :=
  { base := fun w => if w < K then decide (zA < w) else decide (K + zB < w)
    posA := zA
    posB := K + zB }

/-- Single non-colliding symbolic compare-exchange update on a `TwoTokenState`. -/
def stepTwoToken (u v : Nat) (st : TwoTokenState) : TwoTokenState :=
  if u = st.posA then
    if st.base v = false then
      { base := fun w => if w = u then false else st.base w, posA := v, posB := st.posB }
    else st
  else if v = st.posA then
    if st.base u = true then
      { base := fun w => if w = v then true else st.base w, posA := u, posB := st.posB }
    else st
  else if u = st.posB then
    if st.base v = false then
      { base := fun w => if w = u then false else st.base w, posA := st.posA, posB := v }
    else st
  else if v = st.posB then
    if st.base u = true then
      { base := fun w => if w = v then true else st.base w, posA := st.posA, posB := u }
    else st
  else
    { base := applyCE u v st.base, posA := st.posA, posB := st.posB }

/-- Predicate asserting that no gate in `T` directly compares the two mixed transition buckets
    `posA` and `posB` (and every gate has distinct endpoints). -/
def NoTokenCollision : List (Nat × Nat) → TwoTokenState → Prop
  | [], _ => True
  | (u, v) :: rest, st =>
      u ≠ v ∧
      ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA)) ∧
      NoTokenCollision rest (stepTwoToken u v st)

/-- Final adjacent cleaner layer of Batcher's Odd-Even Merge on `2 * K` buckets (`K ≥ 1`). -/
def oddEvenFinalLayer (K : Nat) : List (Nat × Nat) :=
  (List.range (K - 1)).map fun i => (2 * i + 1, 2 * i + 2)

/-- Map a bucket network onto even wires `2 * w`. -/
def mapEven (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (2 * g.1, 2 * g.2)

/-- Map a bucket network onto odd wires `2 * w + 1`. -/
def mapOdd (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (2 * g.1 + 1, 2 * g.2 + 1)

/-- Batcher's Odd-Even Merge template on `2 * 2 ^ t` buckets. -/
def oddEvenMergeTemplate : Nat → List (Nat × Nat)
  | 0 => [(0, 1)]
  | t + 1 =>
      mapEven (oddEvenMergeTemplate t) ++
      mapOdd (oddEvenMergeTemplate t) ++
      oddEvenFinalLayer (2 ^ (t + 1))

/-- Prefix of Batcher's Odd-Even Merge before `oddEvenFinalLayer (2 ^ t)` (for `t ≥ 1`). -/
def oddEvenMergePref : Nat → List (Nat × Nat)
  | 0 => []
  | t + 1 => mapEven (oddEvenMergeTemplate t) ++ mapOdd (oddEvenMergeTemplate t)

/-- Single `d = 1` mirror-fold layer `(i, 2 * M - 1 - i)` for `i < M`. -/
def foldedLayer (M : Nat) : List (Nat × Nat) :=
  (List.range M).map fun i => (i, 2 * M - 1 - i)

/-- Stride-`half` bitonic layer across `numBlocks` contiguous blocks of width `2 * half`. -/
def bitonicBlockLayer (half : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | numBlocks + 1, base =>
      ((List.range half).map fun j => (base + j, base + half + j)) ++
      bitonicBlockLayer half numBlocks (base + 2 * half)

/-- Final adjacent layer `(2 * i, 2 * i + 1)` of Batcher's Bitonic Merge on `2 * K` buckets. -/
def bitonicFinalLayer (K : Nat) : List (Nat × Nat) :=
  bitonicBlockLayer 1 K 0

/-- Stride layers `s = steps, steps - 1, …, 1` (strides `2 ^ s`) for `totalK = 2 ^ t` pairs. -/
def bitonicCleanPrefAux (t : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | s + 1 => bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (t - (s + 1))) 0 ++ bitonicCleanPrefAux t s

/-- Prefix of Batcher's Bitonic Merge on `2 * 2 ^ t` buckets before `bitonicFinalLayer (2 ^ t)`. -/
def bitonicMergePref (t : Nat) : List (Nat × Nat) :=
  foldedLayer (2 ^ t) ++ bitonicCleanPrefAux t (t - 1)

/-- Full Batcher Bitonic Merge template on `2 * 2 ^ t` buckets. -/
def bitonicMergeTemplate (t : Nat) : List (Nat × Nat) :=
  match t with
  | 0 => [(0, 1)]
  | k + 1 => bitonicMergePref (k + 1) ++ bitonicFinalLayer (2 ^ (k + 1))

/-! ### Barrier Family 3 Definitions: Multi-Cycle Oracle V-Cycles & Forward `QCONE-DP` -/

/-- Oracle-exact parallel half-sorter `S_L ⊕ S_R` sorting `[0, M)` and `[M, 2 * M)` independently. -/
def oracleHalfSort (M : Nat) (u : Nat → Bool) : Nat → Bool :=
  let zL := countZerosRange 0 M u
  let zR := countZerosRange M M u
  fun w =>
    if w < M then decide (zL ≤ w)
    else if w < 2 * M then decide (zR ≤ w - M)
    else u w

/-- One oracle V-cycle `(H, U)`: down-network `H`, exact half-sort `S_L ⊕ S_R`, up-network `U`. -/
structure OracleVCycle where
  down : List (Nat × Nat)
  up : List (Nat × Nat)

/-- Compose a sequence of `r` iterated oracle V-cycles left-to-right:
    `(U_r ∘ (S_L ⊕ S_R) ∘ H_r) ∘ ⋯ ∘ (U_1 ∘ (S_L ⊕ S_R) ∘ H_1)`. -/
def applyOracleVCycles (M : Nat) : List OracleVCycle → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | cyc :: rest, v =>
      applyOracleVCycles M rest (applyCEs cyc.up (oracleHalfSort M (applyCEs cyc.down v)))

/-- Extract inter-cycle bridges `U_i ++ H_{i+1}` from a list of oracle V-cycles. -/
def extractBridges : List OracleVCycle → List (List (Nat × Nat))
  | [] => []
  | [_] => []
  | c1 :: c2 :: rest => (c1.up ++ c2.down) :: extractBridges (c2 :: rest)

/-- Apply a list of inter-cycle bridges interleaved with exact oracle half-sorts `S_L ⊕ S_R`. -/
def applyOracleBridges (M : Nat) : List (List (Nat × Nat)) → (Nat → Bool) → (Nat → Bool)
  | [], u => u
  | W :: Ws, u => applyOracleBridges M Ws (oracleHalfSort M (applyCEs W u))

/-- Number of gates in `net` crossing strictly from `[0, M)` to `[M, 2 * M)`. -/
def crossCutGateCount (M : Nat) (net : List (Nat × Nat)) : Nat :=
  (net.filter fun g => decide (g.1 < M ∧ M ≤ g.2)).length

/-- Inter-cycle network `W` decreases the right-half zero count by at most `c` on every input. -/
def HasRightZeroLossLe (M c : Nat) (W : List (Nat × Nat)) : Prop :=
  ∀ u : Nat → Bool, countZerosRange M M u ≤ countZerosRange M M (applyCEs W u) + c

/-- Single-gate forward `QCONE-DP` cost update for standard gate `(a, b)`:
    `c'[a] = min (c a) (c b)`, `c'[b] = c a + c b`. -/
def qconeStep (a b : Nat) (c : Nat → Nat) : Nat → Nat :=
  fun w =>
    if w = a then min (c a) (c b)
    else if w = b then c a + c b
    else c w

/-- Sequential forward `QCONE-DP` cost table along comparator list `net`. -/
def qconeRun : List (Nat × Nat) → (Nat → Nat) → (Nat → Nat)
  | [], c => c
  | (a, b) :: rest, c => qconeRun rest (qconeStep a b c)

/-- Initial `QCONE-DP` cost table for prefix threshold `q`: `0` on `[0, q)`, `1` on `[q, ∞)`. -/
def qconeInit (q : Nat) : Nat → Nat :=
  fun w => if w < q then 0 else 1

/-! ### Challenge Statements (20 Headline Theorems) -/

/-- **BARRIER FAMILY 1A (Narrow-Pipe Hot-Fringe Saturation Barrier):**
    For any cross-block comparator network `pre ++ cross ++ post` on `2 * m` wires where `pre` and
    `post` are arbitrary block-local networks on `A = [0, m)` and `B = [m, 2 * m)`, and `cross`
    touches wires of `A` only inside a hot fringe `F_A` of cardinality `≤ f`, EVERY input `v`
    satisfies `countOnes A (out) ≥ countOnes A v - f` and `countZeros B (out) ≥ countZeros B v - f`,
    regardless of the degree `d_hot` or depth of `pre`, `cross`, and `post`. -/
theorem hotFringe_narrowPipe_saturation_barrier
    (m f : Nat) (F_A : Nat → Bool) (pre cross post : List (Nat × Nat))
    (hpre : IsBlockLocal m pre) (hpost : IsBlockLocal m post)
    (hcross : TouchesLeftOnlyIn m F_A cross) (hcard : maskCard m F_A ≤ f)
    (v : Nat → Bool) :
    let out := applyCEs (pre ++ cross ++ post) v
    countOnesRange 0 m v ≤ countOnesRange 0 m out + f ∧
    countOnesRange 0 m v - f ≤ countOnesRange 0 m out ∧
    countZerosRange m m v ≤ countZerosRange m m out + f ∧
    countZerosRange m m v - f ≤ countZerosRange m m out := by
  sorry

/-- **BARRIER FAMILY 1B (Right-Fringe Narrow-Pipe Saturation Barrier):**
    Dual narrow-pipe saturation theorem when `cross` may touch all of `A` but only touches wires
    of `B = [m, 2 * m)` inside a right hot fringe `F_B` of cardinality `≤ f`. -/
theorem hotFringe_rightFringe_saturation_barrier
    (m f : Nat) (F_B : Nat → Bool) (pre cross post : List (Nat × Nat))
    (hpre : IsBlockLocal m pre) (hpost : IsBlockLocal m post)
    (hcross : TouchesRightOnlyIn m F_B cross) (hcard : maskCard m F_B ≤ f)
    (v : Nat → Bool) :
    let out := applyCEs (pre ++ cross ++ post) v
    countOnesRange 0 m v ≤ countOnesRange 0 m out + f ∧
    countOnesRange 0 m v - f ≤ countOnesRange 0 m out ∧
    countZerosRange m m v ≤ countZerosRange m m out + f ∧
    countZerosRange m m v - f ≤ countZerosRange m m out := by
  sorry

/-- **BARRIER FAMILY 1C (Iterated Multi-Round `HotPer` Capacity Barrier):**
    Composing `r` alternating rounds `(pre_i ++ cross_i ++ post_i)` where round `i` has hot-fringe
    bottleneck width `≤ f_i` (on either side `A` or `B`) moves at most `∑ f_i` ones out of `A`
    and at most `∑ f_i` zeros out of `B`, regardless of intra-block sorting or `d_hot`. -/
theorem hotFringe_multiRound_saturation_barrier
    (m : Nat) (rounds : List (Nat × HotFringeRound))
    (hvalid : ∀ p ∈ rounds,
      IsBlockLocal m p.2.pre ∧ IsBlockLocal m p.2.post ∧
      ((∃ F_A, maskCard m F_A ≤ p.1 ∧ TouchesLeftOnlyIn m F_A p.2.cross) ∨
       (∃ F_B, maskCard m F_B ≤ p.1 ∧ TouchesRightOnlyIn m F_B p.2.cross)))
    (v : Nat → Bool) :
    let F_tot := sumList (rounds.map Prod.fst)
    let out := applyCEs (hotFringeMultiRoundNet (rounds.map Prod.snd)) v
    countOnesRange 0 m v ≤ countOnesRange 0 m out + F_tot ∧
    countOnesRange 0 m v - F_tot ≤ countOnesRange 0 m out ∧
    countZerosRange m m v ≤ countZerosRange m m out + F_tot ∧
    countZerosRange m m v - F_tot ≤ countZerosRange m m out := by
  sorry

/-- **BARRIER FAMILY 1D (Ergodic `1/3` Non-Alignment Across All Dyadic Scales):**
    For every scale `j` with `j + 2 ≤ r` (`m = 2 ^ (r - j) ≥ 4`), the global threshold
    `z = 2 ^ r / 3` satisfies:
    1. Exact period-2 doubling orbit: `z % m = m / 3 ∨ z % m = (2 * m) / 3`.
    2. Strict interior isolation: `m / 3 ≤ z % m ≤ (2 * m) / 3` and `m / 4 ≤ z % m ≤ 3 * m / 4`.
    3. Strict bulk surplus: `m + 1 ≤ 3 * (m - z % m)` (so `m / 3 < m - z % m`).
    4. Exact scale-to-scale alternation whenever `j + 3 ≤ r`. -/
theorem dyadic_third_ergodic_nonalignment (r j : Nat) (hj : j + 2 ≤ r) :
    let m := 2 ^ (r - j)
    let z := 2 ^ r / 3
    4 ≤ m ∧
    (z % m = m / 3 ∨ z % m = (2 * m) / 3) ∧
    m / 3 ≤ z % m ∧
    z % m ≤ (2 * m) / 3 ∧
    m / 4 ≤ z % m ∧
    z % m ≤ 3 * m / 4 ∧
    m + 1 ≤ 3 * (m - z % m) ∧
    (j + 3 ≤ r →
      let m' := 2 ^ (r - (j + 1))
      (z % m = m / 3 ↔ z % m' = (2 * m') / 3) ∧
      (z % m = (2 * m) / 3 ↔ z % m' = m' / 3)) := by
  sorry

/-- **BARRIER FAMILY 1E (`QPyramid p_0 = 0` Ergodic Third-Cut Fringe Overflow Corollary):**
    At every dyadic scale `m = 2 ^ (r - j)` (`j + 2 ≤ r`), any block-local + narrow-pipe
    hot-fringe network `pre ++ cross ++ post` with fringe width `4 * f ≤ m` (covering every
    `K ≥ 4` quantile hot fringe) fails to sort the canonical `1/3`-cut input
    `v w = if w < m then decide (z % m ≤ w) else false`, leaving at least `m / 12 + 1` stray ones
    inside `A = [0, m)` regardless of `d_hot` or depth. -/
theorem qpyramid_third_cut_fringe_overflow
    (r j f : Nat) (hj : j + 2 ≤ r) (hf : 4 * f ≤ 2 ^ (r - j))
    (F_A : Nat → Bool) (pre cross post : List (Nat × Nat))
    (hpre : IsBlockLocal (2 ^ (r - j)) pre)
    (hpost : IsBlockLocal (2 ^ (r - j)) post)
    (hcross : TouchesLeftOnlyIn (2 ^ (r - j)) F_A cross)
    (hcard : maskCard (2 ^ (r - j)) F_A ≤ f) :
    let m := 2 ^ (r - j)
    let z := 2 ^ r / 3
    let v : Nat → Bool := fun w => if w < m then decide (z % m ≤ w) else false
    let out := applyCEs (pre ++ cross ++ post) v
    countOnesRange 0 (2 * m) v = m - z % m ∧
    m / 12 + 1 ≤ countOnesRange 0 m out ∧
    ¬ IsSorted (2 * m) out := by
  sorry

/-- **BARRIER FAMILY 2A (Oblivious `K`-Quantile Lift Gate-Count Lower Bound):**
    Lifting ANY generalized `Merge(2^t, 2^t)` comparator template `T` by sub-bucket halvers of
    size `≥ d * b` costs:
    1. `2 * |lifted| ≥ d * b * (t + 2) * 2 ^ t` for ALL `t : Nat` (Floyd bound), and
    2. `|lifted| ≥ d * b * 2 ^ (t - r) * (2 ^ r - 1) * (t - r)` for ALL `1 ≤ r < t` (full
       `(1 - 2^(-r)) * (d / 2) * (2 * K * b) * (t - r)` MPT rate). -/
theorem quantile_lift_gate_count_lower_bound
    (t b d : Nat) (L : List ((Nat × Nat) × List (Nat × Nat)))
    (hmerge : IsMergeNetPerm (2 ^ t) (2 ^ t) (templateOf L))
    (hdeg : ∀ e ∈ L, d * b ≤ e.2.length) :
    d * b * ((t + 2) * 2 ^ t) ≤ 2 * (liftQuantileNet b L).length ∧
    ∀ r, 1 ≤ r → r < t →
      d * b * (2 ^ (t - r) * (2 ^ r - 1) * (t - r)) ≤ (liftQuantileNet b L).length := by
  sorry

/-- **BARRIER FAMILY 2B (Unattenuated Final-Layer Strays on Oblivious `K`-Quantile Block-Mergers):**
    For ANY lifted `K`-quantile block-merger `L_pref ++ L_final` on `2 * K * b` wires (`b ≥ 1`)
    whose template is a valid `IsMergeNet K K` with a disjoint final bucket layer `L_final`,
    matching-first bipartite prefix halvers, final-layer halvers of size `≤ d * b`, and
    non-colliding transition buckets `(zA, zB)`, there exists a valid `K`-quantile-graded input
    on BOTH halves (`A` and `B`) with exact zero count `(zA + zB + 1) * b` such that the output
    retains at least `b / (d + 1)` stray ones in bucket `zA + zB` (and prefix `[0, (zA + zB + 1) * b)`)
    and at least `b / (d + 1)` stray zeros in bucket `zA + zB + 1` (and suffix). -/
theorem quantile_lift_finalLayer_unattenuated_barrier
    (K b d zA zB : Nat) (hb : 1 ≤ b) (hzA : zA < K) (hzB : zB < K)
    (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat)))
    (hmerge : IsMergeNet K K (templateOf L_pref ++ templateOf L_final))
    (hdisj : DisjointLayer (templateOf L_final))
    (hprefMF : ∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2)
    (hfinBip : ∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b)
    (hnc : NoTokenCollision (templateOf L_pref) (initTwoToken K zA zB)) :
    let r := zA + zB
    let fullNet := liftQuantileNet b (L_pref ++ L_final)
    ∃ v : Nat → Bool,
      IsQuantileGraded K b v ∧
      IsQuantileGraded K b (fun w => v (K * b + w)) ∧
      countZerosRange 0 (2 * K * b) v = (r + 1) * b ∧
      b / (d + 1) ≤ countOnesRange (r * b) b (applyCEs fullNet v) ∧
      b / (d + 1) ≤ countOnesRange 0 ((r + 1) * b) (applyCEs fullNet v) ∧
      b / (d + 1) ≤ countZerosRange ((r + 1) * b) b (applyCEs fullNet v) ∧
      (d < b → ¬ IsSorted (2 * K * b) (applyCEs fullNet v)) := by
  sorry

/-- **BARRIER FAMILY 2C (Unconditional `Ω(log₂ K)` Replication Tax Barrier):**
    If an oblivious `K`-quantile lifted block-merger (`K = 2 ^ t`, sub-bucket size `b ≥ 1`,
    uniform halver size `d * b`) achieves stray count strictly `< s_target` (`1 ≤ s_target`) on
    all `K`-quantile-graded inputs of zero count `(zA + zB + 1) * b`, then the sub-bucket halver
    degree `d` CANNOT shrink with `K` (`b / s_target ≤ d`, indeed `b < s_target * (d + 1)`),
    forcing total comparator cost to grow as `Ω((b / s_target) * (2 * K * b) * log₂ K)`. -/
theorem quantile_lift_logK_replication_barrier
    (t b d s_target zA zB : Nat) (hb : 1 ≤ b) (hs : 1 ≤ s_target)
    (hzA : zA < 2 ^ t) (hzB : zB < 2 ^ t)
    (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat)))
    (hmerge : IsMergeNet (2 ^ t) (2 ^ t) (templateOf L_pref ++ templateOf L_final))
    (hdisj : DisjointLayer (templateOf L_final))
    (hprefMF : ∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2)
    (hfinBip : ∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b)
    (hallDeg : ∀ e ∈ L_pref ++ L_final, d * b ≤ e.2.length)
    (hnc : NoTokenCollision (templateOf L_pref) (initTwoToken (2 ^ t) zA zB))
    (htarget : ∀ v : Nat → Bool,
      IsQuantileGraded (2 ^ t) b v →
      IsQuantileGraded (2 ^ t) b (fun w => v (2 ^ t * b + w)) →
      countZerosRange 0 (2 * 2 ^ t * b) v = (zA + zB + 1) * b →
      countOnesRange 0 ((zA + zB + 1) * b) (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) < s_target) :
    b < s_target * (d + 1) ∧
    b / s_target ≤ d ∧
    (b / s_target) * b * ((t + 2) * 2 ^ t) ≤ 2 * (liftQuantileNet b (L_pref ++ L_final)).length ∧
    ∀ r, 1 ≤ r → r < t →
      (b / s_target) * b * (2 ^ (t - r) * (2 ^ r - 1) * (t - r)) ≤
        (liftQuantileNet b (L_pref ++ L_final)).length := by
  sorry

/-- **BARRIER FAMILY 2D (Explicit Batcher Odd-Even `K`-Quantile Closure — `FQ-OE`):**
    For EVERY `t ≥ 1` (`K = 2 ^ t`) and sub-bucket size `b ≥ 1`, lifting Batcher's Odd-Even Merge
    template `oddEvenMergeTemplate t = oddEvenMergePref t ++ oddEvenFinalLayer (2 ^ t)` with
    matching-first bipartite prefix halvers and final-layer halvers of size `≤ d * b`:
    1. Costs at least `d_min * b * (t * 2 ^ t + 1)` comparators whenever every halver has size
       `≥ d_min * b`, AND
    2. Admits a valid `K`-quantile-graded input on both halves with threshold `z = 2 * b`
       (`zA = 1, zB = 0`) leaving at least `b / (d + 1)` stray ones in bucket `1` (prefix `[0, 2*b)`)
       and at least `b / (d + 1)` stray zeros in bucket `2` (suffix `[2*b, 2*K*b)`). -/
theorem oddEven_quantile_lift_barrier
    (t b d d_min : Nat) (ht : 1 ≤ t) (hb : 1 ≤ b)
    (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat)))
    (hprefT : templateOf L_pref = oddEvenMergePref t)
    (hfinT : templateOf L_final = oddEvenFinalLayer (2 ^ t))
    (hprefMF : ∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2)
    (hfinBip : ∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b)
    (hminDeg : ∀ e ∈ L_pref ++ L_final, d_min * b ≤ e.2.length) :
    let K := 2 ^ t
    let fullNet := liftQuantileNet b (L_pref ++ L_final)
    d_min * b * (t * K + 1) ≤ fullNet.length ∧
    ∃ v : Nat → Bool,
      IsQuantileGraded K b v ∧
      IsQuantileGraded K b (fun w => v (K * b + w)) ∧
      countZerosRange 0 (2 * K * b) v = 2 * b ∧
      b / (d + 1) ≤ countOnesRange b b (applyCEs fullNet v) ∧
      b / (d + 1) ≤ countOnesRange 0 (2 * b) (applyCEs fullNet v) ∧
      b / (d + 1) ≤ countZerosRange (2 * b) b (applyCEs fullNet v) ∧
      (d < b → ¬ IsSorted (2 * K * b) (applyCEs fullNet v)) := by
  sorry

/-- **BARRIER FAMILY 2E (Explicit Batcher Bitonic `K`-Quantile Closure — `FQ-Bit`):**
    For EVERY `t ≥ 1` (`K = 2 ^ t`) and sub-bucket size `b ≥ 1`, lifting Batcher's Bitonic Merge
    template `bitonicMergeTemplate t = bitonicMergePref t ++ bitonicFinalLayer (2 ^ t)` with
    matching-first bipartite prefix halvers and final-layer halvers of size `≤ d * b`:
    1. Costs at least `d_min * b * ((t + 1) * 2 ^ t)` comparators whenever every halver has size
       `≥ d_min * b`, AND
    2. Admits a valid `K`-quantile-graded input on both halves with threshold `z = b`
       (`zA = 0, zB = 0`) leaving at least `b / (d + 1)` stray ones in bucket `0` (`[0, b)`) and
       at least `b / (d + 1)` stray zeros in bucket `1` (`[b, 2 * b)`). -/
theorem bitonic_quantile_lift_barrier
    (t b d d_min : Nat) (ht : 1 ≤ t) (hb : 1 ≤ b)
    (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat)))
    (hprefT : templateOf L_pref = bitonicMergePref t)
    (hfinT : templateOf L_final = bitonicFinalLayer (2 ^ t))
    (hprefMF : ∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2)
    (hfinBip : ∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b)
    (hminDeg : ∀ e ∈ L_pref ++ L_final, d_min * b ≤ e.2.length) :
    let K := 2 ^ t
    let fullNet := liftQuantileNet b (L_pref ++ L_final)
    d_min * b * ((t + 1) * K) ≤ fullNet.length ∧
    ∃ v : Nat → Bool,
      IsQuantileGraded K b v ∧
      IsQuantileGraded K b (fun w => v (K * b + w)) ∧
      countZerosRange 0 (2 * K * b) v = b ∧
      b / (d + 1) ≤ countOnesRange 0 b (applyCEs fullNet v) ∧
      b / (d + 1) ≤ countZerosRange b b (applyCEs fullNet v) ∧
      (d < b → ¬ IsSorted (2 * K * b) (applyCEs fullNet v)) := by
  sorry

/-- **BARRIER FAMILY 3A (Cross-Cut Gate Count Bounds Inter-Cycle Right-Zero Loss):**
    Every standard comparator network `W` on `2 * M` wires loses at most `crossCutGateCount M W`
    zeros from the right half `R = [M, 2 * M)` on every input. -/
theorem hasRightZeroLossLe_of_crossCutGateCount (M : Nat) (W : List (Nat × Nat))
    (hstd : IsStandardNet (2 * M) W) :
    HasRightZeroLossLe M (crossCutGateCount M W) W := by
  sorry

/-- **BARRIER FAMILY 3B (Right Hot-Fringe Bounds Inter-Cycle Right-Zero Loss):**
    Any narrow-pipe inter-cycle bridge `pre ++ cross ++ post` whose cross-block phase touches
    `R = [M, 2 * M)` only inside a fringe `F_B` of size `≤ c` satisfies `HasRightZeroLossLe M c`. -/
theorem hasRightZeroLossLe_of_touchesRightOnlyIn (M c : Nat) (F_B : Nat → Bool)
    (pre cross post : List (Nat × Nat))
    (hpre : IsBlockLocal M pre) (hpost : IsBlockLocal M post)
    (hcross : TouchesRightOnlyIn M F_B cross) (hcard : maskCard M F_B ≤ c) :
    HasRightZeroLossLe M c (pre ++ cross ++ post) := by
  sorry

/-- **BARRIER FAMILY 3C (Multi-Cycle `r`-Pass Oracle V-Cycle Capacity + Final Lightcone Barrier):**
    Generalizes `PassAndVCycleBarriers.oracle_vcycle_barrier` to `r ≥ 1` iterated oracle V-cycles
    with exact sorting oracles `S_L ⊕ S_R` at EVERY cycle!
    Given initial bipartite `H₁` (`H₁.length ≤ d * M`), intermediate inter-cycle bridges
    `(c_j, W_j)` with total right-zero loss `C_seam = ∑ c_j`, and an arbitrary depth-`D_U`
    disjoint-matching final up-sweep `U_last` (even `MirrorFold`!):
    letting `R₁ = C_seam + 1`, `c₀ = (d + 1) * R₁`, and `D_U = U_last.length`, whenever
    `c₀ + (R₁ + 1) * 2 ^ D_U ≤ M`, there exists an input `v` leaving linear dirty span
    `≥ (M - c₀) / 2 ^ D_U - C_seam + 1` (at `r = 1`, `C_seam = 0`: `(M - (d + 1)) / 2^D_U + 1`). -/
theorem oracle_rCycle_vcycle_capacity_barrier
    (M d : Nat)
    (H₁ : List (Nat × Nat))
    (hH1bip : IsBipartiteNet M H₁)
    (hH1len : H₁.length ≤ d * M)
    (bridges : List (Nat × List (Nat × Nat)))
    (hbridges : ∀ p ∈ bridges, IsStandardNet (2 * M) p.2 ∧ HasRightZeroLossLe M p.1 p.2)
    (U_last : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U_last, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : (d + 1) * (sumList (bridges.map Prod.fst) + 1) +
            (sumList (bridges.map Prod.fst) + 2) * 2 ^ U_last.length ≤ M) :
    let C_seam := sumList (bridges.map Prod.fst)
    let R₁ := C_seam + 1
    let c₀ := (d + 1) * R₁
    let width := (M - c₀) / 2 ^ U_last.length - C_seam + 1
    ∃ v : Nat → Bool,
      let out := applyLayers U_last (applyOracleBridges M (bridges.map Prod.snd)
        (oracleHalfSort M (applyCEs H₁ v)))
      HasDirtySpan (2 * M) width out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

/-- **BARRIER FAMILY 3D (Explicit List-of-Cycles Wrapper for `r` Iterated Oracle V-Cycles):**
    Applies `oracle_rCycle_vcycle_capacity_barrier` directly to `applyOracleVCycles M (c₁ :: cs)`
    for any `r = cs.length + 1 ≥ 1` cycles, using `crossCutGateCount M` on every inter-cycle
    bridge `c_i.up ++ c_{i+1}.down` and arbitrary depth-`D_U` disjoint matching layers for the
    final cycle's up-sweep. -/
theorem oracle_rCycle_list_capacity_barrier
    (M d : Nat)
    (c₁ : OracleVCycle) (cs : List OracleVCycle)
    (U_last : List (List (Nat × Nat)))
    (hH1bip : IsBipartiteNet M c₁.down)
    (hH1len : c₁.down.length ≤ d * M)
    (hbridgesStd : ∀ W ∈ extractBridges (c₁ :: cs), IsStandardNet (2 * M) W)
    (hlastEq : ((c₁ :: cs).getLast (List.cons_ne_nil c₁ cs)).up = U_last.flatten)
    (hU : ∀ L ∈ U_last, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : let C_seam := sumList ((extractBridges (c₁ :: cs)).map (crossCutGateCount M))
            (d + 1) * (C_seam + 1) + (C_seam + 2) * 2 ^ U_last.length ≤ M) :
    let C_seam := sumList ((extractBridges (c₁ :: cs)).map (crossCutGateCount M))
    let c₀ := (d + 1) * (C_seam + 1)
    let width := (M - c₀) / 2 ^ U_last.length - C_seam + 1
    ∃ v : Nat → Bool,
      HasDirtySpan (2 * M) width (applyOracleVCycles M (c₁ :: cs) v) ∧
      ¬ IsSorted (2 * M) (applyOracleVCycles M (c₁ :: cs) v) := by
  sorry

/-- **BARRIER FAMILY 3E (Full-Width Top-Gap `r`-Cycle Oracle V-Cycle Barrier):**
    Even when the intermediate inter-cycle bridges `Ws` have ARBITRARY depth and FULL cross-cut
    bandwidth (touching all `2 * M` wires), if no inter-cycle gate `(a, M)` connects wire `M`
    directly into the anti-diagonal top tail `[B, M)` (`g.2 = M → g.1 < B`), then composing
    ANY number `r ≥ 1` of exact oracle V-cycles STILL fails to sort and leaves dirty span
    `≥ (M - max d B) / 2 ^ U_last.length + 1` whenever `max d B + 2 ^ U_last.length ≤ M`. -/
theorem oracle_rCycle_vcycle_topGap_barrier
    (M d B : Nat)
    (H₁ : List (Nat × Nat))
    (hH1bip : IsBipartiteNet M H₁)
    (hH1len : H₁.length ≤ d * M)
    (Ws : List (List (Nat × Nat)))
    (hWs : ∀ W ∈ Ws, IsStandardNet (2 * M) W ∧ ∀ g ∈ W, g.2 = M → g.1 < B)
    (U_last : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U_last, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : max d B + 2 ^ U_last.length ≤ M) :
    let c₀ := max d B
    let width := (M - c₀) / 2 ^ U_last.length + 1
    ∃ v : Nat → Bool,
      let out := applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v)))
      HasDirtySpan (2 * M) width out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

/-- **BARRIER FAMILY 3F (Monotone / Forward-Shift `r`-Cycle Oracle V-Cycle Corollary):**
    If every cross-cut gate `(a, b)` in every inter-cycle bridge `W ∈ Ws` is forward-shifted
    (`a < M → M ≤ b → a + M ≤ b`), then `g.2 = M → g.1 = 0 < 1`, so ANY number `r ≥ 1` of
    exact oracle V-cycles fails with dirty span `≥ (M - max d 1) / 2 ^ U_last.length + 1`. -/
theorem oracle_rCycle_vcycle_monotone_barrier
    (M d : Nat)
    (H₁ : List (Nat × Nat))
    (hH1bip : IsBipartiteNet M H₁)
    (hH1len : H₁.length ≤ d * M)
    (Ws : List (List (Nat × Nat)))
    (hWs : ∀ W ∈ Ws, IsStandardNet (2 * M) W ∧ ∀ g ∈ W, g.1 < M → M ≤ g.2 → g.1 + M ≤ g.2)
    (U_last : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U_last, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : max d 1 + 2 ^ U_last.length ≤ M) :
    let c₀ := max d 1
    let width := (M - c₀) / 2 ^ U_last.length + 1
    ∃ v : Nat → Bool,
      let out := applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v)))
      HasDirtySpan (2 * M) width out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

/-- **BARRIER FAMILY 3G (Sharpness Separation — 2-Cycle Mirror-Fold Oracle Sorter):**
    Proves that BOTH the cross-cut capacity bound (Theorem 3C) and the anti-mirror-fold top-gap
    hypothesis (Theorem 3E) are strictly necessary for `r ≥ 2`: composing just `r = 2` exact
    oracle V-cycles with a single depth-1 mirror-fold `foldedLayer M` sorts EVERY Boolean input
    on `2 * M` wires! -/
theorem twoCycle_mirrorFold_oracle_sorts (M : Nat) (v : Nat → Bool) :
    IsSorted (2 * M) (applyOracleVCycles M [{ down := [], up := foldedLayer M }, { down := [], up := [] }] v) := by
  sorry

/-- **BARRIER FAMILY 3H (Exact Soundness of Forward `QCONE-DP`):**
    For EVERY standard comparator network `net` on `N` wires, EVERY prefix threshold `q ≤ N`,
    and EVERY wire `w < N`, there exists a Boolean input `v` that is `false` on `[0, q)`,
    contains at most `qconeRun net (qconeInit q) w` zeros in `[q, N)`, and outputs `false` at `w`. -/
theorem qcone_dp_sound (N q : Nat) (hq : q ≤ N) (net : List (Nat × Nat))
    (hstd : IsStandardNet N net) (w : Nat) (hw : w < N) :
    ∃ v : Nat → Bool,
      (∀ i < q, v i = false) ∧
      countZerosRange q (N - q) v ≤ qconeRun net (qconeInit q) w ∧
      applyCEs net v w = false := by
  sorry

/-- **BARRIER FAMILY 3I (Forward `QCONE-DP` Dirty-Span Impossibility Theorem):**
    Whenever the forward `QCONE-DP` value at wire `w < N` satisfies
    `q + qconeRun net (qconeInit q) w + S ≤ w + 1` (`1 ≤ S`), `net` fails to sort and exhibits
    an inverted pair spanning at least `S` wires (`HasDirtySpan N S`). -/
theorem qcone_dp_dirty_span_barrier (N q w S : Nat) (hq : q ≤ N) (hw : w < N) (hS : 1 ≤ S)
    (net : List (Nat × Nat)) (hstd : IsStandardNet N net)
    (hgap : q + qconeRun net (qconeInit q) w + S ≤ w + 1) :
    ∃ v : Nat → Bool,
      countZerosRange 0 N v ≤ q + qconeRun net (qconeInit q) w ∧
      HasDirtySpan N S (applyCEs net v) ∧
      ¬ IsSorted N (applyCEs net v) := by
  sorry

/-- **BARRIER FAMILY 3J (Multi-Cycle `r`-Pass `QCONE-DP` Depth Horizon Barrier):**
    For ANY `r`-cycle layered disjoint-matching network (`r = cycles.length`, each cycle of depth
    `≤ D_cyc`) on `[0, N)`, the `q = 0` forward `QCONE-DP` cost at every wire is at most
    `2 ^ (r * D_cyc)`. Hence whenever `2 ^ (r * D_cyc) + S ≤ N` (`1 ≤ S`), the entire `r`-cycle
    network fails to sort and leaves dirty span at least `S` (up to `N - 2 ^ (r * D_cyc)`). -/
theorem multiCycle_qcone_depth_horizon
    (N D_cyc S : Nat) (hS : 1 ≤ S)
    (cycles : List (List (List (Nat × Nat))))
    (hdepth : ∀ C ∈ cycles, C.length ≤ D_cyc)
    (hvalid : ∀ C ∈ cycles, ∀ L ∈ C, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N)
    (hgap : 2 ^ (cycles.length * D_cyc) + S ≤ N) :
    let fullNet := cycles.flatten.flatten
    ∃ v : Nat → Bool,
      countZerosRange 0 N v ≤ 2 ^ (cycles.length * D_cyc) ∧
      HasDirtySpan N S (applyCEs fullNet v) ∧
      ¬ IsSorted N (applyCEs fullNet v) := by
  sorry

end QuantileAndRefVBarriers

end
