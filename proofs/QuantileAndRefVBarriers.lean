module

import HalverCore
import MergeAndSeamBarriers

/-!
# `QuantileAndRefVBarriers`: Hot-Fringe Saturation, Oblivious `K`-Quantile Merge Replication, and Multi-Cycle Oracle `REF-V` Impossibility Theorems

Machine-checked pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only) closing three Wave 5 sorting-network strategy families:

1. **Barrier Family 1 — Narrow-Pipe Hot-Fringe Saturation & Ergodic `1/3` Non-Alignment
   (`QPyramid p_0 = 0` & `HotPer` Closure):**
   - `hotFringe_narrowPipe_saturation_barrier`: Any block-local + narrow-pipe network
     `pre ++ cross ++ post` on `2 * m` wires whose cross-block phase touches at most `f` wires in
     `A = [0, m)` leaves at least `k - f` ones in `A` (and `z_B - f` zeros in `B`) on every input
     with `k` ones in `A`, regardless of the degree `d_hot` or depth of `pre`, `cross`, and `post`.
   - `hotFringe_rightFringe_saturation_barrier`: Dual right-fringe bottleneck on `B = [m, 2 * m)`.
   - `hotFringe_multiRound_saturation_barrier`: Iterated multi-round `HotPer` capacity barrier:
     `r` alternating rounds with fringe widths `f_1, …, f_r` leave at least `k - ∑ f_i` ones in `A`.
   - `dyadic_third_ergodic_nonalignment`: For every scale `m_j = 2 ^ (r - j) ≥ 4` (`j + 2 ≤ r`),
     the non-dyadic cut `z = 2 ^ r / 3` satisfies the exact period-2 doubling-map orbit
     `z % m_j = m_j / 3 ∨ z % m_j = (2 * m_j) / 3`, stays inside `[m_j / 3, 2 * m_j / 3]`
     (and `[m_j / 4, 3 * m_j / 4]`), and forces bulk surplus `m_j + 1 ≤ 3 * (m_j - z % m_j)`.
   - `qpyramid_third_cut_fringe_overflow`: Combining narrow-pipe saturation and ergodic `1/3`
     non-alignment, any narrow-pipe hot-fringe network with `4 * f ≤ m_j` leaves at least
     `m_j / 12 + 1` stray ones in `A` on the canonical `1/3`-cut input at every scale `j + 2 ≤ r`.

2. **Barrier Family 2 — Oblivious `K`-Quantile Block-Merge `Ω(log₂ K)` Replication Tax
   (`FQ-OE` & `FQ-Bit` Closure):**
   - `quantile_lift_gate_count_lower_bound`: Lifting any generalized `Merge(2^t, 2^t)` template
     `T` with sub-bucket halvers of size `≥ d * b` costs at least `d * b * (t + 2) * 2^t / 2`
     gates for all `t` (Floyd) and at least `d * b * 2^(t - r) * (2^r - 1) * (t - r)` gates for
     every `1 ≤ r < t` (full `(1 - 2^(-r)) * (d / 2) * (2 * K * b) * (t - r)` MPT rate).
   - `quantile_lift_finalLayer_unattenuated_barrier`: For any lifted `IsMergeNet K K` template
     `L_pref ++ L_final` with matching-first bipartite prefix halvers, disjoint final bucket layer
     of halvers of size `≤ d * b`, and non-colliding transition buckets `(zA, zB)`, there exists a
     valid `K`-quantile-graded input on both halves leaving at least `b / (d + 1)` strays on both
     sides of the exact cut `(zA + zB + 1) * b` (via `HalverCore.bipartite_universal_lower_bound`).
   - `quantile_lift_logK_replication_barrier`: Any such lifted merger maintaining `< s_target`
     strays must keep `b / s_target ≤ d` (independent of `K`), forcing total CEs/wire to grow
     unconditionally as `Ω((b / s_target) * log₂ K)`.
   - `oddEven_quantile_lift_barrier` & `bitonic_quantile_lift_barrier`: Explicit all-`t ≥ 1`
     (`K = 2 ^ t`) instantiations for Batcher Odd-Even Merge (`t * 2^t + 1` bucket gates,
     `z = 2 * b`) and Batcher Bitonic Merge (`(t + 1) * 2^t` bucket gates, `z = b`).

3. **Barrier Family 3 — Multi-Cycle `r`-Pass Oracle `REF-V` / Iterated V-Cycle Horizon Barriers
   (`w5-b3` Closure) & Sharpness Separation:**
   - `hasRightZeroLossLe_of_crossCutGateCount` & `hasRightZeroLossLe_of_touchesRightOnlyIn`:
     Concrete cross-cut gate count and right-fringe capacity bounds on inter-cycle bridges.
   - `oracle_rCycle_vcycle_capacity_barrier` & `oracle_rCycle_list_capacity_barrier`:
     Generalizes `PassAndVCycleBarriers.oracle_vcycle_barrier` to `r ≥ 1` iterated oracle
     V-cycles `(U_r ∘ (S_L ⊕ S_R) ∘ H_r) ∘ ⋯ ∘ (U_1 ∘ (S_L ⊕ S_R) ∘ H_1)`: even with exact
     sorting oracles `S_L ⊕ S_R` at every cycle and an arbitrary depth-`D_U` final up-sweep `U_r`,
     any `r`-cycle schedule with initial bipartite average degree `≤ d` and total inter-cycle
     right-zero loss `C_seam` leaves dirty span `≥ (M - (d + 1) * (C_seam + 1)) / 2^D_U - C_seam + 1`
     above the explicit horizon.
   - `oracle_rCycle_vcycle_topGap_barrier` & `oracle_rCycle_vcycle_monotone_barrier`:
     Full-width `r`-cycle oracle V-cycle barriers (allowing arbitrary-depth, full-bandwidth
     inter-cycle bridges avoiding direct anti-diagonal edges `(a, M)` with `a ≥ B`, including all
     forward-shifted cross-cut bridges `a + M ≤ b`), leaving dirty span
     `≥ (M - max d B) / 2^D_U + 1`.
   - `twoCycle_mirrorFold_oracle_sorts`: Sharpness separation showing that `r = 2` oracle
     V-cycles with a single depth-1 mirror-fold `foldedLayer M` sort all `2 ^ (2 * M)` Boolean
     inputs, proving both the capacity and top-gap hypotheses are strictly necessary for `r ≥ 2`.
   - `qcone_dp_sound`, `qcone_dp_dirty_span_barrier`, & `multiCycle_qcone_depth_horizon`:
     Exact soundness of the forward `QCONE-DP` witness generator (`c'[a] = min(c[a], c[b])`,
     `c'[b] = c[a] + c[b]`) for arbitrary multi-cycle networks, plus its `2 ^ (r * D_cyc)` depth
     horizon corollary.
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

/-! ### Private Bridge Lemmas & Shared Utilities -/

private theorem applyCEs_eq_halver (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = HalverCore.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem applyCEs_eq_merge (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = MergeAndSeamBarriers.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem shiftNet_eq_halver (off : Nat) (net : List (Nat × Nat)) :
    shiftNet off net = HalverCore.shiftNet off net := rfl

private theorem mergeInput_eq_msb (A B zA zB : Nat) :
    mergeInput A B zA zB = MergeAndSeamBarriers.mergeInput A B zA zB := rfl

private theorem sumFin_eq_halver (n : Nat) (f : Nat → Nat) :
    sumFin n f = HalverCore.sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, HalverCore.sumFin, ih]

private theorem countOnesRange_eq_halver (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = HalverCore.countOnesRange start len v :=
  sumFin_eq_halver len _

private theorem countZerosRange_eq_halver (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v = HalverCore.countZerosRange start len v :=
  sumFin_eq_halver len _

private theorem applyCEs_append (xs ys : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs (xs ++ ys) v = applyCEs ys (applyCEs xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem applyLayers_append : ∀ (L1 L2 : List (List (Nat × Nat))) (v : Nat → Bool),
    applyLayers (L1 ++ L2) v = applyLayers L2 (applyLayers L1 v)
  | [], _, _ => rfl
  | _ :: Ls, L2, _ => applyLayers_append Ls L2 _

private theorem applyLayers_eq_flatten : ∀ (Ls : List (List (Nat × Nat))) (v : Nat → Bool),
    applyLayers Ls v = applyCEs Ls.flatten v
  | [], _ => rfl
  | L :: Ls, v => by
      simp only [applyLayers, List.flatten_cons, applyCEs_append]
      exact applyLayers_eq_flatten Ls (applyCEs L v)

private theorem applyCEs_outside {net : List (Nat × Nat)} {w : Nat}
    (h : ∀ g ∈ net, g.1 ≠ w ∧ g.2 ≠ w) (v : Nat → Bool) :
    applyCEs net v w = v w := by
  rw [applyCEs_eq_halver]
  exact HalverCore.applyCEs_outside h v

private theorem countOnes_add_countZeros (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v + countZerosRange start len v = len := by
  rw [countOnesRange_eq_halver, countZerosRange_eq_halver]
  exact HalverCore.countOnes_add_countZeros start len v

private theorem countOnesRange_add (start a b : Nat) (v : Nat → Bool) :
    countOnesRange start (a + b) v = countOnesRange start a v + countOnesRange (start + a) b v := by
  simp only [countOnesRange_eq_halver]
  exact HalverCore.countOnesRange_add start a b v

private theorem countZerosRange_add (start a b : Nat) (v : Nat → Bool) :
    countZerosRange start (a + b) v = countZerosRange start a v + countZerosRange (start + a) b v := by
  simp only [countZerosRange_eq_halver]
  exact HalverCore.countZerosRange_add start a b v

private theorem countOnesRange_applyCEs {n : Nat} {net : List (Nat × Nat)}
    (hrng : InRange n net) (v : Nat → Bool) :
    countOnesRange 0 n (applyCEs net v) = countOnesRange 0 n v := by
  rw [countOnesRange_eq_halver, countOnesRange_eq_halver, applyCEs_eq_halver]
  exact HalverCore.countOnesRange_applyCEs hrng v

private theorem countZerosRange_applyCEs {n : Nat} {net : List (Nat × Nat)}
    (hrng : InRange n net) (v : Nat → Bool) :
    countZerosRange 0 n (applyCEs net v) = countZerosRange 0 n v := by
  rw [countZerosRange_eq_halver, countZerosRange_eq_halver, applyCEs_eq_halver]
  exact HalverCore.countZerosRange_applyCEs hrng v

private theorem countOnesRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countOnesRange start len u = countOnesRange start len v := by
  simp only [countOnesRange_eq_halver]
  exact HalverCore.countOnesRange_congr h

private theorem countZerosRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countZerosRange start len u = countZerosRange start len v := by
  simp only [countZerosRange_eq_halver]
  exact HalverCore.countZerosRange_congr h

private theorem countOnesRange_le (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v ≤ len := by
  rw [countOnesRange_eq_halver]
  exact HalverCore.countOnesRange_le start len v

private theorem countZerosRange_le (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v ≤ len := by
  rw [countZerosRange_eq_halver]
  exact HalverCore.countZerosRange_le start len v

private theorem isStandardNet_inRange {n : Nat} {net : List (Nat × Nat)}
    (h : IsStandardNet n net) : InRange n net := fun g hg =>
  let ⟨h1, h2⟩ := h g hg
  ⟨Nat.lt_trans h1 h2, h2⟩

private theorem isBipartiteNet_standard {m : Nat} {net : List (Nat × Nat)}
    (h : IsBipartiteNet m net) : IsStandardNet (2 * m) net := fun g hg =>
  let ⟨h1, h2, h3⟩ := h g hg
  ⟨by omega, h3⟩

private theorem not_isSorted_of_dirtySpan {N width : Nat} {v : Nat → Bool}
    (h : HasDirtySpan N width v) : ¬ IsSorted N v := by
  rcases h with ⟨i₁, i₀, hlt, hi₀, h1, h0, _⟩
  intro hs
  have := hs i₁ i₀ (Nat.le_of_lt hlt) hi₀ h1
  rw [this] at h0
  cases h0

private def VecLe (u v : Nat → Bool) : Prop :=
  ∀ w, u w = true → v w = true

private theorem vecLe_false {u v : Nat → Bool} (h : VecLe u v) {w : Nat}
    (hw : v w = false) : u w = false := by
  cases hu : u w with
  | false => rfl
  | true => exact absurd (h w hu) (by rw [hw]; decide)

private theorem applyCE_mono (a b : Nat) {u v : Nat → Bool} (h : VecLe u v) :
    VecLe (applyCE a b u) (applyCE a b v) := by
  intro w hw
  dsimp only [applyCE] at hw ⊢
  by_cases h1 : w = a
  · simp only [h1, ↓reduceIte] at hw ⊢
    cases hua : u a <;> cases hub : u b <;> simp only [hua, hub, Bool.and_false,
      Bool.and_true, Bool.false_eq_true] at hw
    rw [h a hua, h b hub]; rfl
  · simp only [h1, ↓reduceIte] at hw ⊢
    by_cases h2 : w = b
    · simp only [h2, ↓reduceIte] at hw ⊢
      cases hua : u a <;> cases hub : u b <;> simp only [hua, hub, Bool.or_false,
        Bool.or_true, Bool.false_eq_true] at hw
      · rw [h b hub]; exact Bool.or_true _
      · rw [h a hua]; rfl
      · rw [h a hua]; rfl
    · simp only [h2, ↓reduceIte] at hw ⊢
      exact h w hw

private theorem applyCEs_mono : ∀ (net : List (Nat × Nat)) {u v : Nat → Bool},
    VecLe u v → VecLe (applyCEs net u) (applyCEs net v)
  | [], _, _, h => h
  | g :: gs, _, _, h => applyCEs_mono gs (applyCE_mono g.1 g.2 h)

private theorem applyLayers_mono : ∀ (Ls : List (List (Nat × Nat))) {u v : Nat → Bool},
    VecLe u v → VecLe (applyLayers Ls u) (applyLayers Ls v)
  | [], _, _, h => h
  | L :: Ls, _, _, h => applyLayers_mono Ls (applyCEs_mono L h)

private theorem disjointLayer_lt : ∀ {L : List (Nat × Nat)}, DisjointLayer L →
    ∀ g ∈ L, g.1 < g.2
  | [], _, _, h => by cases h
  | _ :: gs, ⟨hlt, _, hrest⟩, g, hg => by
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact hlt
      · exact disjointLayer_lt hrest g hmem

private theorem applyCEs_disjoint_lo : ∀ {L : List (Nat × Nat)}, DisjointLayer L →
    ∀ {a b : Nat}, (a, b) ∈ L → ∀ v, applyCEs L v a = (v a && v b)
  | [], _, _, _, h, _ => by cases h
  | (x, y) :: gs, ⟨_, hdisj, hrest⟩, a, b, hmem, v => by
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        rw [applyCEs, applyCEs_outside (fun h hh => ⟨Ne.symm (hdisj h hh).1, Ne.symm (hdisj h hh).2.1⟩)]
        simp only [applyCE, ↓reduceIte]
      · have hd := hdisj (a, b) htail
        rw [applyCEs, applyCEs_disjoint_lo hrest htail]
        simp only [applyCE, Ne.symm hd.1, Ne.symm hd.2.2.1, Ne.symm hd.2.1, Ne.symm hd.2.2.2, ↓reduceIte]

private theorem applyCEs_disjoint_hi : ∀ {L : List (Nat × Nat)}, DisjointLayer L →
    ∀ {a b : Nat}, (a, b) ∈ L → ∀ v, applyCEs L v b = (v a || v b)
  | [], _, _, _, h, _ => by cases h
  | (x, y) :: gs, ⟨hxy, hdisj, hrest⟩, a, b, hmem, v => by
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        rw [applyCEs, applyCEs_outside (fun h hh => ⟨Ne.symm (hdisj h hh).2.2.1, Ne.symm (hdisj h hh).2.2.2⟩)]
        simp only [applyCE, Nat.ne_of_gt hxy, ↓reduceIte]
      · have hd := hdisj (a, b) htail
        rw [applyCEs, applyCEs_disjoint_hi hrest htail]
        simp only [applyCE, Ne.symm hd.1, Ne.symm hd.2.2.1, Ne.symm hd.2.1, Ne.symm hd.2.2.2, ↓reduceIte]

private theorem disjointLayer_wire_cases : ∀ (L : List (Nat × Nat)) (w : Nat),
    (∃ b, (w, b) ∈ L) ∨ (∃ a, (a, w) ∈ L) ∨ (∀ g ∈ L, g.1 ≠ w ∧ g.2 ≠ w)
  | [], _ => Or.inr (Or.inr fun _ h => by cases h)
  | (a, b) :: gs, w => by
      by_cases h1 : w = a
      · subst w; exact Or.inl ⟨b, List.mem_cons_self ..⟩
      · by_cases h2 : w = b
        · subst w; exact Or.inr (Or.inl ⟨a, List.mem_cons_self ..⟩)
        · rcases disjointLayer_wire_cases gs w with ⟨b', hb'⟩ | ⟨a', ha'⟩ | hnone
          · exact Or.inl ⟨b', List.mem_cons_of_mem _ hb'⟩
          · exact Or.inr (Or.inl ⟨a', List.mem_cons_of_mem _ ha'⟩)
          · exact Or.inr (Or.inr fun g hg =>
              (List.mem_cons.mp hg).elim (fun h => h ▸ ⟨Ne.symm h1, Ne.symm h2⟩) (hnone g))

private theorem disjointLayer_unique_touch :
    ∀ {L : List (Nat × Nat)}, DisjointLayer L →
      ∀ {g h : Nat × Nat}, g ∈ L → h ∈ L →
        (g.1 = h.1 ∨ g.1 = h.2 ∨ g.2 = h.1 ∨ g.2 = h.2) → g = h
  | [], _, _, _, hg, _, _ => by cases hg
  | _ :: xs, ⟨_, hd, hr⟩, g, h, hg, hh, htouch => by
      rcases List.mem_cons.mp hg with rfl | hgs <;> rcases List.mem_cons.mp hh with rfl | hhs
      · rfl
      · have := hd h hhs; omega
      · have := hd g hgs; omega
      · exact disjointLayer_unique_touch hr hgs hhs htouch

private theorem exists_true_of_countOnes_pos {start len : Nat} {v : Nat → Bool}
    (h : 0 < countOnesRange start len v) :
    ∃ i, i < len ∧ v (start + i) = true := by
  rw [countOnesRange_eq_halver] at h
  exact HalverCore.exists_of_sumFin_indicator_pos h

private theorem exists_false_of_countZeros_pos {start len : Nat} {v : Nat → Bool}
    (h : 0 < countZerosRange start len v) :
    ∃ i, i < len ∧ v (start + i) = false := by
  have h1 := countOnes_add_countZeros start len v
  have hlt : countOnesRange start len v < len := by omega
  rw [countOnesRange_eq_halver] at hlt
  exact HalverCore.exists_of_sumFin_indicator_lt hlt

private theorem exists_true_of_countZeros_lt {n : Nat} {v : Nat → Bool}
    (h : countZerosRange 0 n v < n) :
    ∃ i, i < n ∧ v i = true := by
  have h1 := countOnes_add_countZeros 0 n v
  have hpos : 0 < countOnesRange 0 n v := by omega
  rcases exists_true_of_countOnes_pos hpos with ⟨i, hi, hvi⟩
  exact ⟨i, hi, by simpa only [Nat.zero_add] using hvi⟩

private theorem isSorted_zero_prefix_ones_zero {N k : Nat} {v : Nat → Bool}
    (hs : IsSorted N v) (hk : k ≤ N)
    (h1 : 0 < countOnesRange 0 k v) (h0 : 0 < countZerosRange k (N - k) v) : False := by
  rcases exists_true_of_countOnes_pos h1 with ⟨i, hi, hvi⟩
  rcases exists_false_of_countZeros_pos h0 with ⟨j, hj, hvj⟩
  simp only [Nat.zero_add] at hvi
  have htrue := hs i (k + j) (by omega) (by omega) hvi
  rw [htrue] at hvj
  cases hvj

private theorem nodup_map_inj_nat {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List Nat}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_inj_nat hinj hnd.2⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
      exact hnd.1 (hinj y x hfy ▸ hy)

private theorem nodup_length_le_of_subset :
    ∀ {m l : List Nat}, m.Nodup → (∀ x ∈ m, x ∈ l) → m.length ≤ l.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have hx : x ∈ l := hsub x (List.mem_cons_self ..)
      have ih := nodup_length_le_of_subset hnd.2 fun y hy =>
        (List.mem_erase_of_ne (show y ≠ x from fun h => hnd.1 (h ▸ hy))).mpr
          (hsub y (List.mem_cons_of_mem x hy))
      have her := List.length_erase_of_mem hx
      have hpos := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

private theorem countZerosRange_threshold (lo len z : Nat) (hz : z ≤ len) :
    countZerosRange lo len (fun w => decide (lo + z ≤ w)) = z := by
  have hsp := countZerosRange_add lo z (len - z) (fun w => decide (lo + z ≤ w))
  rw [Nat.add_sub_cancel' hz] at hsp
  have h1 : countZerosRange lo z (fun w => decide (lo + z ≤ w)) = z := by
    rw [countZerosRange_eq_halver]
    unfold HalverCore.countZerosRange
    rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
      simp [show ¬ lo + z ≤ lo + i by omega]]
    rw [HalverCore.sumFin_const, Nat.mul_one]
  have h2 : countZerosRange (lo + z) (len - z) (fun w => decide (lo + z ≤ w)) = 0 := by
    rw [countZerosRange_eq_halver]
    unfold HalverCore.countZerosRange
    rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i _ => by
      simp [show lo + z ≤ lo + z + i by omega]]
    exact HalverCore.sumFin_zero _
  omega

/-! ### Part 2: Barrier Family 1 — Narrow-Pipe Hot-Fringe Saturation & Ergodic `1/3` Non-Alignment -/

private theorem countOnesRange_blockLocal_left {m : Nat} {net : List (Nat × Nat)}
    (hloc : IsBlockLocal m net) (v : Nat → Bool) :
    countOnesRange 0 m (applyCEs net v) = countOnesRange 0 m v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have hg := hloc g (List.mem_cons_self ..)
    have hrest : IsBlockLocal m rest := fun h hh => hloc h (List.mem_cons_of_mem _ hh)
    rw [applyCEs, ih hrest]
    rcases hg with ⟨h1, h2⟩ | ⟨h1, _, h2, _⟩
    · rw [countOnesRange_eq_halver, countOnesRange_eq_halver]
      exact HalverCore.countOnesRange_applyCE_inside (lo := 0) (len := m) (by omega) (by omega) v
    · apply countOnesRange_congr
      intro i hi
      simp only [applyCE, show 0 + i ≠ g.1 by omega, show 0 + i ≠ g.2 by omega, ↓reduceIte]

private theorem countZerosRange_blockLocal_right {m : Nat} {net : List (Nat × Nat)}
    (hloc : IsBlockLocal m net) (v : Nat → Bool) :
    countZerosRange m m (applyCEs net v) = countZerosRange m m v := by
  have hrng : InRange (2 * m) net := fun g hg => by
    rcases hloc g hg with ⟨h1, h2⟩ | ⟨_, h1, _, h2⟩ <;> omega
  have htot := countOnesRange_applyCEs hrng v
  have hL := countOnesRange_blockLocal_left hloc v
  have hs1 := countOnesRange_add 0 m m (applyCEs net v)
  have hs2 := countOnesRange_add 0 m m v
  have hcz1 := countOnes_add_countZeros m m (applyCEs net v)
  have hcz2 := countOnes_add_countZeros m m v
  rw [show m + m = 2 * m by omega, Nat.zero_add] at hs1 hs2
  omega

private theorem countOnes_left_touchesLeftOnlyIn {m : Nat} {F_A : Nat → Bool}
    {cross : List (Nat × Nat)} (ht : TouchesLeftOnlyIn m F_A cross) (u : Nat → Bool) :
    countOnesRange 0 m u ≤ countOnesRange 0 m (applyCEs cross u) + maskCard m F_A := by
  have huntouched : ∀ i < m, F_A i = false → applyCEs cross u i = u i := by
    intro i hi hFi
    apply applyCEs_outside
    intro g hg
    have ⟨h1, h2⟩ := ht.2 g hg
    constructor
    · intro heq; rw [heq] at h1; rw [h1 hi] at hFi; cases hFi
    · intro heq; rw [heq] at h2; rw [h2 hi] at hFi; cases hFi
  simp only [countOnesRange_eq_halver, maskCard, sumFin_eq_halver]
  unfold HalverCore.countOnesRange
  rw [← HalverCore.sumFin_add]
  apply HalverCore.sumFin_le
  intro i hi
  simp only [Nat.zero_add]
  cases hFi : F_A i
  · rw [huntouched i hi hFi]
    simp
  · cases u i <;> simp

private theorem countZeros_right_touchesRightOnlyIn {m : Nat} {F_B : Nat → Bool}
    {cross : List (Nat × Nat)} (ht : TouchesRightOnlyIn m F_B cross) (u : Nat → Bool) :
    countZerosRange m m u ≤ countZerosRange m m (applyCEs cross u) + maskCard m F_B := by
  have huntouched : ∀ j < m, F_B j = false → applyCEs cross u (m + j) = u (m + j) := by
    intro j hj hFj
    apply applyCEs_outside
    intro g hg
    have ⟨h1, h2⟩ := ht.2 g hg
    constructor
    · intro heq
      have hge : m ≤ g.1 := by omega
      have hsub : g.1 - m = j := by omega
      have := h1 hge; rw [hsub, hFj] at this; cases this
    · intro heq
      have hge : m ≤ g.2 := by omega
      have hsub : g.2 - m = j := by omega
      have := h2 hge; rw [hsub, hFj] at this; cases this
  simp only [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
  unfold HalverCore.countZerosRange
  rw [← HalverCore.sumFin_add]
  apply HalverCore.sumFin_le
  intro j hj
  cases hFj : F_B j
  · rw [huntouched j hj hFj]
    simp
  · cases u (m + j) <;> simp

private theorem inRange_of_blockLocal {m : Nat} {net : List (Nat × Nat)}
    (h : IsBlockLocal m net) : InRange (2 * m) net := fun g hg => by
  rcases h g hg with ⟨h1, h2⟩ | ⟨_, h1, _, h2⟩ <;> omega

private theorem countZeros_right_iff_countOnes_left {m f : Nat} {net : List (Nat × Nat)}
    (hrng : InRange (2 * m) net) (v : Nat → Bool) :
    countOnesRange 0 m v ≤ countOnesRange 0 m (applyCEs net v) + f ↔
    countZerosRange m m v ≤ countZerosRange m m (applyCEs net v) + f := by
  have htot := countOnesRange_applyCEs hrng v
  have hs1 := countOnesRange_add 0 m m (applyCEs net v)
  have hs2 := countOnesRange_add 0 m m v
  have hcz1 := countOnes_add_countZeros m m (applyCEs net v)
  have hcz2 := countOnes_add_countZeros m m v
  rw [show m + m = 2 * m by omega, Nat.zero_add] at hs1 hs2
  omega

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
  dsimp only
  have hrng : InRange (2 * m) (pre ++ cross ++ post) := by
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact inRange_of_blockLocal hpre g hg
    · exact hcross.1 g hg
    · exact inRange_of_blockLocal hpost g hg
  have h1 : countOnesRange 0 m v ≤ countOnesRange 0 m (applyCEs (pre ++ cross ++ post) v) + f := by
    rw [applyCEs_append, applyCEs_append, countOnesRange_blockLocal_left hpost]
    have hpreEq := countOnesRange_blockLocal_left hpre v
    have hmid := countOnes_left_touchesLeftOnlyIn hcross (applyCEs pre v)
    omega
  have h2 := (countZeros_right_iff_countOnes_left hrng v).mp h1
  exact ⟨h1, by omega, h2, by omega⟩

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
  dsimp only
  have hrng : InRange (2 * m) (pre ++ cross ++ post) := by
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact inRange_of_blockLocal hpre g hg
    · exact hcross.1 g hg
    · exact inRange_of_blockLocal hpost g hg
  have h2 : countZerosRange m m v ≤ countZerosRange m m (applyCEs (pre ++ cross ++ post) v) + f := by
    rw [applyCEs_append, applyCEs_append, countZerosRange_blockLocal_right hpost]
    have hpreEq := countZerosRange_blockLocal_right hpre v
    have hmid := countZeros_right_touchesRightOnlyIn hcross (applyCEs pre v)
    omega
  have h1 := (countZeros_right_iff_countOnes_left hrng v).mpr h2
  exact ⟨h1, by omega, h2, by omega⟩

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
  dsimp only
  induction rounds generalizing v with
  | nil =>
    simp only [List.map_nil, sumList, hotFringeMultiRoundNet, applyCEs, Nat.add_zero, Nat.sub_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons p ps ih =>
    have hp := hvalid p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps,
        IsBlockLocal m q.2.pre ∧ IsBlockLocal m q.2.post ∧
        ((∃ F_A, maskCard m F_A ≤ q.1 ∧ TouchesLeftOnlyIn m F_A q.2.cross) ∨
         (∃ F_B, maskCard m F_B ≤ q.1 ∧ TouchesRightOnlyIn m F_B q.2.cross)) :=
      fun q hq => hvalid q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, sumList, hotFringeMultiRoundNet, applyCEs_append]
    have hstep : countOnesRange 0 m v ≤ countOnesRange 0 m (applyCEs p.2.toNet v) + p.1 ∧
        countZerosRange m m v ≤ countZerosRange m m (applyCEs p.2.toNet v) + p.1 := by
      rcases hp.2.2 with ⟨F_A, hcard, hcr⟩ | ⟨F_B, hcard, hcr⟩
      · have h := hotFringe_narrowPipe_saturation_barrier m p.1 F_A p.2.pre p.2.cross p.2.post
          hp.1 hp.2.1 hcr hcard v
        exact ⟨h.1, h.2.2.1⟩
      · have h := hotFringe_rightFringe_saturation_barrier m p.1 F_B p.2.pre p.2.cross p.2.post
          hp.1 hp.2.1 hcr hcard v
        exact ⟨h.1, h.2.2.1⟩
    have htail := ih hps (applyCEs p.2.toNet v)
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem pow2_mod3_bounds : ∀ r : Nat, 2 ^ r % 3 = 1 ∨ 2 ^ r % 3 = 2
  | 0 => Or.inl rfl
  | r + 1 => by
    rcases pow2_mod3_bounds r with h | h
    · right; rw [Nat.pow_succ]; omega
    · left; rw [Nat.pow_succ]; omega

private theorem pow2_div3_mod_eq (r k : Nat) (hk2 : 2 ≤ k) (hkr : k ≤ r) :
    let m := 2 ^ k
    let z := 2 ^ r / 3
    3 * (z % m) + 2 ^ r % 3 = m ∨ 3 * (z % m) + 2 ^ r % 3 = 2 * m := by
  dsimp only
  have hm4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  have hc : 2 ^ r % 3 = 1 ∨ 2 ^ r % 3 = 2 := pow2_mod3_bounds r
  have hdiv3 : 3 * (2 ^ r / 3) + 2 ^ r % 3 = 2 ^ r := Nat.div_add_mod (2 ^ r) 3
  have hpow : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hkr]
  have hdivm : 2 ^ k * (2 ^ r / 3 / 2 ^ k) + (2 ^ r / 3) % 2 ^ k = 2 ^ r / 3 :=
    Nat.div_add_mod (2 ^ r / 3) (2 ^ k)
  have hrem_lt : (2 ^ r / 3) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by omega)
  let q := 2 ^ r / 3 / 2 ^ k
  let rem := (2 ^ r / 3) % 2 ^ k
  have hmul : 3 * rem + 2 ^ r % 3 + 2 ^ k * (3 * q) = 2 ^ k * 2 ^ (r - k) := by
    have h1 : 3 * (2 ^ k * q + rem) + 2 ^ r % 3 = 2 ^ k * 2 ^ (r - k) := by
      rw [hdivm, hdiv3, hpow]
    have h2 : 3 * (2 ^ k * q) = 2 ^ k * (3 * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
    rw [Nat.mul_add, h2] at h1
    omega
  have hdiv_eq : 3 * rem + 2 ^ r % 3 = 2 ^ k * (2 ^ (r - k) - 3 * q) := by
    have hle : 3 * q ≤ 2 ^ (r - k) := by
      by_cases h : 3 * q ≤ 2 ^ (r - k)
      · exact h
      · exfalso
        have hge : 2 ^ (r - k) + 1 ≤ 3 * q := by omega
        have := Nat.mul_le_mul_left (2 ^ k) hge
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
    have hsub : 2 ^ k * (2 ^ (r - k) - 3 * q) + 2 ^ k * (3 * q) = 2 ^ k * 2 ^ (r - k) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    omega
  let d := 2 ^ (r - k) - 3 * q
  have hdiv_eq' : 3 * rem + 2 ^ r % 3 = 2 ^ k * d := hdiv_eq
  have hrem_lt' : rem < 2 ^ k := hrem_lt
  have hd_pos : 1 ≤ d := by
    by_cases h : 1 ≤ d
    · exact h
    · exfalso
      have hdz : d = 0 := by omega
      rw [hdz, Nat.mul_zero] at hdiv_eq'
      omega
  have hd_le : d ≤ 2 := by
    by_cases h : d ≤ 2
    · exact h
    · exfalso
      have hge : 3 ≤ d := by omega
      have h3 := Nat.mul_le_mul_left (2 ^ k) hge
      rw [Nat.mul_comm (2 ^ k) 3] at h3
      omega
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with hd1 | hd2
  · left; rw [hd1, Nat.mul_one] at hdiv_eq'; exact hdiv_eq'
  · right; rw [hd2, Nat.mul_comm (2 ^ k) 2] at hdiv_eq'; exact hdiv_eq'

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
  dsimp only
  have hm4 : 4 ≤ 2 ^ (r - j) := by
    have : 2 ^ 2 ≤ 2 ^ (r - j) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : 2 ^ r % 3 = 1 ∨ 2 ^ r % 3 = 2 := pow2_mod3_bounds r
  have horb := pow2_div3_mod_eq r (r - j) (by omega) (by omega)
  have heq : (2 ^ r / 3) % 2 ^ (r - j) = 2 ^ (r - j) / 3 ∨
      (2 ^ r / 3) % 2 ^ (r - j) = (2 * 2 ^ (r - j)) / 3 := by
    rcases horb with h | h <;> rcases hc with hc1 | hc2
    · left; omega
    · left; omega
    · right; omega
    · right; omega
  have h13 : 2 ^ (r - j) / 3 ≤ (2 ^ r / 3) % 2 ^ (r - j) := by
    rcases heq with h | h <;> omega
  have h23 : (2 ^ r / 3) % 2 ^ (r - j) ≤ (2 * 2 ^ (r - j)) / 3 := by
    rcases heq with h | h <;> omega
  have h14 : 2 ^ (r - j) / 4 ≤ (2 ^ r / 3) % 2 ^ (r - j) := by omega
  have h34 : (2 ^ r / 3) % 2 ^ (r - j) ≤ 3 * 2 ^ (r - j) / 4 := by omega
  have hsurp : 2 ^ (r - j) + 1 ≤ 3 * (2 ^ (r - j) - (2 ^ r / 3) % 2 ^ (r - j)) := by
    rcases horb with h | h <;> rcases hc with hc1 | hc2 <;> omega
  refine ⟨hm4, heq, h13, h23, h14, h34, hsurp, fun hj3 => ?_⟩
  have hm_eq : 2 ^ (r - j) = 2 * 2 ^ (r - (j + 1)) := by
    have hsub : r - j = (r - (j + 1)) + 1 := by omega
    rw [hsub, Nat.pow_succ, Nat.mul_comm]
  have hm'4 : 4 ≤ 2 ^ (r - (j + 1)) := by
    have : 2 ^ 2 ≤ 2 ^ (r - (j + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmod_step : (2 ^ r / 3) % 2 ^ (r - (j + 1)) =
      ((2 ^ r / 3) % (2 * 2 ^ (r - (j + 1)))) % 2 ^ (r - (j + 1)) := by
    have hmul := Nat.mod_mul_left_mod (2 ^ r / 3) 2 (2 ^ (r - (j + 1)))
    simpa only [Nat.mul_comm] using hmul.symm
  rw [← hm_eq] at hmod_step
  have hlo_ne_hi : 2 ^ (r - j) / 3 ≠ (2 * 2 ^ (r - j)) / 3 := by omega
  have hlo'_ne_hi' : 2 ^ (r - (j + 1)) / 3 ≠ (2 * 2 ^ (r - (j + 1))) / 3 := by omega
  have hfwd1 : (2 ^ r / 3) % 2 ^ (r - j) = 2 ^ (r - j) / 3 →
      (2 ^ r / 3) % 2 ^ (r - (j + 1)) = (2 * 2 ^ (r - (j + 1))) / 3 := by
    intro h
    rw [hmod_step, h, hm_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hfwd2 : (2 ^ r / 3) % 2 ^ (r - j) = (2 * 2 ^ (r - j)) / 3 →
      (2 ^ r / 3) % 2 ^ (r - (j + 1)) = 2 ^ (r - (j + 1)) / 3 := by
    intro h
    rw [hmod_step, h, hm_eq]
    have hlt : 2 ^ (r - (j + 1)) ≤ (2 * (2 * 2 ^ (r - (j + 1)))) / 3 := by omega
    have hsub : (2 * (2 * 2 ^ (r - (j + 1)))) / 3 - 2 ^ (r - (j + 1)) = 2 ^ (r - (j + 1)) / 3 := by omega
    rw [Nat.mod_eq_sub_mod hlt, hsub]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · constructor
    · exact hfwd1
    · intro h'
      rcases heq with h | h
      · exact h
      · exact absurd (hfwd2 h) (by rw [h']; exact Ne.symm hlo'_ne_hi')
  · constructor
    · exact hfwd2
    · intro h'
      rcases heq with h | h
      · exact absurd (hfwd1 h) (by rw [h']; exact hlo'_ne_hi')
      · exact h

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
  dsimp only
  let m := 2 ^ (r - j)
  let z := 2 ^ r / 3
  let v : Nat → Bool := fun w => if w < m then decide (z % m ≤ w) else false
  let out := applyCEs (pre ++ cross ++ post) v
  change countOnesRange 0 (2 * m) v = m - z % m ∧
    m / 12 + 1 ≤ countOnesRange 0 m out ∧ ¬ IsSorted (2 * m) out
  have ⟨hm4, _, h13, _, _, _, hsurp, _⟩ := dyadic_third_ergodic_nonalignment r j hj
  have hrem_lt : z % m < m := Nat.mod_lt _ (by omega)
  have hvL : countOnesRange 0 m v = m - z % m := by
    have hsplit := countOnesRange_add 0 (z % m) (m - z % m) v
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hrem_lt)] at hsplit
    have h0 : countOnesRange 0 (z % m) v = 0 := by
      rw [countOnesRange_eq_halver]
      unfold HalverCore.countOnesRange
      rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
        simp only [v, Nat.zero_add, show i < m by omega, ↓reduceIte,
          decide_eq_false (show ¬ z % m ≤ i by omega), Bool.false_eq_true]]
      exact HalverCore.sumFin_zero _
    have h1 : countOnesRange (z % m) (m - z % m) v = m - z % m := by
      rw [countOnesRange_eq_halver]
      unfold HalverCore.countOnesRange
      rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
        simp only [v, show z % m + i < m by omega, ↓reduceIte,
          decide_eq_true (show z % m ≤ z % m + i by omega)]]
      rw [HalverCore.sumFin_const, Nat.mul_one]
    rw [Nat.zero_add] at hsplit
    omega
  have hvR : countOnesRange m m v = 0 := by
    rw [countOnesRange_eq_halver]
    unfold HalverCore.countOnesRange
    rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i _ => by
      simp only [v, show ¬ m + i < m by omega, ↓reduceIte, Bool.false_eq_true]]
    exact HalverCore.sumFin_zero _
  have hvTot : countOnesRange 0 (2 * m) v = m - z % m := by
    have hs := countOnesRange_add 0 m m v
    rw [show m + m = 2 * m by omega, Nat.zero_add] at hs
    omega
  have hsat := hotFringe_narrowPipe_saturation_barrier m f F_A pre cross post hpre hpost hcross hcard v
  have h12 : m / 12 + 1 ≤ countOnesRange 0 m out := by
    dsimp only [m, z, out] at hsat hvL ⊢
    omega
  have hunsort : ¬ IsSorted (2 * m) out := by
    intro hs
    have hrng : InRange (2 * m) (pre ++ cross ++ post) := by
      intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact inRange_of_blockLocal hpre g hg
      · exact hcross.1 g hg
      · exact inRange_of_blockLocal hpost g hg
    have houtTot := countOnesRange_applyCEs hrng v
    have hsp := countOnesRange_add 0 m m out
    have hczR := countOnes_add_countZeros m m out
    rw [show m + m = 2 * m by omega, Nat.zero_add] at hsp
    have hR0 : 0 < countZerosRange m m out := by
      dsimp only [m, z, out] at hsp hczR houtTot hvTot h12 ⊢
      omega
    exact isSorted_zero_prefix_ones_zero (k := m) hs (by omega)
      (by dsimp only [m, out] at h12 ⊢; omega)
      (by simpa only [show 2 * m - m = m by omega] using hR0)
  exact ⟨hvTot, h12, hunsort⟩

/-! ### Part 3: Barrier Family 2 — Oblivious `K`-Quantile Block-Merge `Ω(log₂ K)` Replication Tax -/

private theorem liftQuantileNet_length (b : Nat) :
    ∀ L : List ((Nat × Nat) × List (Nat × Nat)),
      (liftQuantileNet b L).length = sumList (L.map fun e => e.2.length)
  | [] => rfl
  | (_, H) :: rest => by
      simp only [liftQuantileNet, liftBucketGate, List.length_append, List.length_map,
        List.map_cons, sumList, liftQuantileNet_length b rest]

private theorem liftQuantileNet_append (b : Nat) :
    ∀ L1 L2 : List ((Nat × Nat) × List (Nat × Nat)),
      liftQuantileNet b (L1 ++ L2) = liftQuantileNet b L1 ++ liftQuantileNet b L2
  | [], _ => rfl
  | (g, H) :: rest, L2 => by
      simp only [List.cons_append, liftQuantileNet, liftQuantileNet_append b rest L2, List.append_assoc]

private theorem sumList_ge_const (c : Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, c ≤ x) → c * l.length ≤ sumList l
  | [], _ => by simp [sumList]
  | x :: xs, hall => by
      have hx := hall x (List.mem_cons_self ..)
      have hxs := sumList_ge_const c xs fun y hy => hall y (List.mem_cons_of_mem _ hy)
      simp only [sumList, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem isMergeNetPerm_to_msb {A B : Nat} {T : List (Nat × Nat)}
    (h : IsMergeNetPerm A B T) : MergeAndSeamBarriers.IsMergeNetPerm A B T := by
  rcases h with ⟨hrng, π, hπ, hspec⟩
  refine ⟨hrng, π, hπ, fun zA zB hzA hzB r hr => ?_⟩
  rw [← mergeInput_eq_msb, ← applyCEs_eq_merge]
  exact hspec zA zB hzA hzB r hr

private theorem isMergeNet_to_perm {A B : Nat} {T : List (Nat × Nat)}
    (h : IsMergeNet A B T) : IsMergeNetPerm A B T :=
  ⟨h.1, id, ⟨fun _ hi => hi, fun _ _ _ _ heq => heq, fun j hj => ⟨j, hj, rfl⟩⟩, h.2⟩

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
  have hlen_ge : d * b * (templateOf L).length ≤ (liftQuantileNet b L).length := by
    rw [liftQuantileNet_length]
    have hmap : (templateOf L).length = (L.map fun e => e.2.length).length := by
      simp [templateOf]
    rw [hmap]
    exact sumList_ge_const (d * b) (L.map fun e => e.2.length) fun x hx => by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact hdeg e he
  have hmsb := isMergeNetPerm_to_msb hmerge
  have hfloyd := MergeAndSeamBarriers.merge_floyd_dyadic_lower_bound t hmsb
  constructor
  · calc
      d * b * ((t + 2) * 2 ^ t)
          ≤ d * b * (2 * (templateOf L).length) := Nat.mul_le_mul_left (d * b) hfloyd
      _ = 2 * (d * b * (templateOf L).length) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * (liftQuantileNet b L).length := Nat.mul_le_mul_left 2 hlen_ge
  · intro r hr1 hrt
    have hmpt := MergeAndSeamBarriers.merge_pow2_full_constant t r hr1 hrt hmsb
    exact Nat.le_trans (Nat.mul_le_mul_left (d * b) hmpt) hlen_ge

/-! #### Private Two-Token Symbolic Lifting Engine for Barrier Family 2B -/

private theorem isPerm_comp {m : Nat} {f g : Nat → Nat}
    (hf : IsPerm m f) (hg : IsPerm m g) : IsPerm m (fun i => f (g i)) := by
  refine ⟨fun i hi => hf.1 (g i) (hg.1 i hi),
          fun i j hi hj heq => hg.2.1 i j hi hj (hf.2.1 (g i) (g j) (hg.1 i hi) (hg.1 j hj) heq),
          fun k hk => ?_⟩
  rcases hf.2.2 k hk with ⟨y, hy, hfy⟩
  rcases hg.2.2 y hy with ⟨x, hx, hgx⟩
  exact ⟨x, hx, by dsimp only; rw [hgx, hfy]⟩

private noncomputable def invPerm {m : Nat} {π : Nat → Nat} (hπ : IsPerm m π) : Nat → Nat :=
  fun j => if hj : j < m then Classical.choose (hπ.2.2 j hj) else j

private theorem invPerm_spec {m : Nat} {π : Nat → Nat} (hπ : IsPerm m π) :
    IsPerm m (invPerm hπ) ∧
    (∀ j < m, π (invPerm hπ j) = j) ∧
    (∀ i < m, invPerm hπ (π i) = i) := by
  have hlt : ∀ j < m, invPerm hπ j < m := fun j hj => by
    unfold invPerm; simp only [hj, ↓reduceDIte]; exact (Classical.choose_spec (hπ.2.2 j hj)).1
  have hright : ∀ j < m, π (invPerm hπ j) = j := fun j hj => by
    unfold invPerm; simp only [hj, ↓reduceDIte]; exact (Classical.choose_spec (hπ.2.2 j hj)).2
  have hleft : ∀ i < m, invPerm hπ (π i) = i := fun i hi =>
    hπ.2.1 _ _ (hlt (π i) (hπ.1 i hi)) hi (hright (π i) (hπ.1 i hi))
  refine ⟨⟨hlt, fun a b ha hb heq => ?_, fun i hi => ⟨π i, hπ.1 i hi, hleft i hi⟩⟩, hright, hleft⟩
  rw [← hright a ha, ← hright b hb, heq]

private theorem bucket_addr_inj {b u1 u2 i1 i2 : Nat} (hi1 : i1 < b) (hi2 : i2 < b)
    (heq : u1 * b + i1 = u2 * b + i2) : u1 = u2 ∧ i1 = i2 := by
  have h1 : (u1 * b + i1) / b = u1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi1, Nat.add_zero]
  have h2 : (u2 * b + i2) / b = u2 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi2, Nat.add_zero]
  have hu : u1 = u2 := by rw [← h1, heq, h2]
  exact ⟨hu, by subst hu; omega⟩

private theorem applyCEs_liftBucketGate_outside {b u v : Nat} {H : List (Nat × Nat)}
    (hbip : IsBipartiteNet b H) {w : Nat}
    (hu : ¬ (u * b ≤ w ∧ w < u * b + b)) (hv : ¬ (v * b ≤ w ∧ w < v * b + b))
    (x : Nat → Bool) :
    applyCEs (liftBucketGate b u v H) x w = x w := by
  apply applyCEs_outside
  intro g hg
  rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
  have ⟨h1, h2, h3⟩ := hbip g0 hg0
  constructor <;> intro heq <;> simp only at heq <;> omega

private theorem applyCEs_liftBucketGate_other_bucket {b u v u' i : Nat} {H : List (Nat × Nat)}
    (hbip : IsBipartiteNet b H) (hu' : u' ≠ u) (hv' : u' ≠ v) (hi : i < b) (x : Nat → Bool) :
    applyCEs (liftBucketGate b u v H) x (u' * b + i) = x (u' * b + i) := by
  apply applyCEs_liftBucketGate_outside hbip
  · intro ⟨hlo, hhi⟩
    have ⟨heq, _⟩ := bucket_addr_inj (u1 := u') (u2 := u) hi (show u' * b + i - u * b < b by omega) (by omega)
    exact hu' heq
  · intro ⟨hlo, hhi⟩
    have ⟨heq, _⟩ := bucket_addr_inj (u1 := u') (u2 := v) hi (show u' * b + i - v * b < b by omega) (by omega)
    exact hv' heq

private theorem liftBucketGate_append (b u v : Nat) (H1 H2 : List (Nat × Nat)) :
    liftBucketGate b u v (H1 ++ H2) = liftBucketGate b u v H1 ++ liftBucketGate b u v H2 :=
  List.map_append ..

private theorem applyCEs_liftBucketGate_const_left_false {b u v : Nat} {H : List (Nat × Nat)}
    (hbip : IsBipartiteNet b H) (x : Nat → Bool)
    (hx : ∀ i < b, x (u * b + i) = false) :
    applyCEs (liftBucketGate b u v H) x = x := by
  induction H generalizing x with
  | nil => rfl
  | cons g rest ih =>
    have ⟨h1, h2, h3⟩ := hbip g (List.mem_cons_self ..)
    have hrest : IsBipartiteNet b rest := fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    simp only [liftBucketGate, List.map_cons, applyCEs]
    have hstep : applyCE (u * b + g.1) (v * b + (g.2 - b)) x = x := by
      funext w
      dsimp only [applyCE]
      by_cases hw1 : w = u * b + g.1
      · subst hw1; simp only [↓reduceIte, hx g.1 h1, Bool.false_and]
      · by_cases hw2 : w = v * b + (g.2 - b)
        · subst hw2; simp only [hw1, ↓reduceIte, hx g.1 h1, Bool.false_or]
        · simp only [hw1, hw2, ↓reduceIte]
    rw [hstep]
    exact ih hrest x hx

private theorem applyCEs_liftBucketGate_const_right_true {b u v : Nat} {H : List (Nat × Nat)}
    (hbip : IsBipartiteNet b H) (x : Nat → Bool)
    (hx : ∀ j < b, x (v * b + j) = true) :
    applyCEs (liftBucketGate b u v H) x = x := by
  induction H generalizing x with
  | nil => rfl
  | cons g rest ih =>
    have ⟨h1, h2, h3⟩ := hbip g (List.mem_cons_self ..)
    have hrest : IsBipartiteNet b rest := fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    simp only [liftBucketGate, List.map_cons, applyCEs]
    have hstep : applyCE (u * b + g.1) (v * b + (g.2 - b)) x = x := by
      funext w
      dsimp only [applyCE]
      by_cases hw1 : w = u * b + g.1
      · subst hw1; simp only [↓reduceIte, hx (g.2 - b) (by omega), Bool.and_true]
      · by_cases hw2 : w = v * b + (g.2 - b)
        · subst hw2; simp only [hw1, ↓reduceIte, hx (g.2 - b) (by omega), Bool.or_true]
        · simp only [hw1, hw2, ↓reduceIte]
    rw [hstep]
    exact ih hrest x hx

private theorem applyCEs_liftMatchingLayer {b u v : Nat} (huv : u ≠ v)
    {π : Nat → Nat} (hπ : IsPerm b π) (x : Nat → Bool) :
    (∀ i < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (u * b + i) =
        (x (u * b + i) && x (v * b + π i))) ∧
    (∀ i < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (v * b + π i) =
        (x (u * b + i) || x (v * b + π i))) := by
  have hstep : ∀ k, k ≤ b →
      let net := ((List.range k).map fun i => (u * b + i, v * b + π i))
      (∀ i < b, applyCEs net x (u * b + i) =
          if i < k then (x (u * b + i) && x (v * b + π i)) else x (u * b + i)) ∧
      (∀ i < b, applyCEs net x (v * b + π i) =
          if i < k then (x (u * b + i) || x (v * b + π i)) else x (v * b + π i)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.map_nil, applyCEs, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    | succ k ih =>
      have ⟨ih1, ih2⟩ := ih (by omega)
      dsimp only at ih1 ih2 ⊢
      rw [List.range_succ, List.map_append, List.map_singleton, applyCEs_append]
      simp only [applyCEs]
      have hne_uv : ∀ i < b, ∀ j < b, u * b + i ≠ v * b + j := fun i hi j hj heq =>
        huv (bucket_addr_inj hi hj heq).1
      have hku : applyCEs ((List.range k).map fun i => (u * b + i, v * b + π i)) x (u * b + k) =
          x (u * b + k) := by
        rw [ih1 k (by omega)]; simp only [Nat.lt_irrefl, ↓reduceIte]
      have hkv : applyCEs ((List.range k).map fun i => (u * b + i, v * b + π i)) x (v * b + π k) =
          x (v * b + π k) := by
        rw [ih2 k (by omega)]; simp only [Nat.lt_irrefl, ↓reduceIte]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only [applyCE]
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte, Nat.lt_succ_self, hku, hkv]
        · have h1 : u * b + i ≠ u * b + k := by omega
          have h2 : u * b + i ≠ v * b + π k := hne_uv i hi (π k) (hπ.1 k (by omega))
          simp only [h1, h2, ↓reduceIte, ih1 i hi]
          by_cases hlt : i < k
          · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
          · simp only [hlt, show ¬ i < k + 1 by omega, ↓reduceIte]
      · dsimp only [applyCE]
        by_cases hik : i = k
        · subst hik
          have h1 : v * b + π i ≠ u * b + i := Ne.symm (hne_uv i hi (π i) (hπ.1 i hi))
          simp only [h1, ↓reduceIte, Nat.lt_succ_self, hku, hkv]
        · have h1 : v * b + π i ≠ u * b + k := Ne.symm (hne_uv k (by omega) (π i) (hπ.1 i hi))
          have h2 : v * b + π i ≠ v * b + π k := fun heq =>
            hik (hπ.2.1 i k hi (by omega) (by omega))
          simp only [h1, h2, ↓reduceIte, ih2 i hi]
          by_cases hlt : i < k
          · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
          · simp only [hlt, show ¬ i < k + 1 by omega, ↓reduceIte]
  have hmap : liftBucketGate b u v (matchingLayer b π) =
      (List.range b).map fun i => (u * b + i, v * b + π i) := by
    simp only [liftBucketGate, matchingLayer, List.map_map]
    congr 1; funext i; simp [Nat.add_sub_cancel_left]
  rw [hmap]
  have ⟨h1, h2⟩ := hstep b (Nat.le_refl b)
  exact ⟨fun i hi => by simpa only [hi, ↓reduceIte] using h1 i hi,
         fun i hi => by simpa only [hi, ↓reduceIte] using h2 i hi⟩

private theorem ite_t {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_f {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private def evalTwoToken (st : TwoTokenState) (a b : Bool) (w : Nat) : Bool :=
  if w = st.posA then a else if w = st.posB then b else st.base w

private theorem stepTwoToken_pos_ne {u v : Nat} {st : TwoTokenState}
    (hne : st.posA ≠ st.posB)
    (hnc : ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA))) :
    (stepTwoToken u v st).posA ≠ (stepTwoToken u v st).posB := by
  unfold stepTwoToken
  by_cases h1 : u = st.posA
  · rw [ite_t h1]
    cases hv : st.base v
    · rw [ite_t rfl]; intro heq; exact hnc (Or.inl ⟨h1, heq⟩)
    · rw [ite_f (by decide)]; exact hne
  · rw [ite_f h1]
    by_cases h2 : v = st.posA
    · rw [ite_t h2]
      cases hu : st.base u
      · rw [ite_f (by decide)]; exact hne
      · rw [ite_t rfl]; intro heq; exact hnc (Or.inr ⟨heq, h2⟩)
    · rw [ite_f h2]
      by_cases h3 : u = st.posB
      · rw [ite_t h3]
        cases hv : st.base v
        · rw [ite_t rfl]; intro heq; exact h2 heq.symm
        · rw [ite_f (by decide)]; exact hne
      · rw [ite_f h3]
        by_cases h4 : v = st.posB
        · rw [ite_t h4]
          cases hu : st.base u
          · rw [ite_f (by decide)]; exact hne
          · rw [ite_t rfl]; intro heq; exact h1 heq.symm
        · rw [ite_f h4]; exact hne

private theorem evalTwoToken_step {u v : Nat} {st : TwoTokenState}
    (huv : u ≠ v) (hne : st.posA ≠ st.posB)
    (hnc : ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA)))
    (a b : Bool) :
    applyCE u v (evalTwoToken st a b) = evalTwoToken (stepTwoToken u v st) a b := by
  funext w
  unfold stepTwoToken
  by_cases h1 : u = st.posA
  · have hvA : v ≠ st.posA := fun h => huv (h1.trans h.symm)
    have hvB : v ≠ st.posB := fun h => hnc (Or.inl ⟨h1, h⟩)
    rw [ite_t h1]
    cases hbv : st.base v
    · rw [ite_t rfl]
      dsimp only [applyCE, evalTwoToken]
      rw [ite_t h1, ite_f hvA, ite_f hvB, hbv]
      by_cases hwu : w = u
      · rw [ite_t hwu, hwu, ite_f huv, ite_f (h1 ▸ hne), ite_t rfl]; exact Bool.and_false a
      · rw [ite_f hwu]
        by_cases hwv : w = v
        · rw [ite_t hwv, hwv, ite_t rfl]; exact Bool.or_false a
        · rw [ite_f hwv, ite_f hwv]
          have hwA : w ≠ st.posA := fun h => hwu (h.trans h1.symm)
          rw [ite_f hwA]; by_cases hwB : w = st.posB <;> simp [hwB, hwu]
    · rw [ite_f (by decide)]
      dsimp only [applyCE, evalTwoToken]
      rw [ite_t h1, ite_f hvA, ite_f hvB, hbv]
      by_cases hwu : w = u
      · rw [ite_t hwu, hwu, ite_t h1]; exact Bool.and_true a
      · rw [ite_f hwu]
        by_cases hwv : w = v
        · rw [ite_t hwv, hwv, ite_f hvA, ite_f hvB, hbv]; exact Bool.or_true a
        · rw [ite_f hwv]
  · rw [ite_f h1]
    by_cases h2 : v = st.posA
    · have huB : u ≠ st.posB := fun h => hnc (Or.inr ⟨h, h2⟩)
      rw [ite_t h2]
      cases hbu : st.base u
      · rw [ite_f (by decide)]
        dsimp only [applyCE, evalTwoToken]
        rw [ite_f h1, ite_f huB, hbu, ite_t h2]
        by_cases hwu : w = u
        · rw [ite_t hwu, hwu, ite_f h1, ite_f huB, hbu]; exact Bool.false_and a
        · rw [ite_f hwu]
          by_cases hwv : w = v
          · rw [ite_t hwv, hwv, ite_t h2]; exact Bool.false_or a
          · rw [ite_f hwv]
      · rw [ite_t rfl]
        dsimp only [applyCE, evalTwoToken]
        rw [ite_f h1, ite_f huB, hbu, ite_t h2]
        by_cases hwu : w = u
        · rw [ite_t hwu, hwu, ite_t rfl]; exact Bool.true_and a
        · rw [ite_f hwu]
          by_cases hwv : w = v
          · rw [ite_t hwv, hwv, ite_f (Ne.symm huv), ite_f (h2 ▸ hne), ite_t rfl]; exact Bool.true_or a
          · rw [ite_f hwv, ite_f hwu]
            have hwA : w ≠ st.posA := fun h => hwv (h.trans h2.symm)
            rw [ite_f hwA]; by_cases hwB : w = st.posB <;> simp [hwB, hwv]
    · rw [ite_f h2]
      by_cases h3 : u = st.posB
      · have hvB : v ≠ st.posB := fun h => huv (h3.trans h.symm)
        rw [ite_t h3]
        cases hbv : st.base v
        · rw [ite_t rfl]
          dsimp only [applyCE, evalTwoToken]
          rw [ite_f h1, ite_t h3, ite_f h2, ite_f hvB, hbv]
          by_cases hwu : w = u
          · rw [ite_t hwu, hwu, ite_f h1, ite_f huv, ite_t rfl]; exact Bool.and_false b
          · rw [ite_f hwu]
            by_cases hwv : w = v
            · rw [ite_t hwv, hwv, ite_f h2, ite_t rfl]; exact Bool.or_false b
            · rw [ite_f hwv, ite_f hwv]
              have hwB : w ≠ st.posB := fun h => hwu (h.trans h3.symm)
              by_cases hwA : w = st.posA <;> simp [hwA, hwB, hwu]
        · rw [ite_f (by decide)]
          dsimp only [applyCE, evalTwoToken]
          rw [ite_f h1, ite_t h3, ite_f h2, ite_f hvB, hbv]
          by_cases hwu : w = u
          · rw [ite_t hwu, hwu, ite_f h1, ite_t h3]; exact Bool.and_true b
          · rw [ite_f hwu]
            by_cases hwv : w = v
            · rw [ite_t hwv, hwv, ite_f h2, ite_f hvB, hbv]; exact Bool.or_true b
            · rw [ite_f hwv]
      · rw [ite_f h3]
        by_cases h4 : v = st.posB
        · rw [ite_t h4]
          cases hbu : st.base u
          · rw [ite_f (by decide)]
            dsimp only [applyCE, evalTwoToken]
            rw [ite_f h1, ite_f h3, hbu, ite_f h2, ite_t h4]
            by_cases hwu : w = u
            · rw [ite_t hwu, hwu, ite_f h1, ite_f h3, hbu]; exact Bool.false_and b
            · rw [ite_f hwu]
              by_cases hwv : w = v
              · rw [ite_t hwv, hwv, ite_f h2, ite_t h4]; exact Bool.false_or b
              · rw [ite_f hwv]
          · rw [ite_t rfl]
            dsimp only [applyCE, evalTwoToken]
            rw [ite_f h1, ite_f h3, hbu, ite_f h2, ite_t h4]
            by_cases hwu : w = u
            · rw [ite_t hwu, hwu, ite_f h1, ite_t rfl]; exact Bool.true_and b
            · rw [ite_f hwu]
              by_cases hwv : w = v
              · rw [ite_t hwv, hwv, ite_f h2, ite_f (Ne.symm huv), ite_t rfl]; exact Bool.true_or b
              · rw [ite_f hwv, ite_f hwu]
                have hwB : w ≠ st.posB := fun h => hwv (h.trans h4.symm)
                by_cases hwA : w = st.posA <;> simp [hwA, hwB, hwv]
        · rw [ite_f h4]
          dsimp only [applyCE, evalTwoToken]
          rw [ite_f h1, ite_f h3, ite_f h2, ite_f h4]
          by_cases hwu : w = u
          · rw [ite_t hwu, hwu, ite_f h1, ite_f h3, ite_t rfl]
          · rw [ite_f hwu]
            by_cases hwv : w = v
            · rw [ite_t hwv, hwv, ite_f h2, ite_f h4, ite_f (Ne.symm huv), ite_t rfl]
            · rw [ite_f hwv]
              by_cases hwA : w = st.posA <;> by_cases hwB : w = st.posB <;> simp [hwA, hwB, hwu, hwv]

private def runTwoToken : List (Nat × Nat) → TwoTokenState → TwoTokenState
  | [], st => st
  | (u, v) :: rest, st => runTwoToken rest (stepTwoToken u v st)

private theorem runTwoToken_spec :
    ∀ (T : List (Nat × Nat)) (st : TwoTokenState),
      st.posA ≠ st.posB → NoTokenCollision T st →
      (runTwoToken T st).posA ≠ (runTwoToken T st).posB ∧
      ∀ a b : Bool, applyCEs T (evalTwoToken st a b) = evalTwoToken (runTwoToken T st) a b
  | [], st, hne, _ => ⟨hne, fun _ _ => rfl⟩
  | (u, v) :: rest, st, hne, ⟨huv, hnc, hrest⟩ => by
      have hne' := stepTwoToken_pos_ne hne hnc
      have ⟨hneEnd, hrun⟩ := runTwoToken_spec rest (stepTwoToken u v st) hne' hrest
      refine ⟨hneEnd, fun a b => ?_⟩
      rw [applyCEs, evalTwoToken_step huv hne hnc a b]
      exact hrun a b

private def MatchesTwoToken (K b : Nat) (st : TwoTokenState) (πA πB : Nat → Nat)
    (wA wB x : Nat → Bool) : Prop :=
  ∀ u < 2 * K, ∀ i < b,
    x (u * b + i) =
      if u = st.posA then wA (πA i)
      else if u = st.posB then wB (πB i)
      else st.base u

private theorem liftBucketGate_preserves_twoToken (K b u v : Nat)
    (hu : u < 2 * K) (hv : v < 2 * K) (huv : u ≠ v)
    {H : List (Nat × Nat)} (hH : IsMatchingFirstBipartite b H)
    (st : TwoTokenState) (hne : st.posA ≠ st.posB)
    (hnc : ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA))) :
    ∃ ρA ρB, IsPerm b ρA ∧ IsPerm b ρB ∧
      ∀ πA πB wA wB x,
        MatchesTwoToken K b st πA πB wA wB x →
        MatchesTwoToken K b (stepTwoToken u v st)
          (fun i => πA (ρA i)) (fun i => πB (ρB i)) wA wB
          (applyCEs (liftBucketGate b u v H) x) := by
  have hid : IsPerm b id := ⟨fun _ hi => hi, fun _ _ _ _ h => h, fun j hj => ⟨j, hj, rfl⟩⟩
  rcases hH with ⟨hbip, π, suff, hπ, rfl⟩
  have ⟨hinvP, hinvR, _⟩ := invPerm_spec hπ
  have hsuff : IsBipartiteNet b suff := fun g hg => hbip g (List.mem_append_right _ hg)
  have hml : IsBipartiteNet b (matchingLayer b π) := fun g hg => hbip g (List.mem_append_left _ hg)
  by_cases h1 : u = st.posA
  · have hvA : v ≠ st.posA := fun h => huv (h1.trans h.symm)
    have hvB : v ≠ st.posB := fun h => hnc (Or.inl ⟨h1, h⟩)
    cases hbv : st.base v
    · refine ⟨invPerm hπ, id, hinvP, hid, fun πA πB wA wB x hm => ?_⟩
      have hxR : ∀ j < b, x (v * b + j) = false := fun j hj => by
        rw [hm v hv j hj]; simp [hvA, hvB, hbv]
      rw [liftBucketGate_append, applyCEs_append]
      have ⟨hm1, hm2⟩ := applyCEs_liftMatchingLayer huv hπ x
      have hmidL : ∀ i < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (u * b + i) = false := by
        intro i hi; rw [hm1 i hi, hxR (π i) (hπ.1 i hi), Bool.and_false]
      rw [applyCEs_liftBucketGate_const_left_false hsuff _ hmidL]
      intro w hw i hi
      rw [stepTwoToken, ite_t h1, hbv, ite_t rfl]
      dsimp only
      by_cases hwu : w = u
      · rw [hwu, hmidL i hi, ite_f huv, ite_f (h1 ▸ hne), ite_t rfl]
      · by_cases hwv : w = v
        · rw [hwv]
          have hmj := hm2 (invPerm hπ i) (hinvP.1 i hi)
          rw [hinvR i hi, hxR i hi, Bool.or_false] at hmj
          rw [hmj, hm u hu (invPerm hπ i) (hinvP.1 i hi), ite_t h1, ite_t rfl]
        · have hwne : w ≠ st.posA := fun h => hwu (h.trans h1.symm)
          rw [applyCEs_liftBucketGate_other_bucket hml hwu hwv hi x, hm w hw i hi,
              ite_f hwne, ite_f hwv, ite_f hwu]; rfl
    · refine ⟨id, id, hid, hid, fun πA πB wA wB x hm => ?_⟩
      have hxR : ∀ j < b, x (v * b + j) = true := fun j hj => by
        rw [hm v hv j hj]; simp [hvA, hvB, hbv]
      rw [applyCEs_liftBucketGate_const_right_true hbip x hxR]
      rw [stepTwoToken, ite_t h1, hbv, ite_f (by decide)]
      exact hm
  · by_cases h2 : v = st.posA
    · have huB : u ≠ st.posB := fun h => hnc (Or.inr ⟨h, h2⟩)
      cases hbu : st.base u
      · refine ⟨id, id, hid, hid, fun πA πB wA wB x hm => ?_⟩
        have hxL : ∀ i < b, x (u * b + i) = false := fun i hi => by
          rw [hm u hu i hi]; simp [h1, huB, hbu]
        rw [applyCEs_liftBucketGate_const_left_false hbip x hxL]
        rw [stepTwoToken, ite_f h1, ite_t h2, hbu, ite_f (by decide)]
        exact hm
      · refine ⟨π, id, hπ, hid, fun πA πB wA wB x hm => ?_⟩
        have hxL : ∀ i < b, x (u * b + i) = true := fun i hi => by
          rw [hm u hu i hi]; simp [h1, huB, hbu]
        rw [liftBucketGate_append, applyCEs_append]
        have ⟨hm1, hm2⟩ := applyCEs_liftMatchingLayer huv hπ x
        have hmidR : ∀ j < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (v * b + j) = true := by
          intro j hj
          rcases hπ.2.2 j hj with ⟨i, hi, hij⟩
          rw [← hij, hm2 i hi, hxL i hi, Bool.true_or]
        rw [applyCEs_liftBucketGate_const_right_true hsuff _ hmidR]
        intro w hw i hi
        rw [stepTwoToken, ite_f h1, ite_t h2, hbu, ite_t rfl]
        dsimp only
        by_cases hwu : w = u
        · rw [hwu, hm1 i hi, hxL i hi, Bool.true_and, hm v hv (π i) (hπ.1 i hi), ite_t h2, ite_t rfl]
        · by_cases hwv : w = v
          · rw [hwv, hmidR i hi, ite_f (Ne.symm huv), ite_f (h2 ▸ hne), ite_t rfl]
          · have hwne : w ≠ st.posA := fun h => hwv (h.trans h2.symm)
            rw [applyCEs_liftBucketGate_other_bucket hml hwu hwv hi x, hm w hw i hi,
                ite_f hwne, ite_f hwu, ite_f hwv]; rfl
    · by_cases h3 : u = st.posB
      · have hvB : v ≠ st.posB := fun h => huv (h3.trans h.symm)
        cases hbv : st.base v
        · refine ⟨id, invPerm hπ, hid, hinvP, fun πA πB wA wB x hm => ?_⟩
          have hxR : ∀ j < b, x (v * b + j) = false := fun j hj => by
            rw [hm v hv j hj]; simp [h2, hvB, hbv]
          rw [liftBucketGate_append, applyCEs_append]
          have ⟨hm1, hm2⟩ := applyCEs_liftMatchingLayer huv hπ x
          have hmidL : ∀ i < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (u * b + i) = false := by
            intro i hi; rw [hm1 i hi, hxR (π i) (hπ.1 i hi), Bool.and_false]
          rw [applyCEs_liftBucketGate_const_left_false hsuff _ hmidL]
          intro w hw i hi
          rw [stepTwoToken, ite_f h1, ite_f h2, ite_t h3, hbv, ite_t rfl]
          dsimp only
          by_cases hwu : w = u
          · rw [hwu, hmidL i hi, ite_f h1, ite_f huv, ite_t rfl]
          · by_cases hwv : w = v
            · rw [hwv]
              have hmj := hm2 (invPerm hπ i) (hinvP.1 i hi)
              rw [hinvR i hi, hxR i hi, Bool.or_false] at hmj
              rw [hmj, hm u hu (invPerm hπ i) (hinvP.1 i hi), ite_f h1, ite_t h3, ite_f h2, ite_t rfl]
            · have hwne : w ≠ st.posB := fun h => hwu (h.trans h3.symm)
              rw [applyCEs_liftBucketGate_other_bucket hml hwu hwv hi x, hm w hw i hi,
                  ite_f hwv, ite_f hwne, ite_f hwu]; rfl
        · refine ⟨id, id, hid, hid, fun πA πB wA wB x hm => ?_⟩
          have hxR : ∀ j < b, x (v * b + j) = true := fun j hj => by
            rw [hm v hv j hj]; simp [h2, hvB, hbv]
          rw [applyCEs_liftBucketGate_const_right_true hbip x hxR]
          rw [stepTwoToken, ite_f h1, ite_f h2, ite_t h3, hbv, ite_f (by decide)]
          exact hm
      · by_cases h4 : v = st.posB
        · cases hbu : st.base u
          · refine ⟨id, id, hid, hid, fun πA πB wA wB x hm => ?_⟩
            have hxL : ∀ i < b, x (u * b + i) = false := fun i hi => by
              rw [hm u hu i hi]; simp [h1, h3, hbu]
            rw [applyCEs_liftBucketGate_const_left_false hbip x hxL]
            rw [stepTwoToken, ite_f h1, ite_f h2, ite_f h3, ite_t h4, hbu, ite_f (by decide)]
            exact hm
          · refine ⟨id, π, hid, hπ, fun πA πB wA wB x hm => ?_⟩
            have hxL : ∀ i < b, x (u * b + i) = true := fun i hi => by
              rw [hm u hu i hi]; simp [h1, h3, hbu]
            rw [liftBucketGate_append, applyCEs_append]
            have ⟨hm1, hm2⟩ := applyCEs_liftMatchingLayer huv hπ x
            have hmidR : ∀ j < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (v * b + j) = true := by
              intro j hj
              rcases hπ.2.2 j hj with ⟨i, hi, hij⟩
              rw [← hij, hm2 i hi, hxL i hi, Bool.true_or]
            rw [applyCEs_liftBucketGate_const_right_true hsuff _ hmidR]
            intro w hw i hi
            rw [stepTwoToken, ite_f h1, ite_f h2, ite_f h3, ite_t h4, hbu, ite_t rfl]
            dsimp only
            by_cases hwu : w = u
            · rw [hwu, hm1 i hi, hxL i hi, Bool.true_and, hm v hv (π i) (hπ.1 i hi),
                  ite_f h2, ite_t h4, ite_f h1, ite_t rfl]
            · by_cases hwv : w = v
              · rw [hwv, hmidR i hi, ite_f h2, ite_f (Ne.symm huv), ite_t rfl]
              · have hwne : w ≠ st.posB := fun h => hwv (h.trans h4.symm)
                rw [applyCEs_liftBucketGate_other_bucket hml hwu hwv hi x, hm w hw i hi,
                    ite_f hwu, ite_f hwne, ite_f hwv]; rfl
        · refine ⟨id, id, hid, hid, fun πA πB wA wB x hm => ?_⟩
          cases hbu : st.base u <;> cases hbv : st.base v
          · have hxL : ∀ i < b, x (u * b + i) = false := fun i hi => by
              rw [hm u hu i hi]; simp [h1, h3, hbu]
            rw [applyCEs_liftBucketGate_const_left_false hbip x hxL]
            intro w hw i hi
            simp only [stepTwoToken, h1, h2, h3, h4, ↓reduceIte]
            rw [hm w hw i hi]
            by_cases hwu : w = u
            · subst hwu; simp [applyCE, h1, h3, hbu, hbv]
            · by_cases hwv : w = v
              · subst hwv; simp [applyCE, h2, h4, hwu, hbu, hbv]
              · simp [applyCE, hwu, hwv]
          · have hxL : ∀ i < b, x (u * b + i) = false := fun i hi => by
              rw [hm u hu i hi]; simp [h1, h3, hbu]
            rw [applyCEs_liftBucketGate_const_left_false hbip x hxL]
            intro w hw i hi
            simp only [stepTwoToken, h1, h2, h3, h4, ↓reduceIte]
            rw [hm w hw i hi]
            by_cases hwu : w = u
            · subst hwu; simp [applyCE, h1, h3, hbu, hbv]
            · by_cases hwv : w = v
              · subst hwv; simp [applyCE, h2, h4, hwu, hbu, hbv]
              · simp [applyCE, hwu, hwv]
          · have hxL : ∀ i < b, x (u * b + i) = true := fun i hi => by
              rw [hm u hu i hi]; simp [h1, h3, hbu]
            have hxR : ∀ j < b, x (v * b + j) = false := fun j hj => by
              rw [hm v hv j hj]; simp [h2, h4, hbv]
            rw [liftBucketGate_append, applyCEs_append]
            have ⟨hm1, hm2⟩ := applyCEs_liftMatchingLayer huv hπ x
            have hmidL : ∀ i < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (u * b + i) = false := by
              intro i hi; rw [hm1 i hi, hxR (π i) (hπ.1 i hi), Bool.and_false]
            have hmidR : ∀ j < b, applyCEs (liftBucketGate b u v (matchingLayer b π)) x (v * b + j) = true := by
              intro j hj
              rcases hπ.2.2 j hj with ⟨i, hi, hij⟩
              rw [← hij, hm2 i hi, hxL i hi, Bool.true_or]
            rw [applyCEs_liftBucketGate_const_left_false hsuff _ hmidL]
            intro w hw i hi
            simp only [stepTwoToken, h1, h2, h3, h4, ↓reduceIte]
            by_cases hwu : w = u
            · subst hwu; rw [hmidL i hi]; simp [applyCE, h1, h3, hbu, hbv]
            · by_cases hwv : w = v
              · subst hwv; rw [hmidR i hi]; simp [applyCE, h2, h4, hwu, hbu, hbv]
              · rw [applyCEs_liftBucketGate_other_bucket hml hwu hwv hi x, hm w hw i hi]
                simp [applyCE, hwu, hwv]
          · have hxR : ∀ j < b, x (v * b + j) = true := fun j hj => by
              rw [hm v hv j hj]; simp [h2, h4, hbv]
            rw [applyCEs_liftBucketGate_const_right_true hbip x hxR]
            intro w hw i hi
            simp only [stepTwoToken, h1, h2, h3, h4, ↓reduceIte]
            rw [hm w hw i hi]
            by_cases hwu : w = u
            · subst hwu; simp [applyCE, h1, h3, hbu, hbv]
            · by_cases hwv : w = v
              · subst hwv; simp [applyCE, h2, h4, hwu, hbu, hbv]
              · simp [applyCE, hwu, hwv]

private theorem liftQuantileNet_preserves_twoToken (K b : Nat) :
    ∀ (L : List ((Nat × Nat) × List (Nat × Nat))) (st : TwoTokenState),
      InRange (2 * K) (templateOf L) →
      (∀ e ∈ L, IsMatchingFirstBipartite b e.2) →
      st.posA ≠ st.posB →
      NoTokenCollision (templateOf L) st →
      ∃ πA πB, IsPerm b πA ∧ IsPerm b πB ∧
        ∀ wA wB x,
          MatchesTwoToken K b st id id wA wB x →
          MatchesTwoToken K b (runTwoToken (templateOf L) st) πA πB wA wB
            (applyCEs (liftQuantileNet b L) x)
  | [], st, _, _, _, _ =>
      let hid : IsPerm b id := ⟨fun _ hi => hi, fun _ _ _ _ h => h, fun j hj => ⟨j, hj, rfl⟩⟩
      ⟨id, id, hid, hid, fun _ _ _ h => h⟩
  | ((u, v), H) :: rest, st, hrng, hmf, hne, ⟨huv, hnc, hrestNC⟩ => by
      have ⟨hu, hv⟩ := hrng (u, v) (List.mem_cons_self ..)
      have hH := hmf ((u, v), H) (List.mem_cons_self ..)
      have ⟨ρA, ρB, hρA, hρB, hstep⟩ :=
        liftBucketGate_preserves_twoToken K b u v hu hv huv hH st hne hnc
      have hne' := stepTwoToken_pos_ne hne hnc
      have ⟨πA, πB, hπA, hπB, htail⟩ :=
        liftQuantileNet_preserves_twoToken K b rest (stepTwoToken u v st)
          (fun g hg => hrng g (List.mem_cons_of_mem _ hg))
          (fun e he => hmf e (List.mem_cons_of_mem _ he))
          hne' hrestNC
      refine ⟨fun i => ρA (πA i), fun i => ρB (πB i), isPerm_comp hρA hπA, isPerm_comp hρB hπB,
        fun wA wB x hm => ?_⟩
      simp only [liftQuantileNet, applyCEs_append, templateOf, List.map_cons, runTwoToken]
      have hm1 : MatchesTwoToken K b (stepTwoToken u v st) id id (fun i => wA (ρA i)) (fun i => wB (ρB i))
          (applyCEs (liftBucketGate b u v H) x) := hstep id id wA wB x hm
      exact htail (fun i => wA (ρA i)) (fun i => wB (ρB i)) (applyCEs (liftBucketGate b u v H) x) hm1

private theorem finalLayer_must_pair_tokens (K zA zB : Nat) (hzA : zA < K) (hzB : zB < K)
    (T_pref T_final : List (Nat × Nat))
    (hmerge : IsMergeNet K K (T_pref ++ T_final))
    (hdisj : DisjointLayer T_final)
    (hnc : NoTokenCollision T_pref (initTwoToken K zA zB)) :
    let stEnd := runTwoToken T_pref (initTwoToken K zA zB)
    let r := zA + zB
    (r, r + 1) ∈ T_final ∧
    ((stEnd.posA = r ∧ stEnd.posB = r + 1) ∨ (stEnd.posA = r + 1 ∧ stEnd.posB = r)) := by
  dsimp only
  let st0 := initTwoToken K zA zB
  let stEnd := runTwoToken T_pref st0
  let r := zA + zB
  change (r, r + 1) ∈ T_final ∧
    ((stEnd.posA = r ∧ stEnd.posB = r + 1) ∨ (stEnd.posA = r + 1 ∧ stEnd.posB = r))
  have hne0 : st0.posA ≠ st0.posB := by dsimp [st0, initTwoToken]; omega
  have ⟨hneEnd0, hrun⟩ := runTwoToken_spec T_pref st0 hne0 hnc
  have hneEnd : stEnd.posA ≠ stEnd.posB := hneEnd0
  have hmerge_eval : ∀ a b : Bool, ∀ w < 2 * K,
      applyCEs T_final (evalTwoToken stEnd a b) w =
        decide (r + (if a then 0 else 1) + (if b then 0 else 1) ≤ w) := by
    intro a b w hw
    have hinit : evalTwoToken st0 a b =
        mergeInput K K (zA + if a then 0 else 1) (zB + if b then 0 else 1) := by
      funext i
      dsimp only [evalTwoToken, st0, initTwoToken, mergeInput]
      by_cases hiK : i < K
      · simp only [hiK, ↓reduceIte]
        by_cases h1 : i = zA
        · subst h1; cases a <;> simp
        · have h2 : i ≠ K + zB := by omega
          simp only [h1, h2, ↓reduceIte]
          cases a <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_decide] <;> omega
      · simp only [hiK, ↓reduceIte]
        have h1 : i ≠ zA := by omega
        by_cases h2 : i = K + zB
        · subst h2; cases b <;> simp [h1]
        · simp only [h1, h2, ↓reduceIte]
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_decide] <;> omega
    have hspec := hmerge.2 (zA + if a then 0 else 1) (zB + if b then 0 else 1)
      (by cases a <;> simp <;> omega) (by cases b <;> simp <;> omega) w (by omega)
    rw [applyCEs_append, ← hinit, hrun a b] at hspec
    simpa only [r, Nat.add_assoc, Nat.add_left_comm] using hspec
  have hpair : ∃ g ∈ T_final, (g.1 = r ∨ g.2 = r) ∧
      ((g.1 = stEnd.posA ∧ g.2 = stEnd.posB) ∨ (g.1 = stEnd.posB ∧ g.2 = stEnd.posA)) := by
    have hr00 := hmerge_eval false false r (by omega)
    have hr10 := hmerge_eval true false r (by omega)
    have hr01 := hmerge_eval false true r (by omega)
    have hr11 := hmerge_eval true true r (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false (show ¬ r + 1 + 1 ≤ r by omega),
      decide_eq_false (show ¬ r + 0 + 1 ≤ r by omega),
      decide_eq_true (show r + 0 + 0 ≤ r by omega)] at hr00 hr10 hr01 hr11
    rcases disjointLayer_wire_cases T_final r with ⟨b', hb'⟩ | ⟨a', ha'⟩ | hnone
    · rw [applyCEs_disjoint_lo hdisj hb'] at hr10 hr01 hr11
      have hdependsA : r = stEnd.posA ∨ b' = stEnd.posA := by
        by_cases h1 : r = stEnd.posA
        · exact Or.inl h1
        · by_cases h2 : b' = stEnd.posA
          · exact Or.inr h2
          · exfalso
            have hsame : (evalTwoToken stEnd true true r && evalTwoToken stEnd true true b') =
                (evalTwoToken stEnd false true r && evalTwoToken stEnd false true b') := by
              simp [evalTwoToken, h1, h2]
            rw [hr11, hr01] at hsame; cases hsame
      have hdependsB : r = stEnd.posB ∨ b' = stEnd.posB := by
        by_cases h1 : r = stEnd.posB
        · exact Or.inl h1
        · by_cases h2 : b' = stEnd.posB
          · exact Or.inr h2
          · exfalso
            have hsame : (evalTwoToken stEnd true true r && evalTwoToken stEnd true true b') =
                (evalTwoToken stEnd true false r && evalTwoToken stEnd true false b') := by
              simp [evalTwoToken, h1, h2]
            rw [hr11, hr10] at hsame; cases hsame
      refine ⟨(r, b'), hb', Or.inl rfl, ?_⟩
      rcases hdependsA with hA | hA <;> rcases hdependsB with hB | hB
      · exact absurd (hA.symm.trans hB) hneEnd
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr ⟨hB, hA⟩
      · exact absurd (hA.symm.trans hB) hneEnd
    · rw [applyCEs_disjoint_hi hdisj ha'] at hr00 hr10 hr01 hr11
      exfalso
      have hA : a' = stEnd.posA ∨ r = stEnd.posA := by
        by_cases h1 : a' = stEnd.posA
        · exact Or.inl h1
        · by_cases h2 : r = stEnd.posA
          · exact Or.inr h2
          · exfalso
            have hsame : (evalTwoToken stEnd true true a' || evalTwoToken stEnd true true r) =
                (evalTwoToken stEnd false true a' || evalTwoToken stEnd false true r) := by
              simp [evalTwoToken, h1, h2]
            rw [hr11, hr01] at hsame; cases hsame
      have hB : a' = stEnd.posB ∨ r = stEnd.posB := by
        by_cases h1 : a' = stEnd.posB
        · exact Or.inl h1
        · by_cases h2 : r = stEnd.posB
          · exact Or.inr h2
          · exfalso
            have hsame : (evalTwoToken stEnd true true a' || evalTwoToken stEnd true true r) =
                (evalTwoToken stEnd true false a' || evalTwoToken stEnd true false r) := by
              simp [evalTwoToken, h1, h2]
            rw [hr11, hr10] at hsame; cases hsame
      rcases hA with hA | hA <;> rcases hB with hB | hB
      · exact hneEnd (hA.symm.trans hB)
      · rw [evalTwoToken, ite_t hA] at hr10; cases hr10
      · rw [evalTwoToken, ite_f (by rw [hB]; exact Ne.symm hneEnd), ite_t hB] at hr01; cases hr01
      · exact hneEnd (hA.symm.trans hB)
    · rw [applyCEs_outside hnone] at hr10 hr01 hr11
      exfalso
      by_cases h1 : r = stEnd.posA
      · rw [evalTwoToken, ite_t h1] at hr10; cases hr10
      · by_cases h2 : r = stEnd.posB
        · rw [evalTwoToken, ite_f h1, ite_t h2] at hr01; cases hr01
        · rw [evalTwoToken, ite_f h1, ite_f h2] at hr10 hr11
          rw [hr10] at hr11; cases hr11
  rcases hpair with ⟨⟨a, c⟩, hmem, hr_eq, htok⟩
  have hac : a < c := disjointLayer_lt hdisj (a, c) hmem
  have ha_eq : a = r := by
    rcases hr_eq with rfl | rfl
    · rfl
    · exfalso
      have hr10 := hmerge_eval true false r (by omega)
      rw [applyCEs_disjoint_hi hdisj hmem] at hr10
      rcases htok with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2
        rw [evalTwoToken, ite_t h1, Bool.true_or] at hr10
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false (show ¬ r + 0 + 1 ≤ r by omega)] at hr10
        cases hr10
      · dsimp only at h1 h2
        rw [evalTwoToken, ite_f (by rw [h1]; exact Ne.symm hneEnd), ite_t h1, evalTwoToken,
            ite_t h2, Bool.or_true] at hr10
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false (show ¬ r + 0 + 1 ≤ r by omega)] at hr10
        cases hr10
  subst ha_eq
  have hc_lt : c < 2 * K := by
    have := (hmerge.1 (r, c) (List.mem_append_right _ hmem)).2
    omega
  have hc_eq : c = r + 1 := by
    have hc10 := (hmerge_eval true false c hc_lt).symm
    have hc00 := (hmerge_eval false false c hc_lt).symm
    rw [applyCEs_disjoint_hi hdisj hmem] at hc10 hc00
    rcases htok with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      have hv10 : (evalTwoToken stEnd true false r || evalTwoToken stEnd true false c) = true := by
        rw [evalTwoToken, ite_t h1, Bool.true_or]
      have hv00 : (evalTwoToken stEnd false false r || evalTwoToken stEnd false false c) = false := by
        rw [evalTwoToken, ite_t h1, evalTwoToken, ite_f (by rw [h2]; exact Ne.symm hneEnd), ite_t h2]; rfl
      rw [hv10] at hc10; rw [hv00] at hc00
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff, decide_eq_false_iff_not] at hc10 hc00
      omega
    · dsimp only at h1 h2
      have hv10 : (evalTwoToken stEnd true false r || evalTwoToken stEnd true false c) = true := by
        rw [evalTwoToken, ite_f (by rw [h1]; exact Ne.symm hneEnd), ite_t h1, evalTwoToken,
            ite_t h2, Bool.or_true]
      have hv00 : (evalTwoToken stEnd false false r || evalTwoToken stEnd false false c) = false := by
        rw [evalTwoToken, ite_f (by rw [h1]; exact Ne.symm hneEnd), ite_t h1, evalTwoToken, ite_t h2]; rfl
      rw [hv10] at hc10; rw [hv00] at hc00
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff, decide_eq_false_iff_not] at hc10 hc00
      omega
  subst hc_eq
  refine ⟨hmem, ?_⟩
  rcases htok with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

private theorem liftBucketGate_adj_eq_shift (b r : Nat) {H : List (Nat × Nat)}
    (hbip : IsBipartiteNet b H) :
    liftBucketGate b r (r + 1) H = shiftNet (r * b) H := by
  induction H with
  | nil => rfl
  | cons g rest ih =>
    have ⟨_, h2, _⟩ := hbip g (List.mem_cons_self ..)
    simp only [liftBucketGate, shiftNet, List.map_cons]
    have hrest := ih fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    simp only [liftBucketGate, shiftNet] at hrest
    rw [hrest]
    congr 1
    ext <;> dsimp only
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega

private theorem liftQuantileNet_disjoint_pair_eval (b r : Nat) :
    ∀ (L : List ((Nat × Nat) × List (Nat × Nat))) (Hstar : List (Nat × Nat)),
      DisjointLayer (templateOf L) →
      (∀ e ∈ L, IsBipartiteNet b e.2) →
      ((r, r + 1), Hstar) ∈ L →
      ∀ (x : Nat → Bool) (i : Nat), i < 2 * b →
        applyCEs (liftQuantileNet b L) x (r * b + i) =
          applyCEs Hstar (fun j => x (r * b + j)) i
  | [], _, _, _, hmem, _, _, _ => by cases hmem
  | ((u, v), H) :: rest, Hstar, ⟨huv, hdisj, hrestD⟩, hbip, hmem, x, i, hi => by
      have hH : IsBipartiteNet b H := hbip ((u, v), H) (List.mem_cons_self ..)
      have hrestB : ∀ e ∈ rest, IsBipartiteNet b e.2 := fun e he => hbip e (List.mem_cons_of_mem _ he)
      simp only [liftQuantileNet, applyCEs_append]
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        have hnone : ∀ e ∈ rest, ∀ w, r * b ≤ w → w < r * b + 2 * b →
            ∀ g ∈ liftBucketGate b e.1.1 e.1.2 e.2, g.1 ≠ w ∧ g.2 ≠ w := by
          intro e he w hw1 hw2 g hg
          have hd := hdisj e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
          rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
          have ⟨hg1, hg2, hg3⟩ := hrestB e he g0 hg0
          have hw_cases : (r * b ≤ w ∧ w < r * b + b) ∨ ((r + 1) * b ≤ w ∧ w < (r + 1) * b + b) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          constructor <;> intro hgw <;> dsimp only at hgw
          · rcases hw_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have ⟨heq', _⟩ := bucket_addr_inj (u1 := e.1.1) (u2 := r) hg1
                (show w - r * b < b by omega) (by omega)
              exact hd.1 heq'.symm
            · have ⟨heq', _⟩ := bucket_addr_inj (u1 := e.1.1) (u2 := r + 1) hg1
                (show w - (r + 1) * b < b by omega) (by omega)
              exact hd.2.2.1 heq'.symm
          · rcases hw_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have ⟨heq', _⟩ := bucket_addr_inj (u1 := e.1.2) (u2 := r) (show g0.2 - b < b by omega)
                (show w - r * b < b by omega) (by omega)
              exact hd.2.1 heq'.symm
            · have ⟨heq', _⟩ := bucket_addr_inj (u1 := e.1.2) (u2 := r + 1) (show g0.2 - b < b by omega)
                (show w - (r + 1) * b < b by omega) (by omega)
              exact hd.2.2.2 heq'.symm
        have hout : ∀ (rs : List ((Nat × Nat) × List (Nat × Nat))),
            (∀ e ∈ rs, ∀ w, r * b ≤ w → w < r * b + 2 * b →
              ∀ g ∈ liftBucketGate b e.1.1 e.1.2 e.2, g.1 ≠ w ∧ g.2 ≠ w) →
            ∀ (y : Nat → Bool) (w : Nat), r * b ≤ w → w < r * b + 2 * b →
              applyCEs (liftQuantileNet b rs) y w = y w := by
          intro rs
          induction rs with
          | nil => intro _ y w _ _; rfl
          | cons e' rs' ihrs =>
            intro hno y w hw1 hw2
            simp only [liftQuantileNet, applyCEs_append]
            rw [ihrs (fun e he => hno e (List.mem_cons_of_mem _ he)) _ w hw1 hw2]
            exact applyCEs_outside (hno e' (List.mem_cons_self ..) w hw1 hw2) y
        rw [hout rest hnone _ (r * b + i) (by omega) (by omega)]
        rw [liftBucketGate_adj_eq_shift b r hH, applyCEs_eq_halver, applyCEs_eq_halver, shiftNet_eq_halver]
        have hsh := HalverCore.applyCEs_shift (r * b) H x i
        have hcomm : (fun j => x (j + r * b)) = (fun j => x (r * b + j)) :=
          funext fun j => congrArg x (Nat.add_comm j (r * b))
        rw [hcomm] at hsh
        simpa only [Nat.add_comm i (r * b)] using hsh
      · have hd := hdisj (r, r + 1) (List.mem_map.mpr ⟨((r, r + 1), Hstar), htail, rfl⟩)
        rw [liftQuantileNet_disjoint_pair_eval b r rest Hstar hrestD hrestB htail _ i hi]
        have heq_in : ∀ j < 2 * b,
            applyCEs (liftBucketGate b u v H) x (r * b + j) = x (r * b + j) := by
          intro j hj
          by_cases hjb : j < b
          · exact applyCEs_liftBucketGate_other_bucket hH (Ne.symm hd.1) (Ne.symm hd.2.2.1) hjb x
          · have hsub : r * b + j = (r + 1) * b + (j - b) := by rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hsub]
            exact applyCEs_liftBucketGate_other_bucket hH (Ne.symm hd.2.1) (Ne.symm hd.2.2.2) (by omega) x
        rw [applyCEs_eq_halver Hstar, applyCEs_eq_halver Hstar]
        exact HalverCore.applyCEs_congr_on (lo := 0) (len := 2 * b)
          (fun g hg => by have := hrestB _ htail g hg; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
          (fun j _ hj => heq_in j (by omega)) i (Nat.zero_le _) (by omega)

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
  dsimp only
  let r := zA + zB
  let st0 := initTwoToken K zA zB
  change ∃ v : Nat → Bool,
    IsQuantileGraded K b v ∧
    IsQuantileGraded K b (fun w => v (K * b + w)) ∧
    countZerosRange 0 (2 * K * b) v = (r + 1) * b ∧
    b / (d + 1) ≤ countOnesRange (r * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) ∧
    b / (d + 1) ≤ countOnesRange 0 ((r + 1) * b) (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) ∧
    b / (d + 1) ≤ countZerosRange ((r + 1) * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) ∧
    (d < b → ¬ IsSorted (2 * K * b) (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v))
  have hne0 : st0.posA ≠ st0.posB := by dsimp [st0, initTwoToken]; omega
  have hrngPref : InRange (2 * K) (templateOf L_pref) := fun g hg => by
    have ⟨h1, h2⟩ := hmerge.1 g (List.mem_append_left _ hg)
    exact ⟨by omega, by omega⟩
  have ⟨hmemFinal, hposEnd⟩ := finalLayer_must_pair_tokens K zA zB hzA hzB
    (templateOf L_pref) (templateOf L_final) hmerge hdisj hnc
  rcases List.mem_map.mp hmemFinal with ⟨⟨g0, Hstar⟩, hHstarMem, hg0eq⟩
  dsimp only at hg0eq
  subst hg0eq
  have ⟨hHstarBip, hHstarLen⟩ := hfinBip ((r, r + 1), Hstar) hHstarMem
  have ⟨uStar, huStarCnt, huStarStray⟩ :=
    HalverCore.bipartite_universal_lower_bound b d b (Nat.le_refl b) Hstar hHstarBip hHstarLen
  rw [← countOnesRange_eq_halver] at huStarCnt huStarStray
  rw [← applyCEs_eq_halver] at huStarStray
  have ⟨πA, πB, hπA, hπB, hliftPref⟩ :=
    liftQuantileNet_preserves_twoToken K b L_pref st0 hrngPref hprefMF hne0 hnc
  have ⟨hinvA, _, hinvAL⟩ := invPerm_spec hπA
  have ⟨hinvB, _, hinvBL⟩ := invPerm_spec hπB
  -- Define `wA` and `wB` depending on which of `(r, r+1)` receives `posA` vs `posB`
  let wA : Nat → Bool := fun i =>
    if (runTwoToken (templateOf L_pref) st0).posA = r then
      uStar (invPerm hπA i)
    else
      uStar (b + invPerm hπA i)
  let wB : Nat → Bool := fun i =>
    if (runTwoToken (templateOf L_pref) st0).posA = r then
      uStar (b + invPerm hπB i)
    else
      uStar (invPerm hπB i)
  let v : Nat → Bool := fun w =>
    let u := w / b
    let i := w % b
    if u = st0.posA then wA i
    else if u = st0.posB then wB i
    else st0.base u
  have hv_match : MatchesTwoToken K b st0 id id wA wB v := by
    intro u _ i hi
    dsimp only [v]
    have hdiv : (u * b + i) / b = u := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
    have hmod : (u * b + i) % b = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rw [hdiv, hmod]; rfl
  have hmid := hliftPref wA wB v hv_match
  have hmid_pair : ∀ j < 2 * b,
      applyCEs (liftQuantileNet b L_pref) v (r * b + j) = uStar j := by
    intro j hj
    by_cases hjb : j < b
    · rw [hmid r (by omega) j hjb]
      rcases hposEnd with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hA' : (runTwoToken (templateOf L_pref) st0).posA = r := hA
        rw [ite_t hA'.symm]; dsimp only [wA]; rw [ite_t hA', hinvAL j hjb]
      · have hA' : (runTwoToken (templateOf L_pref) st0).posA = r + 1 := hA
        have hB' : (runTwoToken (templateOf L_pref) st0).posB = r := hB
        rw [ite_f (show r ≠ (runTwoToken (templateOf L_pref) st0).posA by omega),
            ite_t hB'.symm]
        dsimp only [wB]; rw [ite_f (show (runTwoToken (templateOf L_pref) st0).posA ≠ r by omega),
            hinvBL j hjb]
    · have hsub : r * b + j = (r + 1) * b + (j - b) := by rw [Nat.add_mul r 1 b, Nat.one_mul]; omega
      rw [hsub, hmid (r + 1) (by omega) (j - b) (by omega)]
      rcases hposEnd with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hA' : (runTwoToken (templateOf L_pref) st0).posA = r := hA
        have hB' : (runTwoToken (templateOf L_pref) st0).posB = r + 1 := hB
        rw [ite_f (show r + 1 ≠ (runTwoToken (templateOf L_pref) st0).posA by omega),
            ite_t hB'.symm]
        dsimp only [wB]; rw [ite_t hA', hinvBL (j - b) (by omega),
            Nat.add_sub_cancel' (Nat.le_of_not_lt hjb)]
      · have hA' : (runTwoToken (templateOf L_pref) st0).posA = r + 1 := hA
        rw [ite_t hA'.symm]; dsimp only [wA]
        rw [ite_f (show (runTwoToken (templateOf L_pref) st0).posA ≠ r by omega),
            hinvAL (j - b) (by omega), Nat.add_sub_cancel' (Nat.le_of_not_lt hjb)]
  have hout_pair : ∀ j < 2 * b,
      applyCEs (liftQuantileNet b (L_pref ++ L_final)) v (r * b + j) = applyCEs Hstar uStar j := by
    intro j hj
    rw [liftQuantileNet_append, applyCEs_append]
    rw [liftQuantileNet_disjoint_pair_eval b r L_final Hstar hdisj
      (fun e he => (hfinBip e he).1) hHstarMem _ j hj]
    rw [applyCEs_eq_halver Hstar, applyCEs_eq_halver Hstar]
    exact HalverCore.applyCEs_congr_on (lo := 0) (len := 2 * b)
      (fun g hg => by have := hHstarBip g hg; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
      (fun i _ hi => hmid_pair i (by omega)) j (Nat.zero_le _) (by omega)
  have hgradedA : IsQuantileGraded K b v := by
    refine ⟨zA, hzA, fun u hu i hi => ?_, fun u hu huK i hi => ?_⟩
    · rw [hv_match u (by omega) i hi]
      simp [st0, initTwoToken, show u ≠ zA by omega, show u ≠ K + zB by omega,
            show u < K by omega, show ¬ zA < u by omega]
    · rw [hv_match u (by omega) i hi]
      simp [st0, initTwoToken, show u ≠ zA by omega, show u ≠ K + zB by omega,
            huK, hu]
  have hgradedB : IsQuantileGraded K b (fun w => v (K * b + w)) := by
    refine ⟨zB, hzB, fun u hu i hi => ?_, fun u hu huK i hi => ?_⟩
    · dsimp only
      have hadd : K * b + (u * b + i) = (K + u) * b + i := by rw [Nat.add_mul]; omega
      rw [hadd, hv_match (K + u) (by omega) i hi]
      simp [st0, initTwoToken, show K + u ≠ zA by omega, show u ≠ zB by omega,
            show ¬ K + u < K by omega, show ¬ zB < u by omega]
    · dsimp only
      have hadd : K * b + (u * b + i) = (K + u) * b + i := by rw [Nat.add_mul]; omega
      rw [hadd, hv_match (K + u) (by omega) i hi]
      simp [st0, initTwoToken, show K + u ≠ zA by omega, show u ≠ zB by omega,
            show ¬ K + u < K by omega, show zB < u by omega]
  have hv_zeros : countZerosRange 0 (2 * K * b) v = (r + 1) * b := by
    have hbucket_sum : ∀ n, n ≤ 2 * K →
        countZerosRange 0 (n * b) v = sumFin n (fun u => countZerosRange (u * b) b v) := by
      intro n hn
      induction n with
      | zero => simp [countZerosRange, sumFin]
      | succ k ih =>
        rw [Nat.add_mul, Nat.one_mul, countZerosRange_add, Nat.zero_add, ih (by omega), sumFin]
    rw [hbucket_sum (2 * K) (Nat.le_refl _)]
    have hcntA : countZerosRange (zA * b) b v = countZerosRange 0 b wA := by
      rw [countZerosRange_eq_halver, countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      apply HalverCore.sumFin_congr
      intro i hi; rw [hv_match zA (by omega) i hi]; simp [st0, initTwoToken]
    have hcntB : countZerosRange ((K + zB) * b) b v = countZerosRange 0 b wB := by
      rw [countZerosRange_eq_halver, countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      apply HalverCore.sumFin_congr
      intro i hi; rw [hv_match (K + zB) (by omega) i hi]
      simp [st0, initTwoToken, show K + zB ≠ zA by omega]
    have hcntAB : countZerosRange 0 b wA + countZerosRange 0 b wB = b := by
      have hwA_eq : countZerosRange 0 b wA =
          if (runTwoToken (templateOf L_pref) st0).posA = r then
            countZerosRange 0 b uStar
          else countZerosRange b b uStar := by
        simp only [countZerosRange_eq_halver]
        unfold HalverCore.countZerosRange
        split
        · rename_i hcond
          have := HalverCore.sumFin_perm hinvA (fun j => if uStar j = true then 0 else 1)
          simpa only [wA, hcond, ↓reduceIte, Nat.zero_add] using this
        · rename_i hcond
          have := HalverCore.sumFin_perm hinvA (fun j => if uStar (b + j) = true then 0 else 1)
          simpa only [wA, hcond, ↓reduceIte, Nat.zero_add] using this
      have hwB_eq : countZerosRange 0 b wB =
          if (runTwoToken (templateOf L_pref) st0).posA = r then
            countZerosRange b b uStar
          else countZerosRange 0 b uStar := by
        simp only [countZerosRange_eq_halver]
        unfold HalverCore.countZerosRange
        split
        · rename_i hcond
          have := HalverCore.sumFin_perm hinvB (fun j => if uStar (b + j) = true then 0 else 1)
          simpa only [wB, hcond, ↓reduceIte, Nat.zero_add] using this
        · rename_i hcond
          have := HalverCore.sumFin_perm hinvB (fun j => if uStar j = true then 0 else 1)
          simpa only [wB, hcond, ↓reduceIte, Nat.zero_add] using this
      have htot := countOnes_add_countZeros 0 (2 * b) uStar
      have hsp := countZerosRange_add 0 b b uStar
      rw [show b + b = 2 * b by omega, Nat.zero_add] at hsp
      rw [hwA_eq, hwB_eq]
      split <;> omega
    have hsplitK : sumFin (2 * K) (fun u => countZerosRange (u * b) b v) =
        sumFin K (fun u => countZerosRange (u * b) b v) +
        sumFin K (fun u => countZerosRange ((K + u) * b) b v) := by
      simp only [sumFin_eq_halver]
      rw [show 2 * K = K + K by omega, HalverCore.sumFin_split]
    rw [hsplitK]
    have hleftSum : sumFin K (fun u => countZerosRange (u * b) b v) = zA * b + countZerosRange 0 b wA := by
      rw [sumFin_eq_halver]
      have hu := HalverCore.sumFin_update hzA 0 (fun u => countZerosRange (u * b) b v)
      have hrest : HalverCore.sumFin K (fun u => if u = zA then 0 else countZerosRange (u * b) b v) =
          HalverCore.sumFin K (fun u => if u < zA then b else 0) := by
        apply HalverCore.sumFin_congr
        intro u huK
        by_cases h1 : u = zA
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases hlt : u < zA
          · simp only [hlt, ↓reduceIte, countZerosRange_eq_halver]
            unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
              rw [hv_match u (by omega) i hi]
              simp [st0, initTwoToken, h1, show u ≠ K + zB by omega, huK, show ¬ zA < u by omega]]
            rw [HalverCore.sumFin_const, Nat.mul_one]
          · simp only [hlt, ↓reduceIte, countZerosRange_eq_halver]
            unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
              rw [hv_match u (by omega) i hi]
              simp [st0, initTwoToken, h1, show u ≠ K + zB by omega, huK, show zA < u by omega]]
            exact HalverCore.sumFin_zero _
      have hpref : HalverCore.sumFin K (fun u => if u < zA then b else 0) = zA * b := by
        rw [show K = zA + (K - zA) by omega, HalverCore.sumFin_split]
        have h1 : HalverCore.sumFin zA (fun i => if i < zA then b else 0) = zA * b :=
          (HalverCore.sumFin_congr fun i hi => ite_t hi).trans (HalverCore.sumFin_const zA b)
        have h2 : HalverCore.sumFin (K - zA) (fun i => if zA + i < zA then b else 0) = 0 :=
          (HalverCore.sumFin_congr fun i _ => ite_f (by omega)).trans (HalverCore.sumFin_zero _)
        rw [h1, h2, Nat.add_zero]
      rw [hrest, hpref, hcntA] at hu; omega
    have hrightSum : sumFin K (fun u => countZerosRange ((K + u) * b) b v) = zB * b + countZerosRange 0 b wB := by
      rw [sumFin_eq_halver]
      have hu := HalverCore.sumFin_update hzB 0 (fun u => countZerosRange ((K + u) * b) b v)
      have hrest : HalverCore.sumFin K (fun u => if u = zB then 0 else countZerosRange ((K + u) * b) b v) =
          HalverCore.sumFin K (fun u => if u < zB then b else 0) := by
        apply HalverCore.sumFin_congr
        intro u huK
        by_cases h1 : u = zB
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases hlt : u < zB
          · simp only [hlt, ↓reduceIte, countZerosRange_eq_halver]
            unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
              rw [hv_match (K + u) (by omega) i hi]
              simp [st0, initTwoToken, show K + u ≠ zA by omega, h1,
                    show ¬ K + u < K by omega, show ¬ zB < u by omega]]
            rw [HalverCore.sumFin_const, Nat.mul_one]
          · simp only [hlt, ↓reduceIte, countZerosRange_eq_halver]
            unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
              rw [hv_match (K + u) (by omega) i hi]
              simp [st0, initTwoToken, show K + u ≠ zA by omega, h1,
                    show ¬ K + u < K by omega, show zB < u by omega]]
            exact HalverCore.sumFin_zero _
      have hpref : HalverCore.sumFin K (fun u => if u < zB then b else 0) = zB * b := by
        rw [show K = zB + (K - zB) by omega, HalverCore.sumFin_split]
        have h1 : HalverCore.sumFin zB (fun i => if i < zB then b else 0) = zB * b :=
          (HalverCore.sumFin_congr fun i hi => ite_t hi).trans (HalverCore.sumFin_const zB b)
        have h2 : HalverCore.sumFin (K - zB) (fun i => if zB + i < zB then b else 0) = 0 :=
          (HalverCore.sumFin_congr fun i _ => ite_f (by omega)).trans (HalverCore.sumFin_zero _)
        rw [h1, h2, Nat.add_zero]
      rw [hrest, hpref, hcntB] at hu; omega
    rw [hleftSum, hrightSum]
    rw [show (r + 1) * b = zA * b + zB * b + b by
      dsimp only [r]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]]
    omega
  have hout_r : countOnesRange (r * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) =
      countOnesRange 0 b (applyCEs Hstar uStar) := by
    rw [countOnesRange_eq_halver, countOnesRange_eq_halver]; unfold HalverCore.countOnesRange
    apply HalverCore.sumFin_congr
    intro i hi; rw [Nat.zero_add, hout_pair i (by omega)]
  have hout_r1_ones : countOnesRange ((r + 1) * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) =
      countOnesRange b b (applyCEs Hstar uStar) := by
    rw [countOnesRange_eq_halver, countOnesRange_eq_halver]; unfold HalverCore.countOnesRange
    apply HalverCore.sumFin_congr
    intro i hi
    have hadd : (r + 1) * b + i = r * b + (b + i) := by rw [Nat.add_mul r 1 b, Nat.one_mul]; omega
    rw [hadd, hout_pair (b + i) (by omega)]
  have hHstar_tot : countOnesRange 0 (2 * b) (applyCEs Hstar uStar) = b := by
    rw [countOnesRange_applyCEs (fun g hg => by have := hHstarBip g hg; omega) uStar, huStarCnt]
  have hout_r1_zeros : countZerosRange ((r + 1) * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) =
      countOnesRange 0 b (applyCEs Hstar uStar) := by
    have hsp := countOnesRange_add 0 b b (applyCEs Hstar uStar)
    rw [show b + b = 2 * b by omega, Nat.zero_add] at hsp
    have hcz := countOnes_add_countZeros ((r + 1) * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v)
    omega
  have hpref_ge : countOnesRange (r * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) ≤
      countOnesRange 0 ((r + 1) * b) (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) := by
    have hsp := countOnesRange_add 0 (r * b) b (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v)
    rw [Nat.zero_add, show r * b + b = (r + 1) * b by rw [Nat.add_mul r 1 b, Nat.one_mul]] at hsp
    omega
  refine ⟨v, hgradedA, hgradedB, hv_zeros, by omega, by omega, by omega, fun hdb hs => ?_⟩
  have hdiv_pos : 1 ≤ b / (d + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by omega)
  have h1pos : 0 < countOnesRange 0 ((r + 1) * b) (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) := by
    omega
  have h0pos : 0 < countZerosRange ((r + 1) * b) (2 * K * b - (r + 1) * b)
      (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) := by
    have hsp := countZerosRange_add ((r + 1) * b) b ((2 * K - (r + 2)) * b)
      (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v)
    have hlen : b + (2 * K - (r + 2)) * b = 2 * K * b - (r + 1) * b := by
      have h1 : (r + 1) * b + b = (r + 2) * b := by rw [Nat.add_mul (r + 1) 1 b, Nat.one_mul]
      have h2 : (r + 2) * b + (2 * K - (r + 2)) * b = 2 * K * b := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      omega
    rw [hlen] at hsp
    omega
  exact isSorted_zero_prefix_ones_zero hs
    (by have : (r + 1) * b ≤ (2 * K) * b := Nat.mul_le_mul_right b (by omega); exact this) h1pos h0pos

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
  have _ := hs
  rcases quantile_lift_finalLayer_unattenuated_barrier (2 ^ t) b d zA zB hb hzA hzB
      L_pref L_final hmerge hdisj hprefMF hfinBip hnc with
    ⟨v, hgA, hgB, hvz, _, hstray, _, _⟩
  have hlt := htarget v hgA hgB hvz
  have hdiv_lt : b / (d + 1) < s_target := Nat.lt_of_le_of_lt hstray hlt
  have hprod : b < s_target * (d + 1) := by
    have h1 := Nat.div_add_mod b (d + 1)
    have h2 : b % (d + 1) < d + 1 := Nat.mod_lt b (by omega)
    have h3 : b / (d + 1) + 1 ≤ s_target := hdiv_lt
    have h4 := Nat.mul_le_mul_left (d + 1) h3
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (d + 1) s_target] at h4
    omega
  have hd_ge : b / s_target ≤ d := by
    have h1 := Nat.mul_div_le b s_target
    by_cases hle : b / s_target ≤ d
    · exact hle
    · exfalso
      have hge : d + 1 ≤ b / s_target := by omega
      have h2 := Nat.mul_le_mul_left s_target hge
      omega
  have hmerge_full : IsMergeNetPerm (2 ^ t) (2 ^ t) (templateOf (L_pref ++ L_final)) := by
    have htm : templateOf (L_pref ++ L_final) = templateOf L_pref ++ templateOf L_final :=
      List.map_append ..
    rw [htm]
    exact isMergeNet_to_perm hmerge
  have ⟨hfloyd, hmpt⟩ := quantile_lift_gate_count_lower_bound t b (b / s_target)
    (L_pref ++ L_final) hmerge_full fun e he =>
      Nat.le_trans (Nat.mul_le_mul_right b hd_ge) (hallDeg e he)
  exact ⟨hprod, hd_ge, hfloyd, hmpt⟩

/-! #### Explicit Batcher Odd-Even & Bitonic `K`-Quantile Closure (`FQ-OE` & `FQ-Bit`) -/

private theorem applyCEs_mapEven : ∀ (net : List (Nat × Nat)) (v : Nat → Bool) (k : Nat),
    applyCEs (mapEven net) v (2 * k) = applyCEs net (fun i => v (2 * i)) k ∧
    applyCEs (mapEven net) v (2 * k + 1) = v (2 * k + 1)
  | [], _, _ => ⟨rfl, rfl⟩
  | (a, b) :: rest, v, k => by
      simp only [mapEven, List.map_cons, applyCEs]
      have ⟨ih1, ih2⟩ := applyCEs_mapEven rest (applyCE (2 * a) (2 * b) v) k
      have hfn : (fun i => applyCE (2 * a) (2 * b) v (2 * i)) = applyCE a b (fun i => v (2 * i)) := by
        funext i; dsimp only [applyCE]
        by_cases h1 : i = a
        · subst h1; simp
        · by_cases h2 : i = b
          · subst h2; simp [show 2 * i ≠ 2 * a by omega, h1]
          · simp [show 2 * i ≠ 2 * a by omega, show 2 * i ≠ 2 * b by omega, h1, h2]
      change applyCEs (mapEven rest) (applyCE (2 * a) (2 * b) v) (2 * k) = _ ∧
        applyCEs (mapEven rest) (applyCE (2 * a) (2 * b) v) (2 * k + 1) = _
      rw [ih1, ih2, hfn]
      exact ⟨rfl, by dsimp only [applyCE]; simp [show 2 * k + 1 ≠ 2 * a by omega, show 2 * k + 1 ≠ 2 * b by omega]⟩

private theorem applyCEs_mapOdd : ∀ (net : List (Nat × Nat)) (v : Nat → Bool) (k : Nat),
    applyCEs (mapOdd net) v (2 * k) = v (2 * k) ∧
    applyCEs (mapOdd net) v (2 * k + 1) = applyCEs net (fun i => v (2 * i + 1)) k
  | [], _, _ => ⟨rfl, rfl⟩
  | (a, b) :: rest, v, k => by
      simp only [mapOdd, List.map_cons, applyCEs]
      have ⟨ih1, ih2⟩ := applyCEs_mapOdd rest (applyCE (2 * a + 1) (2 * b + 1) v) k
      have hfn : (fun i => applyCE (2 * a + 1) (2 * b + 1) v (2 * i + 1)) =
          applyCE a b (fun i => v (2 * i + 1)) := by
        funext i; dsimp only [applyCE]
        by_cases h1 : i = a
        · subst h1; simp
        · by_cases h2 : i = b
          · subst h2; simp [show 2 * i ≠ 2 * a by omega, h1]
          · simp [show 2 * i ≠ 2 * a by omega, show 2 * i ≠ 2 * b by omega, h1, h2]
      change applyCEs (mapOdd rest) (applyCE (2 * a + 1) (2 * b + 1) v) (2 * k) = _ ∧
        applyCEs (mapOdd rest) (applyCE (2 * a + 1) (2 * b + 1) v) (2 * k + 1) = _
      rw [ih1, ih2, hfn]
      exact ⟨by dsimp only [applyCE]; simp [show 2 * k ≠ 2 * a + 1 by omega, show 2 * k ≠ 2 * b + 1 by omega], rfl⟩

private theorem disjointLayer_oddEvenFinalLayer_aux : ∀ (n start : Nat),
    DisjointLayer ((List.range n).map fun i => (2 * (start + i) + 1, 2 * (start + i) + 2))
  | 0, _ => trivial
  | n + 1, start => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨by omega, fun h hh => ?_, ?_⟩
      · rcases List.mem_map.mp hh with ⟨j, _, rfl⟩
        dsimp only [Function.comp_def]; omega
      · have ih := disjointLayer_oddEvenFinalLayer_aux n (start + 1)
        simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using ih

private theorem disjointLayer_oddEvenFinalLayer (K : Nat) :
    DisjointLayer (oddEvenFinalLayer K) := by
  simpa only [oddEvenFinalLayer, Nat.zero_add] using disjointLayer_oddEvenFinalLayer_aux (K - 1) 0

private theorem oddEvenMergeTemplate_length : ∀ t : Nat,
    (oddEvenMergeTemplate t).length = t * 2 ^ t + 1
  | 0 => rfl
  | t + 1 => by
      simp only [oddEvenMergeTemplate, mapEven, mapOdd, oddEvenFinalLayer, List.length_append,
        List.length_map, List.length_range, oddEvenMergeTemplate_length t]
      have hpow : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by omega)
      have hmul : t * (2 ^ t * 2) = 2 * (t * 2 ^ t) := by
        rw [Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm t 2, Nat.mul_assoc]
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, hmul]
      omega

private theorem oddEvenMergeTemplate_isMergeNet : ∀ t : Nat,
    IsMergeNet (2 ^ t) (2 ^ t) (oddEvenMergeTemplate t)
  | 0 => by
      refine ⟨fun g hg => ?_, fun zA zB hzA hzB r hr => ?_⟩
      · cases List.mem_singleton.mp hg; omega
      · simp only [oddEvenMergeTemplate, applyCEs, applyCE, mergeInput]
        have hr01 : r = 0 ∨ r = 1 := by omega
        have hzA01 : zA = 0 ∨ zA = 1 := by omega
        have hzB01 : zB = 0 ∨ zB = 1 := by omega
        rcases hr01 with rfl | rfl <;> rcases hzA01 with rfl | rfl <;> rcases hzB01 with rfl | rfl <;> decide
  | t + 1 => by
      have ih := oddEvenMergeTemplate_isMergeNet t
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdisj := disjointLayer_oddEvenFinalLayer (2 ^ (t + 1))
      refine ⟨?_, ?_⟩
      · intro g hg
        simp only [oddEvenMergeTemplate, List.mem_append, mapEven, mapOdd, oddEvenFinalLayer,
          List.mem_map, List.mem_range] at hg
        rcases hg with (⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩) | ⟨i, hi, rfl⟩
        · have := ih.1 g0 hg0; simp only; omega
        · have := ih.1 g0 hg0; simp only; omega
        · simp only; omega
      · intro zA zB hzA hzB r hr
        simp only [oddEvenMergeTemplate, applyCEs_append]
        let v0 := mergeInput (2 ^ (t + 1)) (2 ^ (t + 1)) zA zB
        let v1 := applyCEs (mapEven (oddEvenMergeTemplate t)) v0
        let v2 := applyCEs (mapOdd (oddEvenMergeTemplate t)) v1
        let zAe := (zA + 1) / 2
        let zBe := (zB + 1) / 2
        let zAo := zA / 2
        let zBo := zB / 2
        have hv0_even : (fun i => v0 (2 * i)) = mergeInput (2 ^ t) (2 ^ t) zAe zBe := by
          funext i
          dsimp only [v0, mergeInput, zAe, zBe]
          by_cases hi : i < 2 ^ t
          · simp only [hi, show 2 * i < 2 ^ (t + 1) by omega, ↓reduceIte, decide_eq_decide]; omega
          · simp only [hi, show ¬ 2 * i < 2 ^ (t + 1) by omega, ↓reduceIte, decide_eq_decide]; omega
        have hv1_odd : (fun i => v1 (2 * i + 1)) = mergeInput (2 ^ t) (2 ^ t) zAo zBo := by
          funext i
          dsimp only [v1]
          rw [(applyCEs_mapEven (oddEvenMergeTemplate t) v0 i).2]
          dsimp only [v0, mergeInput, zAo, zBo]
          by_cases hi : i < 2 ^ t
          · simp only [hi, show 2 * i + 1 < 2 ^ (t + 1) by omega, ↓reduceIte, decide_eq_decide]; omega
          · simp only [hi, show ¬ 2 * i + 1 < 2 ^ (t + 1) by omega, ↓reduceIte, decide_eq_decide]; omega
        have hv2_even : ∀ k < 2 * 2 ^ t, v2 (2 * k) = decide (zAe + zBe ≤ k) := by
          intro k hk
          dsimp only [v2]
          rw [(applyCEs_mapOdd (oddEvenMergeTemplate t) v1 k).1]
          dsimp only [v1]
          rw [(applyCEs_mapEven (oddEvenMergeTemplate t) v0 k).1, hv0_even]
          exact ih.2 zAe zBe (by omega) (by omega) k (by omega)
        have hv2_odd : ∀ k < 2 * 2 ^ t, v2 (2 * k + 1) = decide (zAo + zBo ≤ k) := by
          intro k hk
          dsimp only [v2]
          rw [(applyCEs_mapOdd (oddEvenMergeTemplate t) v1 k).2, hv1_odd]
          exact ih.2 zAo zBo (by omega) (by omega) k (by omega)
        change applyCEs (oddEvenFinalLayer (2 ^ (t + 1))) v2 r = decide (zA + zB ≤ r)
        by_cases hr0 : r = 0
        · subst hr0
          rw [applyCEs_outside (fun g hg => by
            rcases List.mem_map.mp hg with ⟨i, _, rfl⟩; simp only; omega)]
          have := hv2_even 0 (by omega)
          simp only [Nat.mul_zero] at this
          rw [this]; simp only [decide_eq_decide]; omega
        · by_cases hrtop : r = 2 * 2 ^ (t + 1) - 1
          · rw [applyCEs_outside (fun g hg => by
              rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
              have := List.mem_range.mp hi; simp only; omega)]
            have hr_odd : r = 2 * (2 ^ (t + 1) - 1) + 1 := by omega
            rw [hr_odd, hv2_odd (2 ^ (t + 1) - 1) (by omega)]
            simp only [decide_eq_decide]; omega
          · by_cases hodd : r % 2 = 1
            · let i := r / 2
              have hri : r = 2 * i + 1 := by omega
              have hi : i < 2 ^ (t + 1) - 1 := by omega
              have hmem : (2 * i + 1, 2 * i + 2) ∈ oddEvenFinalLayer (2 ^ (t + 1)) :=
                List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
              rw [hri, applyCEs_disjoint_lo hdisj hmem, hv2_odd i (by omega),
                  show 2 * i + 2 = 2 * (i + 1) by omega, hv2_even (i + 1) (by omega)]
              by_cases h1 : zAo + zBo ≤ i <;> by_cases h2 : zAe + zBe ≤ i + 1
              · simp [h1, h2, show zA + zB ≤ 2 * i + 1 by omega]
              · simp [h1, h2, show ¬ zA + zB ≤ 2 * i + 1 by omega]
              · simp [h1, h2, show ¬ zA + zB ≤ 2 * i + 1 by omega]
              · simp [h1, h2, show ¬ zA + zB ≤ 2 * i + 1 by omega]
            · let i := r / 2 - 1
              have hri : r = 2 * i + 2 := by omega
              have hi : i < 2 ^ (t + 1) - 1 := by omega
              have hmem : (2 * i + 1, 2 * i + 2) ∈ oddEvenFinalLayer (2 ^ (t + 1)) :=
                List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
              rw [hri, applyCEs_disjoint_hi hdisj hmem, hv2_odd i (by omega),
                  show 2 * i + 2 = 2 * (i + 1) by omega, hv2_even (i + 1) (by omega)]
              by_cases h1 : zAo + zBo ≤ i <;> by_cases h2 : zAe + zBe ≤ i + 1
              · simp [h1, h2, show zA + zB ≤ 2 * (i + 1) by omega]
              · simp [h1, h2, show zA + zB ≤ 2 * (i + 1) by omega]
              · simp [h1, h2, show zA + zB ≤ 2 * (i + 1) by omega]
              · simp [h1, h2, show ¬ zA + zB ≤ 2 * (i + 1) by omega]

private theorem noTokenCollision_append :
    ∀ (T1 T2 : List (Nat × Nat)) (st : TwoTokenState),
      NoTokenCollision T1 st →
      NoTokenCollision T2 (runTwoToken T1 st) →
      NoTokenCollision (T1 ++ T2) st
  | [], _, _, _, h2 => h2
  | (u, v) :: rest, T2, st, ⟨huv, hnc, hrest⟩, h2 =>
      ⟨huv, hnc, noTokenCollision_append rest T2 (stepTwoToken u v st) hrest h2⟩

private theorem noTokenCollision_parity_separated :
    ∀ (T : List (Nat × Nat)) (st : TwoTokenState),
      (∀ g ∈ T, g.1 ≠ g.2 ∧ g.1 % 2 = g.2 % 2) →
      st.posA % 2 ≠ st.posB % 2 →
      NoTokenCollision T st ∧
      (runTwoToken T st).posA % 2 = st.posA % 2 ∧
      (runTwoToken T st).posB % 2 = st.posB % 2
  | [], st, _, _ => ⟨trivial, rfl, rfl⟩
  | (u, v) :: rest, st, hall, hpar => by
      have ⟨huv, hpeq⟩ := hall (u, v) (List.mem_cons_self ..)
      have hnc : ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
      have hstepPar : (stepTwoToken u v st).posA % 2 = st.posA % 2 ∧
          (stepTwoToken u v st).posB % 2 = st.posB % 2 := by
        unfold stepTwoToken
        by_cases h1 : u = st.posA
        · rw [ite_t h1]; cases st.base v <;> simp [h1 ▸ hpeq.symm]
        · rw [ite_f h1]
          by_cases h2 : v = st.posA
          · rw [ite_t h2]; cases st.base u <;> simp [h2 ▸ hpeq]
          · rw [ite_f h2]
            by_cases h3 : u = st.posB
            · rw [ite_t h3]; cases st.base v <;> simp [h3 ▸ hpeq.symm]
            · rw [ite_f h3]
              by_cases h4 : v = st.posB
              · rw [ite_t h4]; cases st.base u <;> simp [h4 ▸ hpeq]
              · rw [ite_f h4]; exact ⟨rfl, rfl⟩
      have ⟨hrestNC, hA, hB⟩ := noTokenCollision_parity_separated rest (stepTwoToken u v st)
        (fun g hg => hall g (List.mem_cons_of_mem _ hg)) (by omega)
      exact ⟨⟨huv, hnc, hrestNC⟩, hA.trans hstepPar.1, hB.trans hstepPar.2⟩

private theorem oddEvenMergeTemplate_ne : ∀ t : Nat, ∀ g ∈ oddEvenMergeTemplate t, g.1 ≠ g.2
  | 0, g, hg => by cases List.mem_singleton.mp hg; omega
  | t + 1, g, hg => by
      simp only [oddEvenMergeTemplate, List.mem_append, mapEven, mapOdd, oddEvenFinalLayer,
        List.mem_map] at hg
      rcases hg with (⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩) | ⟨i, _, rfl⟩
      · have := oddEvenMergeTemplate_ne t g0 hg0; simp only; omega
      · have := oddEvenMergeTemplate_ne t g0 hg0; simp only; omega
      · simp only; omega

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
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hcomb : templateOf L_pref ++ templateOf L_final = oddEvenMergeTemplate (k + 1) := by
    rw [hprefT, hfinT]; rfl
  have hmerge : IsMergeNet (2 ^ (k + 1)) (2 ^ (k + 1)) (templateOf L_pref ++ templateOf L_final) := by
    rw [hcomb]; exact oddEvenMergeTemplate_isMergeNet (k + 1)
  have hdisj : DisjointLayer (templateOf L_final) := by
    rw [hfinT]; exact disjointLayer_oddEvenFinalLayer (2 ^ (k + 1))
  have hpow2 : 2 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.pow_succ]; omega
  have hnc : NoTokenCollision (templateOf L_pref) (initTwoToken (2 ^ (k + 1)) 1 0) := by
    rw [hprefT]
    have hpar_init : (initTwoToken (2 ^ (k + 1)) 1 0).posA % 2 ≠ (initTwoToken (2 ^ (k + 1)) 1 0).posB % 2 := by
      dsimp [initTwoToken]; rw [Nat.pow_succ]; omega
    exact (noTokenCollision_parity_separated (oddEvenMergePref (k + 1)) _ (fun g hg => by
      simp only [oddEvenMergePref, List.mem_append, mapEven, mapOdd, List.mem_map] at hg
      rcases hg with ⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩
      · have := oddEvenMergeTemplate_ne k g0 hg0; simp only; omega
      · have := oddEvenMergeTemplate_ne k g0 hg0; simp only; omega) hpar_init).1
  have hlen : d_min * b * ((k + 1) * 2 ^ (k + 1) + 1) ≤ (liftQuantileNet b (L_pref ++ L_final)).length := by
    rw [liftQuantileNet_length]
    have hlen_t : ((L_pref ++ L_final).map fun e => e.2.length).length = (k + 1) * 2 ^ (k + 1) + 1 := by
      rw [List.length_map, ← List.length_map (f := Prod.fst),
          show (L_pref ++ L_final).map Prod.fst = templateOf L_pref ++ templateOf L_final from List.map_append ..,
          hcomb, oddEvenMergeTemplate_length]
    rw [← hlen_t]
    exact sumList_ge_const (d_min * b) _ fun x hx => by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact hminDeg e he
  have hbar := quantile_lift_finalLayer_unattenuated_barrier (2 ^ (k + 1)) b d 1 0 hb
    (by omega) (by omega) L_pref L_final hmerge hdisj hprefMF hfinBip hnc
  simpa only [Nat.add_zero, Nat.one_mul] using And.intro hlen hbar

/-! #### Explicit Batcher Bitonic `K`-Quantile Closure (`FQ-Bit`) -/

private def IsBitonic (n : Nat) (v : Nat → Bool) : Prop :=
  (∃ a b, a ≤ b ∧ b ≤ n ∧ ∀ i < n, v i = decide (a ≤ i ∧ i < b)) ∨
  (∃ a b, a ≤ b ∧ b ≤ n ∧ ∀ i < n, v i = decide (¬ (a ≤ i ∧ i < b)))

private theorem bitonicBlockLayer_length (half : Nat) : ∀ n base,
    (bitonicBlockLayer half n base).length = n * half
  | 0, _ => by simp [bitonicBlockLayer]
  | n + 1, base => by
      simp only [bitonicBlockLayer, List.length_append, List.length_map, List.length_range,
        bitonicBlockLayer_length half n, Nat.add_mul, Nat.one_mul]
      omega

private theorem bitonicBlockLayer_mem (half : Nat) : ∀ n base g,
    g ∈ bitonicBlockLayer half n base →
    ∃ q j, q < n ∧ j < half ∧ g = (base + q * (2 * half) + j, base + q * (2 * half) + half + j)
  | 0, _, _, h => by cases h
  | n + 1, base, g, h => by
      simp only [bitonicBlockLayer, List.mem_append, List.mem_map, List.mem_range] at h
      rcases h with ⟨j, hj, rfl⟩ | htail
      · exact ⟨0, j, Nat.zero_lt_succ _, hj, by simp⟩
      · rcases bitonicBlockLayer_mem half n (base + 2 * half) g htail with ⟨q, j, hq, hj, rfl⟩
        refine ⟨q + 1, j, by omega, hj, ?_⟩
        ext <;> dsimp only <;> rw [Nat.add_mul, Nat.one_mul] <;> omega

private theorem disjointLayer_range_half (half base : Nat) (hh : 1 ≤ half) :
    ∀ k, k ≤ half → DisjointLayer ((List.range k).map fun j => (base + j, base + half + j))
  | 0, _ => trivial
  | k + 1, hk => by
      have hrec : ∀ m s, m + s ≤ half →
          DisjointLayer ((List.range m).map fun j => (base + (s + j), base + half + (s + j))) := by
        intro m
        induction m with
        | zero => intro _ _; trivial
        | succ m ih =>
          intro s hms
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          refine ⟨by omega, fun h hh => ?_, ?_⟩
          · rcases List.mem_map.mp hh with ⟨j, hj, rfl⟩
            have := List.mem_range.mp hj; dsimp only [Function.comp_def]; omega
          · have := ih (s + 1) (by omega)
            simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using this
      simpa only [Nat.zero_add] using hrec (k + 1) 0 (by omega)

private theorem disjointLayer_append {L1 L2 : List (Nat × Nat)}
    (h1 : DisjointLayer L1) (h2 : DisjointLayer L2)
    (hsep : ∀ g ∈ L1, ∀ h ∈ L2, g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2) :
    DisjointLayer (L1 ++ L2) := by
  induction L1 with
  | nil => exact h2
  | cons g gs ih =>
    rcases h1 with ⟨hlt, hdisj, hgs⟩
    refine ⟨hlt, fun h hh => ?_, ih hgs fun x hx => hsep x (List.mem_cons_of_mem _ hx)⟩
    rcases List.mem_append.mp hh with h1' | h2'
    · exact hdisj h h1'
    · exact hsep g (List.mem_cons_self ..) h h2'

private theorem disjointLayer_bitonicBlockLayer (half : Nat) (hh : 1 ≤ half) :
    ∀ n base, DisjointLayer (bitonicBlockLayer half n base)
  | 0, _ => trivial
  | n + 1, base => by
      apply disjointLayer_append (disjointLayer_range_half half base hh half (Nat.le_refl _))
        (disjointLayer_bitonicBlockLayer half hh n (base + 2 * half))
      intro g hg h hh'
      rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
      have hjl := List.mem_range.mp hj
      rcases bitonicBlockLayer_mem half n (base + 2 * half) h hh' with ⟨q, j', _, hj', rfl⟩
      dsimp only; omega

private theorem bitonicBlockLayer_shift (half : Nat) : ∀ n base off,
    shiftNet off (bitonicBlockLayer half n base) = bitonicBlockLayer half n (base + off)
  | 0, _, _ => rfl
  | n + 1, base, off => by
      simp only [bitonicBlockLayer, shiftNet, List.map_append, List.map_map]
      congr 1
      · congr 1; funext j; ext <;> dsimp only [Function.comp_def] <;> omega
      · have := bitonicBlockLayer_shift half n (base + 2 * half) off
        simp only [shiftNet] at this
        rw [this]; congr 1; omega

private theorem bitonicBlockLayer_split (half : Nat) : ∀ n1 n2 base,
    bitonicBlockLayer half (n1 + n2) base =
      bitonicBlockLayer half n1 base ++ bitonicBlockLayer half n2 (base + n1 * (2 * half))
  | 0, n2, base => by simp [bitonicBlockLayer]
  | n1 + 1, n2, base => by
      rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
      simp only [bitonicBlockLayer, List.append_assoc, bitonicBlockLayer_split half n1 n2]
      congr 2; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm (2 * half)]

private theorem applyCEs_comm_disjoint {A B : List (Nat × Nat)}
    (hdisj : ∀ g ∈ A, ∀ h ∈ B, g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2)
    (v : Nat → Bool) :
    applyCEs (A ++ B) v = applyCEs (B ++ A) v := by
  have hsingle : ∀ a b c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ u, applyCE a b (applyCE c d u) = applyCE c d (applyCE a b u) := by
    intro a b c d h1 h2 h3 h4 u
    funext w; dsimp only [applyCE]
    by_cases hwa : w = a
    · subst w; simp [h1, h2, h3, h4]
    · by_cases hwb : w = b
      · subst w; simp [hwa, h1, h2, h3, h4]
      · by_cases hwc : w = c
        · subst w; simp [hwa, hwb, Ne.symm h2, Ne.symm h4]
        · by_cases hwd : w = d
          · subst w; simp [hwa, hwb, hwc, Ne.symm h1, Ne.symm h3]
          · simp [hwa, hwb, hwc, hwd]
  have hcons : ∀ g (net : List (Nat × Nat)),
      (∀ h ∈ net, g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2) →
      ∀ u, applyCEs (g :: net) u = applyCE g.1 g.2 (applyCEs net u) := by
    intro g net hsep
    induction net with
    | nil => intro u; rfl
    | cons h hs ih =>
      intro u
      have hd := hsep h (List.mem_cons_self ..)
      simp only [applyCEs]
      rw [hsingle h.1 h.2 g.1 g.2 (Ne.symm hd.1) (Ne.symm hd.2.2.1) (Ne.symm hd.2.1) (Ne.symm hd.2.2.2)]
      exact ih (fun x hx => hsep x (List.mem_cons_of_mem _ hx)) (applyCE h.1 h.2 u)
  induction A generalizing v with
  | nil => simp
  | cons g gs ih =>
    rw [List.cons_append, applyCEs, ih (fun x hx => hdisj x (List.mem_cons_of_mem _ hx)),
        applyCEs_append, applyCEs_append, applyCEs]
    have hstep := hcons g B (hdisj g (List.mem_cons_self ..)) v
    simp only [applyCEs] at hstep
    rw [← hstep]

private theorem applyCEs_bitonicHalfClean (M : Nat) (v : Nat → Bool) :
    ∀ i < M,
      applyCEs (bitonicBlockLayer M 1 0) v i = (v i && v (M + i)) ∧
      applyCEs (bitonicBlockLayer M 1 0) v (M + i) = (v i || v (M + i)) := by
  intro i hi
  have hM : 1 ≤ M := by omega
  have hdisj := disjointLayer_bitonicBlockLayer M hM 1 0
  have hmem : (i, M + i) ∈ bitonicBlockLayer M 1 0 := by
    simp only [bitonicBlockLayer, List.append_nil, Nat.zero_add, List.mem_map, List.mem_range]
    exact ⟨i, hi, rfl⟩
  exact ⟨applyCEs_disjoint_lo hdisj hmem v, applyCEs_disjoint_hi hdisj hmem v⟩

private theorem bitonicHalfClean_step (M : Nat) (v : Nat → Bool) (hb : IsBitonic (2 * M) v) :
    let u := applyCEs (bitonicBlockLayer M 1 0) v
    IsBitonic M u ∧
    IsBitonic M (fun i => u (M + i)) ∧
    ((∀ i < M, u i = false) ∨ (∀ i < M, u (M + i) = true)) := by
  dsimp only
  let u := applyCEs (bitonicBlockLayer M 1 0) v
  change IsBitonic M u ∧ IsBitonic M (fun i => u (M + i)) ∧
    ((∀ i < M, u i = false) ∨ (∀ i < M, u (M + i) = true))
  have hclean : ∀ i < M, u i = (v i && v (M + i)) ∧ u (M + i) = (v i || v (M + i)) :=
    applyCEs_bitonicHalfClean M v
  rcases hb with ⟨a, b, hab, hb2M, hv⟩ | ⟨a, b, hab, hb2M, hv⟩
  · -- Case 1: `v i = true` iff `a ≤ i < b`
    by_cases hlen : b - a ≤ M
    · -- At most M ones: left half becomes all `false`, right half is bitonic
      have hL0 : ∀ i < M, u i = false := by
        intro i hi
        rw [(hclean i hi).1, hv i (by omega), hv (M + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b
        · have h2 : ¬ (a ≤ M + i ∧ M + i < b) := by omega
          simp [h1, h2]
        · simp [h1]
      have hLbit : IsBitonic M u := Or.inl ⟨0, 0, Nat.le_refl 0, Nat.zero_le M, fun i hi => by
        rw [hL0 i hi]; simp⟩
      have hRbit : IsBitonic M (fun i => u (M + i)) := by
        by_cases haM : M ≤ a
        · refine Or.inl ⟨a - M, b - M, by omega, by omega, fun i hi => ?_⟩
          dsimp only; rw [(hclean i hi).2, hv i (by omega), hv (M + i) (by omega)]
          simp only [show ¬ (a ≤ i ∧ i < b) by omega, decide_false, Bool.false_or, decide_eq_decide]
          omega
        · by_cases hbM : b ≤ M
          · refine Or.inl ⟨a, b, hab, hbM, fun i hi => ?_⟩
            dsimp only; rw [(hclean i hi).2, hv i (by omega), hv (M + i) (by omega)]
            simp only [show ¬ (a ≤ M + i ∧ M + i < b) by omega, decide_false, Bool.or_false]
          · refine Or.inr ⟨b - M, a, by omega, by omega, fun i hi => ?_⟩
            dsimp only; rw [(hclean i hi).2, hv i (by omega), hv (M + i) (by omega)]
            by_cases h1 : a ≤ i ∧ i < b <;> by_cases h2 : a ≤ M + i ∧ M + i < b <;>
              simp [h1, h2] <;> omega
      exact ⟨hLbit, hRbit, Or.inl hL0⟩
    · -- More than M ones: right half becomes all `true`, left half is `1`-interval `[a, b - M)`
      have hR1 : ∀ i < M, u (M + i) = true := by
        intro i hi
        rw [(hclean i hi).2, hv i (by omega), hv (M + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b
        · simp [h1]
        · have h2 : a ≤ M + i ∧ M + i < b := by omega
          simp [h2]
      have hRbit : IsBitonic M (fun i => u (M + i)) :=
        Or.inl ⟨0, M, Nat.zero_le M, Nat.le_refl M, fun i hi => by dsimp only; rw [hR1 i hi]; simp [hi]⟩
      have hLbit : IsBitonic M u := by
        refine Or.inl ⟨a, b - M, by omega, by omega, fun i hi => ?_⟩
        rw [(hclean i hi).1, hv i (by omega), hv (M + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b <;> by_cases h2 : a ≤ M + i ∧ M + i < b <;>
          simp [h1, h2] <;> omega
      exact ⟨hLbit, hRbit, Or.inr hR1⟩
  · -- Case 2: `v i = false` iff `a ≤ i < b`
    by_cases hlen : b - a ≤ M
    · -- At most M zeros: right half becomes all `true`, left half is bitonic
      have hR1 : ∀ i < M, u (M + i) = true := by
        intro i hi
        rw [(hclean i hi).2, hv i (by omega), hv (M + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b
        · have h2 : ¬ (a ≤ M + i ∧ M + i < b) := by omega
          simp [h1, h2]
        · simp [h1]
      have hRbit : IsBitonic M (fun i => u (M + i)) :=
        Or.inl ⟨0, M, Nat.zero_le M, Nat.le_refl M, fun i hi => by dsimp only; rw [hR1 i hi]; simp [hi]⟩
      have hLbit : IsBitonic M u := by
        by_cases haM : M ≤ a
        · refine Or.inr ⟨a - M, b - M, by omega, by omega, fun i hi => ?_⟩
          rw [(hclean i hi).1, hv i (by omega), hv (M + i) (by omega)]
          simp only [show ¬ (a ≤ i ∧ i < b) by omega, not_false_eq_true, decide_true, Bool.true_and,
            decide_eq_decide]
          omega
        · by_cases hbM : b ≤ M
          · refine Or.inr ⟨a, b, hab, hbM, fun i hi => ?_⟩
            rw [(hclean i hi).1, hv i (by omega), hv (M + i) (by omega)]
            simp only [show ¬ (a ≤ M + i ∧ M + i < b) by omega, not_false_eq_true, decide_true,
              Bool.and_true]
          · refine Or.inl ⟨b - M, a, by omega, by omega, fun i hi => ?_⟩
            rw [(hclean i hi).1, hv i (by omega), hv (M + i) (by omega)]
            by_cases h1 : a ≤ i ∧ i < b <;> by_cases h2 : a ≤ M + i ∧ M + i < b <;>
              simp [h1, h2] <;> omega
      exact ⟨hLbit, hRbit, Or.inr hR1⟩
    · -- More than M zeros: left half becomes all `false`, right half is `0`-interval `[a, b - M)`
      have hL0 : ∀ i < M, u i = false := by
        intro i hi
        rw [(hclean i hi).1, hv i (by omega), hv (M + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b
        · simp [h1]
        · have h2 : a ≤ M + i ∧ M + i < b := by omega
          simp [h2]
      have hLbit : IsBitonic M u :=
        Or.inl ⟨0, 0, Nat.le_refl 0, Nat.zero_le M, fun i hi => by rw [hL0 i hi]; simp⟩
      have hRbit : IsBitonic M (fun i => u (M + i)) := by
        refine Or.inr ⟨a, b - M, by omega, by omega, fun i hi => ?_⟩
        dsimp only; rw [(hclean i hi).2, hv i (by omega), hv (M + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b <;> by_cases h2 : a ≤ M + i ∧ M + i < b <;>
          simp [h1, h2] <;> omega
      exact ⟨hLbit, hRbit, Or.inl hL0⟩

private def bitonicCleanHalf : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => bitonicCleanPrefAux k k ++ bitonicFinalLayer (2 ^ k)

private theorem bitonicCleanPrefAux_range (t : Nat) : ∀ s, s ≤ t →
    ∀ g ∈ bitonicCleanPrefAux t s, g.1 < 2 ^ (t + 1) ∧ g.2 < 2 ^ (t + 1)
  | 0, _, _, h => by cases h
  | s + 1, hs, g, hg => by
      rcases List.mem_append.mp hg with h1 | h2
      · rcases bitonicBlockLayer_mem (2 ^ (s + 1)) (2 ^ (t - (s + 1))) 0 g h1 with ⟨q, j, hq, hj, rfl⟩
        have hmul : 2 ^ (t - (s + 1)) * (2 * 2 ^ (s + 1)) = 2 ^ (t + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, ← Nat.pow_add,
              Nat.sub_add_cancel (by omega), Nat.pow_succ, Nat.mul_comm]
        have hq1 : (q + 1) * (2 * 2 ^ (s + 1)) ≤ 2 ^ (t + 1) := by
          rw [← hmul]; exact Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hq1
        simp only; omega
      · exact bitonicCleanPrefAux_range t s (by omega) g h2

private theorem bitonicCleanPrefAux_split (k : Nat) : ∀ s, s ≤ k → ∀ v : Nat → Bool,
    applyCEs (bitonicCleanPrefAux (k + 1) s ++ bitonicFinalLayer (2 ^ (k + 1))) v =
      applyCEs ((bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k)) ++
        shiftNet (2 ^ (k + 1)) (bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k))) v
  | 0, _, v => by
      simp only [bitonicCleanPrefAux, List.nil_append, bitonicFinalLayer]
      have hsp := bitonicBlockLayer_split 1 (2 ^ k) (2 ^ k) 0
      rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega,
          Nat.zero_add, show 2 ^ k * (2 * 1) = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_one]] at hsp
      have hsh := bitonicBlockLayer_shift 1 (2 ^ k) 0 (2 ^ (k + 1))
      rw [Nat.zero_add] at hsh
      rw [hsp, ← hsh]
  | s + 1, hsk, v => by
      simp only [bitonicCleanPrefAux, List.append_assoc]
      have hpow_sub : 2 ^ (k + 1 - (s + 1)) = 2 ^ (k - (s + 1)) + 2 ^ (k - (s + 1)) := by
        have : k + 1 - (s + 1) = (k - (s + 1)) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have hlayer_sp : bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k + 1 - (s + 1))) 0 =
          bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0 ++
          shiftNet (2 ^ (k + 1)) (bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0) := by
        have hsh := bitonicBlockLayer_shift (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0 (2 ^ (k + 1))
        rw [Nat.zero_add] at hsh
        have hmul : 2 ^ (k - (s + 1)) * (2 * 2 ^ (s + 1)) = 2 ^ (k + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, ← Nat.pow_add,
              Nat.sub_add_cancel (by omega), Nat.pow_succ, Nat.mul_comm]
        rw [hpow_sub, bitonicBlockLayer_split, Nat.zero_add, hmul, ← hsh]
      rw [hlayer_sp, applyCEs_append, applyCEs_append,
          ← applyCEs_append (bitonicCleanPrefAux (k + 1) s),
          bitonicCleanPrefAux_split k s (by omega)]
      have hinL : ∀ g ∈ bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k),
          g.1 < 2 ^ (k + 1) ∧ g.2 < 2 ^ (k + 1) := by
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact bitonicCleanPrefAux_range k s (by omega) g h1
        · rcases bitonicBlockLayer_mem 1 (2 ^ k) 0 g h2 with ⟨q, j, hq, hj, rfl⟩
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          simp only; omega
      have hcomm := applyCEs_comm_disjoint
        (A := shiftNet (2 ^ (k + 1)) (bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0))
        (B := bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k))
        (fun g hg h hh => by
          rcases List.mem_map.mp hg with ⟨g0, _, rfl⟩
          have ⟨h1, h2⟩ := hinL h hh
          simp only; omega)
      have hsh_app : shiftNet (2 ^ (k + 1))
          (bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0 ++
            (bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k))) =
          shiftNet (2 ^ (k + 1)) (bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0) ++
          shiftNet (2 ^ (k + 1)) (bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k)) :=
        List.map_append ..
      let L0 := bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (k - (s + 1))) 0
      let M0 := bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k)
      rw [applyCEs_append]
      change applyCEs (shiftNet (2 ^ (k + 1)) M0) (applyCEs M0 (applyCEs (L0 ++ shiftNet (2 ^ (k + 1)) L0) v)) =
        applyCEs (L0 ++ (bitonicCleanPrefAux k s ++ (bitonicFinalLayer (2 ^ k) ++
          shiftNet (2 ^ (k + 1)) (L0 ++ (bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k)))))) v
      calc
        applyCEs (shiftNet (2 ^ (k + 1)) M0) (applyCEs M0 (applyCEs (L0 ++ shiftNet (2 ^ (k + 1)) L0) v))
            = applyCEs (shiftNet (2 ^ (k + 1)) M0)
                (applyCEs (shiftNet (2 ^ (k + 1)) L0 ++ M0) (applyCEs L0 v)) := by
              simp only [M0, applyCEs_append]
        _ = applyCEs (shiftNet (2 ^ (k + 1)) M0)
                (applyCEs (M0 ++ shiftNet (2 ^ (k + 1)) L0) (applyCEs L0 v)) := by
              rw [hcomm (applyCEs L0 v)]
        _ = applyCEs (L0 ++ (bitonicCleanPrefAux k s ++ (bitonicFinalLayer (2 ^ k) ++
              shiftNet (2 ^ (k + 1)) (L0 ++ (bitonicCleanPrefAux k s ++ bitonicFinalLayer (2 ^ k)))))) v := by
              rw [hsh_app]
              simp only [L0, M0, applyCEs_append]

private theorem bitonicCleanHalf_range : ∀ k : Nat, InRange (2 ^ k) (bitonicCleanHalf k)
  | 0, _, h => by cases h
  | k + 1, g, hg => by
      rcases List.mem_append.mp hg with h1 | h2
      · exact bitonicCleanPrefAux_range k k (Nat.le_refl k) g h1
      · rcases bitonicBlockLayer_mem 1 (2 ^ k) 0 g h2 with ⟨q, j, hq, hj, rfl⟩
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        simp only; omega

private theorem bitonicCleanHalf_sorts : ∀ k : Nat, ∀ v : Nat → Bool,
    IsBitonic (2 ^ k) v →
    ∀ r < 2 ^ k,
      applyCEs (bitonicCleanHalf k) v r = decide (countZerosRange 0 (2 ^ k) v ≤ r)
  | 0, v, _, r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [bitonicCleanHalf, applyCEs, countZerosRange, sumFin, Nat.zero_add]
      cases v 0 <;> rfl
  | 1, v, _, r, hr => by
      have h01 : r = 0 ∨ r = 1 := by omega
      simp only [bitonicCleanHalf, bitonicCleanPrefAux, List.nil_append, bitonicFinalLayer,
        Nat.pow_zero, bitonicBlockLayer, List.range_one, List.map_cons, List.map_nil,
        List.append_nil, applyCEs, countZerosRange, sumFin, Nat.zero_add]
      rcases h01 with rfl | rfl <;> cases h0 : v 0 <;> cases h1 : v 1 <;>
        simp [applyCE, h0, h1]
  | k + 2, v, hb, r, hr => by
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsplit_eq : applyCEs (bitonicCleanHalf (k + 2)) v =
          applyCEs (bitonicCleanHalf (k + 1) ++ shiftNet (2 ^ (k + 1)) (bitonicCleanHalf (k + 1)))
            (applyCEs (bitonicBlockLayer (2 ^ (k + 1)) 1 0) v) := by
        simp only [bitonicCleanHalf, bitonicCleanPrefAux, Nat.sub_self, Nat.pow_zero,
          List.append_assoc, applyCEs_append]
        rw [← applyCEs_append (bitonicCleanPrefAux (k + 1) k)]
        simpa only [applyCEs_append] using bitonicCleanPrefAux_split k k (Nat.le_refl k)
          (applyCEs (bitonicBlockLayer (2 ^ (k + 1)) 1 0) v)
      rw [hsplit_eq]
      let u := applyCEs (bitonicBlockLayer (2 ^ (k + 1)) 1 0) v
      have ⟨hLbit, hRbit, hsep⟩ := bitonicHalfClean_step (2 ^ (k + 1)) v (hpow ▸ hb)
      have hclean_rng : InRange (2 ^ (k + 2)) (bitonicBlockLayer (2 ^ (k + 1)) 1 0) := by
        intro g hg
        rcases bitonicBlockLayer_mem (2 ^ (k + 1)) 1 0 g hg with ⟨q, j, hq, hj, rfl⟩
        have hq0 : q = 0 := by omega
        subst hq0; simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add]; omega
      have htot : countZerosRange 0 (2 ^ (k + 2)) u = countZerosRange 0 (2 ^ (k + 2)) v :=
        countZerosRange_applyCEs hclean_rng v
      have htot_sp : countZerosRange 0 (2 ^ (k + 2)) u =
          countZerosRange 0 (2 ^ (k + 1)) u + countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u := by
        have := countZerosRange_add 0 (2 ^ (k + 1)) (2 ^ (k + 1)) u
        rw [Nat.zero_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) by omega] at this
        exact this
      have hLrng := bitonicCleanHalf_range (k + 1)
      rw [applyCEs_append]
      by_cases hrL : r < 2 ^ (k + 1)
      · rw [applyCEs_outside (fun g hg => by
          rcases List.mem_map.mp hg with ⟨g0, _, rfl⟩; simp only; omega)]
        rw [bitonicCleanHalf_sorts (k + 1) u hLbit r hrL]
        rcases hsep with hL0 | hR1
        · have hzL : countZerosRange 0 (2 ^ (k + 1)) u = 2 ^ (k + 1) := by
            rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
              simp only [Nat.zero_add, u, hL0 i hi, Bool.false_eq_true, ↓reduceIte],
                HalverCore.sumFin_const, Nat.mul_one]
          simp only [decide_eq_decide]; omega
        · have hzR : countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u = 0 := by
            rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
              simp only [u, hR1 i hi, ↓reduceIte]]
            exact HalverCore.sumFin_zero _
          simp only [decide_eq_decide]; omega
      · let r' := r - 2 ^ (k + 1)
        have hr' : r' < 2 ^ (k + 1) := by omega
        have hr_eq : r = r' + 2 ^ (k + 1) := by omega
        rw [hr_eq, applyCEs_eq_halver, shiftNet_eq_halver, HalverCore.applyCEs_shift, ← applyCEs_eq_halver]
        have hfun : (fun i => applyCEs (bitonicCleanHalf (k + 1)) u (i + 2 ^ (k + 1))) =
            (fun i => u (2 ^ (k + 1) + i)) := by
          funext i
          rw [applyCEs_outside (fun g hg => by have := hLrng g hg; omega), Nat.add_comm]
        rw [hfun, bitonicCleanHalf_sorts (k + 1) (fun i => u (2 ^ (k + 1) + i)) hRbit r' hr']
        have hzR_eq : countZerosRange 0 (2 ^ (k + 1)) (fun i => u (2 ^ (k + 1) + i)) =
            countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u := by
          rw [countZerosRange_eq_halver, countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
          apply HalverCore.sumFin_congr; intro i _; simp only [Nat.zero_add]
        rw [hzR_eq]
        rcases hsep with hL0 | hR1
        · have hzL : countZerosRange 0 (2 ^ (k + 1)) u = 2 ^ (k + 1) := by
            rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
              simp only [Nat.zero_add, u, hL0 i hi, Bool.false_eq_true, ↓reduceIte],
                HalverCore.sumFin_const, Nat.mul_one]
          simp only [decide_eq_decide]; omega
        · have hzR : countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u = 0 := by
            rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
            rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
              simp only [u, hR1 i hi, ↓reduceIte]]
            exact HalverCore.sumFin_zero _
          have hzL_le := countZerosRange_le 0 (2 ^ (k + 1)) u
          simp only [decide_eq_decide]; omega

private theorem applyCEs_foldedLayer (M : Nat) (v : Nat → Bool) :
    ∀ i < M,
      applyCEs (foldedLayer M) v i = (v i && v (2 * M - 1 - i)) ∧
      applyCEs (foldedLayer M) v (2 * M - 1 - i) = (v i || v (2 * M - 1 - i)) := by
  have hdisj : ∀ n s, n + s ≤ M →
      DisjointLayer ((List.range n).map fun j => (s + j, 2 * M - 1 - (s + j))) := by
    intro n
    induction n with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro s hns
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨by omega, fun h hh => ?_, ?_⟩
      · rcases List.mem_map.mp hh with ⟨j, hj, rfl⟩
        have := List.mem_range.mp hj; dsimp only [Function.comp_def]; omega
      · have := ih (s + 1) (by omega)
        simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using this
  have hd : DisjointLayer (foldedLayer M) := by
    simpa only [foldedLayer, Nat.zero_add] using hdisj M 0 (by omega)
  intro i hi
  have hmem : (i, 2 * M - 1 - i) ∈ foldedLayer M :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  exact ⟨applyCEs_disjoint_lo hd hmem v, applyCEs_disjoint_hi hd hmem v⟩

private theorem foldedLayer_mergeInput_bitonic (M zA zB : Nat) (hzA : zA ≤ M) (hzB : zB ≤ M) :
    let u := applyCEs (foldedLayer M) (mergeInput M M zA zB)
    IsBitonic M u ∧
    IsBitonic M (fun i => u (M + i)) ∧
    ((∀ i < M, u (M + i) = true) ∨ (∀ i < M, u i = false)) ∧
    countZerosRange 0 (2 * M) u = zA + zB := by
  dsimp only
  let v := mergeInput M M zA zB
  let u := applyCEs (foldedLayer M) v
  change IsBitonic M u ∧ IsBitonic M (fun i => u (M + i)) ∧
    ((∀ i < M, u (M + i) = true) ∨ (∀ i < M, u i = false)) ∧
    countZerosRange 0 (2 * M) u = zA + zB
  have hfold : ∀ i < M, u i = (v i && v (2 * M - 1 - i)) ∧ u (2 * M - 1 - i) = (v i || v (2 * M - 1 - i)) :=
    applyCEs_foldedLayer M v
  have hrng : InRange (2 * M) (foldedLayer M) := fun g hg => by
    rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi; simp only; omega
  have htot : countZerosRange 0 (2 * M) u = zA + zB := by
    rw [countZerosRange_applyCEs hrng v]
    have hsp := countZerosRange_add 0 M M v
    rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp
    have hL : countZerosRange 0 M v = zA := by
      have h1 : countZerosRange 0 M v = countZerosRange 0 M (fun w => decide (0 + zA ≤ w)) :=
        countZerosRange_congr fun i hi => by simp [v, mergeInput, hi]
      rw [h1, countZerosRange_threshold 0 M zA hzA]
    have hR : countZerosRange M M v = zB := by
      have h1 : countZerosRange M M v = countZerosRange M M (fun w => decide (M + zB ≤ w)) :=
        countZerosRange_congr fun i _ => by simp [v, mergeInput, show ¬ M + i < M by omega]
      rw [h1, countZerosRange_threshold M M zB hzB]
    omega
  by_cases hsum : zA + zB ≤ M
  · have hR1 : ∀ j < M, u (M + j) = true := by
      intro j hj
      let i := M - 1 - j
      have hi : i < M := by omega
      have hidx : 2 * M - 1 - i = M + j := by omega
      rw [← hidx, (hfold i hi).2]
      dsimp only [v, mergeInput]
      simp only [hi, hidx, show ¬ M + j < M by omega, ↓reduceIte]
      by_cases h1 : zA ≤ i
      · simp [h1]
      · have h2 : M + zB ≤ M + j := by omega
        simp [h2]
    have hRbit : IsBitonic M (fun j => u (M + j)) :=
      Or.inl ⟨0, M, Nat.zero_le M, Nat.le_refl M, fun j hj => by dsimp only; rw [hR1 j hj]; simp [hj]⟩
    have hLbit : IsBitonic M u := by
      refine Or.inl ⟨zA, M - zB, by omega, by omega, fun i hi => ?_⟩
      rw [(hfold i hi).1]
      dsimp only [v, mergeInput]
      simp only [hi, show ¬ 2 * M - 1 - i < M by omega, ↓reduceIte]
      by_cases h1 : zA ≤ i <;> by_cases h2 : M + zB ≤ 2 * M - 1 - i <;> simp [h1, h2] <;> omega
    exact ⟨hLbit, hRbit, Or.inl hR1, htot⟩
  · have hL0 : ∀ i < M, u i = false := by
      intro i hi
      rw [(hfold i hi).1]
      dsimp only [v, mergeInput]
      simp only [hi, show ¬ 2 * M - 1 - i < M by omega, ↓reduceIte]
      by_cases h1 : zA ≤ i
      · have h2 : ¬ M + zB ≤ 2 * M - 1 - i := by omega
        simp [h1, h2]
      · simp [h1]
    have hLbit : IsBitonic M u :=
      Or.inl ⟨0, 0, Nat.le_refl 0, Nat.zero_le M, fun i hi => by rw [hL0 i hi]; simp⟩
    have hRbit : IsBitonic M (fun j => u (M + j)) := by
      refine Or.inr ⟨M - zA, zB, by omega, hzB, fun j hj => ?_⟩
      let i := M - 1 - j
      have hi : i < M := by omega
      have hidx : 2 * M - 1 - i = M + j := by omega
      dsimp only
      rw [← hidx, (hfold i hi).2]
      dsimp only [v, mergeInput]
      simp only [hi, hidx, show ¬ M + j < M by omega, ↓reduceIte]
      by_cases h1 : zA ≤ i <;> by_cases h2 : M + zB ≤ M + j <;> simp [h1, h2] <;> omega
    exact ⟨hLbit, hRbit, Or.inr hL0, htot⟩

private theorem bitonicCleanPrefAux_length (t : Nat) : ∀ s, s ≤ t →
    (bitonicCleanPrefAux t s).length = s * 2 ^ t
  | 0, _ => by simp [bitonicCleanPrefAux]
  | s + 1, hs => by
      simp only [bitonicCleanPrefAux, List.length_append, bitonicBlockLayer_length,
        bitonicCleanPrefAux_length t s (by omega)]
      have hpow : 2 ^ (t - (s + 1)) * 2 ^ (s + 1) = 2 ^ t := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hs]
      rw [hpow, Nat.add_mul, Nat.one_mul]
      omega

private theorem bitonicMergeTemplate_length : ∀ t : Nat,
    (bitonicMergeTemplate t).length = (t + 1) * 2 ^ t
  | 0 => rfl
  | k + 1 => by
      simp only [bitonicMergeTemplate, bitonicMergePref, foldedLayer, bitonicFinalLayer,
        List.length_append, List.length_map, List.length_range, bitonicBlockLayer_length,
        Nat.add_sub_cancel, bitonicCleanPrefAux_length (k + 1) k (by omega), Nat.mul_one]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

private theorem bitonicMergeTemplate_isMergeNet (t : Nat) (ht : 1 ≤ t) :
    IsMergeNet (2 ^ t) (2 ^ t) (bitonicMergeTemplate t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [bitonicMergeTemplate, bitonicMergePref, foldedLayer, bitonicFinalLayer,
      Nat.add_sub_cancel, List.mem_append, List.mem_map, List.mem_range] at hg
    rcases hg with (⟨i, hi, rfl⟩ | h2) | h3
    · simp only; omega
    · have := bitonicCleanPrefAux_range (k + 1) k (by omega) g h2
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      omega
    · rcases bitonicBlockLayer_mem 1 (2 ^ (k + 1)) 0 g h3 with ⟨q, j, hq, hj, rfl⟩
      simp only; omega
  · intro zA zB hzA hzB r hr
    simp only [bitonicMergeTemplate, bitonicMergePref, Nat.add_sub_cancel,
      List.append_assoc, applyCEs_append]
    let u := applyCEs (foldedLayer (2 ^ (k + 1))) (mergeInput (2 ^ (k + 1)) (2 ^ (k + 1)) zA zB)
    have ⟨hLbit, hRbit, hsep, htot0⟩ := foldedLayer_mergeInput_bitonic (2 ^ (k + 1)) zA zB hzA hzB
    have htot : countZerosRange 0 (2 * 2 ^ (k + 1)) u = zA + zB := htot0
    change applyCEs (bitonicFinalLayer (2 ^ (k + 1)))
      (applyCEs (bitonicCleanPrefAux (k + 1) k) u) r = decide (zA + zB ≤ r)
    rw [← applyCEs_append, bitonicCleanPrefAux_split k k (Nat.le_refl k) u]
    change applyCEs (bitonicCleanHalf (k + 1) ++ shiftNet (2 ^ (k + 1)) (bitonicCleanHalf (k + 1))) u r = _
    rw [applyCEs_append]
    have hLrng := bitonicCleanHalf_range (k + 1)
    have htot_sp : countZerosRange 0 (2 * 2 ^ (k + 1)) u =
        countZerosRange 0 (2 ^ (k + 1)) u + countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u := by
      have := countZerosRange_add 0 (2 ^ (k + 1)) (2 ^ (k + 1)) u
      rw [Nat.zero_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 * 2 ^ (k + 1) by omega] at this
      exact this
    by_cases hrL : r < 2 ^ (k + 1)
    · rw [applyCEs_outside (fun g hg => by
        rcases List.mem_map.mp hg with ⟨g0, _, rfl⟩; simp only; omega)]
      rw [bitonicCleanHalf_sorts (k + 1) u hLbit r hrL]
      rcases hsep with hR1 | hL0
      · have hzR : countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u = 0 := by
          rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
          rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
            simp only [u, hR1 i hi, ↓reduceIte]]
          exact HalverCore.sumFin_zero _
        simp only [decide_eq_decide]; omega
      · have hzL : countZerosRange 0 (2 ^ (k + 1)) u = 2 ^ (k + 1) := by
          rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
          rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
            simp only [Nat.zero_add, u, hL0 i hi, Bool.false_eq_true, ↓reduceIte],
              HalverCore.sumFin_const, Nat.mul_one]
        simp only [decide_eq_decide]; omega
    · let r' := r - 2 ^ (k + 1)
      have hr' : r' < 2 ^ (k + 1) := by omega
      have hr_eq : r = r' + 2 ^ (k + 1) := by omega
      rw [hr_eq, applyCEs_eq_halver, shiftNet_eq_halver, HalverCore.applyCEs_shift, ← applyCEs_eq_halver]
      have hfun : (fun i => applyCEs (bitonicCleanHalf (k + 1)) u (i + 2 ^ (k + 1))) =
          (fun i => u (2 ^ (k + 1) + i)) := by
        funext i
        rw [applyCEs_outside (fun g hg => by have := hLrng g hg; omega), Nat.add_comm]
      rw [hfun, bitonicCleanHalf_sorts (k + 1) (fun i => u (2 ^ (k + 1) + i)) hRbit r' hr']
      have hzR_eq : countZerosRange 0 (2 ^ (k + 1)) (fun i => u (2 ^ (k + 1) + i)) =
          countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u := by
        rw [countZerosRange_eq_halver, countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
        apply HalverCore.sumFin_congr; intro i _; simp only [Nat.zero_add]
      rw [hzR_eq]
      rcases hsep with hR1 | hL0
      · have hzR : countZerosRange (2 ^ (k + 1)) (2 ^ (k + 1)) u = 0 := by
          rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
          rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i hi => by
            simp only [u, hR1 i hi, ↓reduceIte]]
          exact HalverCore.sumFin_zero _
        have hzL_le := countZerosRange_le 0 (2 ^ (k + 1)) u
        simp only [decide_eq_decide]; omega
      · have hzL : countZerosRange 0 (2 ^ (k + 1)) u = 2 ^ (k + 1) := by
          rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
          rw [HalverCore.sumFin_congr (g := fun _ => 1) fun i hi => by
            simp only [Nat.zero_add, u, hL0 i hi, Bool.false_eq_true, ↓reduceIte],
              HalverCore.sumFin_const, Nat.mul_one]
        simp only [decide_eq_decide]; omega

private def AllOtherTrue (st : TwoTokenState) : Prop :=
  ∀ w, w ≠ st.posA → w ≠ st.posB → st.base w = true

private theorem allOtherTrue_noop_step {u v : Nat} {st : TwoTokenState}
    (huv : u < v) (hA : st.posA = 0) (hall : AllOtherTrue st)
    (huB : u ≠ st.posB) (hvB : v ≠ st.posB) :
    ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA)) ∧
    (stepTwoToken u v st).posA = 0 ∧
    (stepTwoToken u v st).posB = st.posB ∧
    AllOtherTrue (stepTwoToken u v st) := by
  have hvA : v ≠ st.posA := by omega
  have hnc : ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA)) := by
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hvB h2
    · exact huB h1
  refine ⟨hnc, ?_⟩
  unfold stepTwoToken
  by_cases c1 : u = st.posA
  · have hbv : st.base v = true := hall v hvA hvB
    rw [ite_t c1, hbv, ite_f (by decide)]
    exact ⟨hA, rfl, hall⟩
  · rw [ite_f c1, ite_f hvA, ite_f huB, ite_f hvB]
    refine ⟨hA, rfl, fun w hwA hwB => ?_⟩
    dsimp only [applyCE]
    have hbu : st.base u = true := hall u c1 huB
    have hbv : st.base v = true := hall v hvA hvB
    by_cases h1 : w = u
    · subst h1; simp [hbu, hbv]
    · by_cases h2 : w = v
      · subst h2; simp [h1, hbu, hbv]
      · simp [h1, h2, hall w (by omega) hwB]

private theorem allOtherTrue_layer_noop :
    ∀ (L : List (Nat × Nat)) (st : TwoTokenState),
      st.posA = 0 → AllOtherTrue st →
      (∀ g ∈ L, g.1 < g.2 ∧ g.1 ≠ st.posB ∧ g.2 ≠ st.posB) →
      NoTokenCollision L st ∧
      (runTwoToken L st).posA = 0 ∧
      (runTwoToken L st).posB = st.posB ∧
      AllOtherTrue (runTwoToken L st)
  | [], st, hA, hall, _ => ⟨trivial, hA, rfl, hall⟩
  | (u, v) :: rest, st, hA, hall, hL => by
      have ⟨huv, huB, hvB⟩ := hL (u, v) (List.mem_cons_self ..)
      have ⟨hnc, hA', hB', hall'⟩ := allOtherTrue_noop_step huv hA hall huB hvB
      have ⟨r1, r2, r3, r4⟩ := allOtherTrue_layer_noop rest (stepTwoToken u v st) hA' hall'
        (fun g hg => by rw [hB']; exact hL g (List.mem_cons_of_mem _ hg))
      exact ⟨⟨Nat.ne_of_lt huv, hnc, r1⟩, r2, r3.trans hB', r4⟩

private theorem bitonic_allOtherTrue_step (pB pB' : Nat) (hpB'pos : 0 < pB') (hpB' : pB' < pB) :
    ∀ (L : List (Nat × Nat)) (st : TwoTokenState),
      DisjointLayer L → (pB', pB) ∈ L →
      st.posA = 0 → st.posB = pB → AllOtherTrue st →
      NoTokenCollision L st ∧
      (runTwoToken L st).posA = 0 ∧
      (runTwoToken L st).posB = pB' ∧
      AllOtherTrue (runTwoToken L st)
  | [], _, _, h, _, _, _ => by cases h
  | (u, v) :: rest, st, ⟨huv, hsep, hrestD⟩, hmem, hA, hB, hall => by
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        have hnc : ¬ ((pB' = st.posA ∧ pB = st.posB) ∨ (pB' = st.posB ∧ pB = st.posA)) := by omega
        have hbu : st.base pB' = true := hall pB' (by omega) (by omega)
        have hstep_eq : stepTwoToken pB' pB st =
            { st with posB := pB', base := fun w => if w = pB then true else st.base w } := by
          unfold stepTwoToken
          rw [ite_f (show pB' ≠ st.posA by omega), ite_f (show pB ≠ st.posA by omega),
              ite_f (show pB' ≠ st.posB by omega), ite_t hB.symm, ite_t hbu]
        have hstepA : (stepTwoToken pB' pB st).posA = 0 := by rw [hstep_eq]; exact hA
        have hstepB : (stepTwoToken pB' pB st).posB = pB' := by rw [hstep_eq]
        have hstepAll : AllOtherTrue (stepTwoToken pB' pB st) := by
          intro w hwA hwB
          rw [hstep_eq] at hwA hwB ⊢
          dsimp only at hwA hwB ⊢
          by_cases hwp : w = pB
          · simp [hwp]
          · simp [hwp, hall w (by omega) (by omega)]
        have ⟨r1, r2, r3, r4⟩ := allOtherTrue_layer_noop rest (stepTwoToken pB' pB st)
          hstepA hstepAll (fun g hg => by
            rw [hstepB]
            exact ⟨disjointLayer_lt hrestD g hg, Ne.symm (hsep g hg).1, Ne.symm (hsep g hg).2.1⟩)
        exact ⟨⟨Nat.ne_of_lt huv, hnc, r1⟩, r2, r3.trans hstepB, r4⟩
      · have hd := hsep (pB', pB) htail
        have huB : u ≠ st.posB := fun h => hd.2.1 (h.trans hB)
        have hvB : v ≠ st.posB := fun h => hd.2.2.2 (h.trans hB)
        have ⟨hnc, hA', hB', hall'⟩ := allOtherTrue_noop_step huv hA hall huB hvB
        have ⟨r1, r2, r3, r4⟩ := bitonic_allOtherTrue_step pB pB' hpB'pos hpB' rest
          (stepTwoToken u v st) hrestD htail hA' (hB'.trans hB) hall'
        exact ⟨⟨Nat.ne_of_lt huv, hnc, r1⟩, r2, r3, r4⟩

private theorem disjointLayer_foldedLayer (M : Nat) : DisjointLayer (foldedLayer M) := by
  have hdisj : ∀ n s, n + s ≤ M →
      DisjointLayer ((List.range n).map fun j => (s + j, 2 * M - 1 - (s + j))) := by
    intro n
    induction n with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro s hns
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨by omega, fun h hh => ?_, ?_⟩
      · rcases List.mem_map.mp hh with ⟨j, hj, rfl⟩
        have := List.mem_range.mp hj; dsimp only [Function.comp_def]; omega
      · have := ih (s + 1) (by omega)
        simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using this
  simpa only [foldedLayer, Nat.zero_add] using hdisj M 0 (by omega)

private theorem noTokenCollision_bitonicCleanPrefAux (t : Nat) :
    ∀ s, s < t → ∀ st : TwoTokenState,
      st.posA = 0 → st.posB = 2 ^ (s + 1) - 1 → AllOtherTrue st →
      NoTokenCollision (bitonicCleanPrefAux t s) st := by
  intro s
  induction s with
  | zero => intro _ _ _ _ _; trivial
  | succ s ih =>
    intro hst st hA hB hall
    simp only [bitonicCleanPrefAux]
    have hpow_ge : 2 ≤ 2 ^ (s + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow_next : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hblocks_pos : 1 ≤ 2 ^ (t - (s + 1)) := Nat.one_le_pow _ 2 (by omega)
    have hmem : (2 ^ (s + 1) - 1, 2 ^ (s + 2) - 1) ∈
        bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (t - (s + 1))) 0 := by
      obtain ⟨nb, hnb⟩ : ∃ nb, 2 ^ (t - (s + 1)) = nb + 1 := ⟨2 ^ (t - (s + 1)) - 1, by omega⟩
      rw [hnb, bitonicBlockLayer]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨2 ^ (s + 1) - 1, List.mem_range.mpr (by omega), ?_⟩
      ext <;> dsimp only <;> omega
    have hdisj := disjointLayer_bitonicBlockLayer (2 ^ (s + 1)) (by omega) (2 ^ (t - (s + 1))) 0
    have ⟨hnc1, hA1, hB1, hall1⟩ := bitonic_allOtherTrue_step (2 ^ (s + 2) - 1) (2 ^ (s + 1) - 1)
      (by omega) (by omega) _ st hdisj hmem hA hB hall
    exact noTokenCollision_append _ _ st hnc1 (ih (by omega) _ hA1 hB1 hall1)

private theorem noTokenCollision_bitonicMergePref (t : Nat) (ht : 1 ≤ t) :
    NoTokenCollision (bitonicMergePref t) (initTwoToken (2 ^ t) 0 0) := by
  unfold bitonicMergePref
  have hpow2 : 2 ≤ 2 ^ t := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    omega
  have hall0 : AllOtherTrue (initTwoToken (2 ^ t) 0 0) := by
    intro w hwA hwB
    dsimp only [initTwoToken] at hwA hwB ⊢
    by_cases hw : w < 2 ^ t
    · simp only [hw, ↓reduceIte, decide_eq_true_iff]; omega
    · simp only [hw, ↓reduceIte, decide_eq_true_iff]; omega
  have hmem_fold : (2 ^ t - 1, 2 ^ t) ∈ foldedLayer (2 ^ t) := by
    apply List.mem_map.mpr
    refine ⟨2 ^ t - 1, List.mem_range.mpr (by omega), ?_⟩
    ext <;> dsimp only <;> omega
  have ⟨hnc1, hA1, hB1, hall1⟩ := bitonic_allOtherTrue_step (2 ^ t) (2 ^ t - 1)
    (by omega) (by omega) _ (initTwoToken (2 ^ t) 0 0)
    (disjointLayer_foldedLayer (2 ^ t)) hmem_fold rfl (by simp [initTwoToken]) hall0
  apply noTokenCollision_append _ _ _ hnc1
  have hsub : t - 1 + 1 = t := by omega
  exact noTokenCollision_bitonicCleanPrefAux t (t - 1) (by omega) _ hA1 (by rwa [hsub]) hall1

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
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hcomb : templateOf L_pref ++ templateOf L_final = bitonicMergeTemplate (k + 1) := by
    rw [hprefT, hfinT]; rfl
  have hmerge : IsMergeNet (2 ^ (k + 1)) (2 ^ (k + 1)) (templateOf L_pref ++ templateOf L_final) := by
    rw [hcomb]; exact bitonicMergeTemplate_isMergeNet (k + 1) (by omega)
  have hdisj : DisjointLayer (templateOf L_final) := by
    rw [hfinT]; exact disjointLayer_bitonicBlockLayer 1 (Nat.le_refl 1) (2 ^ (k + 1)) 0
  have hnc : NoTokenCollision (templateOf L_pref) (initTwoToken (2 ^ (k + 1)) 0 0) := by
    rw [hprefT]; exact noTokenCollision_bitonicMergePref (k + 1) (by omega)
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by omega)
  have hlen : d_min * b * ((k + 1 + 1) * 2 ^ (k + 1)) ≤ (liftQuantileNet b (L_pref ++ L_final)).length := by
    rw [liftQuantileNet_length]
    have hlen_t : ((L_pref ++ L_final).map fun e => e.2.length).length = (k + 1 + 1) * 2 ^ (k + 1) := by
      rw [List.length_map, ← List.length_map (f := Prod.fst),
          show (L_pref ++ L_final).map Prod.fst = templateOf L_pref ++ templateOf L_final from List.map_append ..,
          hcomb, bitonicMergeTemplate_length]
    rw [← hlen_t]
    exact sumList_ge_const (d_min * b) _ fun x hx => by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact hminDeg e he
  rcases quantile_lift_finalLayer_unattenuated_barrier (2 ^ (k + 1)) b d 0 0 hb
      (by omega) (by omega) L_pref L_final hmerge hdisj hprefMF hfinBip hnc with
    ⟨v, hgA, hgB, hvz, h1, _, h0, hns⟩
  refine ⟨hlen, v, hgA, hgB, ?_, ?_, ?_, hns⟩
  · simpa only [Nat.zero_add, Nat.one_mul] using hvz
  · simpa only [Nat.add_zero, Nat.zero_mul] using h1
  · simpa only [Nat.zero_add, Nat.one_mul] using h0

/-! ### Part 4: Barrier Family 3 — Multi-Cycle `r`-Pass Oracle `REF-V` / Iterated V-Cycle Barriers & `QCONE-DP` -/

private theorem applyCE_right_zeros_le (M a b : Nat) (hab : a < b) (hb : b < 2 * M) (v : Nat → Bool) :
    countZerosRange M M (applyCE a b v) ≤ countZerosRange M M v ∧
    countZerosRange M M v ≤ countZerosRange M M (applyCE a b v) + if a < M ∧ M ≤ b then 1 else 0 := by
  by_cases ha : a < M
  · by_cases hbM : M ≤ b
    · simp only [ha, hbM, and_self, ↓reduceIte]
      have hupd : countZerosRange M M (applyCE a b v) + (if v b then 0 else 1) =
          countZerosRange M M v + (if (v a || v b) then 0 else 1) := by
        simp only [countZerosRange_eq_halver]
        unfold HalverCore.countZerosRange
        have hu := HalverCore.sumFin_update (n := M) (k := b - M) (by omega)
          (if (v a || v b) then 0 else 1) (fun i => if v (M + i) then 0 else 1)
        have heq : HalverCore.sumFin M (fun i => if applyCE a b v (M + i) then 0 else 1) =
            HalverCore.sumFin M (fun i => if i = b - M then (if (v a || v b) then 0 else 1)
              else if v (M + i) then 0 else 1) :=
          HalverCore.sumFin_congr fun i hi => by
            by_cases h : i = b - M
            · subst h
              simp only [↓reduceIte, applyCE, show M + (b - M) = b by omega,
                show b ≠ a by omega]
            · simp only [h, ↓reduceIte, applyCE, show M + i ≠ a by omega, show M + i ≠ b by omega]
        rw [heq, show M + (b - M) = b by omega] at *
        exact hu
      cases hva : v a <;> cases hvb : v b <;> simp [hva, hvb] at hupd <;> omega
    · simp only [ha, hbM, and_false, ↓reduceIte, Nat.add_zero]
      have heq : countZerosRange M M (applyCE a b v) = countZerosRange M M v :=
        countZerosRange_congr fun i _ => by
          simp only [applyCE, show M + i ≠ a by omega, show M + i ≠ b by omega, ↓reduceIte]
      omega
  · simp only [ha, false_and, ↓reduceIte, Nat.add_zero]
    have heq : countZerosRange M M (applyCE a b v) = countZerosRange M M v := by
      rw [countZerosRange_eq_halver, countZerosRange_eq_halver]
      have h1 : HalverCore.countOnesRange M M (applyCE a b v) = HalverCore.countOnesRange M M v :=
        HalverCore.countOnesRange_applyCE_inside (lo := M) (len := M) (a := a) (b := b)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ v
      have c1 := HalverCore.countOnes_add_countZeros M M (applyCE a b v)
      have c2 := HalverCore.countOnes_add_countZeros M M v
      omega
    omega

private theorem countZerosRange_applyCEs_right_le (M : Nat) :
    ∀ (net : List (Nat × Nat)), IsStandardNet (2 * M) net →
      ∀ v : Nat → Bool, countZerosRange M M (applyCEs net v) ≤ countZerosRange M M v
  | [], _, _ => Nat.le_refl _
  | (a, b) :: rest, hstd, v => by
      have ⟨hab, hb⟩ := hstd (a, b) (List.mem_cons_self ..)
      have h1 := (applyCE_right_zeros_le M a b hab hb v).1
      have h2 := countZerosRange_applyCEs_right_le M rest
        (fun g hg => hstd g (List.mem_cons_of_mem _ hg)) (applyCE a b v)
      exact Nat.le_trans h2 h1

/-- **BARRIER FAMILY 3A (Cross-Cut Gate Count Bounds Inter-Cycle Right-Zero Loss):**
    Every standard comparator network `W` on `2 * M` wires loses at most `crossCutGateCount M W`
    zeros from the right half `R = [M, 2 * M)` on every input. -/
theorem hasRightZeroLossLe_of_crossCutGateCount (M : Nat) (W : List (Nat × Nat))
    (hstd : IsStandardNet (2 * M) W) :
    HasRightZeroLossLe M (crossCutGateCount M W) W := by
  induction W with
  | nil => intro u; simp [crossCutGateCount, applyCEs]
  | cons g rest ih =>
    intro u
    rcases g with ⟨a, b⟩
    have ⟨hab, hb⟩ := hstd (a, b) (List.mem_cons_self ..)
    have hrest := ih (fun h hh => hstd h (List.mem_cons_of_mem _ hh)) (applyCE a b u)
    have hstep := (applyCE_right_zeros_le M a b hab hb u).2
    simp only [crossCutGateCount, List.filter_cons, applyCEs]
    by_cases hc : a < M ∧ M ≤ b
    · rw [ite_t hc] at hstep
      simp only [decide_eq_true hc, ↓reduceIte, List.length_cons]
      unfold crossCutGateCount at hrest
      omega
    · rw [ite_f hc, Nat.add_zero] at hstep
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      unfold crossCutGateCount at hrest
      omega

/-- **BARRIER FAMILY 3B (Right Hot-Fringe Bounds Inter-Cycle Right-Zero Loss):**
    Any narrow-pipe inter-cycle bridge `pre ++ cross ++ post` whose cross-block phase touches
    `R = [M, 2 * M)` only inside a fringe `F_B` of size `≤ c` satisfies `HasRightZeroLossLe M c`. -/
theorem hasRightZeroLossLe_of_touchesRightOnlyIn (M c : Nat) (F_B : Nat → Bool)
    (pre cross post : List (Nat × Nat))
    (hpre : IsBlockLocal M pre) (hpost : IsBlockLocal M post)
    (hcross : TouchesRightOnlyIn M F_B cross) (hcard : maskCard M F_B ≤ c) :
    HasRightZeroLossLe M c (pre ++ cross ++ post) := fun u =>
  (hotFringe_rightFringe_saturation_barrier M c F_B pre cross post hpre hpost hcross hcard u).2.2.1

private theorem oracleHalfSort_counts (M : Nat) (u : Nat → Bool) :
    countZerosRange 0 M (oracleHalfSort M u) = countZerosRange 0 M u ∧
    countZerosRange M M (oracleHalfSort M u) = countZerosRange M M u ∧
    countZerosRange 0 (2 * M) (oracleHalfSort M u) = countZerosRange 0 (2 * M) u := by
  have hzL_le := countZerosRange_le 0 M u
  have hzR_le := countZerosRange_le M M u
  have hL : countZerosRange 0 M (oracleHalfSort M u) = countZerosRange 0 M u := by
    have heq : countZerosRange 0 M (oracleHalfSort M u) =
        countZerosRange 0 M (fun w => decide (0 + countZerosRange 0 M u ≤ w)) :=
      countZerosRange_congr fun i hi => by
        simp only [oracleHalfSort, Nat.zero_add, hi, ↓reduceIte]
    rw [heq, countZerosRange_threshold 0 M _ hzL_le]
  have hR : countZerosRange M M (oracleHalfSort M u) = countZerosRange M M u := by
    have heq : countZerosRange M M (oracleHalfSort M u) =
        countZerosRange M M (fun w => decide (M + countZerosRange M M u ≤ w)) :=
      countZerosRange_congr fun i hi => by
        simp only [oracleHalfSort, show ¬ M + i < M by omega, show M + i < 2 * M by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, decide_eq_decide]
        omega
    rw [heq, countZerosRange_threshold M M _ hzR_le]
  have hsp1 := countZerosRange_add 0 M M (oracleHalfSort M u)
  have hsp2 := countZerosRange_add 0 M M u
  rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp1 hsp2
  exact ⟨hL, hR, by omega⟩

private theorem applyOracleVCycles_eq_bridges (M : Nat) :
    ∀ (c₁ : OracleVCycle) (cs : List OracleVCycle) (v : Nat → Bool),
      applyOracleVCycles M (c₁ :: cs) v =
        applyCEs ((c₁ :: cs).getLast (List.cons_ne_nil c₁ cs)).up
          (applyOracleBridges M (extractBridges (c₁ :: cs))
            (oracleHalfSort M (applyCEs c₁.down v)))
  | c₁, [], _ => rfl
  | c₁, c₂ :: rest, v => by
      rw [show applyOracleVCycles M (c₁ :: c₂ :: rest) v =
            applyOracleVCycles M (c₂ :: rest) (applyCEs c₁.up (oracleHalfSort M (applyCEs c₁.down v))) from rfl,
          applyOracleVCycles_eq_bridges M c₂ rest, ← applyCEs_append]
      rfl

/-! #### Private Multi-Stray Single-Stray-Dominated Final Lightcone & Pigeonhole Engine -/

private def SingleStrayVec (N zL p : Nat) (u : Nat → Bool) : Prop :=
  ∀ w < N, u w = decide (zL ≤ w ∧ w ≠ p)

private def findHiGate (p : Nat) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | g :: gs => if g.2 = p then some g else findHiGate p gs

private theorem findHiGate_some {p : Nat} :
    ∀ {L : List (Nat × Nat)} {g : Nat × Nat}, findHiGate p L = some g → g ∈ L ∧ g.2 = p
  | [], _, h => by cases h
  | x :: xs, g, h => by
      unfold findHiGate at h
      by_cases hx : x.2 = p
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨List.mem_cons_self .., hx⟩
      · simp only [hx, ↓reduceIte] at h
        have ⟨hm, h2⟩ := findHiGate_some h
        exact ⟨List.mem_cons_of_mem _ hm, h2⟩

private theorem findHiGate_none {p : Nat} :
    ∀ {L : List (Nat × Nat)}, findHiGate p L = none → ∀ a, (a, p) ∉ L
  | [], _, _, h => by cases h
  | x :: xs, h, a, hm => by
      unfold findHiGate at h
      by_cases hx : x.2 = p
      · simp only [hx, ↓reduceIte] at h; cases h
      · simp only [hx, ↓reduceIte] at h
        rcases List.mem_cons.mp hm with rfl | htail
        · exact hx rfl
        · exact findHiGate_none h a htail

private def stepStrayPos (L : List (Nat × Nat)) (zL p : Nat) : Nat :=
  match findHiGate p L with
  | some g => if zL ≤ g.1 then g.1 else p
  | none => p

private def runStrayPos : List (List (Nat × Nat)) → Nat → Nat → Nat
  | [], _, p => p
  | L :: Ls, zL, p => runStrayPos Ls zL (stepStrayPos L zL p)

private def stepStraySet (L : List (Nat × Nat)) (P : List Nat) : List Nat :=
  P.flatMap fun p =>
    match findHiGate p L with
    | some g => [g.1, p]
    | none => [p]

private def reachableStraySet : List (List (Nat × Nat)) → List Nat → List Nat
  | [], P => P
  | L :: Ls, P => reachableStraySet Ls (stepStraySet L P)

private theorem stepStrayPos_spec (N : Nat) (L : List (Nat × Nat))
    (hdisj : DisjointLayer L) (hbnd : ∀ g ∈ L, g.2 < N)
    (zL p : Nat) (hzp : zL ≤ p) (hpN : p < N) (u : Nat → Bool) (hu : SingleStrayVec N zL p u) :
    let p' := stepStrayPos L zL p
    zL ≤ p' ∧ p' ≤ p ∧ SingleStrayVec N zL p' (applyCEs L u) := by
  dsimp only [stepStrayPos]
  cases hfind : findHiGate p L with
  | some g =>
      have ⟨hgMem, hg2⟩ := findHiGate_some hfind
      have hglt : g.1 < p := hg2 ▸ disjointLayer_lt hdisj g hgMem
      have hgap : (g.1, p) ∈ L := by cases g; dsimp only at hg2; subst hg2; exact hgMem
      have hother : ∀ w < N, w ≠ g.1 → w ≠ p → applyCEs L u w = u w := by
        intro w hwN hwg1 hwp
        rcases disjointLayer_wire_cases L w with ⟨b, hb⟩ | ⟨a, ha⟩ | hnone
        · have hbne : b ≠ p := fun h => hwg1 (congrArg Prod.fst
            (disjointLayer_unique_touch hdisj hb hgap (Or.inr (Or.inr (Or.inr h)))))
          have hltb : w < b := disjointLayer_lt hdisj (w, b) hb
          have hbN : b < N := hbnd (w, b) hb
          rw [applyCEs_disjoint_lo hdisj hb, hu w hwN, hu b hbN]
          by_cases h1 : zL ≤ w
          · rw [decide_eq_true ⟨h1, hwp⟩, decide_eq_true ⟨by omega, hbne⟩]; rfl
          · rw [decide_eq_false (fun h => h1 h.1)]; rfl
        · have hlta : a < w := disjointLayer_lt hdisj (a, w) ha
          rw [applyCEs_disjoint_hi hdisj ha, hu a (Nat.lt_trans hlta hwN), hu w hwN]
          by_cases h1 : zL ≤ w
          · have hwTrue : decide (zL ≤ w ∧ w ≠ p) = true := decide_eq_true ⟨h1, hwp⟩
            rw [hwTrue, Bool.or_true]
          · have hwFalse : decide (zL ≤ w ∧ w ≠ p) = false := decide_eq_false fun h => h1 h.1
            have haFalse : decide (zL ≤ a ∧ a ≠ p) = false := decide_eq_false fun h => h1 (by omega)
            rw [haFalse, hwFalse]; rfl
        · exact applyCEs_outside hnone u
      by_cases hzg : zL ≤ g.1
      · dsimp only; rw [ite_t hzg]
        refine ⟨hzg, Nat.le_of_lt hglt, fun w hwN => ?_⟩
        by_cases hwg : w = g.1
        · subst w
          have hpf : decide (zL ≤ p ∧ p ≠ p) = false := decide_eq_false fun h => h.2 rfl
          have hgf : decide (zL ≤ g.1 ∧ g.1 ≠ g.1) = false := decide_eq_false fun h => h.2 rfl
          rw [applyCEs_disjoint_lo hdisj hgap, hu g.1 hwN, hu p hpN, hpf, hgf, Bool.and_false]
        · by_cases hwp : w = p
          · subst w
            have hgt : decide (zL ≤ g.1 ∧ g.1 ≠ p) = true := decide_eq_true ⟨hzg, Nat.ne_of_lt hglt⟩
            have hpt : decide (zL ≤ p ∧ p ≠ g.1) = true := decide_eq_true ⟨hzp, Nat.ne_of_gt hglt⟩
            rw [applyCEs_disjoint_hi hdisj hgap, hu g.1 (Nat.lt_trans hglt hpN), hu p hpN, hgt, hpt]; rfl
          · rw [hother w hwN hwg hwp, hu w hwN]
            simp only [decide_eq_decide]
            exact ⟨fun ⟨h1, _⟩ => ⟨h1, hwg⟩, fun ⟨h1, _⟩ => ⟨h1, hwp⟩⟩
      · simp only [hzg, ↓reduceIte]
        refine ⟨hzp, Nat.le_refl p, fun w hwN => ?_⟩
        by_cases hwg : w = g.1
        · subst w
          rw [applyCEs_disjoint_lo hdisj hgap, hu g.1 hwN, hu p hpN,
              decide_eq_false (fun h => hzg h.1)]; rfl
        · by_cases hwp : w = p
          · subst w
            rw [applyCEs_disjoint_hi hdisj hgap, hu g.1 (Nat.lt_trans hglt hpN), hu p hpN,
                decide_eq_false (fun h => hzg h.1), decide_eq_false (fun h => h.2 rfl)]; rfl
          · rw [hother w hwN hwg hwp, hu w hwN]
  | none =>
      have hnoHi : ∀ a, (a, p) ∉ L := findHiGate_none hfind
      refine ⟨hzp, Nat.le_refl p, fun w hwN => ?_⟩
      by_cases hwp : w = p
      · subst w
        rcases disjointLayer_wire_cases L p with ⟨b, hb⟩ | ⟨a, ha⟩ | hnone
        · rw [applyCEs_disjoint_lo hdisj hb, hu p hpN, decide_eq_false (fun h => h.2 rfl)]; rfl
        · exact absurd ha (hnoHi a)
        · rw [applyCEs_outside hnone u, hu p hpN]
      · rcases disjointLayer_wire_cases L w with ⟨b, hb⟩ | ⟨a, ha⟩ | hnone
        · have hbne : b ≠ p := fun h => hnoHi w (h ▸ hb)
          have hltb : w < b := disjointLayer_lt hdisj (w, b) hb
          rw [applyCEs_disjoint_lo hdisj hb, hu w hwN, hu b (hbnd (w, b) hb)]
          by_cases h1 : zL ≤ w
          · rw [decide_eq_true ⟨h1, hwp⟩, decide_eq_true ⟨by omega, hbne⟩]; rfl
          · rw [decide_eq_false (fun h => h1 h.1)]; rfl
        · have hlta : a < w := disjointLayer_lt hdisj (a, w) ha
          by_cases hap : a = p
          · subst a
            have hwTrue : decide (zL ≤ w ∧ w ≠ p) = true := decide_eq_true ⟨by omega, hwp⟩
            rw [applyCEs_disjoint_hi hdisj ha, hu p hpN, hu w hwN, hwTrue, Bool.or_true]
          · rw [applyCEs_disjoint_hi hdisj ha, hu a (Nat.lt_trans hlta hwN), hu w hwN]
            by_cases h1 : zL ≤ w
            · have hwTrue : decide (zL ≤ w ∧ w ≠ p) = true := decide_eq_true ⟨h1, hwp⟩
              rw [hwTrue, Bool.or_true]
            · have hwFalse : decide (zL ≤ w ∧ w ≠ p) = false := decide_eq_false fun h => h1 h.1
              have haFalse : decide (zL ≤ a ∧ a ≠ p) = false := decide_eq_false fun h => h1 (by omega)
              rw [haFalse, hwFalse]; rfl
        · rw [applyCEs_outside hnone u, hu w hwN]

private theorem stepStraySet_length_le (L : List (Nat × Nat)) :
    ∀ (P : List Nat), (stepStraySet L P).length ≤ 2 * P.length
  | [] => Nat.le_refl 0
  | p :: ps => by
      have ih := stepStraySet_length_le L ps
      dsimp only [stepStraySet] at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      cases findHiGate p L <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem reachableStraySet_spec :
    ∀ (U : List (List (Nat × Nat))) (P : List Nat),
      (reachableStraySet U P).length ≤ P.length * 2 ^ U.length ∧
      (∀ x ∈ P, x ∈ reachableStraySet U P) ∧
      (∀ zL p, p ∈ P → runStrayPos U zL p ∈ reachableStraySet U P)
  | [], P => ⟨by simp only [reachableStraySet, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.le_refl],
      fun _ h => h, fun _ _ h => h⟩
  | L :: Ls, P => by
      have ⟨hlen, hkeep, hrun⟩ := reachableStraySet_spec Ls (stepStraySet L P)
      have hstep := stepStraySet_length_le L P
      refine ⟨?_, fun x hx => hkeep x ?_, fun zL p hp => hrun zL _ ?_⟩
      · simp only [reachableStraySet, List.length_cons, Nat.pow_succ]
        have h1 := Nat.mul_le_mul_right (2 ^ Ls.length) hstep
        have h2 : 2 * P.length * 2 ^ Ls.length = P.length * (2 ^ Ls.length * 2) := by
          rw [Nat.mul_comm 2 P.length, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ Ls.length)]
        omega
      · apply List.mem_flatMap.mpr; refine ⟨x, hx, ?_⟩
        cases findHiGate x L <;> simp only [List.mem_cons, List.not_mem_nil, or_true, or_false]
      · apply List.mem_flatMap.mpr; refine ⟨p, hp, ?_⟩
        dsimp only [stepStrayPos]
        cases findHiGate p L with
        | none => exact List.mem_singleton_self p
        | some g =>
            by_cases hzg : zL ≤ g.1 <;> simp only [hzg, ↓reduceIte, List.mem_cons, true_or, or_true]

private theorem runStrayPos_spec (N : Nat) :
    ∀ (U : List (List (Nat × Nat))),
      (∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N) →
      ∀ (zL p : Nat), zL ≤ p → p < N →
        ∀ u : Nat → Bool, SingleStrayVec N zL p u →
          zL ≤ runStrayPos U zL p ∧
          runStrayPos U zL p ≤ p ∧
          SingleStrayVec N zL (runStrayPos U zL p) (applyLayers U u)
  | [], _, zL, p, hzp, _, _, hu => ⟨hzp, Nat.le_refl p, hu⟩
  | L :: Ls, hU, zL, p, hzp, hpN, u, hu => by
      have ⟨hd, hb⟩ := hU L (List.mem_cons_self ..)
      have ⟨hz1, hp1, hu1⟩ := stepStrayPos_spec N L hd hb zL p hzp hpN u hu
      have ⟨hz2, hp2, hu2⟩ := runStrayPos_spec N Ls (fun X hX => hU X (List.mem_cons_of_mem L hX))
        zL (stepStrayPos L zL p) hz1 (Nat.lt_of_le_of_lt hp1 hpN) (applyCEs L u) hu1
      exact ⟨hz2, Nat.le_trans hp2 hp1, hu2⟩

private theorem flatMap_window_length (s R₁ : Nat) :
    ∀ l : List Nat,
      (l.flatMap fun p => (List.range (s + R₁)).map fun r => p + R₁ - r).length = l.length * (s + R₁)
  | [] => by simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, flatMap_window_length s R₁ xs, Nat.add_mul, Nat.one_mul]
      omega

private theorem exists_wide_multiStray_gap (c₀ M K R₁ : Nat)
    (hK : 1 ≤ K) (hgap : c₀ + (R₁ + 1) * K ≤ M)
    (P : List Nat) (hPlen : P.length ≤ K) (hMP : M ∈ P)
    (f : Nat → Nat)
    (hfMem : ∀ Z, c₀ ≤ Z → Z < M → f Z ∈ P)
    (hfGe : ∀ Z, c₀ ≤ Z → Z < M → Z ≤ f Z + R₁) :
    ∃ Z, c₀ ≤ Z ∧ Z < M ∧ Z + ((M - c₀) / K - R₁) ≤ f Z := by
  let s := (M - c₀) / K - R₁
  have hdiv : R₁ + 1 ≤ (M - c₀) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hsPos : 1 ≤ s := by omega
  let dom := (List.range (M - c₀)).map (fun i => c₀ + i)
  by_cases hex : ∃ Z ∈ dom, Z + s ≤ f Z
  · rcases hex with ⟨Z, hZDom, hZWide⟩
    rcases List.mem_map.mp hZDom with ⟨i, hi, rfl⟩
    have hiLt : i < M - c₀ := List.mem_range.mp hi
    exact ⟨c₀ + i, Nat.le_add_right c₀ i, by omega, hZWide⟩
  · exfalso
    let P' := P.erase M
    let topCov := (List.range (s - 1)).map (fun r => M - 1 - r)
    let restCov := P'.flatMap (fun p => (List.range (s + R₁)).map fun r => p + R₁ - r)
    let cover := topCov ++ restCov
    have hP'len : P'.length = P.length - 1 := List.length_erase_of_mem hMP
    have hPpos : 1 ≤ P.length := List.length_pos_of_mem hMP
    have hcovLen : cover.length ≤ K * (s + R₁) - 1 := by
      dsimp only [cover, topCov, restCov]
      rw [List.length_append, List.length_map, List.length_range, flatMap_window_length s R₁ P', hP'len]
      have h1 : (P.length - 1) * (s + R₁) + (s + R₁) = P.length * (s + R₁) := by
        calc (P.length - 1) * (s + R₁) + (s + R₁)
            = (P.length - 1) * (s + R₁) + 1 * (s + R₁) := by rw [Nat.one_mul]
          _ = (P.length - 1 + 1) * (s + R₁) := (Nat.add_mul (P.length - 1) 1 (s + R₁)).symm
          _ = P.length * (s + R₁) := by rw [Nat.sub_add_cancel hPpos]
      have h2 : P.length * (s + R₁) ≤ K * (s + R₁) := Nat.mul_le_mul_right (s + R₁) hPlen
      omega
    have hsub : ∀ Z ∈ dom, Z ∈ cover := by
      intro Z hZDom
      rcases List.mem_map.mp hZDom with ⟨i, hi, rfl⟩
      have hiLt : i < M - c₀ := List.mem_range.mp hi
      have hnot : ¬ (c₀ + i + s ≤ f (c₀ + i)) := fun h => hex ⟨c₀ + i, hZDom, h⟩
      have hlt : f (c₀ + i) < c₀ + i + s := Nat.lt_of_not_le hnot
      have hmemP : f (c₀ + i) ∈ P := hfMem (c₀ + i) (Nat.le_add_right c₀ i) (by omega)
      have hge : c₀ + i ≤ f (c₀ + i) + R₁ := hfGe (c₀ + i) (Nat.le_add_right c₀ i) (by omega)
      by_cases hfM : f (c₀ + i) = M
      · apply List.mem_append_left restCov
        apply List.mem_map.mpr
        refine ⟨M - 1 - (c₀ + i), List.mem_range.mpr (by omega), by omega⟩
      · apply List.mem_append_right topCov
        apply List.mem_flatMap.mpr
        refine ⟨f (c₀ + i), (List.mem_erase_of_ne hfM).mpr hmemP, List.mem_map.mpr ?_⟩
        exact ⟨f (c₀ + i) + R₁ - (c₀ + i), List.mem_range.mpr (by omega), by omega⟩
    have hdomNd : dom.Nodup := nodup_map_inj_nat (fun a b h => by omega) List.nodup_range
    have hdomLen : dom.length = M - c₀ := by
      dsimp only [dom]; rw [List.length_map, List.length_range]
    have hpig := nodup_length_le_of_subset hdomNd hsub
    have hmul : K * (s + R₁) ≤ M - c₀ := by
      have : s + R₁ = (M - c₀) / K := by omega
      rw [this]; exact Nat.mul_div_le (M - c₀) K
    have hKsPos : 1 ≤ K * (s + R₁) := by
      have := Nat.mul_le_mul hK (show 1 ≤ s + R₁ by omega)
      omega
    omega

/-! #### Right-Degree Averaging & Bipartite `R₁`-Zero Witness Family -/

private def hasBipEdge (M : Nat) (net : List (Nat × Nat)) (i j : Nat) : Bool :=
  net.any fun g => g.1 == i && g.2 == M + j

private def rightDegSimple (M : Nat) (net : List (Nat × Nat)) (j : Nat) : Nat :=
  sumFin M (fun i => if hasBipEdge M net i j then 1 else 0)

private theorem sumFin_rightDegSimple_le (M : Nat) (net : List (Nat × Nat)) :
    sumFin M (rightDegSimple M net) ≤ net.length := by
  induction net with
  | nil =>
    rw [sumFin_eq_halver]
    have h0 : HalverCore.sumFin M (rightDegSimple M []) = 0 :=
      (HalverCore.sumFin_congr (g := fun _ => 0) fun _ _ => by
        unfold rightDegSimple; rw [sumFin_eq_halver]; exact HalverCore.sumFin_zero M).trans
        (HalverCore.sumFin_zero M)
    rw [h0]; exact Nat.zero_le _
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    simp only [List.length_cons]
    have hstep : ∀ j, rightDegSimple M ((a, b) :: rest) j ≤
        rightDegSimple M rest j + if M + j = b then 1 else 0 := by
      intro j
      unfold rightDegSimple
      simp only [sumFin_eq_halver]
      by_cases hjb : M + j = b
      · subst hjb
        by_cases ha : a < M
        · have hle : HalverCore.sumFin M (fun i => if hasBipEdge M ((a, M + j) :: rest) i j then 1 else 0) ≤
              HalverCore.sumFin M (fun i => (if hasBipEdge M rest i j then 1 else 0) + if i = a then 1 else 0) :=
            HalverCore.sumFin_le fun i _ => by
              simp only [hasBipEdge, List.any_cons, beq_self_eq_true, Bool.and_true]
              by_cases hia : i = a
              · subst hia; simp [Nat.le_add_left]
              · have hne : (a == i) = false := beq_false_of_ne (Ne.symm hia)
                simp [hne, hia]
          rw [HalverCore.sumFin_add, HalverCore.sumFin_single M a 1 ha] at hle
          simpa only [↓reduceIte] using hle
        · have hle : HalverCore.sumFin M (fun i => if hasBipEdge M ((a, M + j) :: rest) i j then 1 else 0) ≤
              HalverCore.sumFin M (fun i => if hasBipEdge M rest i j then 1 else 0) :=
            HalverCore.sumFin_le fun i hi => by
              have hne : (a == i) = false := beq_false_of_ne (by omega)
              simp only [hasBipEdge, List.any_cons, hne, Bool.false_and, Bool.false_or]
              exact Nat.le_refl _
          simp only [↓reduceIte]; omega
      · have heq : HalverCore.sumFin M (fun i => if hasBipEdge M ((a, b) :: rest) i j then 1 else 0) =
            HalverCore.sumFin M (fun i => if hasBipEdge M rest i j then 1 else 0) :=
          HalverCore.sumFin_congr fun i _ => by
            have hne : (b == M + j) = false := beq_false_of_ne (Ne.symm hjb)
            simp only [hasBipEdge, List.any_cons, hne, Bool.and_false, Bool.false_or]; rfl
        simp only [hjb, ↓reduceIte]; omega
    rw [sumFin_eq_halver] at ih ⊢
    have htot := HalverCore.sumFin_le (n := M) (fun j _ => hstep j)
    rw [HalverCore.sumFin_add] at htot
    have hone : HalverCore.sumFin M (fun j => if M + j = b then 1 else 0) ≤ 1 := by
      by_cases hbM : M ≤ b ∧ b < 2 * M
      · have heq : HalverCore.sumFin M (fun j => if M + j = b then 1 else 0) =
            HalverCore.sumFin M (fun j => if j = b - M then 1 else 0) :=
          HalverCore.sumFin_congr fun j _ => by by_cases h : j = b - M <;> simp [h] <;> omega
        rw [heq, HalverCore.sumFin_single M (b - M) 1 (by omega)]
        exact Nat.le_refl 1
      · rw [HalverCore.sumFin_congr (g := fun _ => 0) fun j hj => by
          simp [show M + j ≠ b by omega], HalverCore.sumFin_zero]
        omega
    omega

private theorem exists_low_deg_mask (m : Nat) (deg : Nat → Nat) :
    ∀ s, s ≤ m → ∃ S : Nat → Bool,
      maskCard m S = s ∧
      sumFin m (fun i => if S i then deg i else 0) * m ≤ s * sumFin m deg := by
  intro s hs
  obtain ⟨r, rfl, hrm⟩ : ∃ r, s = m - r ∧ r ≤ m := ⟨m - s, by omega, by omega⟩
  clear hs; revert hrm
  induction r with
  | zero =>
    intro _
    refine ⟨fun _ => true, by simp [maskCard, sumFin_eq_halver, HalverCore.sumFin_const], ?_⟩
    simp [Nat.mul_comm]
  | succ r ih =>
    intro hrm
    have ⟨S, hScnt, hSsum⟩ := ih (by omega)
    have hpos : 0 < m - r := by omega
    have hmax : ∀ k, k ≤ m → 0 < maskCard k S →
        ∃ idx, idx < k ∧ S idx = true ∧ ∀ i, i < k → S i = true → deg i ≤ deg idx := by
      intro k hk hkp
      induction k with
      | zero => simp [maskCard, sumFin] at hkp
      | succ k ihk =>
        simp only [maskCard, sumFin] at hkp
        cases hSk : S k
        · simp only [hSk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hkp
          rcases ihk (by omega) hkp with ⟨idx, hidx, hSi, hge⟩
          refine ⟨idx, by omega, hSi, fun i hi hS => ?_⟩
          by_cases hik : i = k
          · subst hik; simp [hSk] at hS
          · exact hge i (by omega) hS
        · by_cases hp0 : 0 < maskCard k S
          · rcases ihk (by omega) hp0 with ⟨idx, hidx, hSi, hge⟩
            by_cases hcmp : deg idx ≤ deg k
            · refine ⟨k, by omega, hSk, fun i hi hS => ?_⟩
              by_cases hik : i = k
              · subst hik; exact Nat.le_refl _
              · exact Nat.le_trans (hge i (by omega) hS) hcmp
            · refine ⟨idx, by omega, hSi, fun i hi hS => ?_⟩
              by_cases hik : i = k
              · subst hik; omega
              · exact hge i (by omega) hS
          · have hzero : ∀ i < k, S i = false := by
              have h0 : HalverCore.sumFin k (fun i => if S i then 1 else 0) = 0 := by
                rw [← sumFin_eq_halver]; unfold maskCard at hp0; omega
              exact HalverCore.sumFin_indicator_eq_zero_iff.mp h0
            refine ⟨k, by omega, hSk, fun i hi hS => ?_⟩
            by_cases hik : i = k
            · subst hik; exact Nat.le_refl _
            · exact absurd hS (by simp [hzero i (by omega)])
    rcases hmax m (Nat.le_refl m) (by omega) with ⟨idx, hidx, hSidx, hge⟩
    let S' : Nat → Bool := fun i => if i = idx then false else S i
    have hcnt' : maskCard m S' = m - (r + 1) := by
      unfold maskCard at hScnt ⊢
      rw [sumFin_eq_halver] at hScnt ⊢
      have hu := HalverCore.sumFin_update hidx 0 (fun i => if S i then 1 else 0)
      have heq : (fun i => if S' i then 1 else 0) =
          (fun i => if i = idx then 0 else if S i then 1 else 0) := by
        funext i; by_cases h : i = idx <;> simp [S', h]
      rw [heq]; simp only [hSidx, ↓reduceIte] at hu; omega
    have hsum_drop : sumFin m (fun i => if S' i then deg i else 0) + deg idx =
        sumFin m (fun i => if S i then deg i else 0) := by
      simp only [sumFin_eq_halver]
      have hu := HalverCore.sumFin_update hidx 0 (fun i => if S i then deg i else 0)
      have heq : (fun i => if S' i then deg i else 0) =
          (fun i => if i = idx then 0 else if S i then deg i else 0) := by
        funext i; by_cases h : i = idx <;> simp [S', h]
      rw [heq]; simp only [hSidx, ↓reduceIte] at hu; omega
    have hdom : sumFin m (fun i => if S i then deg i else 0) ≤ (m - r) * deg idx := by
      rw [sumFin_eq_halver]
      calc
        HalverCore.sumFin m (fun i => if S i then deg i else 0)
            ≤ HalverCore.sumFin m (fun i => (if S i then 1 else 0) * deg idx) :=
              HalverCore.sumFin_le fun i hi => by
                cases hSi : S i
                · simp
                · simpa using hge i hi hSi
        _ = (m - r) * deg idx := by
              rw [HalverCore.sumFin_mul_right, ← sumFin_eq_halver]; exact congrArg (· * deg idx) hScnt
    refine ⟨S', hcnt', ?_⟩
    let sumS := sumFin m (fun i => if S i then deg i else 0)
    let sumS' := sumFin m (fun i => if S' i then deg i else 0)
    have havg : sumS' * (m - r) ≤ (m - (r + 1)) * sumS := by
      have hstep : sumS' * (m - r) + deg idx * (m - r) = sumS * (m - r) := by
        rw [← Nat.add_mul, hsum_drop]
      have hrhs : sumS * (m - r) = (m - (r + 1)) * sumS + sumS := by
        rw [show m - r = (m - (r + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      have hle_deg : sumS ≤ deg idx * (m - r) := by rw [Nat.mul_comm]; exact hdom
      omega
    have hmul : sumS' * m * (m - r) ≤ (m - (r + 1)) * sumFin m deg * (m - r) :=
      calc
        sumS' * m * (m - r) = (sumS' * (m - r)) * m := by
          rw [Nat.mul_assoc, Nat.mul_comm m (m - r), ← Nat.mul_assoc]
        _ ≤ ((m - (r + 1)) * sumS) * m := Nat.mul_le_mul_right m havg
        _ = (m - (r + 1)) * (sumS * m) := Nat.mul_assoc _ _ _
        _ ≤ (m - (r + 1)) * ((m - r) * sumFin m deg) := Nat.mul_le_mul_left _ hSsum
        _ = (m - (r + 1)) * sumFin m deg * (m - r) := by
          rw [Nat.mul_assoc, Nat.mul_comm (m - r), ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem pad_mask_exact (m : Nat) :
    ∀ (target : Nat) (A : Nat → Bool),
      maskCard m A ≤ target → target ≤ m →
      ∃ A' : Nat → Bool,
        (∀ i < m, A i = true → A' i = true) ∧
        maskCard m A' = target := by
  intro target A hle htm
  obtain ⟨diff, hdiff⟩ : ∃ diff, target = maskCard m A + diff := ⟨target - maskCard m A, by omega⟩
  revert A hle htm
  induction diff with
  | zero =>
    intro A _ _ hdiff
    exact ⟨A, fun _ _ h => h, by omega⟩
  | succ k ih =>
    intro A hle htm hdiff
    have hlt : maskCard m A < m := by omega
    rw [maskCard, sumFin_eq_halver] at hlt
    rcases HalverCore.exists_of_sumFin_indicator_lt hlt with ⟨idx, hidx, hAidx⟩
    let A1 : Nat → Bool := fun i => if i = idx then true else A i
    have hcnt1 : maskCard m A1 = maskCard m A + 1 := by
      unfold maskCard
      rw [sumFin_eq_halver, sumFin_eq_halver]
      have hu := HalverCore.sumFin_update hidx 1 (fun i => if A i then 1 else 0)
      have heq : (fun i => if A1 i then 1 else 0) =
          (fun i => if i = idx then 1 else if A i then 1 else 0) := by
        funext i; by_cases h : i = idx <;> simp [A1, h]
      rw [heq]; simp only [hAidx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu; exact hu
    rcases ih A1 (by omega) htm (by omega) with ⟨A', hsub, hcard⟩
    refine ⟨A', fun i hi hAi => hsub i hi ?_, hcard⟩
    by_cases h : i = idx
    · simp [A1, h]
    · simp [A1, h, hAi]

private theorem bipartite_fixed_right_zeros_family (M d R₁ : Nat)
    (H : List (Nat × Nat)) (hbip : IsBipartiteNet M H) (hlen : H.length ≤ d * M)
    (hR1 : R₁ ≤ M) :
    ∀ Z, (d + 1) * R₁ ≤ Z → Z < M →
      ∃ v : Nat → Bool,
        countZerosRange 0 (2 * M) v = Z ∧
        countZerosRange 0 M (applyCEs H v) = Z - R₁ ∧
        countZerosRange M M (applyCEs H v) = R₁ := by
  intro Z hZlo hZhi
  have hMpos : 1 ≤ M := by omega
  rcases exists_low_deg_mask M (rightDegSimple M H) R₁ hR1 with ⟨B₀, hB0card, hB0sum⟩
  have htot := Nat.le_trans (sumFin_rightDegSimple_le M H) hlen
  have hdeg_le : sumFin M (fun j => if B₀ j then rightDegSimple M H j else 0) ≤ d * R₁ := by
    have hmul : sumFin M (fun j => if B₀ j then rightDegSimple M H j else 0) * M ≤ (d * R₁) * M := by
      calc
        _ ≤ R₁ * sumFin M (rightDegSimple M H) := hB0sum
        _ ≤ R₁ * (d * M) := Nat.mul_le_mul_left R₁ htot
        _ = (d * R₁) * M := by rw [← Nat.mul_assoc, Nat.mul_comm R₁ d]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  let A_nbr : Nat → Bool := fun i => (List.range M).any fun j => B₀ j && hasBipEdge M H i j
  have hAnbr_le : maskCard M A_nbr ≤ d * R₁ := by
    have h1 : maskCard M A_nbr ≤
        sumFin M (fun i => sumFin M (fun j => if B₀ j && hasBipEdge M H i j then 1 else 0)) := by
      unfold maskCard
      simp only [sumFin_eq_halver]
      apply HalverCore.sumFin_le
      intro i _
      cases hni : A_nbr i
      · simp
      · rcases List.any_eq_true.mp hni with ⟨j, hjMem, hjCond⟩
        have hj : j < M := List.mem_range.mp hjMem
        simpa only [hjCond, ↓reduceIte] using
          HalverCore.sumFin_le_of_eq_zero_outside hj (fun j => if B₀ j && hasBipEdge M H i j then 1 else 0)
    have h2 : sumFin M (fun i => sumFin M (fun j => if B₀ j && hasBipEdge M H i j then 1 else 0)) =
        sumFin M (fun j => if B₀ j then rightDegSimple M H j else 0) := by
      simp only [sumFin_eq_halver]
      rw [HalverCore.sumFin_swap]
      apply HalverCore.sumFin_congr
      intro j _
      cases B₀ j <;> simp [rightDegSimple, sumFin_eq_halver, HalverCore.sumFin_zero]
    omega
  have hZR_le : d * R₁ ≤ Z - R₁ := by rw [Nat.add_mul, Nat.one_mul] at hZlo; omega
  rcases pad_mask_exact M (Z - R₁) A_nbr (Nat.le_trans hAnbr_le hZR_le) (by omega) with
    ⟨A₀, hA0sub, hA0card⟩
  let v : Nat → Bool := fun w =>
    if w < M then !A₀ w else if w < 2 * M then !B₀ (w - M) else true
  -- Prove `applyCEs H v (M + j) = !B₀ j` for all `j < M`
  have hstay : ∀ (net : List (Nat × Nat)) (u : Nat → Bool),
      IsBipartiteNet M net →
      (∀ g ∈ net, ∀ j < M, g.2 = M + j → B₀ j = true → A₀ g.1 = true) →
      (∀ i < M, A₀ i = true → u i = false) →
      (∀ j < M, u (M + j) = !B₀ j) →
      ∀ j < M, applyCEs net u (M + j) = !B₀ j := by
    intro net
    induction net with
    | nil => intro u _ _ _ hR j hj; exact hR j hj
    | cons g rest ih =>
      intro u hbn hcl hL hR j hj
      have ⟨hg1, hg2, hg3⟩ := hbn g (List.mem_cons_self ..)
      apply ih (applyCE g.1 g.2 u)
        (fun x hx => hbn x (List.mem_cons_of_mem _ hx))
        (fun x hx => hcl x (List.mem_cons_of_mem _ hx))
      · intro i hi hAi
        dsimp only [applyCE]
        by_cases h1 : i = g.1
        · subst h1; simp only [↓reduceIte, hL g.1 hi hAi, Bool.false_and]
        · simp only [h1, show i ≠ g.2 by omega, ↓reduceIte, hL i hi hAi]
      · intro k hk
        dsimp only [applyCE]
        have hne1 : M + k ≠ g.1 := by omega
        by_cases h2 : M + k = g.2
        · rw [ite_f hne1, ite_t h2, ← h2]
          cases hBk : B₀ k
          · rw [hR k hk]; simp [hBk]
          · have hAg1 : A₀ g.1 = true := hcl g (List.mem_cons_self ..) k hk h2.symm hBk
            rw [hL g.1 hg1 hAg1, hR k hk]; simp [hBk]
        · simp only [hne1, h2, ↓reduceIte, hR k hk]
      · exact hj
  have hcl : ∀ g ∈ H, ∀ j < M, g.2 = M + j → B₀ j = true → A₀ g.1 = true := by
    intro g hg j hj hg2 hBj
    have hg1 := (hbip g hg).1
    apply hA0sub g.1 hg1
    apply List.any_eq_true.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    rw [hBj, Bool.true_and]
    exact List.any_eq_true.mpr ⟨g, hg, by simp [hg2]⟩
  have houtR_pt : ∀ j < M, applyCEs H v (M + j) = !B₀ j :=
    hstay H v hbip hcl
      (fun i hi hAi => by simp [v, hi, hAi])
      (fun j hj => by simp [v, show ¬ M + j < M by omega, show M + j < 2 * M by omega])
  have houtR : countZerosRange M M (applyCEs H v) = R₁ := by
    have heq : countZerosRange M M (applyCEs H v) = maskCard M B₀ := by
      rw [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
      apply HalverCore.sumFin_congr
      intro j hj; rw [houtR_pt j hj]; cases B₀ j <;> rfl
    rw [heq, hB0card]
  have hvL : countZerosRange 0 M v = Z - R₁ := by
    have heq : countZerosRange 0 M v = maskCard M A₀ := by
      rw [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
      apply HalverCore.sumFin_congr
      intro i hi; simp only [v, Nat.zero_add, hi, ↓reduceIte]; cases A₀ i <;> rfl
    rw [heq, hA0card]
  have hvR : countZerosRange M M v = R₁ := by
    have heq : countZerosRange M M v = maskCard M B₀ := by
      rw [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
      apply HalverCore.sumFin_congr
      intro j hj
      simp only [v, show ¬ M + j < M by omega, show M + j < 2 * M by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      cases B₀ j <;> rfl
    rw [heq, hB0card]
  have hvTot : countZerosRange 0 (2 * M) v = Z := by
    have hsp := countZerosRange_add 0 M M v
    rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp
    have hR1Z : R₁ ≤ Z := by rw [Nat.add_mul, Nat.one_mul] at hZlo; omega
    omega
  have houtTot : countZerosRange 0 (2 * M) (applyCEs H v) = Z := by
    rw [countZerosRange_applyCEs (isStandardNet_inRange (isBipartiteNet_standard hbip)) v, hvTot]
  have houtL : countZerosRange 0 M (applyCEs H v) = Z - R₁ := by
    have hsp := countZerosRange_add 0 M M (applyCEs H v)
    rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp
    omega
  exact ⟨v, hvTot, houtL, houtR⟩

private theorem applyOracleBridges_counts (M : Nat) :
    ∀ (bridges : List (Nat × List (Nat × Nat))),
      (∀ p ∈ bridges, IsStandardNet (2 * M) p.2 ∧ HasRightZeroLossLe M p.1 p.2) →
      ∀ u : Nat → Bool,
        let out := applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M u)
        countZerosRange 0 (2 * M) out = countZerosRange 0 (2 * M) u ∧
        countZerosRange M M out ≤ countZerosRange M M u ∧
        countZerosRange M M u ≤ countZerosRange M M out + sumList (bridges.map Prod.fst) ∧
        ∀ w < 2 * M, out w =
          if w < M then decide (countZerosRange 0 M out ≤ w)
          else decide (countZerosRange M M out ≤ w - M)
  | [], _, u => by
      simp only [List.map_nil, applyOracleBridges, sumList, Nat.add_zero]
      have ⟨hL, hR, hT⟩ := oracleHalfSort_counts M u
      refine ⟨hT, by rw [hR]; exact Nat.le_refl _, by rw [hR]; exact Nat.le_refl _, fun w hw => ?_⟩
      simp only [hL, hR]
      dsimp only [oracleHalfSort]
      by_cases hwM : w < M <;> simp [hwM, hw]
  | (c, W) :: rest, hbr, u => by
      have ⟨hWstd, hWloss⟩ := hbr (c, W) (List.mem_cons_self ..)
      have hrest := fun p hp => hbr p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons, applyOracleBridges, sumList]
      have ⟨hL0, hR0, hT0⟩ := oracleHalfSort_counts M u
      let u1 := applyCEs W (oracleHalfSort M u)
      have hT1 : countZerosRange 0 (2 * M) u1 = countZerosRange 0 (2 * M) u := by
        rw [countZerosRange_applyCEs (isStandardNet_inRange hWstd), hT0]
      have hR1_le : countZerosRange M M u1 ≤ countZerosRange M M u := by
        rw [← hR0]; exact countZerosRange_applyCEs_right_le M W hWstd _
      have hR1_ge : countZerosRange M M u ≤ countZerosRange M M u1 + c := by
        rw [← hR0]; exact hWloss _
      have ⟨ihT, ihLe, ihGe, ihShape⟩ := applyOracleBridges_counts M rest hrest u1
      exact ⟨ihT.trans hT1, Nat.le_trans ihLe hR1_le, by dsimp only [u1] at hR1_ge ihGe; omega, ihShape⟩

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
  dsimp only
  let C_seam := sumList (bridges.map Prod.fst)
  let R₁ := C_seam + 1
  let c₀ := (d + 1) * R₁
  let K := 2 ^ U_last.length
  change ∃ v : Nat → Bool,
    HasDirtySpan (2 * M) ((M - c₀) / K - C_seam + 1)
      (applyLayers U_last (applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M (applyCEs H₁ v)))) ∧
    ¬ IsSorted (2 * M)
      (applyLayers U_last (applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M (applyCEs H₁ v))))
  have hK : 1 ≤ K := Nat.one_le_pow U_last.length 2 (by omega)
  have hR1_le_M : R₁ ≤ M := by
    have : R₁ ≤ (d + 1) * R₁ := Nat.le_mul_of_pos_left R₁ (Nat.succ_pos d)
    dsimp only [R₁, C_seam] at this ⊢
    omega
  have hfam := bipartite_fixed_right_zeros_family M d R₁ H₁ hH1bip hH1len hR1_le_M
  -- Choose for each `Z ∈ [c₀, M)` a concrete input `vZ Z` and track `zL_r(Z)` right before `U_last`
  have hmid_exists : ∀ Z, c₀ ≤ Z → Z < M →
      ∃ v : Nat → Bool,
        let mid := applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M (applyCEs H₁ v))
        countZerosRange 0 (2 * M) mid = Z ∧
        1 ≤ countZerosRange M M mid ∧
        countZerosRange M M mid ≤ R₁ ∧
        Z - R₁ ≤ countZerosRange 0 M mid ∧
        countZerosRange 0 M mid < M ∧
        VecLe mid (fun w => decide (countZerosRange 0 M mid ≤ w ∧ w ≠ M)) := by
    intro Z hZlo hZhi
    rcases hfam Z hZlo hZhi with ⟨v, hvTot, _, hR1eq⟩
    refine ⟨v, ?_⟩
    dsimp only
    have ⟨hT, hRle, hRge, hShape⟩ := applyOracleBridges_counts M bridges hbridges (applyCEs H₁ v)
    let mid := applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M (applyCEs H₁ v))
    have hT_H1 : countZerosRange 0 (2 * M) (applyCEs H₁ v) = Z := by
      rw [countZerosRange_applyCEs (isStandardNet_inRange (isBipartiteNet_standard hH1bip)) v, hvTot]
    have hTm : countZerosRange 0 (2 * M) mid = Z := hT.trans hT_H1
    have hsp_mid := countZerosRange_add 0 M M mid
    rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp_mid
    have hRpos : 1 ≤ countZerosRange M M mid := by
      dsimp only [mid, R₁, C_seam] at hRge hR1eq ⊢; omega
    have hRbound : countZerosRange M M mid ≤ R₁ := by
      dsimp only [mid, R₁, C_seam] at hRle hR1eq ⊢; omega
    have hLlo : Z - R₁ ≤ countZerosRange 0 M mid := by omega
    have hLhi : countZerosRange 0 M mid < M := by omega
    have hvec : VecLe mid (fun w => decide (countZerosRange 0 M mid ≤ w ∧ w ≠ M)) := by
      intro w hw
      by_cases hw2M : w < 2 * M
      · dsimp only [mid] at hw
        rw [hShape w hw2M] at hw
        by_cases hwM : w < M
        · simp only [hwM, ↓reduceIte, decide_eq_true_iff] at hw
          exact decide_eq_true ⟨hw, Nat.ne_of_lt hwM⟩
        · simp only [hwM, ↓reduceIte, decide_eq_true_iff] at hw
          have hwne : w ≠ M := by omega
          exact decide_eq_true ⟨by omega, hwne⟩
      · exact decide_eq_true ⟨by omega, by omega⟩
    exact ⟨hTm, hRpos, hRbound, hLlo, hLhi, hvec⟩
  let zLOf : Nat → Nat := fun Z =>
    if h : c₀ ≤ Z ∧ Z < M then
      let v := Classical.choose (hmid_exists Z h.1 h.2)
      countZerosRange 0 M (applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M (applyCEs H₁ v)))
    else 0
  have ⟨hPlen, hPkeep, hPrun⟩ := reachableStraySet_spec U_last [M]
  simp only [List.length_singleton, Nat.one_mul] at hPlen
  have hMP : M ∈ reachableStraySet U_last [M] := hPkeep M (List.mem_singleton_self M)
  have hfGe : ∀ Z, c₀ ≤ Z → Z < M → Z ≤ runStrayPos U_last (zLOf Z) M + R₁ := by
    intro Z hZlo hZhi
    have hspec := Classical.choose_spec (hmid_exists Z hZlo hZhi)
    have hzL_eq : zLOf Z = countZerosRange 0 M (applyOracleBridges M (bridges.map Prod.snd)
        (oracleHalfSort M (applyCEs H₁ (Classical.choose (hmid_exists Z hZlo hZhi))))) := by
      simp [zLOf, hZlo, hZhi]
    have hrun := runStrayPos_spec (2 * M) U_last hU (zLOf Z) M
      (by rw [hzL_eq]; exact Nat.le_of_lt hspec.2.2.2.2.1) (by omega)
      (fun w => decide (zLOf Z ≤ w ∧ w ≠ M)) (fun _ _ => rfl)
    have := hspec.2.2.2.1
    omega
  obtain ⟨Z, hZlo, hZhi, hgapZ⟩ := exists_wide_multiStray_gap c₀ M K R₁ hK
    (by dsimp only [c₀, R₁, K]; omega)
    (reachableStraySet U_last [M]) hPlen hMP
    (fun Z => runStrayPos U_last (zLOf Z) M)
    (fun Z _ _ => hPrun (zLOf Z) M (List.mem_singleton_self M)) hfGe
  let v := Classical.choose (hmid_exists Z hZlo hZhi)
  have hspec := Classical.choose_spec (hmid_exists Z hZlo hZhi)
  let mid := applyOracleBridges M (bridges.map Prod.snd) (oracleHalfSort M (applyCEs H₁ v))
  have hzL_eq : zLOf Z = countZerosRange 0 M mid := by simp [zLOf, hZlo, hZhi, v, mid]
  let p := runStrayPos U_last (countZerosRange 0 M mid) M
  have hp_eq : p = runStrayPos U_last (zLOf Z) M := by rw [hzL_eq]
  have ⟨hrunGe, hrunLe, hrunSSV⟩ := runStrayPos_spec (2 * M) U_last hU
    (countZerosRange 0 M mid) M (Nat.le_of_lt hspec.2.2.2.2.1) (by omega)
    (fun w => decide (countZerosRange 0 M mid ≤ w ∧ w ≠ M)) (fun _ _ => rfl)
  have hp2M : p < 2 * M := by omega
  have hssv_false : applyLayers U_last (fun w => decide (countZerosRange 0 M mid ≤ w ∧ w ≠ M)) p = false := by
    rw [hrunSSV p hp2M]; exact decide_eq_false fun h => h.2 rfl
  have hout_p : applyLayers U_last mid p = false :=
    vecLe_false (applyLayers_mono U_last hspec.2.2.2.2.2) hssv_false
  have hU_wf : InRange (2 * M) U_last.flatten := by
    intro g hg
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    have ⟨hd, hb⟩ := hU L hL
    have hlt := disjointLayer_lt hd g hgL
    have h2 := hb g hgL
    exact ⟨Nat.lt_trans hlt h2, h2⟩
  have hout_tot : countZerosRange 0 (2 * M) (applyLayers U_last mid) = Z := by
    rw [applyLayers_eq_flatten, countZerosRange_applyCEs hU_wf mid, hspec.1]
  have hdiv : R₁ + 1 ≤ (M - c₀) / K :=
    (Nat.le_div_iff_mul_le hK).mpr (by
      have heq : (R₁ + 1) * K = (C_seam + 2) * K := rfl
      rw [heq]
      dsimp only [c₀, R₁, C_seam, K] at hgap ⊢
      omega)
  have hp_ge_Z : Z < p := by omega
  -- Since `applyLayers U_last mid p = false` and `p ≥ Z`, `[0, Z)` has at most `Z - 1` zeros
  have hpref_lt : countZerosRange 0 Z (applyLayers U_last mid) < Z := by
    have hsp := countZerosRange_add 0 Z (2 * M - Z) (applyLayers U_last mid)
    rw [Nat.add_sub_cancel' (by omega), Nat.zero_add] at hsp
    have htail_pos : 1 ≤ countZerosRange Z (2 * M - Z) (applyLayers U_last mid) := by
      rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      have := HalverCore.sumFin_le_of_eq_zero_outside (n := 2 * M - Z) (k := p - Z) (by omega)
        (fun i => if applyLayers U_last mid (Z + i) then 0 else 1)
      simp only [Nat.add_sub_cancel' (Nat.le_of_lt hp_ge_Z), hout_p, Bool.false_eq_true, ↓reduceIte] at this
      exact this
    omega
  rcases exists_true_of_countZeros_lt hpref_lt with ⟨i₁, hi₁Z, hi₁True⟩
  have hspan : (M - c₀) / K - C_seam + 1 ≤ p - i₁ + 1 := by
    rw [← hp_eq] at hgapZ
    dsimp only [R₁] at hgapZ
    omega
  have hdirty : HasDirtySpan (2 * M) ((M - c₀) / K - C_seam + 1) (applyLayers U_last mid) :=
    ⟨i₁, p, by omega, hp2M, hi₁True, hout_p, hspan⟩
  exact ⟨v, hdirty, not_isSorted_of_dirtySpan hdirty⟩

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
  dsimp only
  let bridges := (extractBridges (c₁ :: cs)).map fun W => (crossCutGateCount M W, W)
  have hmap1 : bridges.map Prod.fst = (extractBridges (c₁ :: cs)).map (crossCutGateCount M) := by
    simp [bridges, List.map_map, Function.comp_def]
  have hmap2 : bridges.map Prod.snd = extractBridges (c₁ :: cs) := by
    simp [bridges, List.map_map, Function.comp_def]
  have hbr : ∀ p ∈ bridges, IsStandardNet (2 * M) p.2 ∧ HasRightZeroLossLe M p.1 p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨W, hW, rfl⟩
    have hstd := hbridgesStd W hW
    exact ⟨hstd, hasRightZeroLossLe_of_crossCutGateCount M W hstd⟩
  rcases oracle_rCycle_vcycle_capacity_barrier M d c₁.down hH1bip hH1len bridges hbr U_last hU
      (by rwa [hmap1]) with ⟨v, hdirty, hns⟩
  refine ⟨v, ?_, ?_⟩
  · rw [applyOracleVCycles_eq_bridges M c₁ cs v, hlastEq, ← applyLayers_eq_flatten]
    simpa only [hmap1, hmap2] using hdirty
  · rw [applyOracleVCycles_eq_bridges M c₁ cs v, hlastEq, ← applyLayers_eq_flatten]
    simpa only [hmap1, hmap2] using hns

/-! #### Full-Width Top-Gap & Monotone Multi-Cycle Oracle V-Cycle Barriers -/

private theorem applyCEs_singleStray_invariant (M zL : Nat) (hzL : zL < M) :
    ∀ (W : List (Nat × Nat)),
      IsStandardNet (2 * M) W →
      (∀ g ∈ W, g.2 = M → g.1 < zL) →
      ∀ u : Nat → Bool, SingleStrayVec (2 * M) zL M u →
        SingleStrayVec (2 * M) zL M (applyCEs W u)
  | [], _, _, _, hu => hu
  | (a, b) :: rest, hstd, htop, u, hu => by
      have ⟨hab, hb⟩ := hstd (a, b) (List.mem_cons_self ..)
      have ha : a < 2 * M := Nat.lt_trans hab hb
      apply applyCEs_singleStray_invariant M zL hzL rest
        (fun g hg => hstd g (List.mem_cons_of_mem _ hg))
        (fun g hg => htop g (List.mem_cons_of_mem _ hg))
      intro w hw
      have hstep : applyCE a b u w = u w := by
        dsimp only [applyCE]
        by_cases h1 : w = a
        · subst w; simp only [↓reduceIte, hu a ha, hu b hb]
          by_cases hbM : b = M
          · have ha_lt : a < zL := htop (a, b) (List.mem_cons_self ..) hbM
            simp [show ¬ zL ≤ a by omega]
          · by_cases hza : zL ≤ a
            · by_cases haM : a = M
              · simp [haM]
              · simp [hza, hbM, haM, show zL ≤ b by omega]
            · simp [hza]
        · by_cases h2 : w = b
          · subst w; simp only [h1, ↓reduceIte, hu a ha, hu b hb]
            by_cases hbM : b = M
            · have ha_lt : a < zL := htop (a, b) (List.mem_cons_self ..) hbM
              simp [hbM, show ¬ zL ≤ a by omega]
            · by_cases hzb : zL ≤ b
              · simp [hzb, hbM]
              · simp [hzb, show ¬ zL ≤ a by omega]
          · simp [h1, h2]
      rw [hstep, hu w hw]

private theorem applyOracleBridges_singleStray_invariant (M zL : Nat) (hzL : zL < M) :
    ∀ (Ws : List (List (Nat × Nat))),
      (∀ W ∈ Ws, IsStandardNet (2 * M) W ∧ ∀ g ∈ W, g.2 = M → g.1 < zL) →
      ∀ u : Nat → Bool, SingleStrayVec (2 * M) zL M u →
        SingleStrayVec (2 * M) zL M (applyOracleBridges M Ws u)
  | [], _, _, hu => hu
  | W :: Ws, hWs, u, hu => by
      have ⟨hstd, htop⟩ := hWs W (List.mem_cons_self ..)
      have h1 := applyCEs_singleStray_invariant M zL hzL W hstd htop u hu
      have h2 : SingleStrayVec (2 * M) zL M (oracleHalfSort M (applyCEs W u)) := by
        have hL : countZerosRange 0 M (applyCEs W u) = zL := by
          have heq : countZerosRange 0 M (applyCEs W u) =
              countZerosRange 0 M (fun w => decide (0 + zL ≤ w)) :=
            countZerosRange_congr fun i hi => by
              rw [Nat.zero_add, h1 i (by omega)]; simp [Nat.ne_of_lt hi]
          rw [heq, countZerosRange_threshold 0 M zL (Nat.le_of_lt hzL)]
        have hR : countZerosRange M M (applyCEs W u) = 1 := by
          have heq : countZerosRange M M (applyCEs W u) =
              countZerosRange M M (fun w => decide (M + 1 ≤ w)) :=
            countZerosRange_congr fun i hi => by
              rw [h1 (M + i) (by omega)]
              by_cases hi0 : i = 0
              · subst hi0; simp [show ¬ M + 1 ≤ M by omega]
              · simp [show zL ≤ M + i by omega, hi0, show M + 1 ≤ M + i by omega]
          rw [heq, countZerosRange_threshold M M 1 (by omega)]
        intro w hw
        dsimp only [oracleHalfSort]
        rw [hL, hR]
        by_cases hwM : w < M
        · simp only [hwM, ↓reduceIte, decide_eq_decide]
          exact ⟨fun h => ⟨h, Nat.ne_of_lt hwM⟩, And.left⟩
        · simp only [hwM, hw, ↓reduceIte, decide_eq_decide]; omega
      exact applyOracleBridges_singleStray_invariant M zL hzL Ws
        (fun X hX => hWs X (List.mem_cons_of_mem _ hX)) _ h2

private theorem exists_wide_stray_gap_single (c₀ M K : Nat) (hK : 1 ≤ K) (hgap : c₀ + K ≤ M)
    (P : List Nat) (hPlen : P.length ≤ K) (hMP : M ∈ P)
    (f : Nat → Nat) (hfMem : ∀ z, c₀ ≤ z → z < M → f z ∈ P) (hfGe : ∀ z, c₀ ≤ z → z < M → z ≤ f z) :
    ∃ zL, c₀ ≤ zL ∧ zL < M ∧ (M - c₀) / K + 1 ≤ f zL - zL + 1 := by
  let s := (M - c₀) / K
  have hsPos : 1 ≤ s := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  let dom := (List.range (M - c₀)).map (fun i => c₀ + i)
  by_cases hex : ∃ z ∈ dom, s < f z - z + 1
  · rcases hex with ⟨z, hzDom, hzWide⟩
    rcases List.mem_map.mp hzDom with ⟨i, hi, rfl⟩
    have hiLt : i < M - c₀ := List.mem_range.mp hi
    exact ⟨c₀ + i, Nat.le_add_right c₀ i, by omega, hzWide⟩
  · exfalso
    let P' := P.erase M
    let topCov := (List.range (s - 1)).map (fun r => M - 1 - r)
    let restCov := P'.flatMap (fun p => (List.range s).map fun r => p - r)
    let cover := topCov ++ restCov
    have hP'len : P'.length = P.length - 1 := List.length_erase_of_mem hMP
    have hPpos : 1 ≤ P.length := List.length_pos_of_mem hMP
    have hflat : ∀ l : List Nat, (l.flatMap fun p => (List.range s).map fun r => p - r).length = l.length * s := by
      intro l; induction l with
      | nil => simp
      | cons _ xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.one_mul]; omega
    have hcovLen : cover.length ≤ K * s - 1 := by
      dsimp only [cover, topCov, restCov]
      rw [List.length_append, List.length_map, List.length_range, hflat P', hP'len]
      have h1 : (P.length - 1) * s + s = P.length * s := by
        calc (P.length - 1) * s + s = (P.length - 1) * s + 1 * s := by rw [Nat.one_mul]
          _ = (P.length - 1 + 1) * s := (Nat.add_mul (P.length - 1) 1 s).symm
          _ = P.length * s := by rw [Nat.sub_add_cancel hPpos]
      have h2 : P.length * s ≤ K * s := Nat.mul_le_mul_right s hPlen
      omega
    have hsub : ∀ z ∈ dom, z ∈ cover := by
      intro z hzDom
      rcases List.mem_map.mp hzDom with ⟨i, hi, rfl⟩
      have hiLt : i < M - c₀ := List.mem_range.mp hi
      have hnot : ¬ (s < f (c₀ + i) - (c₀ + i) + 1) := fun h => hex ⟨c₀ + i, hzDom, h⟩
      have hle : f (c₀ + i) - (c₀ + i) + 1 ≤ s := Nat.le_of_not_lt hnot
      have hmemP : f (c₀ + i) ∈ P := hfMem (c₀ + i) (Nat.le_add_right c₀ i) (by omega)
      have hge : c₀ + i ≤ f (c₀ + i) := hfGe (c₀ + i) (Nat.le_add_right c₀ i) (by omega)
      by_cases hfM : f (c₀ + i) = M
      · apply List.mem_append_left restCov
        apply List.mem_map.mpr
        refine ⟨M - 1 - (c₀ + i), List.mem_range.mpr (by omega), by omega⟩
      · apply List.mem_append_right topCov
        apply List.mem_flatMap.mpr
        refine ⟨f (c₀ + i), (List.mem_erase_of_ne hfM).mpr hmemP, List.mem_map.mpr ?_⟩
        exact ⟨f (c₀ + i) - (c₀ + i), List.mem_range.mpr (by omega), by omega⟩
    have hdomNd : dom.Nodup := nodup_map_inj_nat (fun a b h => by omega) List.nodup_range
    have hdomLen : dom.length = M - c₀ := by dsimp only [dom]; rw [List.length_map, List.length_range]
    have hpig := nodup_length_le_of_subset hdomNd hsub
    have hmul : K * s ≤ M - c₀ := Nat.mul_div_le (M - c₀) K
    have hKsPos : 1 ≤ K * s := Nat.mul_le_mul hK hsPos
    omega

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
  dsimp only
  let c₀ := max d B
  let K := 2 ^ U_last.length
  change ∃ v : Nat → Bool,
    HasDirtySpan (2 * M) ((M - c₀) / K + 1)
      (applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v)))) ∧
    ¬ IsSorted (2 * M)
      (applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v))))
  have hK : 1 ≤ K := Nat.one_le_pow U_last.length 2 (by omega)
  have hMpos : 1 ≤ M := by omega
  have ⟨hPlen, hPkeep, hPrun⟩ := reachableStraySet_spec U_last [M]
  simp only [List.length_singleton, Nat.one_mul] at hPlen
  have hMP : M ∈ reachableStraySet U_last [M] := hPkeep M (List.mem_singleton_self M)
  have hfGe : ∀ z, c₀ ≤ z → z < M → z ≤ runStrayPos U_last z M := fun z _ hzM =>
    (runStrayPos_spec (2 * M) U_last hU z M (Nat.le_of_lt hzM) (by omega)
      (fun w => decide (z ≤ w ∧ w ≠ M)) (fun _ _ => rfl)).1
  obtain ⟨zL, hzLo, hzHi, hspan⟩ := exists_wide_stray_gap_single c₀ M K hK hgap
    (reachableStraySet U_last [M]) hPlen hMP
    (fun z => runStrayPos U_last z M) (fun z _ _ => hPrun z M (List.mem_singleton_self M)) hfGe
  have hfam := bipartite_fixed_right_zeros_family M d 1 H₁ hH1bip hH1len hMpos
  -- Note: `Z = zL + 1` satisfies `(d + 1) * 1 ≤ zL + 1` and `zL + 1 ≤ M`; wait: what if `zL = M - 1`?
  -- Wait: if `zL = M - 1`, `hspan` gives `(M - c₀)/K + 1 ≤ p - (M - 1) + 1 ≤ M - (M - 1) + 1 = 2`,
  -- AND `zL + 1 = M`! So we only need `Z ≤ M` in `bipartite_fixed_right_zeros_family`!
  -- Actually even cleaner: in `bipartite_fixed_right_zeros_family` we need `Z - 1 < M`, which holds for ALL `Z ≤ M`!
  -- Let's construct `v` directly for `zL` (`d ≤ zL < M`, `R₁ = 1`) with `Z = zL + 1 ≤ M`!
  have hv_exists : ∃ v : Nat → Bool,
      countZerosRange 0 M (applyCEs H₁ v) = zL ∧ countZerosRange M M (applyCEs H₁ v) = 1 := by
    by_cases hzM1 : zL + 1 < M
    · rcases hfam (zL + 1) (by omega) hzM1 with ⟨v, _, hL, hR⟩
      exact ⟨v, by omega, hR⟩
    · -- `zL = M - 1`: pick any wire `vR = M + j0` of right-degree `≤ d` (exists by `exists_low_deg_mask`),
      -- set `v` to `0` on `vR` and on `M - 1` wires of `L` containing all `≤ d ≤ M - 1` neighbors of `vR`!
      rcases exists_low_deg_mask M (rightDegSimple M H₁) 1 hMpos with ⟨B₀, hB0c, hB0s⟩
      have htot := Nat.le_trans (sumFin_rightDegSimple_le M H₁) hH1len
      have hdeg_le : sumFin M (fun j => if B₀ j then rightDegSimple M H₁ j else 0) ≤ d := by
        have hmul : sumFin M (fun j => if B₀ j then rightDegSimple M H₁ j else 0) * M ≤ d * M := by
          calc
            _ ≤ 1 * sumFin M (rightDegSimple M H₁) := hB0s
            _ = sumFin M (rightDegSimple M H₁) := Nat.one_mul _
            _ ≤ d * M := htot
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      let A_nbr : Nat → Bool := fun i => (List.range M).any fun j => B₀ j && hasBipEdge M H₁ i j
      have hAnbr_le : maskCard M A_nbr ≤ d := by
        have h1 : maskCard M A_nbr ≤
            sumFin M (fun i => sumFin M (fun j => if B₀ j && hasBipEdge M H₁ i j then 1 else 0)) := by
          unfold maskCard; simp only [sumFin_eq_halver]
          apply HalverCore.sumFin_le; intro i _
          cases hni : A_nbr i
          · simp
          · rcases List.any_eq_true.mp hni with ⟨j, hjMem, hjCond⟩
            simpa only [hjCond, ↓reduceIte] using
              HalverCore.sumFin_le_of_eq_zero_outside (List.mem_range.mp hjMem)
                (fun j => if B₀ j && hasBipEdge M H₁ i j then 1 else 0)
        have h2 : sumFin M (fun i => sumFin M (fun j => if B₀ j && hasBipEdge M H₁ i j then 1 else 0)) =
            sumFin M (fun j => if B₀ j then rightDegSimple M H₁ j else 0) := by
          simp only [sumFin_eq_halver]; rw [HalverCore.sumFin_swap]
          apply HalverCore.sumFin_congr; intro j _
          cases B₀ j <;> simp [rightDegSimple, sumFin_eq_halver, HalverCore.sumFin_zero]
        omega
      rcases pad_mask_exact M zL A_nbr (by omega) (Nat.le_of_lt hzHi) with ⟨A₀, hA0sub, hA0c⟩
      let v : Nat → Bool := fun w => if w < M then !A₀ w else if w < 2 * M then !B₀ (w - M) else true
      have hstay : ∀ (net : List (Nat × Nat)) (u : Nat → Bool),
          IsBipartiteNet M net →
          (∀ g ∈ net, ∀ j < M, g.2 = M + j → B₀ j = true → A₀ g.1 = true) →
          (∀ i < M, A₀ i = true → u i = false) →
          (∀ j < M, u (M + j) = !B₀ j) →
          ∀ j < M, applyCEs net u (M + j) = !B₀ j := by
        intro net; induction net with
        | nil => intro u _ _ _ hR j hj; exact hR j hj
        | cons g rest ih =>
          intro u hbn hcl hL hR j hj
          have ⟨hg1, hg2, hg3⟩ := hbn g (List.mem_cons_self ..)
          apply ih (applyCE g.1 g.2 u)
            (fun x hx => hbn x (List.mem_cons_of_mem _ hx))
            (fun x hx => hcl x (List.mem_cons_of_mem _ hx))
          · intro i hi hAi; dsimp only [applyCE]
            by_cases h1 : i = g.1
            · subst h1; simp only [↓reduceIte, hL g.1 hi hAi, Bool.false_and]
            · simp only [h1, show i ≠ g.2 by omega, ↓reduceIte, hL i hi hAi]
          · intro k hk; dsimp only [applyCE]
            have hne1 : M + k ≠ g.1 := by omega
            by_cases h2 : M + k = g.2
            · rw [ite_f hne1, ite_t h2, ← h2]
              cases hBk : B₀ k
              · rw [hR k hk]; simp [hBk]
              · have hAg1 : A₀ g.1 = true := hcl g (List.mem_cons_self ..) k hk h2.symm hBk
                rw [hL g.1 hg1 hAg1, hR k hk]; simp [hBk]
            · simp only [hne1, h2, ↓reduceIte, hR k hk]
          · exact hj
      have houtR_pt : ∀ j < M, applyCEs H₁ v (M + j) = !B₀ j :=
        hstay H₁ v hH1bip
          (fun g hg j hj hg2 hBj => hA0sub g.1 (hH1bip g hg).1
            (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by
              rw [hBj, Bool.true_and]; exact List.any_eq_true.mpr ⟨g, hg, by simp [hg2]⟩⟩))
          (fun i hi hAi => by simp [v, hi, hAi])
          (fun j hj => by simp [v, show ¬ M + j < M by omega, show M + j < 2 * M by omega])
      have houtR : countZerosRange M M (applyCEs H₁ v) = 1 := by
        have heq : countZerosRange M M (applyCEs H₁ v) = maskCard M B₀ := by
          rw [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
          apply HalverCore.sumFin_congr; intro j hj; rw [houtR_pt j hj]; cases B₀ j <;> rfl
        rw [heq, hB0c]
      have hvL : countZerosRange 0 M v = zL := by
        have heq : countZerosRange 0 M v = maskCard M A₀ := by
          rw [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
          apply HalverCore.sumFin_congr; intro i hi; simp only [v, Nat.zero_add, hi, ↓reduceIte]; cases A₀ i <;> rfl
        rw [heq, hA0c]
      have hvR : countZerosRange M M v = 1 := by
        have heq : countZerosRange M M v = maskCard M B₀ := by
          rw [countZerosRange_eq_halver, maskCard, sumFin_eq_halver]
          apply HalverCore.sumFin_congr; intro j hj
          simp only [v, show ¬ M + j < M by omega, show M + j < 2 * M by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]; cases B₀ j <;> rfl
        rw [heq, hB0c]
      have htot := countZerosRange_applyCEs (isStandardNet_inRange (isBipartiteNet_standard hH1bip)) v
      have hsp1 := countZerosRange_add 0 M M (applyCEs H₁ v)
      have hsp2 := countZerosRange_add 0 M M v
      rw [show M + M = 2 * M by omega, Nat.zero_add] at hsp1 hsp2
      exact ⟨v, by omega, houtR⟩
  rcases hv_exists with ⟨v, hzL_eq, hzR_eq⟩
  have hmid0 : SingleStrayVec (2 * M) zL M (oracleHalfSort M (applyCEs H₁ v)) := by
    intro w hw
    dsimp only [oracleHalfSort]
    rw [hzL_eq, hzR_eq]
    by_cases hwM : w < M
    · simp only [hwM, ↓reduceIte, decide_eq_decide]
      exact ⟨fun h => ⟨h, Nat.ne_of_lt hwM⟩, And.left⟩
    · simp only [hwM, hw, ↓reduceIte, decide_eq_decide]; omega
  have hmidR := applyOracleBridges_singleStray_invariant M zL hzHi Ws
    (fun W hW => ⟨(hWs W hW).1, fun g hg hg2 => Nat.lt_of_lt_of_le ((hWs W hW).2 g hg hg2) (by omega)⟩)
    (oracleHalfSort M (applyCEs H₁ v)) hmid0
  have ⟨_, hpM, hout⟩ := runStrayPos_spec (2 * M) U_last hU zL M (Nat.le_of_lt hzHi) (by omega) _ hmidR
  have hsPos : 1 ≤ (M - c₀) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hlt : zL < runStrayPos U_last zL M := by omega
  have hp2M : runStrayPos U_last zL M < 2 * M := by omega
  have hout1 : applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v))) zL = true := by
    rw [hout zL (Nat.lt_trans hlt hp2M)]
    exact decide_eq_true ⟨Nat.le_refl zL, Nat.ne_of_lt hlt⟩
  have hout0 : applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v)))
      (runStrayPos U_last zL M) = false := by
    rw [hout (runStrayPos U_last zL M) hp2M]
    exact decide_eq_false fun h => h.2 rfl
  have hdirty : HasDirtySpan (2 * M) ((M - c₀) / K + 1)
      (applyLayers U_last (applyOracleBridges M Ws (oracleHalfSort M (applyCEs H₁ v)))) :=
    ⟨zL, runStrayPos U_last zL M, hlt, hp2M, hout1, hout0, hspan⟩
  exact ⟨v, hdirty, not_isSorted_of_dirtySpan hdirty⟩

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
      ¬ IsSorted (2 * M) out :=
  oracle_rCycle_vcycle_topGap_barrier M d 1 H₁ hH1bip hH1len Ws
    (fun W hW => ⟨(hWs W hW).1, fun g hg hg2 => by
      have ⟨h1, _⟩ := (hWs W hW).1 g hg
      have h2 := (hWs W hW).2 g hg (by omega) (by omega)
      omega⟩)
    U_last hU hgap

/-- **BARRIER FAMILY 3G (Sharpness Separation — 2-Cycle Mirror-Fold Oracle Sorter):**
    Proves that BOTH the cross-cut capacity bound (Theorem 3C) and the anti-mirror-fold top-gap
    hypothesis (Theorem 3E) are strictly necessary for `r ≥ 2`: composing just `r = 2` exact
    oracle V-cycles with a single depth-1 mirror-fold `foldedLayer M` sorts EVERY Boolean input
    on `2 * M` wires! -/
theorem twoCycle_mirrorFold_oracle_sorts (M : Nat) (v : Nat → Bool) :
    IsSorted (2 * M) (applyOracleVCycles M [{ down := [], up := foldedLayer M }, { down := [], up := [] }] v) := by
  simp only [applyOracleVCycles, applyCEs]
  let zA := countZerosRange 0 M v
  let zB := countZerosRange M M v
  have hzA : zA ≤ M := countZerosRange_le 0 M v
  have hzB : zB ≤ M := countZerosRange_le M M v
  have hmid_eq : ∀ w < 2 * M, oracleHalfSort M v w = mergeInput M M zA zB w := by
    intro w hw
    dsimp only [oracleHalfSort, mergeInput, zA, zB]
    by_cases hwM : w < M
    · simp [hwM]
    · simp only [hwM, hw, ↓reduceIte, decide_eq_decide]; omega
  have hfold_eq : ∀ w < 2 * M,
      applyCEs (foldedLayer M) (oracleHalfSort M v) w =
        applyCEs (foldedLayer M) (mergeInput M M zA zB) w := fun w hw => by
    rw [applyCEs_eq_halver, applyCEs_eq_halver]
    exact HalverCore.applyCEs_congr_on (lo := 0) (len := 2 * M)
      (fun g hg => by
        rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
        have := List.mem_range.mp hi; simp only; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
      (fun i _ hi => hmid_eq i (by omega)) w (Nat.zero_le _) (by omega)
  have ⟨_, _, hsep, _⟩ := foldedLayer_mergeInput_bitonic M zA zB hzA hzB
  let u := applyCEs (foldedLayer M) (oracleHalfSort M v)
  change IsSorted (2 * M) (oracleHalfSort M u)
  have hsep_u : (∀ i < M, u (M + i) = true) ∨ (∀ i < M, u i = false) := by
    rcases hsep with hR1 | hL0
    · left; intro i hi; dsimp only [u]; rw [hfold_eq (M + i) (by omega)]; exact hR1 i hi
    · right; intro i hi; dsimp only [u]; rw [hfold_eq i (by omega)]; exact hL0 i hi
  intro i j hij hj hti
  dsimp only [oracleHalfSort] at hti ⊢
  rcases hsep_u with hR1 | hL0
  · have hzR : countZerosRange M M u = 0 := by
      rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      rw [HalverCore.sumFin_congr (g := fun _ => 0) fun k hk => by simp [hR1 k hk]]
      exact HalverCore.sumFin_zero _
    rw [hzR] at hti ⊢
    by_cases hiM : i < M <;> by_cases hjM : j < M
    · simp only [hiM, hjM, ↓reduceIte, decide_eq_true_iff] at hti ⊢; omega
    · simp only [hjM, hj, ↓reduceIte, Nat.zero_le, decide_true]
    · omega
    · simp only [hjM, hj, ↓reduceIte, Nat.zero_le, decide_true]
  · have hzL : countZerosRange 0 M u = M := by
      rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      rw [HalverCore.sumFin_congr (g := fun _ => 1) fun k hk => by simp [hL0 k hk],
          HalverCore.sumFin_const, Nat.mul_one]
    rw [hzL] at hti ⊢
    by_cases hiM : i < M
    · simp only [hiM, ↓reduceIte, decide_eq_false (show ¬ M ≤ i by omega)] at hti; cases hti
    · have hjM : ¬ j < M := by omega
      simp only [hiM, show i < 2 * M by omega, hjM, hj, ↓reduceIte, decide_eq_true_iff] at hti ⊢
      omega

/-! #### Exact Soundness of Forward `QCONE-DP` & Multi-Cycle Depth Horizon -/

private theorem countZerosRange_and_le (start len : Nat) (v₁ v₂ : Nat → Bool) :
    countZerosRange start len (fun w => v₁ w && v₂ w) ≤
      countZerosRange start len v₁ + countZerosRange start len v₂ := by
  simp only [countZerosRange_eq_halver]
  unfold HalverCore.countZerosRange
  rw [← HalverCore.sumFin_add]
  apply HalverCore.sumFin_le
  intro i _
  have hbool : ∀ a b : Bool,
      (if (a && b) = true then 0 else 1) ≤ (if a = true then 0 else 1) + (if b = true then 0 else 1) := by
    decide
  exact hbool (v₁ (start + i)) (v₂ (start + i))

private theorem qcone_dp_sound_aux (N q : Nat) (_hq : q ≤ N) :
    ∀ (net : List (Nat × Nat)) (c : Nat → Nat),
      IsStandardNet N net →
      (∀ w < N, ∃ v : Nat → Bool,
        (∀ i < q, v i = false) ∧
        countZerosRange q (N - q) v ≤ c w ∧
        v w = false) →
      ∀ w < N, ∃ v : Nat → Bool,
        (∀ i < q, v i = false) ∧
        countZerosRange q (N - q) v ≤ qconeRun net c w ∧
        applyCEs net v w = false := by
  -- Use snoc induction on `net`? No! Forward induction on `net` works directly if we quantify
  -- over arbitrary monotone starting operator `F : (Nat → Bool) → (Nat → Bool)`!
  have hgen : ∀ (net : List (Nat × Nat)) (F : (Nat → Bool) → (Nat → Bool)) (c : Nat → Nat),
      (∀ u v, VecLe u v → VecLe (F u) (F v)) →
      IsStandardNet N net →
      (∀ w < N, ∃ v : Nat → Bool,
        (∀ i < q, v i = false) ∧
        countZerosRange q (N - q) v ≤ c w ∧
        F v w = false) →
      ∀ w < N, ∃ v : Nat → Bool,
        (∀ i < q, v i = false) ∧
        countZerosRange q (N - q) v ≤ qconeRun net c w ∧
        applyCEs net (F v) w = false := by
    intro net
    induction net with
    | nil => intro F c _ _ hbase w hw; exact hbase w hw
    | cons g rest ih =>
      intro F c hFmono hstd hbase w hw
      rcases g with ⟨a, b⟩
      have ⟨hab, hbN⟩ := hstd (a, b) (List.mem_cons_self ..)
      have haN : a < N := Nat.lt_trans hab hbN
      apply ih (fun v => applyCE a b (F v)) (qconeStep a b c)
        (fun u v huv => applyCE_mono a b (hFmono u v huv))
        (fun h hh => hstd h (List.mem_cons_of_mem _ hh))
      · intro x hx
        dsimp only [qconeStep]
        by_cases hxa : x = a
        · subst x
          simp only [↓reduceIte]
          by_cases hcmp : c a ≤ c b
          · rcases hbase a haN with ⟨v, hvq, hvc, hvf⟩
            refine ⟨v, hvq, by rw [Nat.min_eq_left hcmp]; exact hvc, ?_⟩
            simp only [applyCE, ↓reduceIte, hvf, Bool.false_and]
          · rcases hbase b hbN with ⟨v, hvq, hvc, hvf⟩
            refine ⟨v, hvq, by rw [Nat.min_eq_right (Nat.le_of_not_ge hcmp)]; exact hvc, ?_⟩
            simp only [applyCE, ↓reduceIte, hvf, Bool.and_false]
        · by_cases hxb : x = b
          · subst x
            simp only [hxa, ↓reduceIte]
            rcases hbase a haN with ⟨v₁, hv₁q, hv₁c, hv₁f⟩
            rcases hbase b hbN with ⟨v₂, hv₂q, hv₂c, hv₂f⟩
            let v : Nat → Bool := fun i => v₁ i && v₂ i
            have hle₁ : VecLe v v₁ := fun i hi => by
              dsimp only [v] at hi; cases h : v₁ i <;> simp [h] at hi ⊢
            have hle₂ : VecLe v v₂ := fun i hi => by
              dsimp only [v] at hi; cases h : v₂ i <;> simp [h] at hi ⊢
            refine ⟨v, fun i hi => by dsimp only [v]; rw [hv₁q i hi, hv₂q i hi]; rfl, ?_, ?_⟩
            · have := countZerosRange_and_le q (N - q) v₁ v₂
              dsimp only [v]
              omega
            · simp only [applyCE, hxa, ↓reduceIte,
                vecLe_false (hFmono v v₁ hle₁) hv₁f,
                vecLe_false (hFmono v v₂ hle₂) hv₂f]
              rfl
          · simp only [hxa, hxb, ↓reduceIte]
            rcases hbase x hx with ⟨v, hvq, hvc, hvf⟩
            exact ⟨v, hvq, hvc, by simp only [applyCE, hxa, hxb, ↓reduceIte, hvf]⟩
      · exact hw
  intro net c hstd hbase w hw
  exact hgen net id c (fun _ _ h => h) hstd hbase w hw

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
  apply qcone_dp_sound_aux N q hq net (qconeInit q) hstd ?_ w hw
  intro x hx
  by_cases hxq : x < q
  · refine ⟨fun i => decide (q ≤ i), fun i hi => decide_eq_false (by omega), ?_,
      decide_eq_false (by omega)⟩
    have h0 : countZerosRange q (N - q) (fun i => decide (q ≤ i)) = 0 := by
      rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      rw [HalverCore.sumFin_congr (g := fun _ => 0) fun i _ => by simp]
      exact HalverCore.sumFin_zero _
    rw [h0]; exact Nat.zero_le _
  · refine ⟨fun i => decide (q ≤ i ∧ i ≠ x), fun i hi => decide_eq_false (fun h => by omega), ?_,
      decide_eq_false (fun h => h.2 rfl)⟩
    have h1 : countZerosRange q (N - q) (fun i => decide (q ≤ i ∧ i ≠ x)) = 1 := by
      rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      have heq : HalverCore.sumFin (N - q) (fun i => if decide (q ≤ q + i ∧ q + i ≠ x) = true then 0 else 1) =
          HalverCore.sumFin (N - q) (fun i => if i = x - q then 1 else 0) :=
        HalverCore.sumFin_congr fun i _ => by
          by_cases h : i = x - q
          · subst h; simp [show q + (x - q) = x by omega]
          · simp [show q + i ≠ x by omega, h]
      rw [heq, HalverCore.sumFin_single (N - q) (x - q) 1 (by omega)]
    rw [h1]; simp [qconeInit, hxq]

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
  rcases qcone_dp_sound N q hq net hstd w hw with ⟨v, hvq, hvc, hwf⟩
  have hv_tot : countZerosRange 0 N v ≤ q + qconeRun net (qconeInit q) w := by
    have hsp := countZerosRange_add 0 q (N - q) v
    rw [Nat.add_sub_cancel' hq, Nat.zero_add] at hsp
    have hq_le := countZerosRange_le 0 q v
    omega
  let y := applyCEs net v
  change ∃ v' : Nat → Bool, countZerosRange 0 N v' ≤ q + qconeRun net (qconeInit q) w ∧
    HasDirtySpan N S (applyCEs net v') ∧ ¬ IsSorted N (applyCEs net v')
  have hy_tot : countZerosRange 0 N y = countZerosRange 0 N v :=
    countZerosRange_applyCEs (isStandardNet_inRange hstd) v
  let zBound := q + qconeRun net (qconeInit q) w
  have hzBound_le_w : zBound ≤ w := by omega
  have hpref_lt : countZerosRange 0 zBound y < zBound := by
    have hsp := countZerosRange_add 0 zBound (N - zBound) y
    rw [Nat.add_sub_cancel' (by omega), Nat.zero_add] at hsp
    have htail_pos : 1 ≤ countZerosRange zBound (N - zBound) y := by
      rw [countZerosRange_eq_halver]; unfold HalverCore.countZerosRange
      have := HalverCore.sumFin_le_of_eq_zero_outside (n := N - zBound) (k := w - zBound) (by omega)
        (fun i => if y (zBound + i) then 0 else 1)
      rw [Nat.add_sub_cancel' hzBound_le_w] at this
      have hyw : y w = false := hwf
      simpa only [hyw, Bool.false_eq_true, ↓reduceIte] using this
    omega
  rcases exists_true_of_countZeros_lt hpref_lt with ⟨i₁, hi₁lt, hi₁True⟩
  have hdirty : HasDirtySpan N S y :=
    ⟨i₁, w, by omega, hw, hi₁True, hwf, by omega⟩
  exact ⟨v, hv_tot, hdirty, not_isSorted_of_dirtySpan hdirty⟩

private theorem qconeRun_disjointLayer_le (L : List (Nat × Nat)) (hdisj : DisjointLayer L)
    (c : Nat → Nat) (B : Nat) (hc : ∀ w, c w ≤ B) :
    ∀ w, qconeRun L c w ≤ 2 * B := by
  have haux : ∀ (M : List (Nat × Nat)) (c' : Nat → Nat),
      DisjointLayer M →
      (∀ w, c' w ≤ 2 * B) →
      (∀ g ∈ M, c' g.1 ≤ B ∧ c' g.2 ≤ B) →
      ∀ w, qconeRun M c' w ≤ 2 * B := by
    intro M
    induction M with
    | nil => intro c' _ h2 _ w; exact h2 w
    | cons g rest ih =>
      intro c' ⟨hglt, hsep, hrestD⟩ h2 h1 w
      rcases g with ⟨a, b⟩
      have ⟨haB, hbB⟩ := h1 (a, b) (List.mem_cons_self ..)
      dsimp only at haB hbB
      apply ih (qconeStep a b c') hrestD
      · intro x
        dsimp only [qconeStep]
        by_cases hxa : x = a
        · rw [ite_t hxa]; omega
        · by_cases hxb : x = b
          · rw [ite_f hxa, ite_t hxb]; omega
          · rw [ite_f hxa, ite_f hxb]; exact h2 x
      · intro h hh
        have hd := hsep h hh
        have ⟨hh1, hh2⟩ := h1 h (List.mem_cons_of_mem _ hh)
        dsimp only [qconeStep]
        exact ⟨by simp [Ne.symm hd.1, Ne.symm hd.2.2.1, hh1],
               by simp [Ne.symm hd.2.1, Ne.symm hd.2.2.2, hh2]⟩
  exact haux L c hdisj (fun w => by have := hc w; omega) (fun g _ => ⟨hc g.1, hc g.2⟩)

private theorem qconeRun_append (xs ys : List (Nat × Nat)) (c : Nat → Nat) :
    qconeRun (xs ++ ys) c = qconeRun ys (qconeRun xs c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem qconeRun_layers_le :
    ∀ (Ls : List (List (Nat × Nat))),
      (∀ L ∈ Ls, DisjointLayer L) →
      ∀ (c : Nat → Nat) (B : Nat), (∀ w, c w ≤ B) →
        ∀ w, qconeRun Ls.flatten c w ≤ B * 2 ^ Ls.length
  | [], _, c, B, hc, w => by simp [qconeRun, hc w]
  | L :: Ls, hLs, c, B, hc, w => by
      simp only [List.flatten_cons, qconeRun_append, List.length_cons, Nat.pow_succ]
      have h1 := qconeRun_disjointLayer_le L (hLs L (List.mem_cons_self ..)) c B hc
      have h2 := qconeRun_layers_le Ls (fun X hX => hLs X (List.mem_cons_of_mem _ hX))
        (qconeRun L c) (2 * B) h1 w
      have heq : 2 * B * 2 ^ Ls.length = B * (2 ^ Ls.length * 2) := by
        rw [Nat.mul_comm 2 B, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ Ls.length)]
      omega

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
  dsimp only
  have hflat_len : cycles.flatten.length ≤ cycles.length * D_cyc := by
    induction cycles with
    | nil => simp
    | cons C Cs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hC := hdepth C (List.mem_cons_self ..)
      have hCs := ih (fun X hX => hdepth X (List.mem_cons_of_mem _ hX))
        (fun X hX => hvalid X (List.mem_cons_of_mem _ hX))
        (by
          simp only [List.length_cons] at hgap
          have hle : 2 ^ (Cs.length * D_cyc) ≤ 2 ^ ((Cs.length + 1) * D_cyc) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right D_cyc (Nat.le_succ _))
          omega)
      omega
  have hdisj : ∀ L ∈ cycles.flatten, DisjointLayer L := fun L hL => by
    rcases List.mem_flatten.mp hL with ⟨C, hC, hLC⟩
    exact (hvalid C hC L hLC).1
  have hstd : IsStandardNet N cycles.flatten.flatten := fun g hg => by
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    rcases List.mem_flatten.mp hL with ⟨C, hC, hLC⟩
    have ⟨hd, hb⟩ := hvalid C hC L hLC
    exact ⟨disjointLayer_lt hd g hgL, hb g hgL⟩
  have hpowPos : 1 ≤ 2 ^ (cycles.length * D_cyc) := Nat.one_le_pow _ 2 (by omega)
  have hNpos : 1 ≤ N := by omega
  have hqle : qconeRun cycles.flatten.flatten (qconeInit 0) (N - 1) ≤ 2 ^ (cycles.length * D_cyc) := by
    have h1 := qconeRun_layers_le cycles.flatten hdisj (qconeInit 0) 1
      (fun w => by simp [qconeInit]) (N - 1)
    rw [Nat.one_mul] at h1
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hflat_len)
  rcases qcone_dp_dirty_span_barrier N 0 (N - 1) S (Nat.zero_le N) (by omega) hS
      cycles.flatten.flatten hstd (by omega) with ⟨v, hcnt, hdirty, hns⟩
  exact ⟨v, by omega, hdirty, hns⟩

#print axioms hotFringe_narrowPipe_saturation_barrier
#print axioms hotFringe_rightFringe_saturation_barrier
#print axioms hotFringe_multiRound_saturation_barrier
#print axioms dyadic_third_ergodic_nonalignment
#print axioms qpyramid_third_cut_fringe_overflow
#print axioms quantile_lift_gate_count_lower_bound
#print axioms quantile_lift_finalLayer_unattenuated_barrier
#print axioms quantile_lift_logK_replication_barrier
#print axioms oddEven_quantile_lift_barrier
#print axioms bitonic_quantile_lift_barrier
#print axioms hasRightZeroLossLe_of_crossCutGateCount
#print axioms hasRightZeroLossLe_of_touchesRightOnlyIn
#print axioms oracle_rCycle_vcycle_capacity_barrier
#print axioms oracle_rCycle_list_capacity_barrier
#print axioms oracle_rCycle_vcycle_topGap_barrier
#print axioms oracle_rCycle_vcycle_monotone_barrier
#print axioms twoCycle_mirrorFold_oracle_sorts
#print axioms qcone_dp_sound
#print axioms qcone_dp_dirty_span_barrier
#print axioms multiCycle_qcone_depth_horizon

end QuantileAndRefVBarriers

end

