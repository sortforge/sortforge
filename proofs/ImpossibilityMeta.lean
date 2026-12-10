module

import HalverCore
import PassAndVCycleBarriers
import MergeAndSeamBarriers
import QuantileAndRefVBarriers

/-!
# ImpossibilityMeta: Unifying Structural Impossibility Capstone for Comparator Sorting Networks

Pure core Lean 4.35.0 unifying capstone (zero external dependencies, private upstream imports only,
zero `sorry`, zero `native_decide`, standard axioms only), matching the standalone zero-import
Palomar specification `proofs/palomar/ImpossibilityMeta/Challenge.lean` verbatim.

Organizes the six dead sub-quadratic / `< 10 N log₂ N` comparator-network families and both exact
escape corridors around **Two Universal Structural Obstruction Meta-Theorems + Direct Family
Corollaries + Exact Sharpness Separations (9 headline theorems)**:
1. **Meta-Theorem I (`universal_cut_horizon_meta_barrier`)** — Universal cut-flux composition,
   exact pigeonhole dirty-span obstruction across arbitrary cuts `z ≤ N` (including exact parallel
   cut-sorting oracles), and monotone-stride / lightcone horizon barrier, with corollaries
   `cor_singlePass_stride_and_skipFringe_barrier`, `cor_qpyramid_third_cut_fringe_overflow`, and
   `cor_oracle_rCycle_vcycle_barrier`.
2. **Meta-Theorem II (`universal_bipartite_merge_dilemma`)** — Universal pure-bipartite
   static-vs-sequential equivalence & `⌊k / (D + 1)⌋` floor coupled with sentinel-pinning reduction
   to `Merge(s, s)` and the full-constant `1.0 · s log₂ s` MPT entropy bound, with corollaries
   `cor_prehalve_merge_quadratic_wall`, `cor_unordered_seam_cliff`, and
   `cor_quantile_lift_replication_wall`.
3. **Theorem III (`escape_corridor_separations`)** — Exact sharpness proving strict necessity of
   every hypothesis via 32-wire post-Hourglass `hg32Net`, ordered `d = 1` anti-diagonal folding,
   and the `r = 2` mirror-fold exact oracle sorter.
-/

@[expose] public section

namespace ImpossibilityMeta

/-! ### Section 1: Core Comparator Network & Counting Primitives -/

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

/-- Inverted pair on `[0, N)` spanning at least `width` wires. -/
def HasDirtySpan (N width : Nat) (v : Nat → Bool) : Prop :=
  ∃ i₁ i₀, i₁ < i₀ ∧ i₀ < N ∧ v i₁ = true ∧ v i₀ = false ∧ width ≤ i₀ - i₁ + 1

/-- Every gate lies strictly inside `[0, n)`. -/
def InRange (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < n ∧ g.2 < n

/-- Every gate `(a, b)` is standard (`a < b`) and inside `[0, n)`. -/
def IsStandardNet (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < g.2 ∧ g.2 < n

/-- Standard comparator sorting network on `N` wires. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  IsStandardNet N net ∧ ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- Disjoint matching layer of standard comparators (`a < b`, pairwise disjoint wires). -/
def DisjointLayer : List (Nat × Nat) → Prop
  | [] => True
  | g :: gs =>
      g.1 < g.2 ∧
      (∀ h ∈ gs, g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2) ∧
      DisjointLayer gs

/-- Bijection predicate on `{0, …, m - 1}`. -/
def IsPerm (m : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < m → π i < m) ∧
  (∀ i j, i < m → j < m → π i = π j → i = j) ∧
  (∀ j, j < m → ∃ i, i < m ∧ π i = j)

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

/-- Single `d = 1` anti-diagonal mirror-fold layer `(i, 2 * m - 1 - i)` for `i < m`. -/
def foldedLayer (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, 2 * m - 1 - i)

/-- Bipartite adjacency indicator for `(i, m + j) ∈ net`. -/
def hasEdge (m : Nat) (net : List (Nat × Nat)) (i j : Nat) : Bool :=
  net.any fun g => g.1 == i && g.2 == m + j

/-- Neighborhood indicator `j ∈ Γ(S)` in `B` for `S ⊆ A = [0, m)`. -/
def inNbrhood (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) (j : Nat) : Bool :=
  (List.range m).any fun i => S i && hasEdge m net i j

/-- Neighborhood cardinality `|Γ(S)|` of `S ⊆ [0, m)` in a bipartite network `net`. -/
def nbrCount (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) : Nat :=
  sumFin m (fun j => if inNbrhood m net S j then 1 else 0)

/-! ### Section 2: Meta-Theorem I Definitions (Cut-Flux, Oracles, Stride & Skip-Fringe) -/

/-- Transformer `T` on `[0, N)` has cut-flux capacity `≤ c` across cut `z` if it conserves
    total weight on `[0, N)` and removes at most `c` ones from `[0, z)`. -/
def HasCutFluxLe (N z c : Nat) (T : (Nat → Bool) → (Nat → Bool)) : Prop :=
  (∀ v : Nat → Bool, countOnesRange 0 N (T v) = countOnesRange 0 N v) ∧
  (∀ v : Nat → Bool, countOnesRange 0 z v ≤ countOnesRange 0 z (T v) + c)

/-- Left-to-right composition of arbitrary wire-array transformations (including oracles). -/
def composeStages : List ((Nat → Bool) → (Nat → Bool)) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | f :: fs, v => composeStages fs (f v)

/-- Every gate in `net` stays strictly within `[0, z)` or strictly within `[z, N)`. -/
def IsCutLocal (N z : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, (g.1 < z ∧ g.2 < z) ∨ (z ≤ g.1 ∧ g.1 < N ∧ z ≤ g.2 ∧ g.2 < N)

/-- Exact parallel cut-sorting oracle independently sorting `[0, z)` and `[z, N)`. -/
def oracleCutSort (N z : Nat) (u : Nat → Bool) : Nat → Bool :=
  let zL := countZerosRange 0 z u
  let zR := countZerosRange z (N - z) u
  fun w => if w < z then decide (zL ≤ w) else if w < N then decide (zR ≤ w - z) else u w

/-- Number of gates in `net` crossing strictly from `[0, z)` to `[z, ∞)`. -/
def crossCutGateCount (z : Nat) (net : List (Nat × Nat)) : Nat :=
  (net.filter fun g => decide (g.1 < z ∧ z ≤ g.2)).length

/-- Cardinality of a Boolean mask `F` on `[0, len)`. -/
def maskCard (len : Nat) (F : Nat → Bool) : Nat :=
  sumFin len (fun i => if F i then 1 else 0)

/-- Every gate in `net` lies in `[0, N)` and any endpoint in `[0, z)` lies in `F_L`. -/
def TouchesLeftOnlyIn (N z : Nat) (F_L : Nat → Bool) (net : List (Nat × Nat)) : Prop :=
  InRange N net ∧ ∀ g ∈ net, (g.1 < z → F_L g.1 = true) ∧ (g.2 < z → F_L g.2 = true)

/-- Every gate in `net` lies in `[0, N)` and any endpoint `w ∈ [z, N)` has `F_R (w - z) = true`. -/
def TouchesRightOnlyIn (N z : Nat) (F_R : Nat → Bool) (net : List (Nat × Nat)) : Prop :=
  InRange N net ∧ ∀ g ∈ net, (z ≤ g.1 → F_R (g.1 - z) = true) ∧ (z ≤ g.2 → F_R (g.2 - z) = true)

/-- Disjoint matching layer on `[0, N)` whose comparators all satisfy stride `b - a ≤ s`. -/
def LayerMaxStride (N s : Nat) (L : List (Nat × Nat)) : Prop :=
  DisjointLayer L ∧ ∀ g ∈ L, g.2 < N ∧ g.2 - g.1 ≤ s

/-- Sum of declared stride caps across a sequence of `(strideCap, layer)` pairs. -/
def suffixStrideSum : List (Nat × List (Nat × Nat)) → Nat
  | [] => 0
  | (s, _) :: rest => s + suffixStrideSum rest

/-- Top-down dyadic cascade running `octaves (m - 1)` down to `octaves 0`. -/
def dyadicCascade (octaves : Nat → List (List (Nat × Nat))) : Nat → List (List (Nat × Nat))
  | 0 => []
  | j + 1 => octaves j ++ dyadicCascade octaves j

/-- One scale `M` of a top-down 1-pass skip-fringe network: `even`, `odd`, `coarseSeam`. -/
structure SkipFringeStage where
  even : List (Nat × Nat)
  odd : List (Nat × Nat)
  coarseSeam : List (Nat × Nat)

def IsBipartiteEvenGate (N M : Nat) (g : Nat × Nat) : Prop :=
  0 < M ∧ g.1 / M + 1 = g.2 / M ∧ (g.1 / M) % 2 = 0 ∧ g.2 < N

def LeftDegreeLe (d : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ a : Nat, (net.filter (fun g => decide (g.1 = a))).length ≤ d

def IsOddBlockGate (N M : Nat) (g : Nat × Nat) : Prop :=
  0 < M ∧ M ≤ g.1 ∧ g.1 < g.2 ∧ g.2 + M ≤ N ∧ (g.1 - M) / (2 * M) = (g.2 - M) / (2 * M)

def IsCoarseSeamGate (N M : Nat) (g : Nat × Nat) : Prop :=
  g.1 < g.2 ∧ g.2 < N ∧ ∃ k : Nat, 1 ≤ k ∧ 4 * k * M < N ∧ 4 * k * M - M ≤ g.1 ∧ g.2 < 4 * k * M + M

def ValidSkipFringeStage (N M dE : Nat) (st : SkipFringeStage) : Prop :=
  (∀ g ∈ st.even, IsBipartiteEvenGate N M g) ∧ LeftDegreeLe dE st.even ∧
  (∀ g ∈ st.odd, IsOddBlockGate N M g) ∧ (∀ g ∈ st.coarseSeam, IsCoarseSeamGate N M g)

def skipFringeNet (stages : Nat → SkipFringeStage) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (stages k).even ++ (stages k).odd ++ (stages k).coarseSeam ++ skipFringeNet stages k

/-- One round of block-local preprocessing, narrow-pipe cross network, and block-local postprocessing. -/
structure HotFringeRound where
  pre : List (Nat × Nat)
  cross : List (Nat × Nat)
  post : List (Nat × Nat)

def hotFringeMultiRoundNet : List HotFringeRound → List (Nat × Nat)
  | [] => []
  | r :: rs => r.pre ++ r.cross ++ r.post ++ hotFringeMultiRoundNet rs

/-- One oracle V-cycle `(down, up)` bracketing `oracleCutSort (2 * M) M`. -/
structure OracleVCycle where
  down : List (Nat × Nat)
  up : List (Nat × Nat)

def applyOracleVCycles (M : Nat) : List OracleVCycle → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | cyc :: rest, v =>
      applyOracleVCycles M rest (applyCEs cyc.up (oracleCutSort (2 * M) M (applyCEs cyc.down v)))

def applyOracleBridges (M : Nat) : List (List (Nat × Nat)) → (Nat → Bool) → (Nat → Bool)
  | [], u => u
  | W :: Ws, u => applyOracleBridges M Ws (oracleCutSort (2 * M) M (applyCEs W u))

/-! ### Section 3: Meta-Theorem II Definitions (Merging, Unordered Seams & `K`-Quantile Lifts) -/

/-- Canonical `{0,1}` merge input `0^{zA} 1^{A - zA} ++ 0^{zB} 1^{B - zB}` on `[0, A + B)`. -/
def mergeInput (A _B zA zB : Nat) : Nat → Bool :=
  fun w => if w < A then decide (zA ≤ w) else decide (A + zB ≤ w)

def IsMergeNet (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
    applyCEs net (mergeInput A B zA zB) r = decide (zA + zB ≤ r)

def IsMergeNetPerm (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∃ π, IsPerm (A + B) π ∧
    ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
      applyCEs net (mergeInput A B zA zB) (π r) = decide (zA + zB ≤ r)

def IsBoundedStrayMerge (M s : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (2 * M) net ∧
  ∀ zA zB, M - s ≤ zA → zA ≤ M → zB ≤ s → ∀ r, r < 2 * M →
    applyCEs net (mergeInput M M zA zB) r = decide (zA + zB ≤ r)

def thm2LB (m d k : Nat) : Nat :=
  if k ≤ m then k / (d + 1) else if k ≤ 2 * m then (k - m) + (2 * m - k) / (d + 1) else m

def prodSucc : List Nat → Nat
  | [] => 1
  | d :: ds => (d + 1) * prodSucc ds

def sumDegs : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumDegs ds

def UnorderedChain : List Nat → Nat → Nat → Prop
  | [], x0, xk => x0 ≤ xk
  | d :: ds, x0, xk => ∃ x1, x0 ≤ (d + 1) * x1 ∧ UnorderedChain ds x1 xk

/-- Horizon-3 prefix stray profile `(L0, L1, L2, R0, R1, R2)` scaled by `G = 60` around `z = 1/3`. -/
structure SeamState where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  deriving DecidableEq, Repr

def SeamState.le (a b : SeamState) : Prop :=
  a.l0 ≤ b.l0 ∧ a.l1 ≤ b.l1 ∧ a.l2 ≤ b.l2 ∧ a.r0 ≤ b.r0 ∧ a.r1 ≤ b.r1 ∧ a.r2 ≤ b.r2

def zoomH3 (st : SeamState) : SeamState :=
  ⟨min (60 + 2 * st.r0) (40 + 2 * st.l0), 2 * st.r0, min (2 * st.r0) (60 + 2 * st.r1),
   2 * st.l0, min (2 * st.l0) (60 + 2 * st.l1), 2 * st.l1⟩

def pairUpd (f : Nat → Nat) (lo hi : Nat) : Nat := min hi (lo + f (min 120 (hi - lo)))

def eoStepH3 (curve : Nat → Nat → Nat) (d : Nat) (par : Bool) (st : SeamState) : SeamState :=
  let f := curve d
  if !par then ⟨pairUpd f st.l1 (40 + st.r0), st.l1, pairUpd f 0 st.l1, st.r0, pairUpd f st.r2 st.r0, st.r2⟩
  else ⟨st.l0, pairUpd f st.l2 st.l0, st.l2, pairUpd f st.r1 (20 + st.l0), st.r1, pairUpd f 0 st.r1⟩

def runAltH3 (curve : Nat → Nat → Nat) (p0 : Bool) : List Nat → SeamState → SeamState
  | [], st => st
  | d :: ds, st => runAltH3 curve (!p0) ds (eoStepH3 curve d p0 st)

def IsSeamPostFP (curve : Nat → Nat → Nat) (degs : List Nat) (thresh : Nat) (st : SeamState) : Prop :=
  (runAltH3 curve false degs (zoomH3 st)).le st ∧
  (runAltH3 curve true degs (zoomH3 st)).le st ∧
  st.l2 ≤ thresh ∧ st.r2 ≤ thresh

def IsAdmissibleCurve (curve : Nat → Nat → Nat) : Prop :=
  ∀ d r, r < 120 → curve d r ≤ curve d (r + 1) ∧ curve d (r + 1) ≤ curve d r + 1

def bpRow60 : Nat → List Nat
  | 1  => [5, 10, 15, 20, 25, 30] | 2  => [5, 10, 15, 20, 25, 30]
  | 3  => [4, 8, 13, 17, 22, 27]  | 4  => [3, 7, 11, 15, 20, 25]
  | 5  => [2, 6, 9, 14, 18, 23]   | 6  => [2, 5, 8, 12, 16, 21]
  | 7  => [2, 4, 7, 11, 15, 20]   | 8  => [1, 4, 7, 10, 14, 19]
  | 9  => [1, 3, 6, 9, 13, 18]    | 10 => [1, 3, 5, 9, 12, 17]
  | 11 => [1, 3, 5, 8, 11, 16]    | 12 => [1, 2, 5, 7, 11, 15]
  | 13 => [1, 2, 4, 7, 10, 15]    | 14 => [1, 2, 4, 6, 10, 14]
  | 15 => [1, 2, 4, 6, 9, 14]     | 16 => [0, 2, 3, 6, 9, 13]
  | _  => [0, 0, 0, 0, 0, 0]

def liftBucketGate (b u v : Nat) (H : List (Nat × Nat)) : List (Nat × Nat) :=
  H.map fun g => (u * b + g.1, v * b + (g.2 - b))

def liftQuantileNet (b : Nat) : List ((Nat × Nat) × List (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | (g, H) :: rest => liftBucketGate b g.1 g.2 H ++ liftQuantileNet b rest

def templateOf (L : List ((Nat × Nat) × List (Nat × Nat))) : List (Nat × Nat) := L.map Prod.fst

def IsQuantileGraded (K b : Nat) (v : Nat → Bool) : Prop :=
  ∃ q < K, (∀ u < q, ∀ i < b, v (u * b + i) = false) ∧
           (∀ u, q < u → u < K → ∀ i < b, v (u * b + i) = true)

structure TwoTokenState where
  base : Nat → Bool
  posA : Nat
  posB : Nat

def initTwoToken (K zA zB : Nat) : TwoTokenState :=
  { base := fun w => if w < K then decide (zA < w) else decide (K + zB < w), posA := zA, posB := K + zB }

def stepTwoToken (u v : Nat) (st : TwoTokenState) : TwoTokenState :=
  if u = st.posA then
    if st.base v = false then { base := fun w => if w = u then false else st.base w, posA := v, posB := st.posB } else st
  else if v = st.posA then
    if st.base u = true then { base := fun w => if w = v then true else st.base w, posA := u, posB := st.posB } else st
  else if u = st.posB then
    if st.base v = false then { base := fun w => if w = u then false else st.base w, posA := st.posA, posB := v } else st
  else if v = st.posB then
    if st.base u = true then { base := fun w => if w = v then true else st.base w, posA := st.posA, posB := u } else st
  else { base := applyCE u v st.base, posA := st.posA, posB := st.posB }

def NoTokenCollision : List (Nat × Nat) → TwoTokenState → Prop
  | [], _ => True
  | (u, v) :: rest, st =>
      u ≠ v ∧ ¬ ((u = st.posA ∧ v = st.posB) ∨ (u = st.posB ∧ v = st.posA)) ∧
      NoTokenCollision rest (stepTwoToken u v st)

def oddEvenFinalLayer (K : Nat) : List (Nat × Nat) := (List.range (K - 1)).map fun i => (2 * i + 1, 2 * i + 2)
def mapEven (net : List (Nat × Nat)) : List (Nat × Nat) := net.map fun g => (2 * g.1, 2 * g.2)
def mapOdd (net : List (Nat × Nat)) : List (Nat × Nat) := net.map fun g => (2 * g.1 + 1, 2 * g.2 + 1)

def oddEvenMergeTemplate : Nat → List (Nat × Nat)
  | 0 => [(0, 1)]
  | t + 1 => mapEven (oddEvenMergeTemplate t) ++ mapOdd (oddEvenMergeTemplate t) ++ oddEvenFinalLayer (2 ^ (t + 1))

def oddEvenMergePref : Nat → List (Nat × Nat)
  | 0 => []
  | t + 1 => mapEven (oddEvenMergeTemplate t) ++ mapOdd (oddEvenMergeTemplate t)

def bitonicBlockLayer (half : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, base => ((List.range half).map fun j => (base + j, base + half + j)) ++ bitonicBlockLayer half n (base + 2 * half)

def bitonicFinalLayer (K : Nat) : List (Nat × Nat) := bitonicBlockLayer 1 K 0

def bitonicCleanPrefAux (t : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | s + 1 => bitonicBlockLayer (2 ^ (s + 1)) (2 ^ (t - (s + 1))) 0 ++ bitonicCleanPrefAux t s

def bitonicMergePref (t : Nat) : List (Nat × Nat) := foldedLayer (2 ^ t) ++ bitonicCleanPrefAux t (t - 1)

/-! ### Section 4: Private Bridge Lemmas & First-Principles Cut-Flux Proof -/

private theorem applyCE_eq_hc : applyCE = HalverCore.applyCE := rfl
private theorem isSorted_iff_hc {N v} : IsSorted N v ↔ HalverCore.IsSorted N v := Iff.rfl
private theorem isSorted_iff_ms {N v} : IsSorted N v ↔ MergeAndSeamBarriers.IsSorted N v := Iff.rfl
private theorem isSorted_iff_qr {N v} : IsSorted N v ↔ QuantileAndRefVBarriers.IsSorted N v := Iff.rfl
private theorem hasDirtySpan_iff_pv {N w v} : HasDirtySpan N w v ↔ PassAndVCycleBarriers.HasDirtySpan N w v := Iff.rfl
private theorem hasDirtySpan_iff_qr {N w v} : HasDirtySpan N w v ↔ QuantileAndRefVBarriers.HasDirtySpan N w v := Iff.rfl
private theorem isBipartite_iff_hc {m net} : IsBipartiteNet m net ↔ HalverCore.IsBipartiteNet m net := Iff.rfl
private theorem isBipartite_iff_ms {m net} : IsBipartiteNet m net ↔ MergeAndSeamBarriers.IsBipartiteNet m net := Iff.rfl
private theorem isQuantileGraded_iff_qr {K b v} : IsQuantileGraded K b v ↔ QuantileAndRefVBarriers.IsQuantileGraded K b v := Iff.rfl
private theorem foldedLayer_eq_ms (m : Nat) : foldedLayer m = MergeAndSeamBarriers.foldedLayer m := rfl
private theorem foldedLayer_eq_qr (m : Nat) : foldedLayer m = QuantileAndRefVBarriers.foldedLayer m := rfl
private theorem shiftNet_eq_ms (off : Nat) (net : List (Nat × Nat)) : shiftNet off net = MergeAndSeamBarriers.shiftNet off net := rfl
private theorem templateOf_eq_qr (L : List ((Nat × Nat) × List (Nat × Nat))) : templateOf L = QuantileAndRefVBarriers.templateOf L := rfl

private theorem applyCEs_eq_hc : ∀ (net : List (Nat × Nat)) (v : Nat → Bool), applyCEs net v = HalverCore.applyCEs net v
  | [], _ => rfl | _ :: rest, _ => applyCEs_eq_hc rest _

private theorem applyCEs_eq_ms : ∀ (net : List (Nat × Nat)) (v : Nat → Bool), applyCEs net v = MergeAndSeamBarriers.applyCEs net v
  | [], _ => rfl | _ :: rest, _ => applyCEs_eq_ms rest _

private theorem applyCEs_eq_qr : ∀ (net : List (Nat × Nat)) (v : Nat → Bool), applyCEs net v = QuantileAndRefVBarriers.applyCEs net v
  | [], _ => rfl | _ :: rest, _ => applyCEs_eq_qr rest _

private theorem applyCEs_eq_pv : ∀ (net : List (Nat × Nat)) (v : Nat → Bool), applyCEs net v = PassAndVCycleBarriers.applyCEs net v
  | [], _ => rfl | _ :: rest, _ => applyCEs_eq_pv rest _

private theorem applyLayers_eq_pv : ∀ (Ls : List (List (Nat × Nat))) (v : Nat → Bool),
    applyLayers Ls v = PassAndVCycleBarriers.applyLayers Ls v
  | [], _ => rfl
  | L :: rest, v => by simp only [applyLayers, PassAndVCycleBarriers.applyLayers, applyCEs_eq_pv]; exact applyLayers_eq_pv rest _

private theorem applyLayers_eq_qr : ∀ (Ls : List (List (Nat × Nat))) (v : Nat → Bool),
    applyLayers Ls v = QuantileAndRefVBarriers.applyLayers Ls v
  | [], _ => rfl
  | L :: rest, v => by simp only [applyLayers, QuantileAndRefVBarriers.applyLayers, applyCEs_eq_qr]; exact applyLayers_eq_qr rest _

private theorem sumFin_eq_hc : ∀ (n : Nat) (f : Nat → Nat), sumFin n f = HalverCore.sumFin n f
  | 0, _ => rfl | k + 1, f => by simp only [sumFin, HalverCore.sumFin, sumFin_eq_hc k f]

private theorem sumFin_eq_ms : ∀ (n : Nat) (f : Nat → Nat), sumFin n f = MergeAndSeamBarriers.sumFin n f
  | 0, _ => rfl | k + 1, f => by simp only [sumFin, MergeAndSeamBarriers.sumFin, sumFin_eq_ms k f]

private theorem sumFin_eq_qr : ∀ (n : Nat) (f : Nat → Nat), sumFin n f = QuantileAndRefVBarriers.sumFin n f
  | 0, _ => rfl | k + 1, f => by simp only [sumFin, QuantileAndRefVBarriers.sumFin, sumFin_eq_qr k f]

private theorem sumFin_eq_pv : ∀ (n : Nat) (f : Nat → Nat), sumFin n f = PassAndVCycleBarriers.sumRange f n
  | 0, _ => rfl | k + 1, f => by simp only [sumFin, PassAndVCycleBarriers.sumRange, sumFin_eq_pv k f]

private theorem sumList_eq_qr : ∀ (xs : List Nat), sumList xs = QuantileAndRefVBarriers.sumList xs
  | [] => rfl | x :: rest => by simp only [sumList, QuantileAndRefVBarriers.sumList, sumList_eq_qr rest]

private theorem countOnesRange_eq_hc (s len : Nat) (v : Nat → Bool) : countOnesRange s len v = HalverCore.countOnesRange s len v := sumFin_eq_hc len _
private theorem countZerosRange_eq_hc (s len : Nat) (v : Nat → Bool) : countZerosRange s len v = HalverCore.countZerosRange s len v := sumFin_eq_hc len _
private theorem countOnesRange_eq_ms (s len : Nat) (v : Nat → Bool) : countOnesRange s len v = MergeAndSeamBarriers.countOnesRange s len v := sumFin_eq_ms len _
private theorem countZerosRange_eq_ms (s len : Nat) (v : Nat → Bool) : countZerosRange s len v = MergeAndSeamBarriers.countZerosRange s len v := sumFin_eq_ms len _
private theorem countOnesRange_eq_qr (s len : Nat) (v : Nat → Bool) : countOnesRange s len v = QuantileAndRefVBarriers.countOnesRange s len v := sumFin_eq_qr len _
private theorem countZerosRange_eq_qr (s len : Nat) (v : Nat → Bool) : countZerosRange s len v = QuantileAndRefVBarriers.countZerosRange s len v := sumFin_eq_qr len _

private theorem countZerosRange_eq_pv (s len : Nat) (v : Nat → Bool) :
    countZerosRange s len v = PassAndVCycleBarriers.countZerosRange s len v := by
  rw [countZerosRange, PassAndVCycleBarriers.countZerosRange, sumFin_eq_pv]
  congr 1; funext i; cases v (s + i) <;> rfl

private theorem countZeros_zero_eq_pv (N : Nat) (v : Nat → Bool) :
    countZerosRange 0 N v = PassAndVCycleBarriers.countZeros1D N v := by
  rw [countZerosRange_eq_pv, PassAndVCycleBarriers.countZerosRange, PassAndVCycleBarriers.countZeros1D]
  congr 1; funext i; simp only [Nat.zero_add]

private theorem countOnes_zero_eq_pv (N : Nat) (v : Nat → Bool) :
    countOnesRange 0 N v = PassAndVCycleBarriers.countOnes1D N v := by
  rw [countOnesRange, PassAndVCycleBarriers.countOnes1D, sumFin_eq_pv]
  congr 1; funext i; simp only [Nat.zero_add]

private theorem isSorted_iff_pv (N : Nat) (v : Nat → Bool) :
    IsSorted N v ↔ PassAndVCycleBarriers.IsSorted N v :=
  ⟨fun h i j hij hj hv => h i j (Nat.le_of_lt hij) hj hv,
   fun h i j hij hj hv => if heq : i = j then heq ▸ hv else h i j (Nat.lt_of_le_of_ne hij heq) hj hv⟩

private theorem disjointLayer_iff_pv : ∀ L, DisjointLayer L ↔ PassAndVCycleBarriers.DisjointLayer L
  | [] => Iff.rfl | g :: gs => by simp only [DisjointLayer, PassAndVCycleBarriers.DisjointLayer, disjointLayer_iff_pv gs]

private theorem disjointLayer_iff_qr : ∀ L, DisjointLayer L ↔ QuantileAndRefVBarriers.DisjointLayer L
  | [] => Iff.rfl | g :: gs => by simp only [DisjointLayer, QuantileAndRefVBarriers.DisjointLayer, disjointLayer_iff_qr gs]

private theorem oracleCutSort_eq_qr (M : Nat) (u : Nat → Bool) :
    oracleCutSort (2 * M) M u = QuantileAndRefVBarriers.oracleHalfSort M u := by
  funext w; simp only [oracleCutSort, QuantileAndRefVBarriers.oracleHalfSort, show 2 * M - M = M by omega, countZerosRange_eq_qr]

private theorem oracleCutSort_eq_pv (M : Nat) (u : Nat → Bool) :
    oracleCutSort (2 * M) M u = PassAndVCycleBarriers.oracleHalfSort M u := by
  funext w; simp only [oracleCutSort, PassAndVCycleBarriers.oracleHalfSort, show 2 * M - M = M by omega, countZerosRange_eq_pv]

private theorem cut_conservation {N z : Nat} (hz : z ≤ N) {u v : Nat → Bool}
    (htot : countOnesRange 0 N v = countOnesRange 0 N u) :
    countOnesRange 0 z u + countZerosRange z (N - z) v = countOnesRange 0 z v + countZerosRange z (N - z) u := by
  rw [countOnesRange_eq_hc, countOnesRange_eq_hc] at htot
  rw [countOnesRange_eq_hc, countOnesRange_eq_hc, countZerosRange_eq_hc, countZerosRange_eq_hc]
  have hu := HalverCore.countOnesRange_add 0 z (N - z) u
  have hv := HalverCore.countOnesRange_add 0 z (N - z) v
  have hzu := HalverCore.countOnes_add_countZeros z (N - z) u
  have hzv := HalverCore.countOnes_add_countZeros z (N - z) v
  rw [show z + (N - z) = N by omega, Nat.zero_add] at hu hv; omega

private theorem cut_pigeonhole_dirty_span {N z a b : Nat} (hz : z ≤ N) {out : Nat → Bool}
    (ha1 : 1 ≤ a) (ha : a ≤ countOnesRange 0 z out) (hb1 : 1 ≤ b) (hb : b ≤ countZerosRange z (N - z) out) :
    HasDirtySpan N (a + b) out ∧ ¬ IsSorted N out := by
  rw [countOnesRange_eq_hc] at ha; rw [countZerosRange_eq_hc] at hb
  have haz : a ≤ z := Nat.le_trans ha (HalverCore.countOnesRange_le 0 z out)
  have hbz : b ≤ N - z := Nat.le_trans hb (HalverCore.countZerosRange_le z (N - z) out)
  have hL : 0 < HalverCore.countOnesRange 0 (z - a + 1) out := by
    have hsp := HalverCore.countOnesRange_add 0 (z - a + 1) (a - 1) out
    rw [show z - a + 1 + (a - 1) = z by omega, Nat.zero_add] at hsp
    have := HalverCore.countOnesRange_le (z - a + 1) (a - 1) out; omega
  rcases HalverCore.exists_of_sumFin_indicator_pos (n := z - a + 1) (p := fun i => out (0 + i)) hL with ⟨i₁, hi₁, h1t⟩
  simp only [Nat.zero_add] at h1t
  have hR : 0 < HalverCore.sumFin (N - z - (b - 1)) (fun j => if !out (z + b - 1 + j) then 1 else 0) := by
    have hsp := HalverCore.countZerosRange_add z (b - 1) (N - z - (b - 1)) out
    rw [show b - 1 + (N - z - (b - 1)) = N - z by omega, show z + (b - 1) = z + b - 1 by omega] at hsp
    have hhd := HalverCore.countZerosRange_le z (b - 1) out
    have heq : HalverCore.countZerosRange (z + b - 1) (N - z - (b - 1)) out =
        HalverCore.sumFin (N - z - (b - 1)) (fun j => if !out (z + b - 1 + j) then 1 else 0) :=
      HalverCore.sumFin_congr fun j _ => by cases out (z + b - 1 + j) <;> rfl
    omega
  rcases HalverCore.exists_of_sumFin_indicator_pos hR with ⟨j, hj, hjt⟩
  have h0f : out (z + b - 1 + j) = false := by cases h : out (z + b - 1 + j) <;> simp_all
  refine ⟨⟨i₁, z + b - 1 + j, by omega, by omega, h1t, h0f, by omega⟩, fun hsort => ?_⟩
  have h := hsort i₁ (z + b - 1 + j) (by omega) (by omega) h1t; rw [h0f] at h; cases h

private theorem composeStages_cutFlux {N z : Nat}
    (stages : List (Nat × ((Nat → Bool) → (Nat → Bool))))
    (hflux : ∀ p ∈ stages, HasCutFluxLe N z p.1 p.2) (v : Nat → Bool) :
    countOnesRange 0 N (composeStages (stages.map Prod.snd) v) = countOnesRange 0 N v ∧
    countOnesRange 0 z v ≤ countOnesRange 0 z (composeStages (stages.map Prod.snd) v) + sumList (stages.map Prod.fst) := by
  induction stages generalizing v with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons p rest ih =>
    have ⟨hp1, hp2⟩ := hflux p (List.mem_cons_self ..)
    have ⟨hr1, hr2⟩ := ih (fun q hq => hflux q (List.mem_cons_of_mem _ hq)) (p.2 v)
    simp only [List.map_cons, composeStages, sumList]
    exact ⟨hr1.trans (hp1 v), by have := hp2 v; omega⟩

private theorem sumFin_decide_ge (len k : Nat) :
    HalverCore.sumFin len (fun i => if decide (k ≤ i) then 1 else 0) = len - k := by
  induction len with
  | zero => simp [HalverCore.sumFin]
  | succ n ih => simp only [HalverCore.sumFin, ih]; by_cases h : k ≤ n <;> simp [h] <;> omega

private theorem hasCutFluxLe_cutLocal {N z : Nat} (hz : z ≤ N) {net : List (Nat × Nat)}
    (hloc : IsCutLocal N z net) : HasCutFluxLe N z 0 (applyCEs net) := by
  have hrng : HalverCore.InRange N net := fun g hg => by
    rcases hloc g hg with ⟨h1, h2⟩ | ⟨_, h1, _, h2⟩ <;> exact ⟨by omega, by omega⟩
  refine ⟨fun v => by rw [countOnesRange_eq_hc, countOnesRange_eq_hc, applyCEs_eq_hc]; exact HalverCore.countOnesRange_applyCEs hrng v, fun v => ?_⟩
  have hkeep : ∀ gs, IsCutLocal N z gs → ∀ u, countOnesRange 0 z (applyCEs gs u) = countOnesRange 0 z u := by
    intro gs hgs; induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
      rcases g with ⟨a, b⟩; intro u
      have hg := hgs (a, b) (List.mem_cons_self ..)
      rw [applyCEs, ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')), countOnesRange_eq_hc, countOnesRange_eq_hc]
      rcases hg with ⟨h1, h2⟩ | ⟨h1, _, h2, _⟩
      · rw [applyCE_eq_hc]; exact HalverCore.countOnesRange_applyCE_inside ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ u
      · exact HalverCore.countOnesRange_congr fun i hi => by
          simp only [Nat.zero_add, applyCE, show i ≠ a by omega, show i ≠ b by omega, ↓reduceIte]
  rw [hkeep net hloc v]; omega

private theorem hasCutFluxLe_oracleCutSort {N z : Nat} (hz : z ≤ N) :
    HasCutFluxLe N z 0 (oracleCutSort N z) := by
  have hL : ∀ v, countOnesRange 0 z (oracleCutSort N z v) = countOnesRange 0 z v := fun v => by
    rw [countOnesRange_eq_hc, countOnesRange_eq_hc]
    have hc : HalverCore.countOnesRange 0 z (oracleCutSort N z v) =
        HalverCore.sumFin z (fun i => if decide (countZerosRange 0 z v ≤ i) then 1 else 0) :=
      HalverCore.sumFin_congr fun i hi => by simp only [Nat.zero_add, oracleCutSort, hi, ↓reduceIte]
    rw [hc, sumFin_decide_ge, countZerosRange_eq_hc]; have := HalverCore.countOnes_add_countZeros 0 z v; omega
  have hR : ∀ v, countOnesRange z (N - z) (oracleCutSort N z v) = countOnesRange z (N - z) v := fun v => by
    rw [countOnesRange_eq_hc, countOnesRange_eq_hc]
    have hc : HalverCore.countOnesRange z (N - z) (oracleCutSort N z v) =
        HalverCore.sumFin (N - z) (fun i => if decide (countZerosRange z (N - z) v ≤ i) then 1 else 0) :=
      HalverCore.sumFin_congr fun i hi => by
        simp only [oracleCutSort, show ¬(z + i < z) by omega, show z + i < N by omega, show z + i - z = i by omega, ↓reduceIte]
    rw [hc, sumFin_decide_ge, countZerosRange_eq_hc]; have := HalverCore.countOnes_add_countZeros z (N - z) v; omega
  refine ⟨fun v => ?_, fun v => by rw [hL v]; omega⟩
  rw [countOnesRange_eq_hc, countOnesRange_eq_hc]
  have h1 := HalverCore.countOnesRange_add 0 z (N - z) (oracleCutSort N z v)
  have h2 := HalverCore.countOnesRange_add 0 z (N - z) v
  rw [show z + (N - z) = N by omega, Nat.zero_add] at h1 h2
  have hLv := hL v; have hRv := hR v; rw [countOnesRange_eq_hc, countOnesRange_eq_hc] at hLv hRv; omega

private theorem hasCutFluxLe_standard {N z : Nat} {net : List (Nat × Nat)}
    (hstd : IsStandardNet N net) : HasCutFluxLe N z (crossCutGateCount z net) (applyCEs net) := by
  have hrng : HalverCore.InRange N net := fun g hg => by have := hstd g hg; exact ⟨by omega, by omega⟩
  refine ⟨fun v => by rw [countOnesRange_eq_hc, countOnesRange_eq_hc, applyCEs_eq_hc]; exact HalverCore.countOnesRange_applyCEs hrng v, fun v => ?_⟩
  induction net generalizing v with
  | nil => simp [applyCEs, crossCutGateCount]
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have ⟨h12, h2N⟩ := hstd (a, b) (List.mem_cons_self ..)
    have hrest := ih (fun g' hg' => hstd g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hrng g' (List.mem_cons_of_mem _ hg')) (applyCE a b v)
    have hstep : countOnesRange 0 z v ≤ countOnesRange 0 z (applyCE a b v) + (if a < z ∧ z ≤ b then 1 else 0) := by
      rw [countOnesRange_eq_hc, countOnesRange_eq_hc]
      by_cases h1 : a < z
      · by_cases h2 : z ≤ b
        · simp only [h1, h2, and_self, ↓reduceIte]
          have hu1 := HalverCore.sumFin_update h1 0 (fun i => if v (0 + i) then 1 else 0)
          have hu2 := HalverCore.sumFin_update h1 0 (fun i => if applyCE a b v (0 + i) then 1 else 0)
          have heq : HalverCore.sumFin z (fun i => if i = a then 0 else if applyCE a b v (0 + i) then 1 else 0) =
              HalverCore.sumFin z (fun i => if i = a then 0 else if v (0 + i) then 1 else 0) :=
            HalverCore.sumFin_congr fun i hi => by
              by_cases hia : i = a
              · simp [hia]
              · simp [hia, applyCE, show i ≠ b by omega]
          rw [heq] at hu2
          have hbit : (if v (0 + a) = true then 1 else 0) ≤ 1 := by cases v (0 + a) <;> decide
          unfold HalverCore.countOnesRange; omega
        · simp only [h1, h2, and_false, ↓reduceIte]; rw [applyCE_eq_hc]
          have := HalverCore.countOnesRange_applyCE_inside (lo := 0) (len := z) (a := a) (b := b)
            ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ v
          omega
      · simp only [h1, false_and, ↓reduceIte]
        have := HalverCore.countOnesRange_congr (start := 0) (len := z) (u := applyCE a b v) (v := v) fun i hi => by
          simp only [Nat.zero_add, applyCE, show i ≠ a by omega, show i ≠ b by omega, ↓reduceIte]
        omega
    unfold crossCutGateCount at hrest ⊢
    simp only [applyCEs, List.filter_cons]
    by_cases hc : a < z ∧ z ≤ b
    · simp only [hc, and_self, decide_true, List.length_cons, ↓reduceIte] at hstep ⊢; omega
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep ⊢; omega

private theorem hasCutFluxLe_touchesLeft {N z : Nat} {F_L : Nat → Bool} {net : List (Nat × Nat)}
    (ht : TouchesLeftOnlyIn N z F_L net) : HasCutFluxLe N z (maskCard z F_L) (applyCEs net) := by
  refine ⟨fun v => by rw [countOnesRange_eq_hc, countOnesRange_eq_hc, applyCEs_eq_hc]; exact HalverCore.countOnesRange_applyCEs ht.1 v, fun v => ?_⟩
  rw [countOnesRange_eq_hc, countOnesRange_eq_hc, maskCard, sumFin_eq_hc, applyCEs_eq_hc]
  have hle : HalverCore.sumFin z (fun i => if v (0 + i) then 1 else 0) ≤
      HalverCore.sumFin z (fun i => (if HalverCore.applyCEs net v (0 + i) then 1 else 0) + (if F_L i then 1 else 0)) :=
    HalverCore.sumFin_le fun i hi => by
      simp only [Nat.zero_add]
      cases hF : F_L i
      · have hout : HalverCore.applyCEs net v i = v i := by
          apply HalverCore.applyCEs_outside
          intro g hg; have ⟨h1, h2⟩ := ht.2 g hg
          constructor
          · intro heq; subst heq; rw [h1 hi] at hF; cases hF
          · intro heq; subst heq; rw [h2 hi] at hF; cases hF
        simp [hout]
      · cases v i <;> cases HalverCore.applyCEs net v i <;> decide
  rw [HalverCore.sumFin_add] at hle; exact hle

private theorem hasCutFluxLe_touchesRight {N z : Nat} (hz : z ≤ N) {F_R : Nat → Bool}
    {net : List (Nat × Nat)} (ht : TouchesRightOnlyIn N z F_R net) :
    HasCutFluxLe N z (maskCard (N - z) F_R) (applyCEs net) := by
  have htot : ∀ v, countOnesRange 0 N (applyCEs net v) = countOnesRange 0 N v := fun v => by
    rw [countOnesRange_eq_hc, countOnesRange_eq_hc, applyCEs_eq_hc]; exact HalverCore.countOnesRange_applyCEs ht.1 v
  refine ⟨htot, fun v => ?_⟩
  have hcons := cut_conservation hz (htot v)
  have hzr : countZerosRange z (N - z) v ≤ countZerosRange z (N - z) (applyCEs net v) + maskCard (N - z) F_R := by
    rw [countZerosRange_eq_hc, countZerosRange_eq_hc, maskCard, sumFin_eq_hc, applyCEs_eq_hc]
    have hle : HalverCore.sumFin (N - z) (fun i => if v (z + i) then 0 else 1) ≤
        HalverCore.sumFin (N - z) (fun i => (if HalverCore.applyCEs net v (z + i) then 0 else 1) + (if F_R i then 1 else 0)) :=
      HalverCore.sumFin_le fun i hi => by
        cases hF : F_R i
        · have hout : HalverCore.applyCEs net v (z + i) = v (z + i) := by
            apply HalverCore.applyCEs_outside
            intro g hg; have ⟨h1, h2⟩ := ht.2 g hg
            constructor
            · intro heq; have := h1 (by omega); rw [show g.1 - z = i by omega] at this; rw [this] at hF; cases hF
            · intro heq; have := h2 (by omega); rw [show g.2 - z = i by omega] at this; rw [this] at hF; cases hF
          simp [hout]
        · cases v (z + i) <;> cases HalverCore.applyCEs net v (z + i) <;> decide
    rw [HalverCore.sumFin_add] at hle; exact hle
  omega

private theorem hasCutFluxLe_mono {N z c c' : Nat} {T : (Nat → Bool) → (Nat → Bool)}
    (h : HasCutFluxLe N z c T) (hc : c ≤ c') : HasCutFluxLe N z c' T :=
  ⟨h.1, fun v => by have := h.2 v; omega⟩

/-! ### Section 5: Meta-Theorem I & Corollaries I.1–I.3 -/

/-- **META-THEOREM I (Universal Cut-Footprint & Causal-Horizon Obstruction):**
    Governs every `N`-wire comparator architecture across every cut `z ≤ N` (even with arbitrary
    cut-preserving block transformations or exact parallel cut-sorting oracles):
    (1) Cut-flux composition, weight conservation, and tight pigeonhole dirty span `(k - F) + (zR - F)`;
    (2) Concrete cut-flux realizations for cut-local networks, `oracleCutSort`, standard networks,
        and left/right hot fringes;
    (3) Lightcone + monotone-stride causal-horizon obstruction `N - S - 2^t + 1`. -/
theorem universal_cut_horizon_meta_barrier (N z : Nat) (hz : z ≤ N) :
    (∀ (stages : List (Nat × ((Nat → Bool) → (Nat → Bool)))),
      (∀ p ∈ stages, HasCutFluxLe N z p.1 p.2) →
      ∀ v : Nat → Bool,
        let F := sumList (stages.map Prod.fst)
        let out := composeStages (stages.map Prod.snd) v
        countOnesRange 0 N out = countOnesRange 0 N v ∧
        countOnesRange 0 z v ≤ countOnesRange 0 z out + F ∧
        countZerosRange z (N - z) v ≤ countZerosRange z (N - z) out + F ∧
        (F < countOnesRange 0 z v → F < countZerosRange z (N - z) v →
          HasDirtySpan N ((countOnesRange 0 z v - F) + (countZerosRange z (N - z) v - F)) out ∧
          ¬ IsSorted N out)) ∧
    ((∀ net, IsCutLocal N z net → HasCutFluxLe N z 0 (applyCEs net)) ∧
     HasCutFluxLe N z 0 (oracleCutSort N z) ∧
     (∀ net, IsStandardNet N net → HasCutFluxLe N z (crossCutGateCount z net) (applyCEs net)) ∧
     (∀ F_L net, TouchesLeftOnlyIn N z F_L net → HasCutFluxLe N z (maskCard z F_L) (applyCEs net)) ∧
     (∀ F_R net, TouchesRightOnlyIn N z F_R net → HasCutFluxLe N z (maskCard (N - z) F_R) (applyCEs net))) ∧
    (∀ (prefixLayers : List (List (Nat × Nat)))
       (suffixLayers : List (Nat × List (Nat × Nat))),
      (∀ L ∈ prefixLayers, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N) →
      (∀ sl ∈ suffixLayers, LayerMaxStride N sl.1 sl.2) →
      2 ^ prefixLayers.length + suffixStrideSum suffixLayers < N →
      let full := prefixLayers ++ suffixLayers.map Prod.snd
      let width := N - suffixStrideSum suffixLayers - 2 ^ prefixLayers.length + 1
      ∃ v : Nat → Bool,
        countZerosRange 0 N v ≤ 2 ^ prefixLayers.length ∧
        HasDirtySpan N width (applyLayers full v) ∧
        ¬ IsSorted N (applyLayers full v)) := by
  refine ⟨?_, ⟨fun _ h => hasCutFluxLe_cutLocal hz h, hasCutFluxLe_oracleCutSort hz,
    fun _ h => hasCutFluxLe_standard h, fun _ _ h => hasCutFluxLe_touchesLeft h,
    fun _ _ h => hasCutFluxLe_touchesRight hz h⟩, ?_⟩
  · intro stages hflux v
    have ⟨htot, hones⟩ := composeStages_cutFlux stages hflux v
    have hcons := cut_conservation hz htot
    refine ⟨htot, hones, by omega, fun hk hzR => cut_pigeonhole_dirty_span hz (by omega) (by omega) (by omega) (by omega)⟩
  · intro pre suf hpre hsuf hgap
    have hsufSum : ∀ xs, suffixStrideSum xs = PassAndVCycleBarriers.suffixStrideSum xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons p rest ih => rcases p with ⟨s, L⟩; simp only [suffixStrideSum, PassAndVCycleBarriers.suffixStrideSum, ih]
    have hpre' : ∀ L ∈ pre, PassAndVCycleBarriers.DisjointLayer L ∧ ∀ g ∈ L, g.2 < N :=
      fun L hL => ⟨(disjointLayer_iff_pv L).mp (hpre L hL).1, (hpre L hL).2⟩
    have hsuf' : ∀ sl ∈ suf, PassAndVCycleBarriers.LayerMaxStride N sl.1 sl.2 :=
      fun sl hsl => ⟨(disjointLayer_iff_pv sl.2).mp (hsuf sl hsl).1, (hsuf sl hsl).2⟩
    rw [hsufSum] at hgap
    rcases PassAndVCycleBarriers.maxStride_monotone_turtle_barrier N pre suf hpre' hsuf' hgap with
      ⟨v, hzv, _, _, _, _, _, _, _, _, _, hdirty, hns⟩
    refine ⟨v, by simpa only [countZeros_zero_eq_pv] using hzv, ?_, ?_⟩
    · simpa only [hasDirtySpan_iff_pv, applyLayers_eq_pv, hsufSum] using hdirty
    · intro hs; exact hns ((isSorted_iff_pv N _).mp (by simpa only [applyLayers_eq_pv] using hs))

/-- **COROLLARY I.1 (Single-Pass Stride & Skip-Fringe Closure):**
    Closes single-pass fixed-degree dyadic/Comb cascades and 1-pass bipartite skip-fringe enhancers
    on `N = 2 ^ m` wires. -/
theorem cor_singlePass_stride_and_skipFringe_barrier (m : Nat) :
    (∀ (d k : Nat), k ≤ m →
      ∀ (octaves : Nat → List (List (Nat × Nat))),
        (∀ j < m, (octaves j).length ≤ d) →
        (∀ j < m, ∀ L ∈ octaves j, LayerMaxStride (2 ^ m) (2 ^ j) L) →
        2 ^ (d * k) + d * (2 ^ (m - k) - 1) < 2 ^ m →
        let N := 2 ^ m
        let width := N - d * (2 ^ (m - k) - 1) - 2 ^ (d * k) + 1
        ∃ v : Nat → Bool,
          countZerosRange 0 N v ≤ 2 ^ (d * k) ∧
          HasDirtySpan N width (applyLayers (dyadicCascade octaves m) v) ∧
          ¬ IsSorted N (applyLayers (dyadicCascade octaves m) v)) ∧
    (3 ≤ m → ∀ (dE : Nat) (stages : Nat → SkipFringeStage),
      (∀ j < m, ValidSkipFringeStage (2 ^ m) (2 ^ j) dE (stages j)) →
      (dE + 1) ^ 3 ≤ 3 * (2 ^ m / 4) + 1 →
      let N := 2 ^ m
      let C := (dE + 1) ^ 3
      let y := applyCEs (skipFringeNet stages m)
      ∃ v : Nat → Bool,
        countOnesRange 0 N v ≤ C ∧
        HasDirtySpan N (3 * (N / 4) + 3 - C) (y v) ∧
        ¬ IsSorted N (y v)) := by
  constructor
  · intro d k hk octaves hlen hval hgap
    have hval' : ∀ j < m, ∀ L ∈ octaves j, PassAndVCycleBarriers.LayerMaxStride (2 ^ m) (2 ^ j) L :=
      fun j hj L hL => ⟨(disjointLayer_iff_pv L).mp (hval j hj L hL).1, (hval j hj L hL).2⟩
    have hcasc : ∀ n, dyadicCascade octaves n = PassAndVCycleBarriers.dyadicCascade octaves n := by
      intro n; induction n with | zero => rfl | succ n ih => simp only [dyadicCascade, PassAndVCycleBarriers.dyadicCascade, ih]
    rcases PassAndVCycleBarriers.dyadic_cascade_fixed_degree_barrier m d k hk octaves hlen hval' hgap with
      ⟨v, hzv, hdirty, hns⟩
    refine ⟨v, by simpa only [countZeros_zero_eq_pv] using hzv,
      by simpa only [hasDirtySpan_iff_pv, applyLayers_eq_pv, hcasc] using hdirty,
      fun hs => hns ((isSorted_iff_pv _ _).mp (by simpa only [applyLayers_eq_pv, hcasc] using hs))⟩
  · intro hm dE stages hvalid hcap
    let toPV : SkipFringeStage → PassAndVCycleBarriers.SkipFringeStage := fun st => ⟨st.even, st.odd, st.coarseSeam⟩
    have hnet : ∀ n, skipFringeNet stages n = PassAndVCycleBarriers.skipFringeNet (fun j => toPV (stages j)) n := by
      intro n; induction n with | zero => rfl | succ n ih => simp only [skipFringeNet, PassAndVCycleBarriers.skipFringeNet, toPV, ih]
    rcases PassAndVCycleBarriers.skipFringe_onePass_escape_barrier m dE hm (fun j => toPV (stages j)) hvalid hcap with
      ⟨v, hv1, _, _, _, _, _, _, _, _, _, hdirty, hns⟩
    refine ⟨v, by simpa only [countOnes_zero_eq_pv] using hv1,
      by simpa only [hasDirtySpan_iff_pv, applyCEs_eq_pv, hnet] using hdirty,
      fun hs => hns ((isSorted_iff_pv _ _).mp (by simpa only [applyCEs_eq_pv, hnet] using hs))⟩

/-- **COROLLARY I.2 (Iterated Narrow-Pipe `HotPer` Saturation & Ergodic `1/3` `QPyramid` Closure):**
    Derived directly from Meta-Theorem I: multi-round narrow-pipe hot-fringe saturation plus
    `QPyramid (p₀ = 0)` overflow `≥ m_j / 12 + 1` across every dyadic scale `m_j = 2 ^ (r - j) ≥ 4`. -/
theorem cor_qpyramid_third_cut_fringe_overflow :
    (∀ (m : Nat) (rounds : List (Nat × HotFringeRound)),
      (∀ p ∈ rounds,
        IsCutLocal (2 * m) m p.2.pre ∧ IsCutLocal (2 * m) m p.2.post ∧
        ((∃ F_A, maskCard m F_A ≤ p.1 ∧ TouchesLeftOnlyIn (2 * m) m F_A p.2.cross) ∨
         (∃ F_B, maskCard m F_B ≤ p.1 ∧ TouchesRightOnlyIn (2 * m) m F_B p.2.cross))) →
      ∀ v : Nat → Bool,
        let F_tot := sumList (rounds.map Prod.fst)
        let out := applyCEs (hotFringeMultiRoundNet (rounds.map Prod.snd)) v
        countOnesRange 0 m v ≤ countOnesRange 0 m out + F_tot ∧
        countZerosRange m m v ≤ countZerosRange m m out + F_tot ∧
        (F_tot < countOnesRange 0 m v → F_tot < countZerosRange m m v →
          HasDirtySpan (2 * m) ((countOnesRange 0 m v - F_tot) + (countZerosRange m m v - F_tot)) out ∧
          ¬ IsSorted (2 * m) out)) ∧
    (∀ (r j f : Nat), j + 2 ≤ r → 4 * f ≤ 2 ^ (r - j) →
      ∀ (F_A : Nat → Bool) (pre cross post : List (Nat × Nat)),
        IsCutLocal (2 * 2 ^ (r - j)) (2 ^ (r - j)) pre →
        IsCutLocal (2 * 2 ^ (r - j)) (2 ^ (r - j)) post →
        TouchesLeftOnlyIn (2 * 2 ^ (r - j)) (2 ^ (r - j)) F_A cross →
        maskCard (2 ^ (r - j)) F_A ≤ f →
        let m := 2 ^ (r - j)
        let z := 2 ^ r / 3
        let v : Nat → Bool := fun w => if w < m then decide (z % m ≤ w) else false
        let out := applyCEs (pre ++ cross ++ post) v
        countOnesRange 0 (2 * m) v = m - z % m ∧
        m / 12 + 1 ≤ countOnesRange 0 m out ∧
        HasDirtySpan (2 * m) ((m / 12 + 1) + (m - f)) out ∧
        ¬ IsSorted (2 * m) out) := by
  constructor
  · intro m rounds hvalid v
    have ⟨hmeta, ⟨hloc, _, _, hL, hR⟩, _⟩ := universal_cut_horizon_meta_barrier (2 * m) m (by omega)
    let toStages : List (Nat × HotFringeRound) → List (Nat × ((Nat → Bool) → (Nat → Bool))) :=
      fun rs => rs.flatMap fun p => [(0, applyCEs p.2.pre), (p.1, applyCEs p.2.cross), (0, applyCEs p.2.post)]
    have hsum : ∀ rs, sumList ((toStages rs).map Prod.fst) = sumList (rs.map Prod.fst) := by
      intro rs; induction rs with
      | nil => rfl
      | cons p rest ih => simp only [toStages, List.flatMap_cons, List.map_cons,
          List.cons_append, List.nil_append, sumList] at ih ⊢; omega
    have hcomp : ∀ rs u, composeStages ((toStages rs).map Prod.snd) u = applyCEs (hotFringeMultiRoundNet (rs.map Prod.snd)) u := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro u
        simp only [toStages, List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
          composeStages, hotFringeMultiRoundNet]
        rw [ih]; simp only [applyCEs_eq_hc, HalverCore.applyCEs_append]
    have hflux : ∀ q ∈ toStages rounds, HasCutFluxLe (2 * m) m q.1 q.2 := by
      intro q hq
      simp only [toStages, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨p, hp, rfl | rfl | rfl⟩
      · exact hloc p.2.pre (hvalid p hp).1
      · rcases (hvalid p hp).2.2 with ⟨F_A, hc, ht⟩ | ⟨F_B, hc, ht⟩
        · exact hasCutFluxLe_mono (hL F_A p.2.cross ht) hc
        · exact hasCutFluxLe_mono (hR F_B p.2.cross ht) (by simpa only [show 2 * m - m = m by omega] using hc)
      · exact hloc p.2.post (hvalid p hp).2.1
    have ⟨_, h1, h2, h3⟩ := hmeta (toStages rounds) hflux v
    rw [hsum, hcomp] at h1 h2 h3
    rw [show 2 * m - m = m by omega] at h2 h3
    exact ⟨h1, h2, h3⟩
  · intro r j f hj hf F_A pre cross post hpre hpost hcross hcard
    let m := 2 ^ (r - j)
    let z := 2 ^ r / 3
    let v : Nat → Bool := fun w => if w < m then decide (z % m ≤ w) else false
    have ⟨hmeta, ⟨hloc, _, _, hL, _⟩, _⟩ := universal_cut_horizon_meta_barrier (2 * m) m (by omega)
    have ⟨hm4, _, _, _, _, _, hsurp, _⟩ := QuantileAndRefVBarriers.dyadic_third_ergodic_nonalignment r j hj
    have hm4' : 4 ≤ m := hm4
    have hf' : 4 * f ≤ m := hf
    have hsurp' : m + 1 ≤ 3 * (m - z % m) := hsurp
    have hvL : countOnesRange 0 m v = m - z % m := by
      rw [countOnesRange_eq_hc]
      exact (HalverCore.sumFin_congr fun i hi => by simp only [v, Nat.zero_add, hi, ↓reduceIte]).trans (sumFin_decide_ge m (z % m))
    have hvR0 : countOnesRange m m v = 0 := by
      rw [countOnesRange_eq_hc]
      exact (HalverCore.sumFin_congr fun i _ => by simp [v, show ¬(m + i < m) by omega]).trans (HalverCore.sumFin_zero m)
    have hvTot : countOnesRange 0 (2 * m) v = m - z % m := by
      rw [countOnesRange_eq_hc]
      have hsp := HalverCore.countOnesRange_add 0 m m v
      rw [show m + m = 2 * m by omega, Nat.zero_add] at hsp
      rw [countOnesRange_eq_hc] at hvL hvR0; omega
    have hvZR : countZerosRange m m v = m := by
      rw [countZerosRange_eq_hc]; have := HalverCore.countOnes_add_countZeros m m v
      rw [countOnesRange_eq_hc] at hvR0; omega
    let stages : List (Nat × ((Nat → Bool) → (Nat → Bool))) := [(0, applyCEs pre), (f, applyCEs cross), (0, applyCEs post)]
    have hflux : ∀ p ∈ stages, HasCutFluxLe (2 * m) m p.1 p.2 := by
      intro p hp; simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hloc pre hpre
      · exact hasCutFluxLe_mono (hL F_A cross hcross) hcard
      · exact hloc post hpost
    have ⟨_, h1, _, h3⟩ := hmeta stages hflux v
    have hcomp : composeStages (stages.map Prod.snd) v = applyCEs (pre ++ cross ++ post) v := by
      simp only [stages, List.map_cons, List.map_nil, composeStages, applyCEs_eq_hc, HalverCore.applyCEs_append]
    have hsum : sumList (stages.map Prod.fst) = f := by simp [stages, sumList]
    rw [hcomp, hsum, hvL] at h1 h3
    rw [show 2 * m - m = m by omega, hvZR] at h3
    have ⟨⟨i₁, i₀, hlt, hhi, h1i, h0i, hspan⟩, hns⟩ := h3 (by omega) (by omega)
    have hcnt : m / 12 + 1 ≤ countOnesRange 0 m (applyCEs (pre ++ cross ++ post) v) := by omega
    exact ⟨hvTot, hcnt, ⟨i₁, i₀, hlt, hhi, h1i, h0i, by omega⟩, hns⟩

/-- **COROLLARY I.3 (Multi-Cycle `r`-Pass Oracle `REF-V` & General 1-Cycle V-Cycle Closure):**
    Capacity-bounded `r`-cycle oracle V-cycle barrier, full-width anti-fold top-gap `r`-cycle
    oracle V-cycle barrier, and general (possibly non-bipartite) 1-cycle oracle V-cycle barrier. -/
theorem cor_oracle_rCycle_vcycle_barrier (M : Nat) :
    (∀ (d : Nat) (H₁ : List (Nat × Nat)),
      IsBipartiteNet M H₁ → H₁.length ≤ d * M →
      ∀ (bridges : List (Nat × List (Nat × Nat))),
        (∀ p ∈ bridges, IsStandardNet (2 * M) p.2 ∧ HasCutFluxLe (2 * M) M p.1 (applyCEs p.2)) →
      ∀ (U_last : List (List (Nat × Nat))),
        (∀ L ∈ U_last, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M) →
      (d + 1) * (sumList (bridges.map Prod.fst) + 1) +
        (sumList (bridges.map Prod.fst) + 2) * 2 ^ U_last.length ≤ M →
      let C_seam := sumList (bridges.map Prod.fst)
      let width := (M - (d + 1) * (C_seam + 1)) / 2 ^ U_last.length - C_seam + 1
      ∃ v : Nat → Bool,
        let out := applyLayers U_last (applyOracleBridges M (bridges.map Prod.snd)
          (oracleCutSort (2 * M) M (applyCEs H₁ v)))
        HasDirtySpan (2 * M) width out ∧ ¬ IsSorted (2 * M) out) ∧
    (∀ (d B : Nat) (H₁ : List (Nat × Nat)),
      IsBipartiteNet M H₁ → H₁.length ≤ d * M →
      ∀ (Ws : List (List (Nat × Nat))),
        (∀ W ∈ Ws, IsStandardNet (2 * M) W ∧ ∀ g ∈ W, g.2 = M → g.1 < B) →
      ∀ (U_last : List (List (Nat × Nat))),
        (∀ L ∈ U_last, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M) →
      max d B + 2 ^ U_last.length ≤ M →
      let width := (M - max d B) / 2 ^ U_last.length + 1
      ∃ v : Nat → Bool,
        let out := applyLayers U_last (applyOracleBridges M Ws
          (oracleCutSort (2 * M) M (applyCEs H₁ v)))
        HasDirtySpan (2 * M) width out ∧ ¬ IsSorted (2 * M) out) ∧
    (∀ (H U : List (List (Nat × Nat))),
      (∀ L ∈ H, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M) →
      (∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M) →
      (2 ^ H.length - 1) + 2 ^ U.length ≤ M →
      let width := (M - (2 ^ H.length - 1)) / 2 ^ U.length + 1
      ∃ v : Nat → Bool,
        let out := applyLayers U (oracleCutSort (2 * M) M (applyLayers H v))
        HasDirtySpan (2 * M) width out ∧ ¬ IsSorted (2 * M) out) := by
  have hbr_eq : ∀ Ws u, applyOracleBridges M Ws u = QuantileAndRefVBarriers.applyOracleBridges M Ws u := by
    intro Ws; induction Ws with
    | nil => intro _; rfl
    | cons W rest ih => intro u; simp only [applyOracleBridges, QuantileAndRefVBarriers.applyOracleBridges,
        applyCEs_eq_qr, oracleCutSort_eq_qr]; exact ih _
  refine ⟨?_, ?_, ?_⟩
  · intro d H₁ hH1bip hH1len bridges hbridges U_last hU hgap
    have hbridges' : ∀ p ∈ bridges,
        QuantileAndRefVBarriers.IsStandardNet (2 * M) p.2 ∧ QuantileAndRefVBarriers.HasRightZeroLossLe M p.1 p.2 := by
      intro p hp; have ⟨hstd, hflux⟩ := hbridges p hp
      refine ⟨hstd, fun u => ?_⟩
      have hcons := cut_conservation (N := 2 * M) (z := M) (by omega) (hflux.1 u)
      have hloss := hflux.2 u
      rw [show 2 * M - M = M by omega, countZerosRange_eq_qr, countZerosRange_eq_qr, applyCEs_eq_qr] at hcons
      rw [applyCEs_eq_qr] at hloss; omega
    have hU' : ∀ L ∈ U_last, QuantileAndRefVBarriers.DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M :=
      fun L hL => ⟨(disjointLayer_iff_qr L).mp (hU L hL).1, (hU L hL).2⟩
    rw [sumList_eq_qr] at hgap
    rcases QuantileAndRefVBarriers.oracle_rCycle_vcycle_capacity_barrier M d H₁ hH1bip hH1len
        bridges hbridges' U_last hU' hgap with ⟨v, hdirty, hns⟩
    exact ⟨v, by simpa only [hasDirtySpan_iff_qr, applyLayers_eq_qr, hbr_eq, oracleCutSort_eq_qr, applyCEs_eq_qr, sumList_eq_qr] using hdirty,
      by simpa only [isSorted_iff_qr, applyLayers_eq_qr, hbr_eq, oracleCutSort_eq_qr, applyCEs_eq_qr] using hns⟩
  · intro d B H₁ hH1bip hH1len Ws hWs U_last hU hgap
    have hU' : ∀ L ∈ U_last, QuantileAndRefVBarriers.DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M :=
      fun L hL => ⟨(disjointLayer_iff_qr L).mp (hU L hL).1, (hU L hL).2⟩
    rcases QuantileAndRefVBarriers.oracle_rCycle_vcycle_topGap_barrier M d B H₁ hH1bip hH1len
        Ws hWs U_last hU' hgap with ⟨v, hdirty, hns⟩
    exact ⟨v, by simpa only [hasDirtySpan_iff_qr, applyLayers_eq_qr, hbr_eq, oracleCutSort_eq_qr, applyCEs_eq_qr] using hdirty,
      by simpa only [isSorted_iff_qr, applyLayers_eq_qr, hbr_eq, oracleCutSort_eq_qr, applyCEs_eq_qr] using hns⟩
  · intro H U hH hU hgap
    have hH' : ∀ L ∈ H, PassAndVCycleBarriers.DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M :=
      fun L hL => ⟨(disjointLayer_iff_pv L).mp (hH L hL).1, (hH L hL).2⟩
    have hU' : ∀ L ∈ U, PassAndVCycleBarriers.DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M :=
      fun L hL => ⟨(disjointLayer_iff_pv L).mp (hU L hL).1, (hU L hL).2⟩
    rcases PassAndVCycleBarriers.oracle_vcycle_barrier_general M H hH' U hU' hgap with
      ⟨v, _, _, _, _, _, _, _, _, _, _, hdirty, hns⟩
    exact ⟨v, by simpa only [hasDirtySpan_iff_pv, applyLayers_eq_pv, oracleCutSort_eq_pv] using hdirty,
      fun hs => hns ((isSorted_iff_pv _ _).mp (by simpa only [applyLayers_eq_pv, oracleCutSort_eq_pv] using hs))⟩

/-! ### Section 6: Meta-Theorem II & Corollaries II.1–II.2 -/

private theorem nbrCount_eq_hc (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) :
    nbrCount m net S = HalverCore.nbrCount m net S := sumFin_eq_hc m _

private theorem isMergeNet_iff_qr (A B : Nat) (net : List (Nat × Nat)) :
    IsMergeNet A B net ↔ QuantileAndRefVBarriers.IsMergeNet A B net := by
  simp only [IsMergeNet, QuantileAndRefVBarriers.IsMergeNet, InRange, QuantileAndRefVBarriers.InRange, applyCEs_eq_qr]; exact Iff.rfl

private theorem isMergeNetPerm_iff_ms (A B : Nat) (net : List (Nat × Nat)) :
    IsMergeNetPerm A B net ↔ MergeAndSeamBarriers.IsMergeNetPerm A B net := by
  simp only [IsMergeNetPerm, MergeAndSeamBarriers.IsMergeNetPerm, InRange, MergeAndSeamBarriers.InRange,
    IsPerm, MergeAndSeamBarriers.IsPerm, applyCEs_eq_ms]; exact Iff.rfl

private theorem isBoundedStrayMerge_iff_ms (M s : Nat) (net : List (Nat × Nat)) :
    IsBoundedStrayMerge M s net ↔ MergeAndSeamBarriers.IsBoundedStrayMerge M s net := by
  simp only [IsBoundedStrayMerge, MergeAndSeamBarriers.IsBoundedStrayMerge, InRange,
    MergeAndSeamBarriers.InRange, applyCEs_eq_ms]; exact Iff.rfl

private theorem isSortingNet_iff_ms (N : Nat) (net : List (Nat × Nat)) :
    IsSortingNet N net ↔ MergeAndSeamBarriers.IsSortingNet N net := by
  simp only [IsSortingNet, MergeAndSeamBarriers.IsSortingNet, IsStandardNet,
    IsSorted, MergeAndSeamBarriers.IsSorted, applyCEs_eq_ms]

private def toMSSeamState (st : SeamState) : MergeAndSeamBarriers.SeamState := ⟨st.l0, st.l1, st.l2, st.r0, st.r1, st.r2⟩

private theorem runAltH3_toMS (curve : Nat → Nat → Nat) (p0 : Bool) (degs : List Nat) (st : SeamState) :
    toMSSeamState (runAltH3 curve p0 degs st) = MergeAndSeamBarriers.runAltH3 curve p0 degs (toMSSeamState st) := by
  induction degs generalizing p0 st with
  | nil => rfl
  | cons d ds ih => simp only [runAltH3, MergeAndSeamBarriers.runAltH3]; rw [ih]; cases p0 <;> rfl

private theorem isSeamPostFP_toMS (curve : Nat → Nat → Nat) (degs : List Nat) (thresh : Nat)
    (st : SeamState) (h : IsSeamPostFP curve degs thresh st) :
    MergeAndSeamBarriers.IsSeamPostFP curve degs thresh (toMSSeamState st) := by
  rcases h with ⟨h0, h1, hl2, hr2⟩
  have h0' : (toMSSeamState (runAltH3 curve false degs (zoomH3 st))).le (toMSSeamState st) := h0
  have h1' : (toMSSeamState (runAltH3 curve true degs (zoomH3 st))).le (toMSSeamState st) := h1
  rw [runAltH3_toMS] at h0' h1'; exact ⟨h0', h1', hl2, hr2⟩

private def toQRToken (st : TwoTokenState) : QuantileAndRefVBarriers.TwoTokenState := ⟨st.base, st.posA, st.posB⟩

private theorem stepTwoToken_toQR (u v : Nat) (st : TwoTokenState) :
    toQRToken (stepTwoToken u v st) = QuantileAndRefVBarriers.stepTwoToken u v (toQRToken st) := by
  unfold stepTwoToken QuantileAndRefVBarriers.stepTwoToken toQRToken
  by_cases h1 : u = st.posA
  · simp only [h1, ↓reduceIte]; cases st.base v <;> rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v = st.posA
    · simp only [h2, ↓reduceIte]; cases st.base u <;> rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : u = st.posB
      · simp only [h3, ↓reduceIte]; cases st.base v <;> rfl
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v = st.posB
        · simp only [h4, ↓reduceIte]; cases st.base u <;> rfl
        · simp only [h4, ↓reduceIte]; rfl

private theorem noTokenCollision_toQR : ∀ (T : List (Nat × Nat)) (st : TwoTokenState),
    NoTokenCollision T st → QuantileAndRefVBarriers.NoTokenCollision T (toQRToken st)
  | [], _, _ => trivial
  | (u, v) :: rest, st, ⟨hne, hnc, hrest⟩ => by
    refine ⟨hne, hnc, ?_⟩; rw [← stepTwoToken_toQR]; exact noTokenCollision_toQR rest _ hrest

private theorem liftQuantileNet_eq_qr (b : Nat) : ∀ L, liftQuantileNet b L = QuantileAndRefVBarriers.liftQuantileNet b L
  | [] => rfl | _ :: rest => by simp only [liftQuantileNet, QuantileAndRefVBarriers.liftQuantileNet, liftQuantileNet_eq_qr b rest]; rfl

private theorem oddEvenMergeTemplate_eq_qr : ∀ t, oddEvenMergeTemplate t = QuantileAndRefVBarriers.oddEvenMergeTemplate t
  | 0 => rfl | t + 1 => by simp only [oddEvenMergeTemplate, QuantileAndRefVBarriers.oddEvenMergeTemplate, oddEvenMergeTemplate_eq_qr t]; rfl

private theorem oddEvenMergePref_eq_qr : ∀ t, oddEvenMergePref t = QuantileAndRefVBarriers.oddEvenMergePref t
  | 0 => rfl | t + 1 => by simp only [oddEvenMergePref, QuantileAndRefVBarriers.oddEvenMergePref, oddEvenMergeTemplate_eq_qr t]; rfl

private theorem bitonicBlockLayer_eq_qr (half : Nat) : ∀ n base, bitonicBlockLayer half n base = QuantileAndRefVBarriers.bitonicBlockLayer half n base
  | 0, _ => rfl | n + 1, base => by simp only [bitonicBlockLayer, QuantileAndRefVBarriers.bitonicBlockLayer, bitonicBlockLayer_eq_qr half n]

private theorem bitonicCleanPrefAux_eq_qr (t : Nat) : ∀ s, bitonicCleanPrefAux t s = QuantileAndRefVBarriers.bitonicCleanPrefAux t s
  | 0 => rfl | s + 1 => by simp only [bitonicCleanPrefAux, QuantileAndRefVBarriers.bitonicCleanPrefAux, bitonicBlockLayer_eq_qr, bitonicCleanPrefAux_eq_qr t s]

private theorem bitonicMergePref_eq_qr (t : Nat) : bitonicMergePref t = QuantileAndRefVBarriers.bitonicMergePref t := by
  simp only [bitonicMergePref, QuantileAndRefVBarriers.bitonicMergePref, bitonicCleanPrefAux_eq_qr]; rfl

/-- **META-THEOREM II (Universal Unordered-Bipartite Neighborhood × Oblivious-Merge Entropy Dilemma):**
    Combines pure-bipartite static-vs-sequential equivalence + universal `⌊k / (D + 1)⌋` floor with
    sentinel-pinning reduction to `Merge(s, s)`, the full-constant `1.0 · s log₂ s` MPT bound, and
    the coupled pre-halver × cleanup dilemma on `2 * M` wires. -/
theorem universal_bipartite_merge_dilemma (M D : Nat) :
    (∀ (H : List (Nat × Nat)), IsBipartiteNet M H →
      (∀ k s, k ≤ 2 * M →
        ((∃ v : Nat → Bool, countOnesRange 0 (2 * M) v = k ∧ s ≤ countOnesRange 0 M (applyCEs H v)) ↔
         (∃ S : Nat → Bool, sumFin M (fun i => if S i then 1 else 0) = s ∧ s + nbrCount M H S ≤ k))) ∧
      (H.length ≤ D * M → ∀ k, k ≤ M →
        ∃ v : Nat → Bool, countOnesRange 0 (2 * M) v = k ∧
          k / (D + 1) ≤ countOnesRange 0 M (applyCEs H v))) ∧
    ((∀ s, s ≤ M → ∀ U, IsBoundedStrayMerge M s U →
        ∃ U', U'.length ≤ U.length ∧ IsMergeNetPerm s s U') ∧
     (∀ A t, 1 ≤ t → t < A → ∀ net, IsMergeNetPerm A A net →
        (t + 1) ^ (A - t) * 2 ^ (2 * t) ≤ 2 ^ net.length) ∧
     (∀ k r, 1 ≤ r → r < k → ∀ net, IsMergeNetPerm (2 ^ k) (2 ^ k) net →
        2 ^ (k - r) * (2 ^ r - 1) * (k - r) ≤ net.length)) ∧
    (∀ (H S_L S_R U : List (Nat × Nat)),
      IsBipartiteNet M H → H.length ≤ D * M →
      IsSortingNet M S_L → IsSortingNet M S_R → InRange (2 * M) U →
      (∀ v : Nat → Bool, IsSorted (2 * M) (applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v)) →
      IsBoundedStrayMerge M (M / (D + 1)) U ∧
      (∃ U', U'.length ≤ U.length ∧ IsMergeNetPerm (M / (D + 1)) (M / (D + 1)) U') ∧
      (∀ q, 3 ≤ q → 1 ≤ (M / q) / (2 * (D + 1)) →
        let s₂ := (M / q) / (2 * (D + 1))
        (s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂) ≤ 2 ^ U.length)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro H hbip
    exact ⟨fun k s hk => by simpa only [countOnesRange_eq_hc, applyCEs_eq_hc, sumFin_eq_hc, nbrCount_eq_hc] using
             HalverCore.bipartite_stray_iff_neighborhood M k s hk H hbip,
           fun hlen k hk => by simpa only [countOnesRange_eq_hc, applyCEs_eq_hc] using
             HalverCore.bipartite_universal_lower_bound M D k hk H hbip hlen⟩
  · intro s hs U hU
    rcases MergeAndSeamBarriers.boundedStrayMerge_reduces_to_merge_perm M s hs ((isBoundedStrayMerge_iff_ms M s U).mp hU) with ⟨U', hlen, hm⟩
    exact ⟨U', hlen, (isMergeNetPerm_iff_ms s s U').mpr hm⟩
  · intro A t ht1 htA net hm
    exact MergeAndSeamBarriers.merge_floyd_mpt_lower_bound A t ht1 htA ((isMergeNetPerm_iff_ms A A net).mp hm)
  · intro k r hr1 hrk net hm
    exact MergeAndSeamBarriers.merge_pow2_full_constant k r hr1 hrk ((isMergeNetPerm_iff_ms (2 ^ k) (2 ^ k) net).mp hm)
  · intro H S_L S_R U hbip hHlen hSL hSR hUrng hsorts
    have hsorts' : ∀ v : Nat → Bool, MergeAndSeamBarriers.IsSorted (2 * M)
        (MergeAndSeamBarriers.applyCEs (H ++ S_L ++ MergeAndSeamBarriers.shiftNet M S_R ++ U) v) :=
      fun v => by simpa only [isSorted_iff_ms, shiftNet_eq_ms, applyCEs_eq_ms] using hsorts v
    have ⟨hbm, U', hUlen, hUm⟩ := MergeAndSeamBarriers.bipartiteHalver_forces_mid_merge M D
      hbip hHlen ((isSortingNet_iff_ms M S_L).mp hSL) ((isSortingNet_iff_ms M S_R).mp hSR) hUrng hsorts'
    exact ⟨(isBoundedStrayMerge_iff_ms M _ U).mpr hbm, ⟨U', hUlen, (isMergeNetPerm_iff_ms _ _ U').mpr hUm⟩,
      fun q hq hs2 => MergeAndSeamBarriers.bipartiteHalver_plus_prunedMerge_barrier M D q hq
        hbip hHlen ((isSortingNet_iff_ms M S_L).mp hSL) ((isSortingNet_iff_ms M S_R).mp hSR) hUrng hsorts' hs2⟩

/-- **COROLLARY II.1 (Pre-Halving + Pruned Merge Quadratic Wall & Single-Level Net Loss):**
    Forces `0.25 · (1 - 2^(1 - r)) · N · (log₂ N)²` gates for fixed-degree bipartite pre-halving
    plus recursive half-sorts and arbitrary cleanup, with strict net loss for all `D ≥ 2`. -/
theorem cor_prehalve_merge_quadratic_wall :
    (∀ (D r c : Nat), 2 ≤ r → 2 * (D + 1) ≤ 2 ^ c →
      ∀ (T : Nat → Nat),
        (∀ k, ∃ H S_L S_R U : List (Nat × Nat),
          IsBipartiteNet (2 ^ k) H ∧ H.length ≤ D * 2 ^ k ∧
          IsSortingNet (2 ^ k) S_L ∧ IsSortingNet (2 ^ k) S_R ∧
          InRange (2 * 2 ^ k) U ∧
          (∀ v : Nat → Bool, IsSorted (2 * 2 ^ k) (applyCEs (H ++ S_L ++ shiftNet (2 ^ k) S_R ++ U) v)) ∧
          2 * T k + H.length + U.length ≤ T (k + 1)) →
        ∀ m, r + c ≤ m →
          (2 ^ r - 2) * 2 ^ m * ((m - (r + c)) * (m - (r + c) - 1)) ≤ 4 * 2 ^ r * T m) ∧
    ((1 + 1 = 2 ^ 1) ∧
     (∀ D, 2 ≤ D → D + 1 < 2 ^ D) ∧
     (∀ D, 3 ≤ D → D + 1 ≤ 2 ^ (D - 1)) ∧
     (∀ D M k save, 2 ≤ D → 1 ≤ M → save ≤ k → 2 ^ save ≤ D + 1 →
       k * M + M ≤ D * M + (k - save) * M)) := by
  refine ⟨fun D r c hr hc T hrec => MergeAndSeamBarriers.halver_plus_merge_quadratic_barrier D r c hr hc T fun k => ?_,
    MergeAndSeamBarriers.singleLevel_prehalve_net_loss⟩
  rcases hrec k with ⟨H, S_L, S_R, U, hbip, hHlen, hSL, hSR, hUrng, hsorts, hT⟩
  exact ⟨H, S_L, S_R, U, hbip, hHlen, (isSortingNet_iff_ms _ _).mp hSL, (isSortingNet_iff_ms _ _).mp hSR,
    hUrng, fun v => by simpa only [isSorted_iff_ms, shiftNet_eq_ms, applyCEs_eq_ms] using hsorts v, hT⟩

/-- **COROLLARY II.2a (1D Memoryless Unordered Block-Reset Seam Cliffs):**
    Unordered chain degree-product bound plus horizon-3 (`G = 60, z = 1/3`) heterogeneous `1/(d+1)`
    and uniform Bassalygo–Pinsker seam cliffs. -/
theorem cor_unordered_seam_cliff :
    (∀ (ds : List Nat) (x0 xk : Nat), UnorderedChain ds x0 xk →
      x0 ≤ xk * prodSucc ds ∧ x0 ≤ xk * 2 ^ sumDegs ds) ∧
    (∀ (curve : Nat → Nat → Nat),
      (∀ d r, r ≤ 120 → thm2LB 60 d r ≤ curve d r) →
      ∀ (degs : List Nat), (∀ d ∈ degs, 1 ≤ d) → sumDegs degs ≤ 13 →
      ∀ post : SeamState, ¬ IsSeamPostFP curve degs 3 post) ∧
    (∀ (curve : Nat → Nat → Nat),
      IsAdmissibleCurve curve →
      (∀ d r, r ≤ 60 → r / (d + 1) ≤ curve d r) →
      (∀ d r, r ≤ 60 → r + curve d (60 - r) ≤ curve d (60 + r)) →
      (∀ d, 1 ≤ d → d ≤ 16 → ∀ j, j < 6 → (bpRow60 d).getD j 0 ≤ curve d (10 * (j + 1))) →
      ∀ (h d : Nat), 1 ≤ d → d ≤ 16 → h * d ≤ 53 →
      ∀ post : SeamState, ¬ IsSeamPostFP curve (List.replicate h d) 3 post) := by
  have hprod : ∀ ds, prodSucc ds = MergeAndSeamBarriers.prodSucc ds := by
    intro ds; induction ds with | nil => rfl | cons d rest ih => simp only [prodSucc, MergeAndSeamBarriers.prodSucc, ih]
  have hsum : ∀ ds, sumDegs ds = MergeAndSeamBarriers.sumDegs ds := by
    intro ds; induction ds with | nil => rfl | cons d rest ih => simp only [sumDegs, MergeAndSeamBarriers.sumDegs, ih]
  have hchain : ∀ {ds x0 xk}, UnorderedChain ds x0 xk → MergeAndSeamBarriers.UnorderedChain ds x0 xk := by
    intro ds; induction ds with
    | nil => intro _ _ h; exact h
    | cons _ _ ih => intro _ _ ⟨x1, hx, hr⟩; exact ⟨x1, hx, ih hr⟩
  exact ⟨fun ds x0 xk h => by rw [hprod, hsum]; exact MergeAndSeamBarriers.unordered_zoom_degree_lower_bound ds x0 xk (hchain h),
    fun curve hdom degs hpos hcost post hfp =>
      MergeAndSeamBarriers.unordered_seam_thm2_hetero_ge_7 curve hdom degs hpos (by rwa [← hsum])
        (toMSSeamState post) (isSeamPostFP_toMS curve degs 3 post hfp),
    fun curve hadm hthm2 hexcess hbp h d hd1 hd16 hcost post hfp =>
      MergeAndSeamBarriers.unordered_seam_bp_uniform_ge_24 curve hadm hthm2 hexcess hbp
        h d hd1 hd16 hcost (toMSSeamState post) (isSeamPostFP_toMS curve _ 3 post hfp)⟩

/-- **COROLLARY II.2b (Oblivious `K`-Quantile `Ω(log₂ K)` Replication Wall — General, `FQ-OE`, `FQ-Bit`):**
    General `K`-quantile replication tax plus explicit Batcher Odd-Even (`FQ-OE`) and Bitonic
    (`FQ-Bit`) closures for all `t ≥ 1, b ≥ 1`. -/
theorem cor_quantile_lift_replication_wall :
    (∀ (t b d s_target zA zB : Nat), 1 ≤ b → 1 ≤ s_target → zA < 2 ^ t → zB < 2 ^ t →
      ∀ (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat))),
        IsMergeNet (2 ^ t) (2 ^ t) (templateOf L_pref ++ templateOf L_final) →
        DisjointLayer (templateOf L_final) →
        (∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2) →
        (∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b) →
        (∀ e ∈ L_pref ++ L_final, d * b ≤ e.2.length) →
        NoTokenCollision (templateOf L_pref) (initTwoToken (2 ^ t) zA zB) →
        (∀ v : Nat → Bool,
          IsQuantileGraded (2 ^ t) b v →
          IsQuantileGraded (2 ^ t) b (fun w => v (2 ^ t * b + w)) →
          countZerosRange 0 (2 * 2 ^ t * b) v = (zA + zB + 1) * b →
          countOnesRange 0 ((zA + zB + 1) * b) (applyCEs (liftQuantileNet b (L_pref ++ L_final)) v) < s_target) →
        b < s_target * (d + 1) ∧
        b / s_target ≤ d ∧
        (b / s_target) * b * ((t + 2) * 2 ^ t) ≤ 2 * (liftQuantileNet b (L_pref ++ L_final)).length ∧
        ∀ r, 1 ≤ r → r < t →
          (b / s_target) * b * (2 ^ (t - r) * (2 ^ r - 1) * (t - r)) ≤
            (liftQuantileNet b (L_pref ++ L_final)).length) ∧
    (∀ (t b d d_min : Nat), 1 ≤ t → 1 ≤ b →
      ∀ (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat))),
        templateOf L_pref = oddEvenMergePref t →
        templateOf L_final = oddEvenFinalLayer (2 ^ t) →
        (∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2) →
        (∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b) →
        (∀ e ∈ L_pref ++ L_final, d_min * b ≤ e.2.length) →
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
          (d < b → ¬ IsSorted (2 * K * b) (applyCEs fullNet v))) ∧
    (∀ (t b d d_min : Nat), 1 ≤ t → 1 ≤ b →
      ∀ (L_pref L_final : List ((Nat × Nat) × List (Nat × Nat))),
        templateOf L_pref = bitonicMergePref t →
        templateOf L_final = bitonicFinalLayer (2 ^ t) →
        (∀ e ∈ L_pref, IsMatchingFirstBipartite b e.2) →
        (∀ e ∈ L_final, IsBipartiteNet b e.2 ∧ e.2.length ≤ d * b) →
        (∀ e ∈ L_pref ++ L_final, d_min * b ≤ e.2.length) →
        let K := 2 ^ t
        let fullNet := liftQuantileNet b (L_pref ++ L_final)
        d_min * b * ((t + 1) * K) ≤ fullNet.length ∧
        ∃ v : Nat → Bool,
          IsQuantileGraded K b v ∧
          IsQuantileGraded K b (fun w => v (K * b + w)) ∧
          countZerosRange 0 (2 * K * b) v = b ∧
          b / (d + 1) ≤ countOnesRange 0 b (applyCEs fullNet v) ∧
          b / (d + 1) ≤ countZerosRange b b (applyCEs fullNet v) ∧
          (d < b → ¬ IsSorted (2 * K * b) (applyCEs fullNet v))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t b d s_target zA zB hb hs hzA hzB L_pref L_final hmerge hdisj hprefMF hfinBip hallDeg hnc htarget
    have htarget' : ∀ v : Nat → Bool,
        QuantileAndRefVBarriers.IsQuantileGraded (2 ^ t) b v →
        QuantileAndRefVBarriers.IsQuantileGraded (2 ^ t) b (fun w => v (2 ^ t * b + w)) →
        QuantileAndRefVBarriers.countZerosRange 0 (2 * 2 ^ t * b) v = (zA + zB + 1) * b →
        QuantileAndRefVBarriers.countOnesRange 0 ((zA + zB + 1) * b)
          (QuantileAndRefVBarriers.applyCEs (QuantileAndRefVBarriers.liftQuantileNet b (L_pref ++ L_final)) v) < s_target := by
      intro v h1 h2 hz
      simpa only [countOnesRange_eq_qr, applyCEs_eq_qr, liftQuantileNet_eq_qr] using
        htarget v h1 h2 (by simpa only [countZerosRange_eq_qr] using hz)
    simpa only [liftQuantileNet_eq_qr] using QuantileAndRefVBarriers.quantile_lift_logK_replication_barrier
      t b d s_target zA zB hb hs hzA hzB L_pref L_final
      ((isMergeNet_iff_qr _ _ _).mp hmerge) ((disjointLayer_iff_qr _).mp hdisj)
      hprefMF hfinBip hallDeg (noTokenCollision_toQR _ _ hnc) htarget'
  · intro t b d d_min ht hb L_pref L_final hprefT hfinT hprefMF hfinBip hminDeg
    simpa only [isQuantileGraded_iff_qr, isSorted_iff_qr, liftQuantileNet_eq_qr,
      countZerosRange_eq_qr, countOnesRange_eq_qr, applyCEs_eq_qr] using
      QuantileAndRefVBarriers.oddEven_quantile_lift_barrier t b d d_min ht hb L_pref L_final
        (hprefT.trans (oddEvenMergePref_eq_qr t)) hfinT hprefMF hfinBip hminDeg
  · intro t b d d_min ht hb L_pref L_final hprefT hfinT hprefMF hfinBip hminDeg
    have hfinT' : QuantileAndRefVBarriers.templateOf L_final = QuantileAndRefVBarriers.bitonicFinalLayer (2 ^ t) := by
      simpa only [templateOf_eq_qr, bitonicFinalLayer, QuantileAndRefVBarriers.bitonicFinalLayer, bitonicBlockLayer_eq_qr] using hfinT
    simpa only [isQuantileGraded_iff_qr, isSorted_iff_qr, liftQuantileNet_eq_qr,
      countZerosRange_eq_qr, countOnesRange_eq_qr, applyCEs_eq_qr] using
      QuantileAndRefVBarriers.bitonic_quantile_lift_barrier t b d d_min ht hb L_pref L_final
        (hprefT.trans (bitonicMergePref_eq_qr t)) hfinT' hprefMF hfinBip hminDeg

/-! ### Section 7: Theorem III — Exact Escape-Corridor Sharpness Separations -/

/-- **THEOREM III (Exact Escape-Corridor Sharpness Separations):**
    Shows that every structural hypothesis of Meta-Theorems I & II is strictly necessary via
    (a) non-bipartite intra-half feedback (`hg32Net`), (b) ordered `d = 1` anti-diagonal folding
    (`foldedLayer m`), and (c) the `r = 2` mirror-fold exact oracle sorter. -/
theorem escape_corridor_separations :
    (∃ hg : List (Nat × Nat),
      hg.length = 96 ∧
      IsStandardNet 32 hg ∧
      (∀ v : Nat → Bool, countOnesRange 0 32 v ≤ 8 →
        countOnesRange 0 16 (applyCEs hg v) = 0) ∧
      (∀ v : Nat → Bool, countZerosRange 0 32 v ≤ 8 →
        countZerosRange 16 16 (applyCEs hg v) = 0) ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 16 (applyCEs hg v) ≤ min (countOnesRange 0 16 v) (countOnesRange 16 16 v)) ∧
      (∀ bip : List (Nat × Nat), IsBipartiteNet 16 bip → bip.length ≤ 96 →
        (∃ v, countOnesRange 0 32 v = 7 ∧ 1 ≤ countOnesRange 0 16 (applyCEs bip v)) ∧
        (∃ v, countOnesRange 0 32 v = 8 ∧ 1 ≤ countOnesRange 0 16 (applyCEs bip v)))) ∧
    (∀ m D : Nat, D < m →
      (IsBipartiteNet m (foldedLayer m) ∧ (foldedLayer m).length = m ∧
        ∀ v : Nat → Bool, IsSorted m v → IsSorted m (fun j => v (m + j)) →
          (countOnesRange 0 (2 * m) v ≤ m → countOnesRange 0 m (applyCEs (foldedLayer m) v) = 0) ∧
          (countZerosRange 0 (2 * m) v ≤ m → countZerosRange m m (applyCEs (foldedLayer m) v) = 0)) ∧
      (∀ H : List (Nat × Nat), IsBipartiteNet m H → H.length ≤ D * m →
        (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = D + 1 ∧
          1 ≤ countOnesRange 0 m (applyCEs H v)) ∧
        (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = m ∧
          m / (D + 1) ≤ countOnesRange 0 m (applyCEs H v) ∧ 1 ≤ m / (D + 1)))) ∧
    (∀ M : Nat, ∀ v : Nat → Bool,
      IsSorted (2 * M) (applyOracleVCycles M [{ down := [], up := foldedLayer M }, { down := [], up := [] }] v)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [IsStandardNet, isBipartite_iff_hc, countOnesRange_eq_hc, countZerosRange_eq_hc, applyCEs_eq_hc] using
      HalverCore.exists_hourglass32_beats_bipartite
  · intro m D hDm
    simpa only [isBipartite_iff_ms, isSorted_iff_ms, foldedLayer_eq_ms,
      countOnesRange_eq_ms, countZerosRange_eq_ms, applyCEs_eq_ms] using
      MergeAndSeamBarriers.ordered_fold_beats_all_unordered_bipartite m D hDm
  · intro M v
    simpa only [isSorted_iff_qr, applyOracleVCycles, QuantileAndRefVBarriers.applyOracleVCycles,
      foldedLayer_eq_qr, applyCEs_eq_qr, oracleCutSort_eq_qr] using
      QuantileAndRefVBarriers.twoCycle_mirrorFold_oracle_sorts M v

#print axioms universal_cut_horizon_meta_barrier
#print axioms cor_singlePass_stride_and_skipFringe_barrier
#print axioms cor_qpyramid_third_cut_fringe_overflow
#print axioms cor_oracle_rCycle_vcycle_barrier
#print axioms universal_bipartite_merge_dilemma
#print axioms cor_prehalve_merge_quadratic_wall
#print axioms cor_unordered_seam_cliff
#print axioms cor_quantile_lift_replication_wall
#print axioms escape_corridor_separations

end ImpossibilityMeta

end
