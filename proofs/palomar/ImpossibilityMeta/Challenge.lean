module

/-!
# Palomar Challenge: `ImpossibilityMeta`

Trusted statement surface for `ImpossibilityMeta` (Anton Totomanov, *SortForge*, 2026),
matching `proofs/ImpossibilityMeta.lean` verbatim.

Zero external imports (pure core Lean 4.35.0). Organizes the six dead sub-quadratic /
`< 10 N log₂ N` comparator-network families and both exact escape corridors around **Two Universal
Structural Obstruction Meta-Theorems + Direct Family Corollaries + Exact Sharpness Separations
(9 headline theorems)**:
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

/-! ### Challenge Statements (9 Unifying Capstone Theorems) -/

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end ImpossibilityMeta

end
