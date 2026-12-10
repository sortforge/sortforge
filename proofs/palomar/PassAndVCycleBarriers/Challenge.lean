module

/-!
# Multi-Pass Stride, Skip-Fringe & Oracle-V-Cycle Impossibility Theorems

Trusted statement surface for `PassAndVCycleBarriers`. All definitions and headline theorems below
are pure core Lean 4 with zero external dependencies and match `proofs/PassAndVCycleBarriers.lean`.
-/

@[expose] public section

namespace PassAndVCycleBarriers

/-! ### Shared Core Definitions -/

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w =>
    if w = a then (v a && v b)
    else if w = b then (v a || v b)
    else v w

/-- Apply a list of compare-exchange gates sequentially from left to right. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | g :: gs, v => applyCEs gs (applyCE g.1 g.2 v)

/-- Apply a list of comparator layers sequentially from left to right. -/
def applyLayers : List (List (Nat × Nat)) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | L :: Ls, v => applyLayers Ls (applyCEs L v)

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Number of `false` (zero) entries of `f` on `[0, n)`. -/
def countZeros1D (n : Nat) (f : Nat → Bool) : Nat :=
  sumRange (fun i => if f i = false then 1 else 0) n

/-- Number of `true` (one) entries of `f` on `[0, n)`. -/
def countOnes1D (n : Nat) (f : Nat → Bool) : Nat :=
  sumRange (fun i => if f i = true then 1 else 0) n

/-- Number of `false` (zero) entries of `f` on `[start, start + len)`. -/
def countZerosRange (start len : Nat) (f : Nat → Bool) : Nat :=
  sumRange (fun i => if f (start + i) = false then 1 else 0) len

/-- A Boolean array `v` is sorted (non-decreasing) on `[0, N)`. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i < j → j < N → v i = true → v j = true

/-- A Boolean array `v` on `[0, N)` exhibits an inverted pair spanning at least `width` wires. -/
def HasDirtySpan (N width : Nat) (v : Nat → Bool) : Prop :=
  ∃ i₁ i₀, i₁ < i₀ ∧ i₀ < N ∧ v i₁ = true ∧ v i₀ = false ∧ width ≤ i₀ - i₁ + 1

/-- A disjoint matching layer of standard comparators: every gate `(a, b)` satisfies `a < b`,
    and distinct gates in `L` touch pairwise disjoint wires. -/
def DisjointLayer : List (Nat × Nat) → Prop
  | [] => True
  | g :: gs =>
      g.1 < g.2 ∧
      (∀ h ∈ gs, g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2) ∧
      DisjointLayer gs

/-- A disjoint matching layer on `[0, N)` whose comparators all have stride `b - a ≤ s`. -/
def LayerMaxStride (N s : Nat) (L : List (Nat × Nat)) : Prop :=
  DisjointLayer L ∧ ∀ g ∈ L, g.2 < N ∧ g.2 - g.1 ≤ s

/-- Sum of declared stride caps across a sequence of `(strideCap, layer)` pairs. -/
def suffixStrideSum : List (Nat × List (Nat × Nat)) → Nat
  | [] => 0
  | (s, _) :: rest => s + suffixStrideSum rest

/-- Even `2B`-aligned block comparator network on `[0, N)`. -/
def IsEvenBlockNet (N B : Nat) (net : List (Nat × Nat)) : Prop :=
  0 < B ∧ ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N ∧ g.1 / (2 * B) = g.2 / (2 * B)

/-- Shifted odd `2B`-block comparator network on `[0, N)` (allowing gates strictly inside `[0, B)`
    or inside a single shifted block `[(2k + 1) B, (2k + 3) B)`). -/
def IsOddBlockNet (N B : Nat) (net : List (Nat × Nat)) : Prop :=
  0 < B ∧ ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N ∧
    (g.2 < B ∨ (B ≤ g.1 ∧ (g.1 - B) / (2 * B) = (g.2 - B) / (2 * B)))

/-- Top-down dyadic cascade running `octaves (m - 1)` (stride cap `2^(m - 1)`) down to
    `octaves 0` (stride cap `1`). -/
def dyadicCascade (octaves : Nat → List (List (Nat × Nat))) : Nat → List (List (Nat × Nat))
  | 0 => []
  | j + 1 => octaves j ++ dyadicCascade octaves j

/-- Geometric stride-cap tail condition: the first stride cap is at most `bound`, and every
    consecutive pair `(s, s')` satisfies `q * s' ≤ p * s`. -/
def IsGeomStrideSchedule (p q : Nat) : Nat → List (Nat × List (Nat × Nat)) → Prop
  | _, [] => True
  | bound, (s, _) :: rest =>
      s ≤ bound ∧
      match rest with
      | [] => True
      | (s', _) :: _ => q * s' ≤ p * s ∧ IsGeomStrideSchedule p q s' rest

/-- One scale `M` of a top-down 1-pass skip-fringe network: `even`, then `odd`, then `coarseSeam`. -/
structure SkipFringeStage where
  even : List (Nat × Nat)
  odd : List (Nat × Nat)
  coarseSeam : List (Nat × Nat)

/-- Gate `(a, b)` links the left half `[2qM, 2qM + M)` to the right half `[2qM + M, 2qM + 2M)`
    of a single `2M`-aligned block inside `[0, N)`. -/
def IsBipartiteEvenGate (N M : Nat) (g : Nat × Nat) : Prop :=
  0 < M ∧ g.1 / M + 1 = g.2 / M ∧ (g.1 / M) % 2 = 0 ∧ g.2 < N

/-- Every wire appears as the lower endpoint `g.1` of at most `d` gates in `net`. -/
def LeftDegreeLe (d : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ a : Nat, (net.filter (fun g => decide (g.1 = a))).length ≤ d

/-- Gate `(a, b)` lies inside a single shifted odd `2M`-block within `[M, N - M)`. -/
def IsOddBlockGate (N M : Nat) (g : Nat × Nat) : Prop :=
  0 < M ∧ M ≤ g.1 ∧ g.1 < g.2 ∧ g.2 + M ≤ N ∧ (g.1 - M) / (2 * M) = (g.2 - M) / (2 * M)

/-- Gate `(a, b)` lies inside a coarse seam window `[4kM - M, 4kM + M)` (`1 ≤ k`, `4kM < N`). -/
def IsCoarseSeamGate (N M : Nat) (g : Nat × Nat) : Prop :=
  g.1 < g.2 ∧ g.2 < N ∧
  ∃ k : Nat, 1 ≤ k ∧ 4 * k * M < N ∧ 4 * k * M - M ≤ g.1 ∧ g.2 < 4 * k * M + M

/-- Valid bipartite skip-fringe stage at scale `M` with `even` left-degree cap `dE`. -/
def ValidSkipFringeStage (N M dE : Nat) (st : SkipFringeStage) : Prop :=
  (∀ g ∈ st.even, IsBipartiteEvenGate N M g) ∧
  LeftDegreeLe dE st.even ∧
  (∀ g ∈ st.odd, IsOddBlockGate N M g) ∧
  (∀ g ∈ st.coarseSeam, IsCoarseSeamGate N M g)

/-- One scale `M` of a general (possibly non-bipartite) layered skip-fringe network. -/
structure LayeredSkipFringeStage where
  evenLayers : List (List (Nat × Nat))
  odd : List (Nat × Nat)
  coarseSeam : List (Nat × Nat)

/-- Valid general layered skip-fringe stage at scale `M` with at most `dE` disjoint intra-block
    matching layers in `evenLayers`, regardless of whether those matchings are bipartite. -/
def ValidLayeredSkipFringeStage (N M dE : Nat) (st : LayeredSkipFringeStage) : Prop :=
  0 < M ∧
  st.evenLayers.length ≤ dE ∧
  (∀ L ∈ st.evenLayers, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N ∧ g.1 / (2 * M) = g.2 / (2 * M)) ∧
  (∀ g ∈ st.odd, IsOddBlockGate N M g) ∧
  (∀ g ∈ st.coarseSeam, IsCoarseSeamGate N M g)

/-- Flatten top-down skip-fringe stages across scales `M = 2^(k - 1), 2^(k - 2), ..., 1`. -/
def skipFringeNet (stages : Nat → SkipFringeStage) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 =>
      let st := stages k
      st.even ++ st.odd ++ st.coarseSeam ++ skipFringeNet stages k

/-- Convert a `LayeredSkipFringeStage` to a `SkipFringeStage` by flattening `evenLayers`. -/
def LayeredSkipFringeStage.toStage (st : LayeredSkipFringeStage) : SkipFringeStage :=
  { even := st.evenLayers.flatten, odd := st.odd, coarseSeam := st.coarseSeam }

/-- Every gate `(a, b)` in `net` crosses strictly from `[0, M)` to `[M, 2 * M)`. -/
def IsBipartiteHalverNet (M : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < M ∧ M ≤ g.2 ∧ g.2 < 2 * M

/-- Number of gates in `net` whose upper endpoint `g.2` equals `b`. -/
def rightDegree (net : List (Nat × Nat)) (b : Nat) : Nat :=
  (net.filter (fun g => decide (g.2 = b))).length

/-- Oracle-exact parallel half-sorter `S_L ⊕ S_R` sorting `[0, M)` and `[M, 2 * M)` independently. -/
def oracleHalfSort (M : Nat) (u : Nat → Bool) : Nat → Bool :=
  let zL := countZerosRange 0 M u
  let zR := countZerosRange M M u
  fun w =>
    if w < M then decide (zL ≤ w)
    else if w < 2 * M then decide (zR ≤ w - M)
    else u w

/-! ### Headline Theorems -/

/-- Max-Stride Monotone Turtle Barrier: splitting a disjoint-matching network on `[0, N)` into `t`
    arbitrary matching layers plus suffix layers of total stride cap `S` with `2 ^ t + S < N` yields
    a Boolean input with `≤ 2 ^ t` zeros whose output is unsorted with dirty span `≥ N - S - 2 ^ t + 1`. -/
theorem maxStride_monotone_turtle_barrier
    (N : Nat)
    (prefixLayers : List (List (Nat × Nat)))
    (suffixLayers : List (Nat × List (Nat × Nat)))
    (hpre : ∀ L ∈ prefixLayers, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N)
    (hsuf : ∀ sl ∈ suffixLayers, LayerMaxStride N sl.1 sl.2)
    (hgap : 2 ^ prefixLayers.length + suffixStrideSum suffixLayers < N) :
    let full := prefixLayers ++ suffixLayers.map Prod.snd
    let t := prefixLayers.length
    let S := suffixStrideSum suffixLayers
    ∃ v : Nat → Bool,
      countZeros1D N v ≤ 2 ^ t ∧
      ∃ i₁ i₀,
        i₁ < 2 ^ t ∧
        N - 1 ≤ i₀ + S ∧
        i₁ < i₀ ∧
        i₀ < N ∧
        applyLayers full v i₁ = true ∧
        applyLayers full v i₀ = false ∧
        N - S - 2 ^ t + 1 ≤ i₀ - i₁ + 1 ∧
        HasDirtySpan N (N - S - 2 ^ t + 1) (applyLayers full v) ∧
        ¬ IsSorted N (applyLayers full v) := by
  sorry

/-- No contiguous window `[lo, lo + B₀)` of width `B₀ < width` contains both endpoints of every
    inversion of an array satisfying `HasDirtySpan N width v`. -/
theorem exists_inversion_escaping_window {N width B₀ : Nat} {v : Nat → Bool}
    (h : HasDirtySpan N width v) (hB : B₀ < width) :
    ∃ i₁ i₀, i₁ < i₀ ∧ i₀ < N ∧ v i₁ = true ∧ v i₀ = false ∧
      ∀ lo : Nat, ¬ (lo ≤ i₁ ∧ i₀ < lo + B₀) := by
  sorry

/-- No two-stage brick window finisher `evenNet ++ oddNet` of half-block size `B₀` can sort an
    array with dirty span `width > 4 * B₀`. -/
theorem twoStageWindowFinisher_unsorted {N width B₀ : Nat} {y : Nat → Bool}
    (hdirty : HasDirtySpan N width y) (hB : 4 * B₀ < width)
    (evenNet oddNet : List (Nat × Nat))
    (heven : IsEvenBlockNet N B₀ evenNet) (hodd : IsOddBlockNet N B₀ oddNet) :
    ¬ IsSorted N (applyCEs (evenNet ++ oddNet) y) := by
  sorry

/-- Fixed-degree 1-pass dyadic cascade barrier on `N = 2 ^ m` wires. -/
theorem dyadic_cascade_fixed_degree_barrier
    (m d k : Nat) (hk : k ≤ m)
    (octaves : Nat → List (List (Nat × Nat)))
    (hlen : ∀ j < m, (octaves j).length ≤ d)
    (hval : ∀ j < m, ∀ L ∈ octaves j, LayerMaxStride (2 ^ m) (2 ^ j) L)
    (hgap : 2 ^ (d * k) + d * (2 ^ (m - k) - 1) < 2 ^ m) :
    let N := 2 ^ m
    let net := dyadicCascade octaves m
    let width := N - d * (2 ^ (m - k) - 1) - 2 ^ (d * k) + 1
    ∃ v : Nat → Bool,
      countZeros1D N v ≤ 2 ^ (d * k) ∧
      HasDirtySpan N width (applyLayers net v) ∧
      ¬ IsSorted N (applyLayers net v) := by
  sorry

/-- Geometric / bounded-tail Comb schedule barrier. -/
theorem comb_geometric_schedule_barrier
    (N p q s₀ c : Nat) (hpq : p < q)
    (prefixLayers : List (List (Nat × Nat)))
    (geomTail : List (Nat × List (Nat × Nat)))
    (unitTail : List (List (Nat × Nat)))
    (hpre : ∀ L ∈ prefixLayers, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N)
    (hgeomVal : ∀ sl ∈ geomTail, LayerMaxStride N sl.1 sl.2)
    (hgeomSched : IsGeomStrideSchedule p q s₀ geomTail)
    (hunitVal : ∀ L ∈ unitTail, LayerMaxStride N c L)
    (hgap : 2 ^ prefixLayers.length + (q * s₀) / (q - p) + unitTail.length * c < N) :
    let full := prefixLayers ++ geomTail.map Prod.snd ++ unitTail
    let tailBound := (q * s₀) / (q - p) + unitTail.length * c
    let width := N - tailBound - 2 ^ prefixLayers.length + 1
    ∃ v : Nat → Bool,
      countZeros1D N v ≤ 2 ^ prefixLayers.length ∧
      HasDirtySpan N width (applyLayers full v) ∧
      ¬ IsSorted N (applyLayers full v) := by
  sorry

/-- Any sequence of at most `d` disjoint matching layers flattens to left-degree at most `d`. -/
theorem leftDegreeLe_of_disjointLayers (d : Nat) :
    ∀ (Ls : List (List (Nat × Nat))), Ls.length ≤ d → (∀ L ∈ Ls, DisjointLayer L) →
      LeftDegreeLe d Ls.flatten := by
  sorry

/-- Universal `(d_E + 1)^3` 1-Pass Seam-Reinforcement Escape Theorem for bipartite `Even(dE)`
    followed by arbitrary shifted-block `Odd` and `CoarseSeam` networks on `N = 2 ^ m` (`3 ≤ m`). -/
theorem skipFringe_onePass_escape_barrier
    (m dE : Nat) (hm : 3 ≤ m)
    (stages : Nat → SkipFringeStage)
    (hvalid : ∀ j < m, ValidSkipFringeStage (2 ^ m) (2 ^ j) dE (stages j))
    (hcap : (dE + 1) ^ 3 ≤ 3 * (2 ^ m / 4) + 1) :
    let N := 2 ^ m
    let C := (dE + 1) ^ 3
    let y := applyCEs (skipFringeNet stages m)
    ∃ v : Nat → Bool,
      countOnes1D N v ≤ C ∧
      ∃ i₁ i₀,
        i₁ ≤ N / 4 - 2 ∧
        N - C ≤ i₀ ∧
        i₁ < i₀ ∧
        i₀ < N ∧
        y v i₁ = true ∧
        y v i₀ = false ∧
        3 * (N / 4) + 3 - C ≤ i₀ - i₁ + 1 ∧
        HasDirtySpan N (3 * (N / 4) + 3 - C) (y v) ∧
        ¬ IsSorted N (y v) := by
  sorry

/-- Arbitrary (possibly non-bipartite) layered 1-pass skip-fringe escape barrier with bound
    `2 ^ (3 * dE)`. -/
theorem skipFringe_onePass_escape_barrier_general
    (m dE : Nat) (hm : 3 ≤ m)
    (stages : Nat → LayeredSkipFringeStage)
    (hvalid : ∀ j < m, ValidLayeredSkipFringeStage (2 ^ m) (2 ^ j) dE (stages j))
    (hcap : 2 ^ (3 * dE) ≤ 3 * (2 ^ m / 4) + 1) :
    let N := 2 ^ m
    let C := 2 ^ (3 * dE)
    let y := applyCEs (skipFringeNet (fun j => (stages j).toStage) m)
    ∃ v : Nat → Bool,
      countOnes1D N v ≤ C ∧
      ∃ i₁ i₀,
        i₁ ≤ N / 4 - 2 ∧
        N - C ≤ i₀ ∧
        i₁ < i₀ ∧
        i₀ < N ∧
        y v i₁ = true ∧
        y v i₀ = false ∧
        3 * (N / 4) + 3 - C ≤ i₀ - i₁ + 1 ∧
        HasDirtySpan N (3 * (N / 4) + 3 - C) (y v) ∧
        ¬ IsSorted N (y v) := by
  sorry

/-- General bipartite right-degree oracle-recursive V-cycle impossibility theorem. -/
theorem oracle_vcycle_barrier_bipartite
    (M d vR : Nat) (hvRLo : M ≤ vR) (hvRHi : vR < 2 * M)
    (H : List (Nat × Nat))
    (hHbip : IsBipartiteHalverNet M H)
    (hdeg : rightDegree H vR ≤ d)
    (U : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : d + 2 ^ U.length ≤ M) :
    ∃ v : Nat → Bool, ∃ zL p : Nat,
      let out := applyLayers U (oracleHalfSort M (applyCEs H v))
      d ≤ zL ∧
      zL < p ∧
      p ≤ M ∧
      p < 2 * M ∧
      out zL = true ∧
      out p = false ∧
      M - d < 2 ^ U.length * (p - zL + 1) ∧
      (M - d) / 2 ^ U.length + 1 ≤ p - zL + 1 ∧
      HasDirtySpan (2 * M) ((M - d) / 2 ^ U.length + 1) out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

/-- Oracle-Recursive V-Cycle Impossibility Theorem for layered bipartite down-networks `H`. -/
theorem oracle_vcycle_barrier
    (M : Nat)
    (H : List (List (Nat × Nat)))
    (hH : ∀ L ∈ H, DisjointLayer L ∧ IsBipartiteHalverNet M L)
    (U : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : H.length + 2 ^ U.length ≤ M) :
    ∃ v : Nat → Bool, ∃ zL p : Nat,
      let out := applyLayers U (oracleHalfSort M (applyLayers H v))
      H.length ≤ zL ∧
      zL < p ∧
      p ≤ M ∧
      p < 2 * M ∧
      out zL = true ∧
      out p = false ∧
      M - H.length < 2 ^ U.length * (p - zL + 1) ∧
      (M - H.length) / 2 ^ U.length + 1 ≤ p - zL + 1 ∧
      HasDirtySpan (2 * M) ((M - H.length) / 2 ^ U.length + 1) out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

/-- Average-degree bipartite oracle-recursive V-cycle impossibility corollary. -/
theorem oracle_vcycle_barrier_avg_degree
    (M d : Nat)
    (H : List (Nat × Nat))
    (hHbip : IsBipartiteHalverNet M H)
    (hsize : H.length < (d + 1) * M)
    (U : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : d + 2 ^ U.length ≤ M) :
    ∃ v : Nat → Bool, ∃ zL p : Nat,
      let out := applyLayers U (oracleHalfSort M (applyCEs H v))
      d ≤ zL ∧
      zL < p ∧
      p ≤ M ∧
      p < 2 * M ∧
      out zL = true ∧
      out p = false ∧
      M - d < 2 ^ U.length * (p - zL + 1) ∧
      (M - d) / 2 ^ U.length + 1 ≤ p - zL + 1 ∧
      HasDirtySpan (2 * M) ((M - d) / 2 ^ U.length + 1) out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

/-- Arbitrary (possibly non-bipartite) layered down-network oracle-recursive V-cycle impossibility. -/
theorem oracle_vcycle_barrier_general
    (M : Nat)
    (H : List (List (Nat × Nat)))
    (hH : ∀ L ∈ H, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (U : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : (2 ^ H.length - 1) + 2 ^ U.length ≤ M) :
    let c₀ := 2 ^ H.length - 1
    ∃ v : Nat → Bool, ∃ zL p : Nat,
      let out := applyLayers U (oracleHalfSort M (applyLayers H v))
      c₀ ≤ zL ∧
      zL < p ∧
      p ≤ M ∧
      p < 2 * M ∧
      out zL = true ∧
      out p = false ∧
      M - c₀ < 2 ^ U.length * (p - zL + 1) ∧
      (M - c₀) / 2 ^ U.length + 1 ≤ p - zL + 1 ∧
      HasDirtySpan (2 * M) ((M - c₀) / 2 ^ U.length + 1) out ∧
      ¬ IsSorted (2 * M) out := by
  sorry

end PassAndVCycleBarriers

end
