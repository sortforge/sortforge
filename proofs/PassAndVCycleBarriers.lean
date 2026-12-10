module

/-!
# `PassAndVCycleBarriers`: Multi-Pass Stride, Skip-Fringe & Oracle-V-Cycle Impossibility Theorems

Machine-checked pure core Lean 4.35.0 formalization of three unconditional dirty-window lower-bound
and impossibility theorems closing major sorting-network strategy families:

1. **Max-Stride Monotone Turtle Barrier** (`maxStride_monotone_turtle_barrier`, with corollaries
   `dyadic_cascade_fixed_degree_barrier` and `comb_geometric_schedule_barrier`, plus
   `exists_inversion_escaping_window` and `twoStageWindowFinisher_unsorted`):
   Closes single-pass `CombSort`, `Coprime-Comb`, `Prime-Comb`, `Expander-Comb`, and fixed-degree
   top-down dyadic cascades regardless of translation invariance or graph expansion.
2. **Universal `(d_E + 1)^3` 1-Pass Seam-Reinforcement Escape Theorem**
   (`skipFringe_onePass_escape_barrier`, with `leftDegreeLe_of_disjointLayers` and the arbitrary
   non-bipartite intra-block variant `skipFringe_onePass_escape_barrier_general`):
   Closes all 1-pass top-down `Even(d_E) ++ Odd ++ CoarseSeam` skip-fringe networks on `N = 2^m`
   (`m ≥ 3`) wires, independent of `Odd` depth, `CoarseSeam` depth, and matching choices, with the
   sharp dirty-window lower bound `3 * (N / 4) + 3 - (d_E + 1)^3`.
3. **Oracle-Recursive V-Cycle Impossibility Theorem** (`oracle_vcycle_barrier`, with general
   bipartite right-degree form `oracle_vcycle_barrier_bipartite`, average-degree corollary
   `oracle_vcycle_barrier_avg_degree`, and arbitrary non-bipartite down-network form
   `oracle_vcycle_barrier_general`):
   Closes all 1-V-cycle `U ∘ (S_L ⊕ S_R) ∘ H` architectures even when the recursive half-sorters
   `S_L, S_R` are oracle-exact sorters, proving dirty span `≥ (M - c₀) / 2 ^ D_U + 1`.

Zero external dependencies (pure core Lean 4), zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace PassAndVCycleBarriers

/-! ### Part 1: Shared Core Definitions -/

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

/-! ### Part 2: Core Helper Lemmas -/

private theorem if_pos_helper {c : Prop} [Decidable c] {α : Type} {t e : α} (h : c) :
    (if c then t else e) = t := by simp only [h, ↓reduceIte]

private theorem if_neg_helper {c : Prop} [Decidable c] {α : Type} {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by simp only [h, ↓reduceIte]

private theorem not_isSorted_of_dirtySpan {N width : Nat} {v : Nat → Bool}
    (h : HasDirtySpan N width v) : ¬ IsSorted N v := by
  rcases h with ⟨i₁, i₀, hlt, hi₀, h1, h0, _⟩
  intro hs
  have := hs i₁ i₀ hlt hi₀ h1
  rw [this] at h0
  cases h0

private theorem applyCEs_append : ∀ (n1 n2 : List (Nat × Nat)) (v : Nat → Bool),
    applyCEs (n1 ++ n2) v = applyCEs n2 (applyCEs n1 v)
  | [], _, _ => rfl
  | _ :: gs, n2, _ => applyCEs_append gs n2 _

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

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ l, P l := by
  have aux : ∀ r l, P l → P (l ++ r) := by
    intro r
    induction r with
    | nil => intro l hl; rwa [List.append_nil]
    | cons x xs ih =>
        intro l hl
        have := ih (l ++ [x]) (hsnoc l x hl)
        rwa [List.append_assoc, List.singleton_append] at this
  intro l
  simpa only [List.nil_append] using aux l [] hnil

private theorem nodup_filter_nat (p : Nat → Bool) :
    ∀ {l : List Nat}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
        exact nodup_filter_nat p hnd.2
      · simp only [List.filter_cons, hpx, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_nat p hnd.2⟩

private theorem nodup_take_nat : ∀ (n : Nat) {l : List Nat}, l.Nodup → (l.take n).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, [], _ => List.nodup_nil
  | n + 1, x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.take_succ_cons, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_of_mem_take hm), nodup_take_nat n hnd.2⟩

private theorem nodup_map_inj_nat {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List Nat}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_inj_nat hinj hnd.2⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
      exact hnd.1 (hinj y x hfy ▸ hy)

private theorem sumRange_congr {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumRange]
      rw [sumRange_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumRange_mono {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
      simp only [sumRange]
      exact Nat.add_le_add (sumRange_mono n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

private theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
      simp only [sumRange, sumRange_add f g n]
      omega

private theorem sumRange_zero : ∀ n, sumRange (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [sumRange, sumRange_zero n]

private theorem sumRange_const (c : Nat) : ∀ n, sumRange (fun _ => c) n = n * c
  | 0 => by simp only [sumRange, Nat.zero_mul]
  | n + 1 => by
      simp only [sumRange, sumRange_const c n, Nat.add_mul, Nat.one_mul]

private theorem sumRange_split (f : Nat → Nat) (a : Nat) :
    ∀ b, sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b
  | 0 => by simp only [Nat.add_zero, sumRange]
  | b + 1 => by
      rw [← Nat.add_assoc]
      simp only [sumRange, sumRange_split f a b, Nat.add_assoc]

private theorem sumRange_update (f : Nat → Nat) (a val : Nat) :
    ∀ n, a < n → sumRange (fun i => if i = a then val else f i) n + f a = sumRange f n + val
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      simp only [sumRange]
      by_cases hna : n = a
      · subst hna
        have hpref : sumRange (fun i => if i = n then val else f i) n = sumRange f n :=
          sumRange_congr n fun i hi => by simp only [Nat.ne_of_lt hi, ↓reduceIte]
        simp only [hpref, ↓reduceIte]
        omega
      · have ih := sumRange_update f a val n (by omega)
        simp only [hna, ↓reduceIte]
        omega

private theorem sumRange_bool_add (n : Nat) (f : Nat → Bool) :
    countZeros1D n f + countOnes1D n f = n := by
  unfold countZeros1D countOnes1D
  rw [← sumRange_add]
  have h1 : sumRange (fun i => (if f i = false then 1 else 0) + (if f i = true then 1 else 0)) n =
      sumRange (fun _ => 1) n :=
    sumRange_congr n fun i _ => by cases f i <;> rfl
  rw [h1, sumRange_const, Nat.mul_one]

private theorem exists_zero_of_sumRange_lt (f : Nat → Nat) :
    ∀ n, sumRange f n < n → ∃ i < n, f i = 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      simp only [sumRange] at h
      by_cases hfn : f n = 0
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
      · obtain ⟨i, hi, hfi⟩ := exists_zero_of_sumRange_lt f n (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

private theorem countZeros1D_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i < n, f i = g i) : countZeros1D n f = countZeros1D n g :=
  sumRange_congr n fun i hi => by rw [h i hi]

private theorem countZeros1D_applyCE (N a b : Nat) (hab : a ≠ b) (ha : a < N) (hb : b < N)
    (v : Nat → Bool) : countZeros1D N (applyCE a b v) = countZeros1D N v := by
  unfold countZeros1D
  let f : Nat → Nat := fun i => if v i = false then 1 else 0
  let fa : Nat := if (v a && v b) = false then 1 else 0
  let fb : Nat := if (v a || v b) = false then 1 else 0
  have heq : sumRange (fun i => if applyCE a b v i = false then 1 else 0) N =
      sumRange (fun i => if i = a then fa else if i = b then fb else f i) N :=
    sumRange_congr N fun i _ => by
      dsimp only [applyCE, f, fa, fb]
      by_cases h1 : i = a
      · have hl : (if i = a then (v a && v b) else if i = b then (v a || v b) else v i) = (v a && v b) :=
          if_pos_helper h1
        have hr : (if i = a then fa else if i = b then fb else f i) = fa := if_pos_helper h1
        exact (congrArg (fun x => if x = false then 1 else 0) hl).trans hr.symm
      · by_cases h2 : i = b
        · have hl : (if i = a then (v a && v b) else if i = b then (v a || v b) else v i) = (v a || v b) := by
            rw [if_neg_helper h1, if_pos_helper h2]
          have hr : (if i = a then fa else if i = b then fb else f i) = fb := by
            rw [if_neg_helper h1, if_pos_helper h2]
          exact (congrArg (fun x => if x = false then 1 else 0) hl).trans hr.symm
        · have hl : (if i = a then (v a && v b) else if i = b then (v a || v b) else v i) = v i := by
            rw [if_neg_helper h1, if_neg_helper h2]
          have hr : (if i = a then fa else if i = b then fb else f i) = f i := by
            rw [if_neg_helper h1, if_neg_helper h2]
          exact (congrArg (fun x => if x = false then 1 else 0) hl).trans hr.symm
  have h1 := sumRange_update (fun i => if i = b then fb else f i) a fa N ha
  have h2 := sumRange_update f b fb N hb
  have h1' : sumRange (fun i => if i = a then fa else if i = b then fb else f i) N + f a =
      sumRange (fun i => if i = b then fb else f i) N + fa := by
    simpa only [hab, ↓reduceIte] using h1
  have h2' : sumRange (fun i => if i = b then fb else f i) N + f b =
      sumRange (fun i => if v i = false then 1 else 0) N + fb := h2
  rw [heq]
  have hsum : fa + fb = f a + f b := by
    dsimp only [f, fa, fb]
    have aux : ∀ x y : Bool, (if (x && y) = false then 1 else 0) + (if (x || y) = false then 1 else 0) =
        (if x = false then 1 else 0) + (if y = false then 1 else 0)
      | false, false | false, true | true, false | true, true => rfl
    exact aux (v a) (v b)
  omega

private theorem countZeros1D_applyCEs (N : Nat) :
    ∀ (net : List (Nat × Nat)), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) →
      ∀ v, countZeros1D N (applyCEs net v) = countZeros1D N v
  | [], _, _ => rfl
  | g :: gs, hwf, v => by
      have hg := hwf g (List.mem_cons_self ..)
      rw [applyCEs, countZeros1D_applyCEs N gs (fun h hh => hwf h (List.mem_cons_of_mem g hh))]
      exact countZeros1D_applyCE N g.1 g.2 (Nat.ne_of_lt hg.1) (Nat.lt_trans hg.1 hg.2) hg.2 v

private theorem countOnes1D_applyCEs (N : Nat) (net : List (Nat × Nat))
    (hwf : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    countOnes1D N (applyCEs net v) = countOnes1D N v := by
  have h1 := sumRange_bool_add N (applyCEs net v)
  have h2 := sumRange_bool_add N v
  have h3 := countZeros1D_applyCEs N net hwf v
  omega

private theorem bool_and_zero_le : ∀ b₁ b₂ : Bool,
    (if (b₁ && b₂) = false then 1 else 0) ≤
      (if b₁ = false then 1 else 0) + (if b₂ = false then 1 else 0)
  | false, false | false, true | true, false | true, true => by decide

private theorem countZeros1D_and_le (N : Nat) (v₁ v₂ : Nat → Bool) :
    countZeros1D N (fun w => v₁ w && v₂ w) ≤ countZeros1D N v₁ + countZeros1D N v₂ := by
  unfold countZeros1D
  rw [← sumRange_add]
  exact sumRange_mono N fun i _ => bool_and_zero_le (v₁ i) (v₂ i)

private theorem countOnes1D_mem_le (N : Nat) :
    ∀ (S : List Nat), countOnes1D N (fun w => decide (w ∈ S)) ≤ S.length
  | [] => by
      unfold countOnes1D
      have h0 : sumRange (fun i => if decide (i ∈ ([] : List Nat)) = true then 1 else 0) N =
          sumRange (fun _ => 0) N := sumRange_congr N fun _ _ => rfl
      rw [h0, sumRange_zero]
      exact Nat.zero_le 0
  | x :: xs => by
      have ih := countOnes1D_mem_le N xs
      have hle : countOnes1D N (fun w => decide (w ∈ x :: xs)) ≤
          countOnes1D N (fun w => decide (w = x)) + countOnes1D N (fun w => decide (w ∈ xs)) := by
        unfold countOnes1D
        rw [← sumRange_add]
        exact sumRange_mono N fun i _ => by
          dsimp only
          by_cases h1 : i = x <;> by_cases h2 : i ∈ xs <;> simp only [h1, h2, List.mem_cons,
            true_or, or_true, or_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hx : countOnes1D N (fun w => decide (w = x)) ≤ 1 := by
        unfold countOnes1D
        by_cases hxN : x < N
        · have hu := sumRange_update (fun _ => 0) x 1 N hxN
          rw [sumRange_zero] at hu
          have heq : sumRange (fun i => if decide (i = x) = true then 1 else 0) N =
              sumRange (fun i => if i = x then 1 else 0) N :=
            sumRange_congr N fun i _ => by by_cases h : i = x <;> simp only [h, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [heq]; omega
        · have h0 : sumRange (fun i => if decide (i = x) = true then 1 else 0) N =
              sumRange (fun _ => 0) N :=
            sumRange_congr N fun i hi => by
              have hne : i ≠ x := by omega
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [h0, sumRange_zero]
          omega
      simp only [List.length_cons]
      omega

private theorem countZeros1D_not_mem_eq :
    ∀ (S : List Nat) (N : Nat), S.Nodup → (∀ x ∈ S, x < N) →
      countZeros1D N (fun w => decide (w ∉ S)) = S.length
  | [], N, _, _ => by
      unfold countZeros1D
      have h0 : sumRange (fun i => if decide (i ∉ ([] : List Nat)) = false then 1 else 0) N =
          sumRange (fun _ => 0) N := sumRange_congr N fun _ _ => rfl
      rw [h0, sumRange_zero]; rfl
  | x :: xs, N, hnd, hlt => by
      rw [List.nodup_cons] at hnd
      have hxN : x < N := hlt x (List.mem_cons_self ..)
      have ih := countZeros1D_not_mem_eq xs N hnd.2 fun y hy => hlt y (List.mem_cons_of_mem x hy)
      have hu := sumRange_update (fun i => if decide (i ∉ xs) = false then 1 else 0) x 1 N hxN
      have heq : countZeros1D N (fun w => decide (w ∉ x :: xs)) =
          sumRange (fun i => if i = x then 1 else if decide (i ∉ xs) = false then 1 else 0) N :=
        sumRange_congr N fun i _ => by
          dsimp only
          by_cases hix : i = x
          · simp only [hix, List.mem_cons, true_or, not_true_eq_false, decide_false, ↓reduceIte]
          · simp only [hix, List.mem_cons, false_or, ↓reduceIte]
      unfold countZeros1D at ih
      simp only [hnd.1, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte, Nat.add_zero] at hu
      rw [heq, hu, ih, List.length_cons]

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

private theorem applyCEs_untouched : ∀ (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat),
    (∀ g ∈ net, w ≠ g.1 ∧ w ≠ g.2) → applyCEs net v w = v w
  | [], _, _, _ => rfl
  | g :: gs, v, w, h => by
      have hg := h g (List.mem_cons_self ..)
      rw [applyCEs, applyCEs_untouched gs _ w (fun x hx => h x (List.mem_cons_of_mem g hx))]
      dsimp only [applyCE]
      simp only [hg.1, hg.2, ↓reduceIte]

private theorem applyCEs_disjoint_lo : ∀ {L : List (Nat × Nat)}, DisjointLayer L →
    ∀ {a b : Nat}, (a, b) ∈ L → ∀ v, applyCEs L v a = (v a && v b)
  | [], _, _, _, h, _ => by cases h
  | (x, y) :: gs, ⟨_, hdisj, hrest⟩, a, b, hmem, v => by
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        rw [applyCEs, applyCEs_untouched gs _ x (fun h hh => ⟨(hdisj h hh).1, (hdisj h hh).2.1⟩)]
        dsimp only [applyCE]; simp only [↓reduceIte]
      · have hd := hdisj (a, b) htail
        rw [applyCEs, applyCEs_disjoint_lo hrest htail]
        dsimp only [applyCE]
        simp only [Ne.symm hd.1, Ne.symm hd.2.2.1, Ne.symm hd.2.1, Ne.symm hd.2.2.2, ↓reduceIte]

private theorem applyCEs_disjoint_hi : ∀ {L : List (Nat × Nat)}, DisjointLayer L →
    ∀ {a b : Nat}, (a, b) ∈ L → ∀ v, applyCEs L v b = (v a || v b)
  | [], _, _, _, h, _ => by cases h
  | (x, y) :: gs, ⟨hxy, hdisj, hrest⟩, a, b, hmem, v => by
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        rw [applyCEs, applyCEs_untouched gs _ y (fun h hh => ⟨(hdisj h hh).2.2.1, (hdisj h hh).2.2.2⟩)]
        dsimp only [applyCE]; simp only [Nat.ne_of_gt hxy, ↓reduceIte]
      · have hd := hdisj (a, b) htail
        rw [applyCEs, applyCEs_disjoint_hi hrest htail]
        dsimp only [applyCE]
        simp only [Ne.symm hd.1, Ne.symm hd.2.2.1, Ne.symm hd.2.1, Ne.symm hd.2.2.2, ↓reduceIte]

private theorem disjointLayer_wire_cases : ∀ (L : List (Nat × Nat)) (w : Nat),
    (∃ b, (w, b) ∈ L) ∨ (∃ a, (a, w) ∈ L) ∨ (∀ g ∈ L, w ≠ g.1 ∧ w ≠ g.2)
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
              (List.mem_cons.mp hg).elim (fun h => h ▸ ⟨h1, h2⟩) (hnone g))

private theorem exists_true_lt_preserved (B : Nat) :
    ∀ (net : List (Nat × Nat)), (∀ g ∈ net, g.1 < B → g.2 < B) →
      ∀ (u : Nat → Bool), (∃ w < B, u w = true) → ∃ w < B, applyCEs net u w = true
  | [], _, _, h => h
  | (a, b) :: gs, hnc, u, ⟨w, hwB, huw⟩ => by
      apply exists_true_lt_preserved B gs (fun g hg => hnc g (List.mem_cons_of_mem _ hg))
      have hab : a < B → b < B := hnc (a, b) (List.mem_cons_self ..)
      by_cases h1 : w = a
      · subst w
        have hbB : b < B := hab hwB
        by_cases hba : b = a
        · subst hba
          exact ⟨b, hwB, by dsimp only [applyCE]; simp only [↓reduceIte, huw]; rfl⟩
        · exact ⟨b, hbB, by dsimp only [applyCE]; simp only [hba, ↓reduceIte, huw]; rfl⟩
      · by_cases h2 : w = b
        · subst w
          exact ⟨b, hwB, by dsimp only [applyCE]; simp only [h1, ↓reduceIte, huw]; exact Bool.or_true _⟩
        · exact ⟨w, hwB, by dsimp only [applyCE]; simp only [h1, h2, ↓reduceIte, huw]⟩

private theorem exists_false_ge_preserved (N B : Nat) :
    ∀ (net : List (Nat × Nat)),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) →
      (∀ g ∈ net, B ≤ g.2 → B ≤ g.1) →
      ∀ (u : Nat → Bool), (∃ w, B ≤ w ∧ w < N ∧ u w = false) →
        ∃ w, B ≤ w ∧ w < N ∧ applyCEs net u w = false
  | [], _, _, _, h => h
  | (a, b) :: gs, hwf, hnc, u, ⟨w, hBw, hwN, huw⟩ => by
      apply exists_false_ge_preserved N B gs
        (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
        (fun g hg => hnc g (List.mem_cons_of_mem _ hg))
      have ⟨hab, hbN⟩ := hwf (a, b) (List.mem_cons_self ..)
      have haB : B ≤ b → B ≤ a := hnc (a, b) (List.mem_cons_self ..)
      by_cases h1 : w = a
      · subst w
        exact ⟨a, hBw, hwN, by dsimp only [applyCE]; simp only [↓reduceIte, huw]; rfl⟩
      · by_cases h2 : w = b
        · subst w
          exact ⟨a, haB hBw, Nat.lt_trans hab hbN, by
            dsimp only [applyCE]; simp only [↓reduceIte, huw]; exact Bool.and_false _⟩
        · exact ⟨w, hBw, hwN, by dsimp only [applyCE]; simp only [h1, h2, ↓reduceIte, huw]⟩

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

private theorem backward_zero_cone_le (N bound : Nat) :
    ∀ (Ls : List (List (Nat × Nat))),
      (∀ L ∈ Ls, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N) →
      ∀ w₀, w₀ ≤ bound →
        ∃ v : Nat → Bool,
          (∀ w, bound < w → v w = true) ∧
          countZeros1D (bound + 1) v ≤ 2 ^ Ls.length ∧
          applyLayers Ls v w₀ = false := by
  intro Ls
  refine list_snoc_ind (P := fun Ls =>
    (∀ L ∈ Ls, DisjointLayer L ∧ ∀ g ∈ L, g.2 < N) →
      ∀ w₀, w₀ ≤ bound →
        ∃ v : Nat → Bool,
          (∀ w, bound < w → v w = true) ∧
          countZeros1D (bound + 1) v ≤ 2 ^ Ls.length ∧
          applyLayers Ls v w₀ = false) ?_ ?_ Ls
  · intro _ w₀ hw₀
    refine ⟨fun w => decide (w ≠ w₀), fun w hw => decide_eq_true (by omega), ?_,
      decide_eq_false (fun h => h rfl)⟩
    have heq : countZeros1D (bound + 1) (fun w => decide (w ≠ w₀)) =
        countZeros1D (bound + 1) (fun w => decide (w ∉ [w₀])) :=
      countZeros1D_congr fun i _ => by simp only [List.mem_singleton]
    have hnd : ([w₀] : List Nat).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    rw [heq, countZeros1D_not_mem_eq [w₀] (bound + 1) hnd
      (fun x hx => by cases List.mem_singleton.mp hx; omega)]
    simp only [List.length_singleton, List.length_nil, Nat.pow_zero, Nat.le_refl]
  · intro Ls L ih hwf w₀ hw₀
    have hLs : ∀ X ∈ Ls, DisjointLayer X ∧ ∀ g ∈ X, g.2 < N :=
      fun X hX => hwf X (List.mem_append_left [L] hX)
    have ⟨hLdisj, _⟩ := hwf L (List.mem_append_right Ls (List.mem_singleton_self L))
    simp only [List.length_append, List.length_singleton, applyLayers_append, applyLayers]
    rcases disjointLayer_wire_cases L w₀ with ⟨b, hb⟩ | ⟨a, ha⟩ | hnone
    · obtain ⟨v, hhi, hcnt, hout⟩ := ih hLs w₀ hw₀
      refine ⟨v, hhi, Nat.le_trans hcnt (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)), ?_⟩
      rw [applyCEs_disjoint_lo hLdisj hb, hout]; rfl
    · have hal : a < w₀ := disjointLayer_lt hLdisj (a, w₀) ha
      obtain ⟨v₁, hhi₁, hcnt₁, hout₁⟩ := ih hLs a (Nat.le_of_lt (Nat.lt_of_lt_of_le hal hw₀))
      obtain ⟨v₂, hhi₂, hcnt₂, hout₂⟩ := ih hLs w₀ hw₀
      let v : Nat → Bool := fun w => v₁ w && v₂ w
      have hle₁ : VecLe v v₁ := fun w hw => by
        dsimp only [v] at hw
        cases h1 : v₁ w <;> simp only [h1, Bool.false_and, Bool.false_eq_true] at hw
        rfl
      have hle₂ : VecLe v v₂ := fun w hw => by
        dsimp only [v] at hw
        cases h2 : v₂ w <;> simp only [h2, Bool.and_false, Bool.false_eq_true] at hw
        rfl
      refine ⟨v, fun w hw => by dsimp only [v]; rw [hhi₁ w hw, hhi₂ w hw]; rfl, ?_, ?_⟩
      · have hc : countZeros1D (bound + 1) v ≤ countZeros1D (bound + 1) v₁ + countZeros1D (bound + 1) v₂ :=
          countZeros1D_and_le (bound + 1) v₁ v₂
        rw [Nat.pow_succ]
        omega
      · rw [applyCEs_disjoint_hi hLdisj ha,
            vecLe_false (applyLayers_mono Ls hle₁) hout₁,
            vecLe_false (applyLayers_mono Ls hle₂) hout₂]
        rfl
    · obtain ⟨v, hhi, hcnt, hout⟩ := ih hLs w₀ hw₀
      refine ⟨v, hhi, Nat.le_trans hcnt (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)), ?_⟩
      rw [applyCEs_untouched L _ w₀ hnone, hout]

/-! ### Part 3: Theorem 1 — Max-Stride Monotone Turtle Barrier -/

/-- Single-layer rightmost-zero lag lemma: a disjoint matching layer of max stride `≤ s` on `[0, N)`
    moves any `false` wire left by at most `s` positions. -/
theorem forward_zero_step (N s : Nat) (L : List (Nat × Nat)) (hL : LayerMaxStride N s L)
    (u : Nat → Bool) (p : Nat) (hp : p < N) (hup : u p = false) :
    ∃ p' < N, p ≤ p' + s ∧ applyCEs L u p' = false := by
  rcases disjointLayer_wire_cases L p with ⟨b, hb⟩ | ⟨a, ha⟩ | hnone
  · refine ⟨p, hp, Nat.le_add_right p s, ?_⟩
    rw [applyCEs_disjoint_lo hL.1 hb, hup]; rfl
  · have halt : a < p := disjointLayer_lt hL.1 (a, p) ha
    have hstr : p - a ≤ s := (hL.2 (a, p) ha).2
    refine ⟨a, Nat.lt_trans halt hp, by omega, ?_⟩
    rw [applyCEs_disjoint_lo hL.1 ha, hup]; exact Bool.and_false _
  · refine ⟨p, hp, Nat.le_add_right p s, ?_⟩
    rw [applyCEs_untouched L u p hnone, hup]

private theorem forward_zero_suffix (N : Nat) :
    ∀ (suffixLayers : List (Nat × List (Nat × Nat))),
      (∀ sl ∈ suffixLayers, LayerMaxStride N sl.1 sl.2) →
      ∀ (u : Nat → Bool) (p : Nat), p < N → u p = false →
        ∃ i₀ < N, p ≤ i₀ + suffixStrideSum suffixLayers ∧
          applyLayers (suffixLayers.map Prod.snd) u i₀ = false
  | [], _, u, p, hp, hup => ⟨p, hp, by simp only [suffixStrideSum, Nat.add_zero, Nat.le_refl], hup⟩
  | (s, L) :: rest, hsuf, u, p, hp, hup => by
      have hL := hsuf (s, L) (List.mem_cons_self ..)
      obtain ⟨p', hp'N, hlag, hup'⟩ := forward_zero_step N s L hL u p hp hup
      obtain ⟨i₀, hi₀N, hlag', hi₀⟩ := forward_zero_suffix N rest
        (fun x hx => hsuf x (List.mem_cons_of_mem _ hx)) (applyCEs L u) p' hp'N hup'
      simp only [List.map_cons, applyLayers, suffixStrideSum]
      exact ⟨i₀, hi₀N, by omega, hi₀⟩

/-- **LANDMARK THEOREM 1 (Max-Stride Monotone Turtle Barrier):**
    For any split of a disjoint-matching comparator network on `[0, N)` into `t = prefixLayers.length`
    arbitrary matching layers followed by suffix layers with total stride cap
    `S = suffixStrideSum suffixLayers` satisfying `2 ^ t + S < N`, there exists a Boolean input `v`
    with at most `2 ^ t` zeros whose output contains a `true` at `i₁ < 2 ^ t` and a `false` at
    `i₀ < N` with `N - 1 ≤ i₀ + S`, forcing unsortedness and dirty span `≥ N - S - 2 ^ t + 1`. -/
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
  dsimp only
  have hpowPos : 1 ≤ 2 ^ prefixLayers.length := Nat.one_le_pow prefixLayers.length 2 (by omega)
  have hNpos : 0 < N := by omega
  obtain ⟨v, _, hvCnt, hmid⟩ := backward_zero_cone_le N (N - 1) prefixLayers hpre (N - 1) (Nat.le_refl _)
  rw [Nat.sub_add_cancel hNpos] at hvCnt
  let full := prefixLayers ++ suffixLayers.map Prod.snd
  let y := applyLayers full v
  have hyEq : y = applyLayers (suffixLayers.map Prod.snd) (applyLayers prefixLayers v) :=
    applyLayers_append prefixLayers (suffixLayers.map Prod.snd) v
  obtain ⟨i₀, hi₀N, hlag, hi₀False⟩ := forward_zero_suffix N suffixLayers hsuf
    (applyLayers prefixLayers v) (N - 1) (by omega) hmid
  rw [← hyEq] at hi₀False
  have hfullWf : ∀ g ∈ full.flatten, g.1 < g.2 ∧ g.2 < N := by
    intro g hg
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    rcases List.mem_append.mp hL with hLp | hLs
    · have ⟨hd, hb⟩ := hpre L hLp
      exact ⟨disjointLayer_lt hd g hgL, hb g hgL⟩
    · rcases List.mem_map.mp hLs with ⟨sl, hsl, rfl⟩
      have ⟨hd, hb⟩ := hsuf sl hsl
      exact ⟨disjointLayer_lt hd g hgL, (hb g hgL).1⟩
  have hyCnt : countZeros1D N y ≤ 2 ^ prefixLayers.length := by
    dsimp only [y]
    rw [applyLayers_eq_flatten, countZeros1D_applyCEs N full.flatten hfullWf v]
    exact hvCnt
  have hi₀Ge : 2 ^ prefixLayers.length ≤ i₀ := by omega
  have hsplit : countZeros1D N y =
      countZeros1D (2 ^ prefixLayers.length) y +
      countZerosRange (2 ^ prefixLayers.length) (N - 2 ^ prefixLayers.length) y := by
    unfold countZeros1D countZerosRange
    have := sumRange_split (fun i => if y i = false then 1 else 0) (2 ^ prefixLayers.length)
      (N - 2 ^ prefixLayers.length)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have htailPos : 1 ≤ countZerosRange (2 ^ prefixLayers.length) (N - 2 ^ prefixLayers.length) y := by
    unfold countZerosRange
    have hu := sumRange_update (fun i => if y (2 ^ prefixLayers.length + i) = false then 1 else 0)
      (i₀ - 2 ^ prefixLayers.length) 0 (N - 2 ^ prefixLayers.length) (by omega)
    simp only [Nat.add_sub_cancel' hi₀Ge, hi₀False, ↓reduceIte, Nat.add_zero] at hu
    omega
  have hprefLt : countZeros1D (2 ^ prefixLayers.length) y < 2 ^ prefixLayers.length := by omega
  obtain ⟨i₁, hi₁Lt, hi₁Zero⟩ := exists_zero_of_sumRange_lt
    (fun i => if y i = false then 1 else 0) (2 ^ prefixLayers.length) hprefLt
  have hi₁True : y i₁ = true := by
    cases hy1 : y i₁ with
    | true => rfl
    | false => rw [hy1] at hi₁Zero; cases hi₁Zero
  have hspan : N - suffixStrideSum suffixLayers - 2 ^ prefixLayers.length + 1 ≤ i₀ - i₁ + 1 := by omega
  have hdirty : HasDirtySpan N (N - suffixStrideSum suffixLayers - 2 ^ prefixLayers.length + 1) y :=
    ⟨i₁, i₀, by omega, hi₀N, hi₁True, hi₀False, hspan⟩
  exact ⟨v, hvCnt, i₁, i₀, hi₁Lt, hlag, by omega, hi₀N, hi₁True, hi₀False, hspan, hdirty,
    not_isSorted_of_dirtySpan hdirty⟩

/-- Clean window-span exclusion: if `HasDirtySpan N width v` and `B₀ < width`, no contiguous window
    `[lo, lo + B₀)` covers every inversion `(i₁, i₀)` of `v`. -/
theorem exists_inversion_escaping_window {N width B₀ : Nat} {v : Nat → Bool}
    (h : HasDirtySpan N width v) (hB : B₀ < width) :
    ∃ i₁ i₀, i₁ < i₀ ∧ i₀ < N ∧ v i₁ = true ∧ v i₀ = false ∧
      ∀ lo : Nat, ¬ (lo ≤ i₁ ∧ i₀ < lo + B₀) := by
  rcases h with ⟨i₁, i₀, hlt, hi₀N, h1, h0, hspan⟩
  exact ⟨i₁, i₀, hlt, hi₀N, h1, h0, fun lo ⟨h1lo, h2hi⟩ => by omega⟩

private theorem lt_mul_of_div_lt {x k m : Nat} (hm : 0 < m) (h : x / m < k) : x < k * m := by
  have h1 := Nat.div_add_mod x m
  have h2 := Nat.mod_lt x hm
  have h3 : (x / m + 1) * m ≤ k * m := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.one_mul] at h3
  rw [Nat.mul_comm] at h1
  omega

/-- No two-stage brick window finisher `evenNet ++ oddNet` (even `2B₀`-aligned blocks followed by
    shifted odd `2B₀`-blocks) can sort an array with dirty span `width > 4 * B₀`. -/
theorem twoStageWindowFinisher_unsorted {N width B₀ : Nat} {y : Nat → Bool}
    (hdirty : HasDirtySpan N width y) (hB : 4 * B₀ < width)
    (evenNet oddNet : List (Nat × Nat))
    (heven : IsEvenBlockNet N B₀ evenNet) (hodd : IsOddBlockNet N B₀ oddNet) :
    ¬ IsSorted N (applyCEs (evenNet ++ oddNet) y) := by
  rcases hdirty with ⟨i₁, i₀, _, hi₀N, h1, h0, hspan⟩
  have hBpos : 0 < B₀ := heven.1
  have h2Bpos : 0 < 2 * B₀ := by omega
  let q := i₁ / (2 * B₀)
  have hqLo : q * (2 * B₀) ≤ i₁ := Nat.div_mul_le_self i₁ (2 * B₀)
  have hqHi : i₁ < (q + 1) * (2 * B₀) := lt_mul_of_div_lt h2Bpos (Nat.lt_succ_self q)
  have hstep2 : (q + 2) * (2 * B₀) = q * (2 * B₀) + 4 * B₀ := by
    rw [Nat.add_mul]; omega
  have hi₀Ge : (q + 2) * (2 * B₀) ≤ i₀ := by omega
  let u := applyCEs evenNet y
  obtain ⟨j₁, hj₁Lt, hj₁True⟩ := exists_true_lt_preserved ((q + 1) * (2 * B₀)) evenNet
    (fun g hg hg1 => by
      have ⟨_, _, hblk⟩ := heven.2 g hg
      have hdiv : g.1 / (2 * B₀) < q + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [hblk] at hdiv
      exact lt_mul_of_div_lt h2Bpos hdiv)
    y ⟨i₁, hqHi, h1⟩
  obtain ⟨j₀, hj₀Ge, hj₀N, hj₀False⟩ := exists_false_ge_preserved N ((q + 2) * (2 * B₀)) evenNet
    (fun g hg => let ⟨ha, hb, _⟩ := heven.2 g hg; ⟨ha, hb⟩)
    (fun g hg hg2 => by
      have ⟨_, _, hblk⟩ := heven.2 g hg
      have hdiv : q + 2 ≤ g.2 / (2 * B₀) := (Nat.le_div_iff_mul_le h2Bpos).mpr hg2
      rw [← hblk] at hdiv
      exact Nat.le_trans (Nat.mul_le_mul_right (2 * B₀) hdiv) (Nat.div_mul_le_self g.1 (2 * B₀)))
    y ⟨i₀, hi₀Ge, hi₀N, h0⟩
  let mid := (q + 1) * (2 * B₀) + B₀
  have hmidLt : mid < (q + 2) * (2 * B₀) := by
    dsimp only [mid]
    rw [Nat.add_mul (q + 1) 1 (2 * B₀), Nat.one_mul]
    omega
  obtain ⟨k₁, hk₁Lt, hk₁True⟩ := exists_true_lt_preserved mid oddNet
    (fun g hg hg1 => by
      rcases (hodd.2 g hg).2.2 with hsmall | ⟨hBg1, hblk⟩
      · dsimp only [mid] at *; omega
      · have hlt := (hodd.2 g hg).1
        have hg1' : g.1 - B₀ < (2 * B₀) * (q + 1) := by
          dsimp only [mid] at hg1
          rw [Nat.mul_comm]; omega
        have hdiv : (g.1 - B₀) / (2 * B₀) < q + 1 := Nat.div_lt_of_lt_mul hg1'
        rw [hblk] at hdiv
        have hg2' : g.2 - B₀ < (q + 1) * (2 * B₀) := lt_mul_of_div_lt h2Bpos hdiv
        dsimp only [mid]; omega)
    u ⟨j₁, by dsimp only [mid]; omega, hj₁True⟩
  obtain ⟨k₀, hk₀Ge, hk₀N, hk₀False⟩ := exists_false_ge_preserved N mid oddNet
    (fun g hg => let ⟨ha, hb, _⟩ := hodd.2 g hg; ⟨ha, hb⟩)
    (fun g hg hg2 => by
      rcases (hodd.2 g hg).2.2 with hsmall | ⟨hBg1, hblk⟩
      · dsimp only [mid] at hg2; omega
      · have hdiv : q + 1 ≤ (g.2 - B₀) / (2 * B₀) :=
          (Nat.le_div_iff_mul_le h2Bpos).mpr (by dsimp only [mid] at hg2; omega)
        rw [← hblk] at hdiv
        have hg1' : (q + 1) * (2 * B₀) ≤ g.1 - B₀ :=
          Nat.le_trans (Nat.mul_le_mul_right (2 * B₀) hdiv) (Nat.div_mul_le_self (g.1 - B₀) (2 * B₀))
        dsimp only [mid]; omega)
    u ⟨j₀, by omega, hj₀N, hj₀False⟩
  rw [applyCEs_append]
  intro hs
  have := hs k₁ k₀ (by omega) hk₀N hk₁True
  rw [this] at hk₀False; cases hk₀False

private def dyadicPrefix (octaves : Nat → List (List (Nat × Nat))) (r : Nat) :
    Nat → List (List (Nat × Nat))
  | 0 => []
  | k + 1 => octaves (r + k) ++ dyadicPrefix octaves r k

private theorem dyadicCascade_split (octaves : Nat → List (List (Nat × Nat))) (r : Nat) :
    ∀ k, dyadicCascade octaves (r + k) = dyadicPrefix octaves r k ++ dyadicCascade octaves r
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc, dyadicCascade, dyadicPrefix, dyadicCascade_split octaves r k, List.append_assoc]

private theorem dyadicPrefix_length_le (octaves : Nat → List (List (Nat × Nat))) (r d : Nat) :
    ∀ k, (∀ j < k, (octaves (r + j)).length ≤ d) → (dyadicPrefix octaves r k).length ≤ d * k
  | 0, _ => by simp only [dyadicPrefix, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | k + 1, hlen => by
      have h1 := hlen k (Nat.lt_succ_self k)
      have ih := dyadicPrefix_length_le octaves r d k fun j hj => hlen j (Nat.lt_succ_of_lt hj)
      simp only [dyadicPrefix, List.length_append, Nat.mul_add, Nat.mul_one]
      omega

private theorem mem_dyadicPrefix (octaves : Nat → List (List (Nat × Nat))) (r : Nat) :
    ∀ k L, L ∈ dyadicPrefix octaves r k → ∃ j < k, L ∈ octaves (r + j)
  | 0, _, h => by cases h
  | k + 1, L, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact ⟨k, Nat.lt_succ_self k, h1⟩
      · obtain ⟨j, hj, hmem⟩ := mem_dyadicPrefix octaves r k L h2
        exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩

private def tagDyadicSuffix (octaves : Nat → List (List (Nat × Nat))) :
    Nat → List (Nat × List (Nat × Nat))
  | 0 => []
  | r + 1 => (octaves r).map (fun L => (2 ^ r, L)) ++ tagDyadicSuffix octaves r

private theorem suffixStrideSum_append :
    ∀ (a b : List (Nat × List (Nat × Nat))),
      suffixStrideSum (a ++ b) = suffixStrideSum a + suffixStrideSum b
  | [], _ => by simp only [List.nil_append, suffixStrideSum, Nat.zero_add]
  | (_, _) :: rest, b => by
      simp only [List.cons_append, suffixStrideSum, suffixStrideSum_append rest b, Nat.add_assoc]

private theorem suffixStrideSum_map_const (c : Nat) :
    ∀ (Ls : List (List (Nat × Nat))), suffixStrideSum (Ls.map fun L => (c, L)) = Ls.length * c
  | [] => by simp only [List.map_nil, suffixStrideSum, List.length_nil, Nat.zero_mul]
  | _ :: Ls => by
      simp only [List.map_cons, suffixStrideSum, List.length_cons, suffixStrideSum_map_const c Ls,
        Nat.add_mul, Nat.one_mul]
      omega

private theorem tagDyadicSuffix_map_snd (octaves : Nat → List (List (Nat × Nat))) :
    ∀ r, (tagDyadicSuffix octaves r).map Prod.snd = dyadicCascade octaves r
  | 0 => rfl
  | r + 1 => by
      simp only [tagDyadicSuffix, dyadicCascade, List.map_append, List.map_map,
        tagDyadicSuffix_map_snd octaves r]
      have h : (Prod.snd ∘ fun L : List (Nat × Nat) => (2 ^ r, L)) = id := rfl
      rw [h, List.map_id]

private theorem tagDyadicSuffix_sum_le (octaves : Nat → List (List (Nat × Nat))) (d : Nat) :
    ∀ r, (∀ j < r, (octaves j).length ≤ d) →
      suffixStrideSum (tagDyadicSuffix octaves r) ≤ d * (2 ^ r - 1)
  | 0, _ => by simp only [tagDyadicSuffix, suffixStrideSum, Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.le_refl]
  | r + 1, hlen => by
      have h1 := hlen r (Nat.lt_succ_self r)
      have ih := tagDyadicSuffix_sum_le octaves d r fun j hj => hlen j (Nat.lt_succ_of_lt hj)
      rw [tagDyadicSuffix, suffixStrideSum_append, suffixStrideSum_map_const]
      have hmul : (octaves r).length * 2 ^ r ≤ d * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) h1
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      have hid : d * 2 ^ r + d * (2 ^ r - 1) = d * (2 ^ (r + 1) - 1) := by
        rw [← Nat.mul_add, Nat.pow_succ]
        congr 1; omega
      omega

private theorem tagDyadicSuffix_valid (N : Nat) (octaves : Nat → List (List (Nat × Nat))) :
    ∀ r, (∀ j < r, ∀ L ∈ octaves j, LayerMaxStride N (2 ^ j) L) →
      ∀ sl ∈ tagDyadicSuffix octaves r, LayerMaxStride N sl.1 sl.2
  | 0, _, _, h => by cases h
  | r + 1, hval, sl, hsl => by
      rcases List.mem_append.mp hsl with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨L, hL, rfl⟩
        exact hval r (Nat.lt_succ_self r) L hL
      · exact tagDyadicSuffix_valid N octaves r (fun j hj => hval j (Nat.lt_succ_of_lt hj)) sl h2

/-- **Corollary 1A (Fixed-Degree 1-Pass Dyadic Cascade Barrier):**
    Any 1-pass top-down dyadic cascade on `N = 2 ^ m` wires executing at most `d` arbitrary matching
    layers at each stride cap `2 ^ (m - 1), 2 ^ (m - 2), ..., 1` fails to sort — with dirty span
    `≥ 2 ^ m - d * (2 ^ (m - k) - 1) - 2 ^ (d * k) + 1` — for every cutoff `k ≤ m` satisfying
    `2 ^ (d * k) + d * (2 ^ (m - k) - 1) < 2 ^ m`. -/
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
  dsimp only
  have hrm : (m - k) + k = m := Nat.sub_add_cancel hk
  have hpreLen : (dyadicPrefix octaves (m - k) k).length ≤ d * k :=
    dyadicPrefix_length_le octaves (m - k) d k fun j hj => hlen ((m - k) + j) (by omega)
  have hpowLe : 2 ^ (dyadicPrefix octaves (m - k) k).length ≤ 2 ^ (d * k) :=
    Nat.pow_le_pow_right (by omega) hpreLen
  have hsufSum : suffixStrideSum (tagDyadicSuffix octaves (m - k)) ≤ d * (2 ^ (m - k) - 1) :=
    tagDyadicSuffix_sum_le octaves d (m - k) fun j hj => hlen j (by omega)
  have hpreVal : ∀ L ∈ dyadicPrefix octaves (m - k) k, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 ^ m := by
    intro L hL
    obtain ⟨j, hj, hmem⟩ := mem_dyadicPrefix octaves (m - k) k L hL
    have hv := hval ((m - k) + j) (by omega) L hmem
    exact ⟨hv.1, fun g hg => (hv.2 g hg).1⟩
  have hsufVal : ∀ sl ∈ tagDyadicSuffix octaves (m - k), LayerMaxStride (2 ^ m) sl.1 sl.2 :=
    tagDyadicSuffix_valid (2 ^ m) octaves (m - k) fun j hj => hval j (by omega)
  obtain ⟨v, hvCnt, i₁, i₀, _, _, hlt, hi₀N, h1, h0, hspan, _, hunsort⟩ :=
    maxStride_monotone_turtle_barrier (2 ^ m) (dyadicPrefix octaves (m - k) k)
      (tagDyadicSuffix octaves (m - k)) hpreVal hsufVal (by omega)
  have hnetEq : dyadicPrefix octaves (m - k) k ++ (tagDyadicSuffix octaves (m - k)).map Prod.snd =
      dyadicCascade octaves m := by
    rw [tagDyadicSuffix_map_snd, ← dyadicCascade_split octaves (m - k) k, hrm]
  rw [hnetEq] at h1 h0 hunsort
  exact ⟨v, Nat.le_trans hvCnt hpowLe, ⟨i₁, i₀, hlt, hi₀N, h1, h0, by omega⟩, hunsort⟩

/-- Pure-`Nat` tail-sum bound for any geometric stride schedule `q * s_{i+1} ≤ p * s_i` (`p < q`),
    covering integer floor-rounded schedules such as CombSort. -/
theorem geomStrideSchedule_sum_le (p q : Nat) (hpq : p < q) :
    ∀ (bound : Nat) (tail : List (Nat × List (Nat × Nat))),
      IsGeomStrideSchedule p q bound tail →
      (q - p) * suffixStrideSum tail ≤ q * bound
  | _, [], _ => Nat.zero_le _
  | bound, [(s, _)], ⟨hs, _⟩ => by
      simp only [suffixStrideSum, Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_right s (Nat.sub_le q p)) (Nat.mul_le_mul_left q hs)
  | bound, (s, _) :: (s', L') :: rest, ⟨hs, hratio, hrest⟩ => by
      have ih := geomStrideSchedule_sum_le p q hpq s' ((s', L') :: rest) hrest
      simp only [suffixStrideSum] at ih ⊢
      have h1 : (q - p) * s + p * s = q * s := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
      have h2 : q * s ≤ q * bound := Nat.mul_le_mul_left q hs
      rw [Nat.mul_add]
      omega

/-- **Corollary 1B (Geometric / Bounded-Tail Comb Schedule Barrier):**
    Any matching-layer network `prefixLayers ++ geomTail ++ unitTail` where `geomTail` starts at
    stride `≤ s₀` with ratio `q * s_{i+1} ≤ p * s_i` (`p < q`) and `unitTail` has stride cap `≤ c`
    fails to sort with dirty span `≥ N - (q * s₀) / (q - p) - unitTail.length * c - 2 ^ t + 1`
    whenever `2 ^ t + (q * s₀) / (q - p) + unitTail.length * c < N`. -/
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
  dsimp only
  have hgeomLe : suffixStrideSum geomTail ≤ (q * s₀) / (q - p) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]
      exact geomStrideSchedule_sum_le p q hpq s₀ geomTail hgeomSched)
  have hsufSum : suffixStrideSum (geomTail ++ unitTail.map fun L => (c, L)) ≤
      (q * s₀) / (q - p) + unitTail.length * c := by
    rw [suffixStrideSum_append, suffixStrideSum_map_const]
    omega
  have hsufVal : ∀ sl ∈ geomTail ++ unitTail.map (fun L => (c, L)), LayerMaxStride N sl.1 sl.2 := by
    intro sl hsl
    rcases List.mem_append.mp hsl with h1 | h2
    · exact hgeomVal sl h1
    · rcases List.mem_map.mp h2 with ⟨L, hL, rfl⟩
      exact hunitVal L hL
  obtain ⟨v, hvCnt, i₁, i₀, _, _, hlt, hi₀N, h1, h0, hspan, _, hunsort⟩ :=
    maxStride_monotone_turtle_barrier N prefixLayers (geomTail ++ unitTail.map fun L => (c, L))
      hpre hsufVal (by omega)
  have hnetEq : prefixLayers ++ (geomTail ++ unitTail.map fun L => (c, L)).map Prod.snd =
      prefixLayers ++ geomTail.map Prod.snd ++ unitTail := by
    rw [List.map_append, List.map_map, List.append_assoc]
    have h : (Prod.snd ∘ fun L : List (Nat × Nat) => (c, L)) = id := rfl
    rw [h, List.map_id]
  rw [hnetEq] at h1 h0 hunsort
  exact ⟨v, hvCnt, ⟨i₁, i₀, hlt, hi₀N, h1, h0, by omega⟩, hunsort⟩

/-! ### Part 4: Theorem 2 — Universal `(d_E + 1)^3` 1-Pass Seam-Reinforcement Escape Theorem -/

private theorem filter_mem_cons_le (a : Nat) (as : List Nat) :
    ∀ (l : List (Nat × Nat)),
      (l.filter (fun g => decide (g.1 ∈ a :: as))).length ≤
      (l.filter (fun g => decide (g.1 = a))).length +
      (l.filter (fun g => decide (g.1 ∈ as))).length
  | [] => Nat.le_refl 0
  | g :: gs => by
      have ih := filter_mem_cons_le a as gs
      by_cases h1 : g.1 = a
      · by_cases h2 : g.1 ∈ as
        · rw [List.filter_cons, List.filter_cons, List.filter_cons,
              if_pos_helper (decide_eq_true (List.mem_cons_of_mem a h2)),
              if_pos_helper (decide_eq_true h1), if_pos_helper (decide_eq_true h2)]
          simp only [List.length_cons]; omega
        · rw [List.filter_cons, List.filter_cons, List.filter_cons,
              if_pos_helper (decide_eq_true (h1 ▸ List.mem_cons_self ..)),
              if_pos_helper (decide_eq_true h1), if_neg_helper (by simp only [h2, decide_false, Bool.false_eq_true, not_false_eq_true])]
          simp only [List.length_cons]; omega
      · by_cases h2 : g.1 ∈ as
        · rw [List.filter_cons, List.filter_cons, List.filter_cons,
              if_pos_helper (decide_eq_true (List.mem_cons_of_mem a h2)),
              if_neg_helper (by simp only [h1, decide_false, Bool.false_eq_true, not_false_eq_true]),
              if_pos_helper (decide_eq_true h2)]
          simp only [List.length_cons]; omega
        · have h12 : g.1 ∉ a :: as := fun h => (List.mem_cons.mp h).elim h1 h2
          rw [List.filter_cons, List.filter_cons, List.filter_cons,
              if_neg_helper (by simp only [h12, decide_false, Bool.false_eq_true, not_false_eq_true]),
              if_neg_helper (by simp only [h1, decide_false, Bool.false_eq_true, not_false_eq_true]),
              if_neg_helper (by simp only [h2, decide_false, Bool.false_eq_true, not_false_eq_true])]
          exact ih

private theorem filter_mem_nil :
    ∀ (l : List (Nat × Nat)), l.filter (fun g => decide (g.1 ∈ ([] : List Nat))) = []
  | [] => rfl
  | _ :: gs => by rw [List.filter_cons]; exact filter_mem_nil gs

private theorem filter_mem_length_le (net : List (Nat × Nat)) (d : Nat) (hdeg : LeftDegreeLe d net) :
    ∀ (S : List Nat), (net.filter (fun g => decide (g.1 ∈ S))).length ≤ S.length * d
  | [] => by
      rw [filter_mem_nil net]
      exact Nat.zero_le _
  | a :: as => by
      have ha := hdeg a
      have ih := filter_mem_length_le net d hdeg as
      have hs := filter_mem_cons_le a as net
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private def liftOnesBipartite (net : List (Nat × Nat)) (S : List Nat) : List Nat :=
  S ++ (net.filter (fun g => decide (g.1 ∈ S))).map Prod.snd

private theorem liftOnesBipartite_sound_aux (N M : Nat) (S : List Nat) (hS : ∀ x ∈ S, x < M) :
    ∀ (sub : List (Nat × Nat)),
      (∀ g ∈ sub, IsBipartiteEvenGate N M g) →
      ∀ (u : Nat → Bool),
        (∀ x ∈ S, u x = true) →
        (∀ g ∈ sub, g.1 ∈ S → u g.2 = true) →
        ∀ x ∈ S, applyCEs sub u x = true
  | [], _, u, hSu, _, x, hx => hSu x hx
  | (a, b) :: gs, hbip, u, hSu, hNu, x, hx => by
      have ⟨_, hdiv, heven, _⟩ := hbip (a, b) (List.mem_cons_self ..)
      dsimp only at hdiv heven
      apply liftOnesBipartite_sound_aux N M S hS gs
        (fun g hg => hbip g (List.mem_cons_of_mem _ hg))
      · intro y hy
        have hyM : y < M := hS y hy
        have hyb : y ≠ b := by
          intro heq
          have : y / M = 0 := Nat.div_eq_of_lt hyM
          rw [heq] at this
          omega
        dsimp only [applyCE]
        by_cases hya : y = a
        · subst hya
          simp only [↓reduceIte, hSu y hy, hNu (y, b) (List.mem_cons_self ..) hy]; rfl
        · simp only [hya, hyb, ↓reduceIte, hSu y hy]
      · intro g hg hg1
        have ⟨_, hgdiv, _, _⟩ := hbip g (List.mem_cons_of_mem _ hg)
        have hg1div : g.1 / M = 0 := Nat.div_eq_of_lt (hS g.1 hg1)
        have hga : g.2 ≠ a := by intro heq; rw [heq] at hgdiv; omega
        dsimp only [applyCE]
        by_cases hgb : g.2 = b
        · rw [if_neg_helper hga, if_pos_helper hgb, ← hgb, hNu g (List.mem_cons_of_mem _ hg) hg1]
          exact Bool.or_true _
        · rw [if_neg_helper hga, if_neg_helper hgb]
          exact hNu g (List.mem_cons_of_mem _ hg) hg1
      · exact hx

private theorem liftOnesBipartite_spec (N M d : Nat) (net : List (Nat × Nat))
    (hbip : ∀ g ∈ net, IsBipartiteEvenGate N M g) (hdeg : LeftDegreeLe d net)
    (S : List Nat) (hS : ∀ x ∈ S, x < M) :
    let T := liftOnesBipartite net S
    T.length ≤ S.length * (d + 1) ∧
    (∀ x ∈ T, x < 2 * M) ∧
    (∀ u : Nat → Bool, (∀ x ∈ T, u x = true) → ∀ x ∈ S, applyCEs net u x = true) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [liftOnesBipartite]
    rw [List.length_append, List.length_map, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact Nat.add_le_add_right (filter_mem_length_le net d hdeg S) S.length
  · intro x hx
    rcases List.mem_append.mp hx with hxS | hxN
    · have := hS x hxS; omega
    · rcases List.mem_map.mp hxN with ⟨g, hg, rfl⟩
      have ⟨hgmem, hg1S⟩ := List.mem_filter.mp hg
      have ⟨hMpos, hdiv, _, _⟩ := hbip g hgmem
      have hg1div : g.1 / M = 0 := Nat.div_eq_of_lt (hS g.1 (of_decide_eq_true hg1S))
      exact lt_mul_of_div_lt hMpos (by omega)
  · intro u hu
    apply liftOnesBipartite_sound_aux N M S hS net hbip u
    · intro x hx; exact hu x (List.mem_append_left _ hx)
    · intro g hg hg1
      exact hu g.2 (List.mem_append_right _ (List.mem_map.mpr
        ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hg1⟩, rfl⟩))

private theorem skipFringe_forward_escape (m : Nat) (stages : Nat → SkipFringeStage)
    (heven : ∀ j, j + 4 ≤ m → ∀ g ∈ (stages j).even,
      g.1 / (2 * 2 ^ j) = g.2 / (2 * 2 ^ j))
    (hodd : ∀ j, j + 4 ≤ m → ∀ g ∈ (stages j).odd, IsOddBlockGate (2 ^ m) (2 ^ j) g)
    (hseam : ∀ j, j + 4 ≤ m → ∀ g ∈ (stages j).coarseSeam, IsCoarseSeamGate (2 ^ m) (2 ^ j) g) :
    ∀ k, k + 3 ≤ m → ∀ u : Nat → Bool,
      (∃ w < 2 ^ (m - 2) - 2 ^ k, u w = true) →
      ∃ w < 2 ^ (m - 2) - 1, applyCEs (skipFringeNet stages k) u w = true
  | 0, _, _, h => by simpa only [Nat.pow_zero, skipFringeNet, applyCEs] using h
  | k + 1, hk, u, hu => by
      have hk4 : k + 4 ≤ m := by omega
      let M := 2 ^ k
      have hMpos : 0 < M := Nat.one_le_pow k 2 (by omega)
      have h2Mpos : 0 < 2 * M := by omega
      let c := 2 ^ (m - 4 - k)
      have hcPos : 1 ≤ c := Nat.one_le_pow (m - 4 - k) 2 (by omega)
      have hQ : 2 ^ (m - 2) = 4 * c * M := by
        dsimp only [c, M]
        have h4 : 4 = 2 ^ 2 := rfl
        rw [h4, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have h4cM : 2 * c * (2 * M) = 4 * c * M := by
        calc 2 * c * (2 * M) = 2 * (c * (2 * M)) := Nat.mul_assoc 2 c (2 * M)
          _ = 2 * (2 * (c * M)) := by rw [Nat.mul_left_comm c 2 M]
          _ = 4 * (c * M) := (Nat.mul_assoc 2 2 (c * M)).symm
          _ = 4 * c * M := (Nat.mul_assoc 4 c M).symm
      have hB1 : 2 ^ (m - 2) - 2 * M = (2 * c - 1) * (2 * M) := by
        rw [hQ, Nat.sub_mul, Nat.one_mul, h4cM]
      have hB2 : 2 ^ (m - 2) - M = (2 * c - 1) * (2 * M) + M := by
        have h2 : 2 * M ≤ 4 * c * M := by
          have := Nat.mul_le_mul_right (2 * M) (show 1 ≤ 2 * c by omega)
          rwa [Nat.one_mul, h4cM] at this
        omega
      have hu1 : ∃ w < 2 ^ (m - 2) - 2 * M, applyCEs (stages k).even u w = true := by
        apply exists_true_lt_preserved (2 ^ (m - 2) - 2 * M) (stages k).even
        · intro g hg hg1
          have hblk := heven k hk4 g hg
          rw [hB1] at hg1 ⊢
          have hdiv : g.1 / (2 * M) < 2 * c - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          rw [hblk] at hdiv
          exact lt_mul_of_div_lt h2Mpos hdiv
        · rwa [Nat.pow_succ, Nat.mul_comm] at hu
      have hu1' : ∃ w < 2 ^ (m - 2) - M, applyCEs (stages k).even u w = true := by
        rcases hu1 with ⟨w, hw, hwt⟩
        exact ⟨w, by omega, hwt⟩
      have hu2 : ∃ w < 2 ^ (m - 2) - M, applyCEs (stages k).odd (applyCEs (stages k).even u) w = true := by
        apply exists_true_lt_preserved (2 ^ (m - 2) - M) (stages k).odd _ _ hu1'
        intro g hg hg1
        have ⟨_, hMg1, _, _, hblk⟩ := hodd k hk4 g hg
        have hg1' : g.1 - M < (2 * M) * (2 * c - 1) := by rw [Nat.mul_comm]; omega
        have hdiv : (g.1 - M) / (2 * M) < 2 * c - 1 := Nat.div_lt_of_lt_mul hg1'
        rw [hblk] at hdiv
        have hg2' : g.2 - M < (2 * c - 1) * (2 * M) := lt_mul_of_div_lt h2Mpos hdiv
        omega
      have hu3 : ∃ w < 2 ^ (m - 2) - M,
          applyCEs (stages k).coarseSeam (applyCEs (stages k).odd (applyCEs (stages k).even u)) w = true := by
        apply exists_true_lt_preserved (2 ^ (m - 2) - M) (stages k).coarseSeam _ _ hu2
        intro g hg hg1
        rcases (hseam k hk4 g hg).2.2 with ⟨r, _, _, hrLo, hrHi⟩
        have hrc : r < c := by
          by_cases hge : c ≤ r
          · have hle : 4 * c * M ≤ 4 * r * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hge)
            rw [hQ] at hg1
            dsimp only [M] at hrLo hg1 hle
            omega
          · omega
        have hstep : 4 * r * M + 4 * M ≤ 4 * c * M := by
          have h := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hrc)
          rwa [Nat.mul_add 4 r 1, Nat.mul_one, Nat.add_mul (4 * r) 4 M] at h
        rw [hQ]
        dsimp only [M] at hrHi hstep ⊢
        omega
      simp only [skipFringeNet, applyCEs_append]
      exact skipFringe_forward_escape m stages heven hodd hseam k (by omega) _ hu3

private theorem skipFringe_finish_from_top_cone (m C : Nat) (hm : 3 ≤ m)
    (stages : Nat → SkipFringeStage)
    (hwf : ∀ j < m,
      (∀ g ∈ (stages j).even, g.1 < g.2 ∧ g.2 < 2 ^ m) ∧
      (∀ g ∈ (stages j).odd, IsOddBlockGate (2 ^ m) (2 ^ j) g) ∧
      (∀ g ∈ (stages j).coarseSeam, IsCoarseSeamGate (2 ^ m) (2 ^ j) g))
    (hevenBlk : ∀ j, j + 4 ≤ m → ∀ g ∈ (stages j).even, g.1 / (2 * 2 ^ j) = g.2 / (2 * 2 ^ j))
    (_hCpos : 1 ≤ C)
    (hC : C ≤ 3 * (2 ^ m / 4) + 1)
    (v : Nat → Bool)
    (hvCnt : countOnes1D (2 ^ m) v ≤ C)
    (hzero : applyCEs ((stages (m - 1)).even ++ (stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam ++
        (stages (m - 2)).even ++ (stages (m - 2)).odd ++ (stages (m - 2)).coarseSeam ++
        (stages (m - 3)).even) v 0 = true) :
    let N := 2 ^ m
    let y := applyCEs (skipFringeNet stages m) v
    let width := 3 * (N / 4) + 3 - C
    ∃ i₁ i₀,
      i₁ ≤ N / 4 - 2 ∧
      N - C ≤ i₀ ∧
      i₁ < i₀ ∧
      i₀ < N ∧
      y i₁ = true ∧
      y i₀ = false ∧
      width ≤ i₀ - i₁ + 1 ∧
      HasDirtySpan N width y ∧
      ¬ IsSorted N y := by
  dsimp only
  have hQeq : 2 ^ m / 4 = 2 ^ (m - 2) := by
    have h4 : 2 ^ m = 2 ^ (m - 2) * 4 := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
    rw [h4, Nat.mul_div_cancel (2 ^ (m - 2)) (Nat.zero_lt_succ 3)]
  have hN4 : 2 ^ m = 4 * (2 ^ m / 4) := by
    rw [hQeq, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have hQpos : 2 ≤ 2 ^ (m - 2) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ m - 2 by omega)
  have hEpos : 1 ≤ 2 ^ (m - 3) := Nat.one_le_pow (m - 3) 2 Nat.zero_lt_two
  have hQE : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have hsplit : skipFringeNet stages m =
      ((stages (m - 1)).even ++ (stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam ++
       (stages (m - 2)).even ++ (stages (m - 2)).odd ++ (stages (m - 2)).coarseSeam ++
       (stages (m - 3)).even) ++
      (stages (m - 3)).odd ++ (stages (m - 3)).coarseSeam ++ skipFringeNet stages (m - 3) := by
    have hm1 : skipFringeNet stages m = skipFringeNet stages ((m - 3) + 1 + 1 + 1) :=
      congrArg (skipFringeNet stages) (by omega)
    rw [hm1]
    simp only [skipFringeNet, show m - 3 + 1 + 1 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega,
      List.append_assoc]
  have htopOdd : ∀ g ∈ (stages (m - 3)).odd, 0 ≠ g.1 ∧ 0 ≠ g.2 := fun g hg => by
    have ⟨_, h1, h2, _, _⟩ := (hwf (m - 3) (by omega)).2.1 g hg
    omega
  have htopSeam : ∀ g ∈ (stages (m - 3)).coarseSeam, 0 ≠ g.1 ∧ 0 ≠ g.2 := fun g hg => by
    rcases (hwf (m - 3) (by omega)).2.2 g hg with ⟨h1, _, r, hr1, _, hrLo, _⟩
    have : 4 * 2 ^ (m - 3) ≤ 4 * r * 2 ^ (m - 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hr1)
    omega
  have hy0 : applyCEs ((stages (m - 1)).even ++ (stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam ++
      (stages (m - 2)).even ++ (stages (m - 2)).odd ++ (stages (m - 2)).coarseSeam ++
      (stages (m - 3)).even ++ (stages (m - 3)).odd ++ (stages (m - 3)).coarseSeam) v 0 = true := by
    simp only [applyCEs_append]
    rw [applyCEs_untouched (stages (m - 3)).coarseSeam _ 0 htopSeam,
        applyCEs_untouched (stages (m - 3)).odd _ 0 htopOdd]
    simpa only [applyCEs_append] using hzero
  obtain ⟨i₁, hi₁Lt, hi₁True⟩ := skipFringe_forward_escape m stages hevenBlk
    (fun j hj => (hwf j (by omega)).2.1) (fun j hj => (hwf j (by omega)).2.2)
    (m - 3) (by omega) _ ⟨0, by omega, hy0⟩
  let y := applyCEs (skipFringeNet stages m) v
  have hyEq : applyCEs (skipFringeNet stages (m - 3))
      (applyCEs ((stages (m - 1)).even ++ (stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam ++
        (stages (m - 2)).even ++ (stages (m - 2)).odd ++ (stages (m - 2)).coarseSeam ++
        (stages (m - 3)).even ++ (stages (m - 3)).odd ++ (stages (m - 3)).coarseSeam) v) = y := by
    dsimp only [y]
    rw [hsplit]
    simp only [applyCEs_append]
  rw [hyEq] at hi₁True
  have hnetWf : ∀ k ≤ m, ∀ g ∈ skipFringeNet stages k, g.1 < g.2 ∧ g.2 < 2 ^ m := by
    intro k
    induction k with
    | zero => intro _ _ h; cases h
    | succ k ih =>
        intro hk g hg
        simp only [skipFringeNet, List.mem_append] at hg
        rcases hg with ((he | ho) | hs) | hr
        · exact (hwf k (by omega)).1 g he
        · have ⟨_, _, hlt, hup, _⟩ := (hwf k (by omega)).2.1 g ho
          exact ⟨hlt, by omega⟩
        · have ⟨hlt, hup, _⟩ := (hwf k (by omega)).2.2 g hs
          exact ⟨hlt, hup⟩
        · exact ih (by omega) g hr
  have hyOnes : countOnes1D (2 ^ m) y ≤ C := by
    dsimp only [y]
    rw [countOnes1D_applyCEs (2 ^ m) (skipFringeNet stages m) (hnetWf m (Nat.le_refl m)) v]
    exact hvCnt
  have hCN : C < 2 ^ m := by omega
  have hsplitOnes : countOnes1D (2 ^ m) y =
      countOnes1D (2 ^ m - C) y + sumRange (fun i => if y (2 ^ m - C + i) = true then 1 else 0) C := by
    unfold countOnes1D
    have := sumRange_split (fun i => if y i = true then 1 else 0) (2 ^ m - C) C
    rwa [Nat.sub_add_cancel (Nat.le_of_lt hCN)] at this
  have hi₁Below : i₁ < 2 ^ m - C := by omega
  have hprefPos : 1 ≤ countOnes1D (2 ^ m - C) y := by
    unfold countOnes1D
    have hu := sumRange_update (fun i => if y i = true then 1 else 0) i₁ 0 (2 ^ m - C) hi₁Below
    simp only [hi₁True, ↓reduceIte, Nat.add_zero] at hu
    omega
  have htailLt : sumRange (fun i => if y (2 ^ m - C + i) = true then 1 else 0) C < C := by omega
  obtain ⟨r, hrLt, hrZero⟩ := exists_zero_of_sumRange_lt
    (fun i => if y (2 ^ m - C + i) = true then 1 else 0) C htailLt
  have hi₀False : y (2 ^ m - C + r) = false := by
    cases hyi : y (2 ^ m - C + r) with
    | false => rfl
    | true => rw [hyi] at hrZero; cases hrZero
  have hspan : 3 * (2 ^ m / 4) + 3 - C ≤ (2 ^ m - C + r) - i₁ + 1 := by omega
  have hdirty : HasDirtySpan (2 ^ m) (3 * (2 ^ m / 4) + 3 - C) y :=
    ⟨i₁, 2 ^ m - C + r, by omega, by omega, hi₁True, hi₀False, hspan⟩
  exact ⟨i₁, 2 ^ m - C + r, by omega, by omega, by omega, by omega, hi₁True, hi₀False, hspan, hdirty,
    not_isSorted_of_dirtySpan hdirty⟩

private theorem untouched_below_odd_seam (N M : Nat) (st : SkipFringeStage)
    (hodd : ∀ g ∈ st.odd, IsOddBlockGate N M g)
    (hseam : ∀ g ∈ st.coarseSeam, IsCoarseSeamGate N M g)
    (u : Nat → Bool) (x : Nat) (hx : x < M) :
    applyCEs (st.odd ++ st.coarseSeam) u x = u x := by
  rw [applyCEs_append, applyCEs_untouched st.coarseSeam _ x, applyCEs_untouched st.odd _ x]
  · intro g hg; have ⟨_, h1, h2, _, _⟩ := hodd g hg; omega
  · intro g hg
    rcases hseam g hg with ⟨h1, _, r, hr1, _, hrLo, _⟩
    have : 4 * M ≤ 4 * r * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hr1)
    omega

private theorem filter_fst_eq_nil (a : Nat) :
    ∀ (l : List (Nat × Nat)), (∀ h ∈ l, a ≠ h.1) → l.filter (fun h => decide (h.1 = a)) = []
  | [], _ => rfl
  | h :: hs, hall => by
      have hne : h.1 ≠ a := Ne.symm (hall h (List.mem_cons_self ..))
      rw [List.filter_cons, if_neg_helper (by simp only [hne, decide_false, Bool.false_eq_true, not_false_eq_true])]
      exact filter_fst_eq_nil a hs fun x hx => hall x (List.mem_cons_of_mem h hx)

private theorem leftDegree_disjoint_le_one (a : Nat) :
    ∀ (K : List (Nat × Nat)), DisjointLayer K →
      (K.filter (fun g => decide (g.1 = a))).length ≤ 1
  | [], _ => Nat.zero_le 1
  | g :: gs, ⟨_, hd, hr⟩ => by
      by_cases hga : g.1 = a
      · subst hga
        rw [List.filter_cons, if_pos_helper (decide_eq_true rfl),
            filter_fst_eq_nil g.1 gs (fun h hh => (hd h hh).1)]
        exact Nat.le_refl 1
      · rw [List.filter_cons, if_neg_helper (by simp only [hga, decide_false, Bool.false_eq_true, not_false_eq_true])]
        exact leftDegree_disjoint_le_one a gs hr

/-- Any sequence of at most `d` disjoint matching layers flattens to a network with left-degree `≤ d`. -/
theorem leftDegreeLe_of_disjointLayers (d : Nat) :
    ∀ (Ls : List (List (Nat × Nat))), Ls.length ≤ d → (∀ L ∈ Ls, DisjointLayer L) →
      LeftDegreeLe d Ls.flatten
  | [], _, _, _ => by simp only [List.flatten_nil, List.filter_nil, List.length_nil, Nat.zero_le]
  | L :: Ls, hlen, hdisj, a => by
      simp only [List.flatten_cons, List.filter_append, List.length_append]
      have h1 := leftDegree_disjoint_le_one a L (hdisj L (List.mem_cons_self ..))
      have h2 := leftDegreeLe_of_disjointLayers (d - 1) Ls
        (by simp only [List.length_cons] at hlen; omega)
        (fun X hX => hdisj X (List.mem_cons_of_mem L hX)) a
      simp only [List.length_cons] at hlen
      omega

/-- **LANDMARK THEOREM 2 (Universal `(d_E + 1)^3` 1-Pass Seam-Reinforcement Escape Theorem):**
    For every `m ≥ 3` (`N = 2 ^ m`), every `dE : Nat` with `(dE + 1) ^ 3 ≤ 3 * (N / 4) + 1`, and
    every 1-pass top-down bipartite skip-fringe network `Even(dE) ++ Odd ++ CoarseSeam`, regardless
    of `Odd` depth, `CoarseSeam` depth, or matching choices, there exists a Boolean input `v` with
    `countOnes1D N v ≤ (dE + 1) ^ 3` whose output has a `true` at `i₁ ≤ N / 4 - 2` and a `false` at
    `i₀ ≥ N - (dE + 1) ^ 3`, yielding dirty span `≥ 3 * (N / 4) + 3 - (dE + 1) ^ 3`. -/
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
  dsimp only
  have h12 : 2 * 2 ^ (m - 3) = 2 ^ (m - 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have h23 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have hv1 := hvalid (m - 1) (by omega)
  have hv2 := hvalid (m - 2) (by omega)
  have hv3 := hvalid (m - 3) (by omega)
  let S2 := liftOnesBipartite (stages (m - 3)).even [0]
  have ⟨hS2len, hS2lt, hS2snd⟩ := liftOnesBipartite_spec (2 ^ m) (2 ^ (m - 3)) dE (stages (m - 3)).even
    hv3.1 hv3.2.1 [0] (fun x hx => by cases List.mem_singleton.mp hx; exact Nat.one_le_pow _ 2 (by omega))
  rw [h12] at hS2lt
  let S1 := liftOnesBipartite (stages (m - 2)).even S2
  have ⟨hS1len, hS1lt, hS1snd⟩ := liftOnesBipartite_spec (2 ^ m) (2 ^ (m - 2)) dE (stages (m - 2)).even
    hv2.1 hv2.2.1 S2 hS2lt
  rw [h23] at hS1lt
  let S0 := liftOnesBipartite (stages (m - 1)).even S1
  have ⟨hS0len, _, hS0snd⟩ := liftOnesBipartite_spec (2 ^ m) (2 ^ (m - 1)) dE (stages (m - 1)).even
    hv1.1 hv1.2.1 S1 hS1lt
  let v : Nat → Bool := fun w => decide (w ∈ S0)
  have hvCnt : countOnes1D (2 ^ m) v ≤ (dE + 1) ^ 3 := by
    have h1 := countOnes1D_mem_le (2 ^ m) S0
    simp only [List.length_singleton, Nat.one_mul] at hS2len
    have hpow : (dE + 1) ^ 3 = (dE + 1) * (dE + 1) * (dE + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    exact Nat.le_trans h1 (Nat.le_trans hS0len (Nat.le_trans (Nat.mul_le_mul_right _ hS1len)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS2len)) (Nat.le_of_eq hpow.symm))))
  have u1_ok : ∀ x ∈ S1,
      applyCEs ((stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam)
        (applyCEs (stages (m - 1)).even v) x = true := by
    intro x hx
    rw [untouched_below_odd_seam (2 ^ m) (2 ^ (m - 1)) (stages (m - 1)) hv1.2.2.1 hv1.2.2.2 _ x (hS1lt x hx)]
    exact hS0snd v (fun z hz => decide_eq_true hz) x hx
  let after1 := applyCEs ((stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam)
    (applyCEs (stages (m - 1)).even v)
  have u2_ok : ∀ x ∈ S2,
      applyCEs ((stages (m - 2)).odd ++ (stages (m - 2)).coarseSeam)
        (applyCEs (stages (m - 2)).even after1) x = true := by
    intro x hx
    rw [untouched_below_odd_seam (2 ^ m) (2 ^ (m - 2)) (stages (m - 2)) hv2.2.2.1 hv2.2.2.2 _ x (hS2lt x hx)]
    exact hS1snd after1 u1_ok x hx
  have hzero : applyCEs ((stages (m - 1)).even ++ (stages (m - 1)).odd ++ (stages (m - 1)).coarseSeam ++
      (stages (m - 2)).even ++ (stages (m - 2)).odd ++ (stages (m - 2)).coarseSeam ++
      (stages (m - 3)).even) v 0 = true := by
    simp only [applyCEs_append]
    have hz := hS2snd _ u2_ok 0 (List.mem_singleton_self 0)
    simpa only [after1, applyCEs_append] using hz
  have hwf : ∀ j < m,
      (∀ g ∈ (stages j).even, g.1 < g.2 ∧ g.2 < 2 ^ m) ∧
      (∀ g ∈ (stages j).odd, IsOddBlockGate (2 ^ m) (2 ^ j) g) ∧
      (∀ g ∈ (stages j).coarseSeam, IsCoarseSeamGate (2 ^ m) (2 ^ j) g) := by
    intro j hj
    have hv := hvalid j hj
    refine ⟨fun g hg => ?_, hv.2.2.1, hv.2.2.2⟩
    have ⟨hMpos, hdiv, _, hltN⟩ := hv.1 g hg
    have hlt1 : g.1 < (g.1 / 2 ^ j + 1) * 2 ^ j := lt_mul_of_div_lt hMpos (Nat.lt_succ_self _)
    have hge2 : (g.2 / 2 ^ j) * 2 ^ j ≤ g.2 := Nat.div_mul_le_self g.2 (2 ^ j)
    rw [hdiv] at hlt1
    exact ⟨Nat.lt_of_lt_of_le hlt1 hge2, hltN⟩
  have hevenBlk : ∀ j, j + 4 ≤ m → ∀ g ∈ (stages j).even, g.1 / (2 * 2 ^ j) = g.2 / (2 * 2 ^ j) := by
    intro j hj g hg
    have ⟨_, hdiv, hev, _⟩ := (hvalid j (by omega)).1 g hg
    rw [Nat.mul_comm 2 (2 ^ j), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← hdiv]
    omega
  exact ⟨v, hvCnt, skipFringe_finish_from_top_cone m ((dE + 1) ^ 3) hm stages hwf hevenBlk
    (Nat.one_le_pow 3 (dE + 1) (by omega)) hcap v hvCnt hzero⟩

private theorem backward_one_cone_layer (B : Nat) (L : List (Nat × Nat))
    (hdisj : DisjointLayer L) (hclosed : ∀ g ∈ L, g.1 < B → g.2 < B) :
    ∀ (S : List Nat), (∀ x ∈ S, x < B) →
      ∃ T : List Nat, T.length ≤ 2 * S.length ∧ (∀ x ∈ T, x < B) ∧
        ∀ u : Nat → Bool, (∀ x ∈ T, u x = true) → ∀ x ∈ S, applyCEs L u x = true
  | [], _ => ⟨[], Nat.le_refl 0, (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | w :: ws, hS => by
      have hwB : w < B := hS w (List.mem_cons_self ..)
      obtain ⟨T, hTlen, hTB, hTsnd⟩ := backward_one_cone_layer B L hdisj hclosed ws
        fun x hx => hS x (List.mem_cons_of_mem w hx)
      rcases disjointLayer_wire_cases L w with ⟨b, hb⟩ | ⟨a, ha⟩ | hnone
      · refine ⟨w :: b :: T, by simp only [List.length_cons]; omega, fun x hx => ?_, fun u hu x hx => ?_⟩
        · rcases List.mem_cons.mp hx with hxw | hx'
          · subst x; exact hwB
          · rcases List.mem_cons.mp hx' with hxb | hxT
            · subst x; exact hclosed (w, b) hb hwB
            · exact hTB x hxT
        · rcases List.mem_cons.mp hx with hxw | hxws
          · subst x
            rw [applyCEs_disjoint_lo hdisj hb, hu w (List.mem_cons_self ..),
                hu b (List.mem_cons_of_mem _ (List.mem_cons_self ..))]; rfl
          · exact hTsnd u (fun z hz => hu z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) x hxws
      · refine ⟨w :: T, by simp only [List.length_cons]; omega, fun x hx => ?_, fun u hu x hx => ?_⟩
        · exact (List.mem_cons.mp hx).elim (fun h => h ▸ hwB) (hTB x)
        · rcases List.mem_cons.mp hx with hxw | hxws
          · subst x
            rw [applyCEs_disjoint_hi hdisj ha, hu w (List.mem_cons_self ..)]; exact Bool.or_true _
          · exact hTsnd u (fun z hz => hu z (List.mem_cons_of_mem _ hz)) x hxws
      · refine ⟨w :: T, by simp only [List.length_cons]; omega, fun x hx => ?_, fun u hu x hx => ?_⟩
        · exact (List.mem_cons.mp hx).elim (fun h => h ▸ hwB) (hTB x)
        · rcases List.mem_cons.mp hx with hxw | hxws
          · subst x
            rw [applyCEs_untouched L u w hnone, hu w (List.mem_cons_self ..)]
          · exact hTsnd u (fun z hz => hu z (List.mem_cons_of_mem _ hz)) x hxws

private theorem backward_one_cone_layers (B : Nat) :
    ∀ (Ls : List (List (Nat × Nat))),
      (∀ L ∈ Ls, DisjointLayer L ∧ ∀ g ∈ L, g.1 < B → g.2 < B) →
      ∀ (S : List Nat), (∀ x ∈ S, x < B) →
        ∃ T : List Nat, T.length ≤ S.length * 2 ^ Ls.length ∧ (∀ x ∈ T, x < B) ∧
          ∀ u : Nat → Bool, (∀ x ∈ T, u x = true) → ∀ x ∈ S, applyLayers Ls u x = true
  | [], _, S, hS => ⟨S, by simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.le_refl], hS,
      fun _ hu => hu⟩
  | L :: Ls, hwf, S, hS => by
      have ⟨hLdisj, hLcl⟩ := hwf L (List.mem_cons_self ..)
      obtain ⟨Mset, hMlen, hMB, hMsnd⟩ := backward_one_cone_layers B Ls
        (fun X hX => hwf X (List.mem_cons_of_mem L hX)) S hS
      obtain ⟨T, hTlen, hTB, hTsnd⟩ := backward_one_cone_layer B L hLdisj hLcl Mset hMB
      refine ⟨T, ?_, hTB, fun u hu x hx => hMsnd (applyCEs L u) (hTsnd u hu) x hx⟩
      simp only [List.length_cons, Nat.pow_succ]
      have h1 : 2 * Mset.length ≤ S.length * (2 ^ Ls.length * 2) := by
        have h := Nat.mul_le_mul_left 2 hMlen
        rw [Nat.mul_comm 2 (S.length * 2 ^ Ls.length), Nat.mul_assoc] at h
        exact h
      exact Nat.le_trans hTlen h1

/-- **Corollary 2A (Non-Bipartite General Layered 1-Pass Skip-Fringe Escape):**
    Even when `Even(M)` consists of at most `dE` arbitrary (non-bipartite) disjoint matching layers
    inside each `2M`-aligned block, the same top-down 1-pass escape holds with `countOnes1D N v ≤ 2 ^ (3 * dE)`
    and dirty span `≥ 3 * (N / 4) + 3 - 2 ^ (3 * dE)` whenever `2 ^ (3 * dE) ≤ 3 * (N / 4) + 1`. -/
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
  dsimp only
  have blockClosed : ∀ (M : Nat) (g : Nat × Nat), 0 < M → g.1 / (2 * M) = g.2 / (2 * M) →
      g.1 < 2 * M → g.2 < 2 * M := fun M g hM hblk hg1 => by
    have h1 : g.1 / (2 * M) = 0 := Nat.div_eq_of_lt hg1
    rw [hblk] at h1
    simpa only [Nat.one_mul] using lt_mul_of_div_lt (m := 2 * M) (k := 1) (by omega) (by omega)
  have h12 : 2 * 2 ^ (m - 3) = 2 ^ (m - 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have h23 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have hv1 := hvalid (m - 1) (by omega)
  have hv2 := hvalid (m - 2) (by omega)
  have hv3 := hvalid (m - 3) (by omega)
  obtain ⟨S2, hS2len, hS2lt, hS2snd⟩ := backward_one_cone_layers (2 * 2 ^ (m - 3)) (stages (m - 3)).evenLayers
    (fun L hL => let ⟨hd, hb⟩ := hv3.2.2.1 L hL; ⟨hd, fun g hg => blockClosed _ g hv3.1 (hb g hg).2⟩)
    [0] (fun x hx => by cases List.mem_singleton.mp hx; exact Nat.mul_pos (by omega) hv3.1)
  have hS2lt' : ∀ x ∈ S2, x < 2 * 2 ^ (m - 2) := fun x hx => by have := hS2lt x hx; omega
  obtain ⟨S1, hS1len, hS1lt, hS1snd⟩ := backward_one_cone_layers (2 * 2 ^ (m - 2)) (stages (m - 2)).evenLayers
    (fun L hL => let ⟨hd, hb⟩ := hv2.2.2.1 L hL; ⟨hd, fun g hg => blockClosed _ g hv2.1 (hb g hg).2⟩)
    S2 hS2lt'
  have hS1lt' : ∀ x ∈ S1, x < 2 * 2 ^ (m - 1) := fun x hx => by have := hS1lt x hx; omega
  obtain ⟨S0, hS0len, _, hS0snd⟩ := backward_one_cone_layers (2 * 2 ^ (m - 1)) (stages (m - 1)).evenLayers
    (fun L hL => let ⟨hd, hb⟩ := hv1.2.2.1 L hL; ⟨hd, fun g hg => blockClosed _ g hv1.1 (hb g hg).2⟩)
    S1 hS1lt'
  let v : Nat → Bool := fun w => decide (w ∈ S0)
  have hvCnt : countOnes1D (2 ^ m) v ≤ 2 ^ (3 * dE) := by
    have hp1 : 2 ^ (stages (m - 1)).evenLayers.length ≤ 2 ^ dE := Nat.pow_le_pow_right (by omega) hv1.2.1
    have hp2 : 2 ^ (stages (m - 2)).evenLayers.length ≤ 2 ^ dE := Nat.pow_le_pow_right (by omega) hv2.2.1
    have hp3 : 2 ^ (stages (m - 3)).evenLayers.length ≤ 2 ^ dE := Nat.pow_le_pow_right (by omega) hv3.2.1
    simp only [List.length_singleton, Nat.one_mul] at hS2len
    have hpow : 2 ^ dE * 2 ^ dE * 2 ^ dE = 2 ^ (3 * dE) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h2' : S2.length ≤ 2 ^ dE := Nat.le_trans hS2len hp3
    have h1' : S1.length ≤ 2 ^ dE * 2 ^ dE := Nat.le_trans hS1len (Nat.mul_le_mul h2' hp2)
    have h0' : S0.length ≤ 2 ^ dE * 2 ^ dE * 2 ^ dE := Nat.le_trans hS0len (Nat.mul_le_mul h1' hp1)
    exact Nat.le_trans (countOnes1D_mem_le (2 ^ m) S0) (hpow ▸ h0')
  let flatStages := fun j => (stages j).toStage
  have u1_ok : ∀ x ∈ S1,
      applyCEs ((flatStages (m - 1)).odd ++ (flatStages (m - 1)).coarseSeam)
        (applyCEs (flatStages (m - 1)).even v) x = true := by
    intro x hx
    rw [untouched_below_odd_seam (2 ^ m) (2 ^ (m - 1)) (flatStages (m - 1)) hv1.2.2.2.1 hv1.2.2.2.2 _ x
      (h23 ▸ hS1lt x hx)]
    dsimp only [flatStages, LayeredSkipFringeStage.toStage]
    rw [← applyLayers_eq_flatten]
    exact hS0snd v (fun z hz => decide_eq_true hz) x hx
  let after1 := applyCEs ((flatStages (m - 1)).odd ++ (flatStages (m - 1)).coarseSeam)
    (applyCEs (flatStages (m - 1)).even v)
  have u2_ok : ∀ x ∈ S2,
      applyCEs ((flatStages (m - 2)).odd ++ (flatStages (m - 2)).coarseSeam)
        (applyCEs (flatStages (m - 2)).even after1) x = true := by
    intro x hx
    rw [untouched_below_odd_seam (2 ^ m) (2 ^ (m - 2)) (flatStages (m - 2)) hv2.2.2.2.1 hv2.2.2.2.2 _ x
      (h12 ▸ hS2lt x hx)]
    dsimp only [flatStages, LayeredSkipFringeStage.toStage]
    rw [← applyLayers_eq_flatten]
    exact hS1snd after1 u1_ok x hx
  have hzero : applyCEs ((flatStages (m - 1)).even ++ (flatStages (m - 1)).odd ++ (flatStages (m - 1)).coarseSeam ++
      (flatStages (m - 2)).even ++ (flatStages (m - 2)).odd ++ (flatStages (m - 2)).coarseSeam ++
      (flatStages (m - 3)).even) v 0 = true := by
    have hz : applyLayers (stages (m - 3)).evenLayers
        (applyCEs ((flatStages (m - 2)).odd ++ (flatStages (m - 2)).coarseSeam)
          (applyCEs (flatStages (m - 2)).even after1)) 0 = true :=
      hS2snd _ u2_ok 0 (List.mem_singleton_self 0)
    rw [applyLayers_eq_flatten] at hz
    simpa only [after1, flatStages, LayeredSkipFringeStage.toStage, applyCEs_append] using hz
  have hwf : ∀ j < m,
      (∀ g ∈ (flatStages j).even, g.1 < g.2 ∧ g.2 < 2 ^ m) ∧
      (∀ g ∈ (flatStages j).odd, IsOddBlockGate (2 ^ m) (2 ^ j) g) ∧
      (∀ g ∈ (flatStages j).coarseSeam, IsCoarseSeamGate (2 ^ m) (2 ^ j) g) := by
    intro j hj
    have hv := hvalid j hj
    refine ⟨fun g hg => ?_, hv.2.2.2.1, hv.2.2.2.2⟩
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    have ⟨hd, hb⟩ := hv.2.2.1 L hL
    exact ⟨disjointLayer_lt hd g hgL, (hb g hgL).1⟩
  have hevenBlk : ∀ j, j + 4 ≤ m → ∀ g ∈ (flatStages j).even, g.1 / (2 * 2 ^ j) = g.2 / (2 * 2 ^ j) := by
    intro j hj g hg
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    exact (((hvalid j (by omega)).2.2.1 L hL).2 g hgL).2
  exact ⟨v, hvCnt, skipFringe_finish_from_top_cone m (2 ^ (3 * dE)) hm flatStages hwf hevenBlk
    (Nat.one_le_pow (3 * dE) 2 (by omega)) hcap v hvCnt hzero⟩

/-! ### Part 5: Theorem 3 — Oracle-Recursive V-Cycle Impossibility Theorem -/

private def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedupNat xs else x :: dedupNat xs

private theorem mem_dedupNat : ∀ (l : List Nat) (x : Nat), x ∈ dedupNat l ↔ x ∈ l
  | [], _ => Iff.rfl
  | a :: as, x => by
      dsimp only [dedupNat]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte, mem_dedupNat as x]
        exact ⟨fun h => List.mem_cons_of_mem a h, fun h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) id⟩
      · simp only [ha, ↓reduceIte, List.mem_cons, mem_dedupNat as x]

private theorem dedupNat_nodup : ∀ (l : List Nat), (dedupNat l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
      dsimp only [dedupNat]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte]; exact dedupNat_nodup as
      · simp only [ha, ↓reduceIte, List.nodup_cons]
        exact ⟨fun h => ha ((mem_dedupNat as a).mp h), dedupNat_nodup as⟩

private theorem dedupNat_length_le : ∀ (l : List Nat), (dedupNat l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: as => by
      dsimp only [dedupNat]
      have ih := dedupNat_length_le as
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte, List.length_cons]; omega
      · simp only [ha, ↓reduceIte, List.length_cons]; omega

private theorem filter_length_add_compl (p : Nat → Bool) :
    ∀ (l : List Nat), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: as => by
      have ih := filter_length_add_compl p as
      cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem pad_subset_exact (M zL : Nat) (base : List Nat)
    (hnd : base.Nodup) (hsub : ∀ x ∈ base, x < M) (hlo : base.length ≤ zL) (hhi : zL ≤ M) :
    ∃ A : List Nat, A.Nodup ∧ A.length = zL ∧ (∀ x ∈ A, x < M) ∧ (∀ x ∈ base, x ∈ A) := by
  let rest := (List.range M).filter (fun x => decide (x ∉ base))
  let covered := (List.range M).filter (fun x => decide (x ∈ base))
  have hcovNd : covered.Nodup := nodup_filter_nat _ List.nodup_range
  have hcovLen : covered.length ≤ base.length :=
    nodup_length_le_of_subset hcovNd fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hpart : covered.length + rest.length = M := by
    have h := filter_length_add_compl (fun x => decide (x ∈ base)) (List.range M)
    have hreq : (List.range M).filter (fun x => !decide (x ∈ base)) = rest := by
      dsimp only [rest]
      induction List.range M with
      | nil => rfl
      | cons a as ih =>
          by_cases hm : a ∈ base <;> simp only [List.filter_cons, hm, not_true_eq_false,
            not_false_eq_true, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, ih]
    rw [hreq, List.length_range] at h
    exact h
  let extra := rest.take (zL - base.length)
  have hextraLen : extra.length = zL - base.length := by
    dsimp only [extra]; rw [List.length_take]; omega
  have hextraNd : extra.Nodup := nodup_take_nat _ (nodup_filter_nat _ List.nodup_range)
  refine ⟨base ++ extra, ?_, by rw [List.length_append, hextraLen]; omega, ?_,
    fun x hx => List.mem_append_left extra hx⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hextraNd, fun a ha b hb heq => ?_⟩
    subst heq
    have hmem : a ∈ rest := List.mem_of_mem_take hb
    exact (of_decide_eq_true (List.mem_filter.mp hmem).2) ha
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hsub x h1
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take h2)).1

private theorem pad_bool_zeros_exact (M zL : Nat) (v₀ : Nat → Bool)
    (hlo : countZeros1D M v₀ ≤ zL) (hhi : zL ≤ M) :
    ∃ v : Nat → Bool,
      VecLe v v₀ ∧
      (∀ w, M ≤ w → v w = v₀ w) ∧
      countZeros1D M v = zL := by
  let base := (List.range M).filter (fun i => decide (v₀ i = false))
  have hbaseNd : base.Nodup := nodup_filter_nat _ List.nodup_range
  have hbaseSub : ∀ x ∈ base, x < M := fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1
  have hbaseEq : countZeros1D M (fun w => decide (w ∉ base)) = countZeros1D M v₀ :=
    countZeros1D_congr fun i hi => by
      dsimp only [base]
      cases hvi : v₀ i <;> simp only [List.mem_filter, List.mem_range, hi, hvi, true_and,
        Bool.true_eq_false, decide_false, not_false_eq_true, decide_true, not_true_eq_false, Bool.false_eq_true]
  have hbaseLen : base.length = countZeros1D M v₀ := by
    rw [← countZeros1D_not_mem_eq base M hbaseNd hbaseSub, hbaseEq]
  obtain ⟨A, hANd, hALen, hASub, hABase⟩ := pad_subset_exact M zL base hbaseNd hbaseSub (hbaseLen ▸ hlo) hhi
  refine ⟨fun w => if w < M then decide (w ∉ A) else v₀ w, ?_, fun w hw => by
    simp only [show ¬ w < M by omega, ↓reduceIte], ?_⟩
  · intro w hw
    by_cases hwM : w < M
    · simp only [hwM, ↓reduceIte] at hw
      cases hvw : v₀ w with
      | true => rfl
      | false =>
          have hmem : w ∈ base := List.mem_filter.mpr ⟨List.mem_range.mpr hwM, decide_eq_true hvw⟩
          exact absurd (hABase w hmem) (of_decide_eq_true hw)
    · simpa only [hwM, ↓reduceIte] using hw
  · rw [show countZeros1D M (fun w => if w < M then decide (w ∉ A) else v₀ w) =
          countZeros1D M (fun w => decide (w ∉ A)) from
          countZeros1D_congr fun i hi => if_pos_helper hi,
        countZeros1D_not_mem_eq A M hANd hASub, hALen]

private theorem bipartite_single_right_zero (M vR : Nat) (hvRLo : M ≤ vR) (hvRHi : vR < 2 * M)
    (A : List Nat) :
    ∀ (sub : List (Nat × Nat)),
      IsBipartiteHalverNet M sub →
      ∀ (u : Nat → Bool),
        (∀ a ∈ A, u a = false) →
        (∀ g ∈ sub, g.2 = vR → g.1 ∈ A) →
        u vR = false →
        (∀ b, M ≤ b → b < 2 * M → b ≠ vR → u b = true) →
        applyCEs sub u vR = false ∧
        ∀ b, M ≤ b → b < 2 * M → b ≠ vR → applyCEs sub u b = true
  | [], _, _, _, _, hvRf, hrest => ⟨hvRf, hrest⟩
  | (a, b) :: gs, hbip, u, hAf, hN, hvRf, hrest => by
      have ⟨haM, hMb, hb2M⟩ := hbip (a, b) (List.mem_cons_self ..)
      apply bipartite_single_right_zero M vR hvRLo hvRHi A gs
        (fun g hg => hbip g (List.mem_cons_of_mem _ hg))
      · intro x hx
        dsimp only [applyCE]
        by_cases hxa : x = a
        · subst x; simp only [↓reduceIte, hAf a hx]; rfl
        · by_cases hxb : x = b
          · subst x; simp only [hxa, ↓reduceIte]
            by_cases hbv : b = vR
            · rw [hbv, hvRf, hAf a (hN (a, b) (List.mem_cons_self ..) hbv)]; rfl
            · exact absurd (hrest b hMb hb2M hbv) (by rw [hAf b hx]; decide)
          · simp only [hxa, hxb, ↓reduceIte, hAf x hx]
      · intro g hg hg2; exact hN g (List.mem_cons_of_mem _ hg) hg2
      · dsimp only [applyCE]
        simp only [show vR ≠ a by omega, ↓reduceIte]
        by_cases hvb : vR = b
        · rw [if_pos_helper hvb, ← hvb, hvRf, hAf a (hN (a, b) (List.mem_cons_self ..) hvb.symm)]; rfl
        · rw [if_neg_helper hvb, hvRf]
      · intro y hyLo hyHi hyNe
        dsimp only [applyCE]
        simp only [show y ≠ a by omega, ↓reduceIte]
        by_cases hyb : y = b
        · subst y; simp only [↓reduceIte, hrest b hyLo hyHi hyNe]; exact Bool.or_true _
        · simp only [hyb, ↓reduceIte, hrest y hyLo hyHi hyNe]

private theorem countZerosRange_applyCE_ge_le (M a b : Nat) (hab : a < b) (hb : b < 2 * M)
    (u : Nat → Bool) :
    countZerosRange M M (applyCE a b u) ≤ countZerosRange M M u := by
  by_cases hMa : M ≤ a
  · have htot := countZeros1D_applyCE (2 * M) a b (Nat.ne_of_lt hab) (Nat.lt_trans hab hb) hb u
    have hsp1 := sumRange_split (fun i => if applyCE a b u i = false then 1 else 0) M M
    have hsp2 := sumRange_split (fun i => if u i = false then 1 else 0) M M
    have hleft : countZeros1D M (applyCE a b u) = countZeros1D M u :=
      countZeros1D_congr fun i hi => by
        dsimp only [applyCE]; simp only [show i ≠ a by omega, show i ≠ b by omega, ↓reduceIte]
    unfold countZeros1D countZerosRange at *
    rw [show 2 * M = M + M by omega] at htot
    omega
  · unfold countZerosRange
    exact sumRange_mono M fun i _ => by
      dsimp only [applyCE]
      simp only [show M + i ≠ a by omega, ↓reduceIte]
      by_cases hib : M + i = b
      · simp only [hib, ↓reduceIte]; cases u a <;> cases u b <;> decide
      · simp only [hib, ↓reduceIte, Nat.le_refl]

private theorem countZerosRange_applyCEs_ge_le (M : Nat) :
    ∀ (net : List (Nat × Nat)), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * M) →
      ∀ u, countZerosRange M M (applyCEs net u) ≤ countZerosRange M M u
  | [], _, _ => Nat.le_refl _
  | g :: gs, hwf, u => by
      have hg := hwf g (List.mem_cons_self ..)
      exact Nat.le_trans
        (countZerosRange_applyCEs_ge_le M gs (fun h hh => hwf h (List.mem_cons_of_mem g hh)) _)
        (countZerosRange_applyCE_ge_le M g.1 g.2 hg.1 hg.2 u)

private def SingleStrayVec (N zL p : Nat) (u : Nat → Bool) : Prop :=
  ∀ w < N, u w = decide (zL ≤ w ∧ w ≠ p)

private def findHiGate (p : Nat) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | g :: gs => if g.2 = p then some g else findHiGate p gs

private theorem findHiGate_some {p : Nat} :
    ∀ {L : List (Nat × Nat)} {g : Nat × Nat}, findHiGate p L = some g → g ∈ L ∧ g.2 = p
  | [], _, h => by cases h
  | x :: xs, g, h => by
      dsimp only [findHiGate] at h
      by_cases hx : x.2 = p
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨List.mem_cons_self .., hx⟩
      · simp only [hx, ↓reduceIte] at h
        have ⟨hm, he⟩ := findHiGate_some h
        exact ⟨List.mem_cons_of_mem x hm, he⟩

private theorem findHiGate_none {p : Nat} :
    ∀ {L : List (Nat × Nat)}, findHiGate p L = none → ∀ a, (a, p) ∉ L
  | [], _, _, h => by cases h
  | x :: xs, h, a, hm => by
      dsimp only [findHiGate] at h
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
        · have hane : a ≠ p := fun h => by
            have heq := disjointLayer_unique_touch hdisj ha hgap (Or.inr (Or.inl h))
            have h1 := disjointLayer_lt hdisj (a, w) ha
            have := congrArg Prod.fst heq
            dsimp only at this
            omega
          have hlta : a < w := disjointLayer_lt hdisj (a, w) ha
          rw [applyCEs_disjoint_hi hdisj ha, hu a (Nat.lt_trans hlta hwN), hu w hwN]
          by_cases h1 : zL ≤ w
          · have hwTrue : decide (zL ≤ w ∧ w ≠ p) = true := decide_eq_true ⟨h1, hwp⟩
            rw [hwTrue, Bool.or_true]
          · have hwFalse : decide (zL ≤ w ∧ w ≠ p) = false := decide_eq_false fun h => h1 h.1
            have haFalse : decide (zL ≤ a ∧ a ≠ p) = false := decide_eq_false fun h => h1 (by omega)
            rw [haFalse, hwFalse]; rfl
        · exact applyCEs_untouched L u w hnone
      by_cases hzg : zL ≤ g.1
      · simp only [hzg, ↓reduceIte]
        refine ⟨trivial, Nat.le_of_lt hglt, fun w hwN => ?_⟩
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
        · rw [applyCEs_untouched L u p hnone, hu p hpN]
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
        · rw [applyCEs_untouched L u w hnone, hu w hwN]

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

private theorem flatMap_range_length (s : Nat) :
    ∀ l : List Nat, (l.flatMap fun p => (List.range s).map fun r => p - r).length = l.length * s
  | [] => by simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, flatMap_range_length s xs, Nat.add_mul, Nat.one_mul]
      omega

private theorem exists_wide_stray_gap (c₀ M K : Nat) (hK : 1 ≤ K) (hgap : c₀ + K ≤ M)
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
    let restCov := P'.flatMap (fun p => (List.range s).map (fun r => p - r))
    let cover := topCov ++ restCov
    have hP'len : P'.length = P.length - 1 := List.length_erase_of_mem hMP
    have hPpos : 1 ≤ P.length := List.length_pos_of_mem hMP
    have hcovLen : cover.length ≤ K * s - 1 := by
      dsimp only [cover, topCov, restCov]
      rw [List.length_append, List.length_map, List.length_range, flatMap_range_length s P', hP'len]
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
    have hdomLen : dom.length = M - c₀ := by
      dsimp only [dom]; rw [List.length_map, List.length_range]
    have hpig := nodup_length_le_of_subset hdomNd hsub
    have hmul : K * s ≤ M - c₀ := Nat.mul_div_le (M - c₀) K
    have hKsPos : 1 ≤ K * s := Nat.mul_le_mul hK hsPos
    omega

private theorem oracle_vcycle_from_family (M c₀ : Nat)
    (downNet : (Nat → Bool) → (Nat → Bool))
    (U : List (List (Nat × Nat)))
    (hU : ∀ L ∈ U, DisjointLayer L ∧ ∀ g ∈ L, g.2 < 2 * M)
    (hgap : c₀ + 2 ^ U.length ≤ M)
    (hgen : ∀ zL, c₀ ≤ zL → zL < M →
      ∃ v : Nat → Bool, countZerosRange 0 M (downNet v) = zL ∧ countZerosRange M M (downNet v) = 1) :
    ∃ v : Nat → Bool, ∃ zL p : Nat,
      let out := applyLayers U (oracleHalfSort M (downNet v))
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
  have hK : 1 ≤ 2 ^ U.length := Nat.one_le_pow U.length 2 (by omega)
  have ⟨hPlen, hPkeep, hPrun⟩ := reachableStraySet_spec U [M]
  simp only [List.length_singleton, Nat.one_mul] at hPlen
  have hMP : M ∈ reachableStraySet U [M] := hPkeep M (List.mem_singleton_self M)
  have hfGe : ∀ z, c₀ ≤ z → z < M → z ≤ runStrayPos U z M := fun z _ hzM =>
    (runStrayPos_spec (2 * M) U hU z M (Nat.le_of_lt hzM) (by omega)
      (fun w => decide (z ≤ w ∧ w ≠ M)) (fun _ _ => rfl)).1
  obtain ⟨zL, hzLo, hzHi, hspan⟩ := exists_wide_stray_gap c₀ M (2 ^ U.length) hK hgap
    (reachableStraySet U [M]) hPlen hMP
    (fun z => runStrayPos U z M) (fun z _ _ => hPrun z M (List.mem_singleton_self M)) hfGe
  obtain ⟨v, hzL_eq, hzR_eq⟩ := hgen zL hzLo hzHi
  let mid := oracleHalfSort M (downNet v)
  have hmid : SingleStrayVec (2 * M) zL M mid := by
    intro w hw
    dsimp only [mid, oracleHalfSort]
    rw [hzL_eq, hzR_eq]
    by_cases hwM : w < M
    · rw [if_pos_helper hwM]; simp only [decide_eq_decide]; exact ⟨fun h => ⟨h, Nat.ne_of_lt hwM⟩, And.left⟩
    · rw [if_neg_helper hwM, if_pos_helper hw]; simp only [decide_eq_decide]; omega
  have ⟨_, hpM, hout⟩ := runStrayPos_spec (2 * M) U hU zL M (Nat.le_of_lt hzHi) (by omega) mid hmid
  have hsPos : 1 ≤ (M - c₀) / 2 ^ U.length := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hlt : zL < runStrayPos U zL M := by omega
  have hp2M : runStrayPos U zL M < 2 * M := by omega
  have hout1 : applyLayers U mid zL = true := by
    rw [hout zL (Nat.lt_trans hlt hp2M)]
    exact decide_eq_true ⟨Nat.le_refl zL, Nat.ne_of_lt hlt⟩
  have hout0 : applyLayers U mid (runStrayPos U zL M) = false := by
    rw [hout (runStrayPos U zL M) hp2M]
    exact decide_eq_false fun h => h.2 rfl
  have hmul : M - c₀ < 2 ^ U.length * (runStrayPos U zL M - zL + 1) := by
    have hdiv := Nat.div_add_mod (M - c₀) (2 ^ U.length)
    have hmod := Nat.mod_lt (M - c₀) hK
    have hle := Nat.mul_le_mul_left (2 ^ U.length) hspan
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  have hdirty : HasDirtySpan (2 * M) ((M - c₀) / 2 ^ U.length + 1) (applyLayers U mid) :=
    ⟨zL, runStrayPos U zL M, hlt, hp2M, hout1, hout0, hspan⟩
  exact ⟨v, zL, runStrayPos U zL M, hzLo, hlt, hpM, hp2M, hout1, hout0, hmul, hspan, hdirty,
    not_isSorted_of_dirtySpan hdirty⟩

/-- General bipartite right-degree form of Theorem 3: if a bipartite down-network `H` on
    `[0, M) × [M, 2 * M)` has some right wire `vR ∈ [M, 2 * M)` with `rightDegree H vR ≤ d`, and
    the disjoint-matching up-network `U` satisfies `d + 2 ^ U.length ≤ M`, then `U ∘ (S_L ⊕ S_R) ∘ H`
    fails to sort with dirty span `≥ (M - d) / 2 ^ U.length + 1`. -/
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
  apply oracle_vcycle_from_family M d (applyCEs H) U hU hgap
  intro zL hzLo hzHi
  let nbrs := (H.filter (fun g => decide (g.2 = vR))).map Prod.fst
  have hbaseLen : (dedupNat nbrs).length ≤ zL := by
    have h1 := dedupNat_length_le nbrs
    have h2 : nbrs.length = rightDegree H vR := List.length_map Prod.fst
    omega
  have hbaseSub : ∀ x ∈ dedupNat nbrs, x < M := fun x hx => by
    rcases List.mem_map.mp ((mem_dedupNat nbrs x).mp hx) with ⟨g, hg, rfl⟩
    exact (hHbip g (List.mem_filter.mp hg).1).1
  obtain ⟨A, hANd, hALen, hASub, hABase⟩ := pad_subset_exact M zL (dedupNat nbrs)
    (dedupNat_nodup nbrs) hbaseSub hbaseLen (Nat.le_of_lt hzHi)
  let v : Nat → Bool := fun w => if w < M then decide (w ∉ A) else decide (w ≠ vR)
  have ⟨houtR, houtRest⟩ := bipartite_single_right_zero M vR hvRLo hvRHi A H hHbip v
    (fun a ha => by dsimp only [v]; simp only [hASub a ha, ↓reduceIte, ha, not_true_eq_false, decide_false])
    (fun g hg hg2 => hABase g.1 ((mem_dedupNat nbrs g.1).mpr
      (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hg2⟩, rfl⟩)))
    (by dsimp only [v]; rw [if_neg_helper (show ¬ vR < M by omega)]; exact decide_eq_false fun h => h rfl)
    (fun b _ _ hbNe => by dsimp only [v]; rw [if_neg_helper (show ¬ b < M by omega)]; exact decide_eq_true hbNe)
  have hzR : countZerosRange M M (applyCEs H v) = 1 := by
    unfold countZerosRange
    have heq : sumRange (fun i => if applyCEs H v (M + i) = false then 1 else 0) M =
        sumRange (fun i => if i = vR - M then 1 else 0) M :=
      sumRange_congr M fun i hi => by
        by_cases h : i = vR - M
        · subst h; simp only [↓reduceIte, Nat.add_sub_cancel' hvRLo, houtR]
        · simp only [h, ↓reduceIte, houtRest (M + i) (Nat.le_add_right M i) (by omega) (by omega),
            Bool.true_eq_false]
    have hu := sumRange_update (fun _ => 0) (vR - M) 1 M (by omega)
    rw [sumRange_zero] at hu
    rw [heq]; omega
  have hvRcnt : countZerosRange M M v = 1 := by
    unfold countZerosRange
    have heq : sumRange (fun i => if v (M + i) = false then 1 else 0) M =
        sumRange (fun i => if i = vR - M then 1 else 0) M :=
      sumRange_congr M fun i hi => by
        dsimp only [v]
        simp only [show ¬ M + i < M by omega, ↓reduceIte]
        by_cases h : i = vR - M
        · subst h
          rw [Nat.add_sub_cancel' hvRLo, if_pos_helper rfl, decide_eq_false (fun h => h rfl)]; rfl
        · rw [if_neg_helper h, decide_eq_true (show M + i ≠ vR by omega)]; rfl
    have hu := sumRange_update (fun _ => 0) (vR - M) 1 M (by omega)
    rw [sumRange_zero] at hu
    rw [heq]; omega
  have hvLcnt : countZerosRange 0 M v = zL := by
    have heq : countZerosRange 0 M v = countZeros1D M (fun w => decide (w ∉ A)) :=
      sumRange_congr M fun i hi => by dsimp only [v]; simp only [Nat.zero_add, hi, ↓reduceIte]
    rw [heq, countZeros1D_not_mem_eq A M hANd hASub, hALen]
  have hwfH : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * M := fun g hg =>
    let ⟨h1, h2, h3⟩ := hHbip g hg; ⟨by omega, h3⟩
  have htot := countZeros1D_applyCEs (2 * M) H hwfH v
  have hsp1 := sumRange_split (fun i => if applyCEs H v i = false then 1 else 0) M M
  have hsp2 := sumRange_split (fun i => if v i = false then 1 else 0) M M
  have hzL_eq : countZerosRange 0 M (applyCEs H v) = zL := by
    have h01 : countZerosRange 0 M (applyCEs H v) = countZeros1D M (applyCEs H v) :=
      sumRange_congr M fun i _ => by rw [Nat.zero_add]
    have h02 : countZerosRange 0 M v = countZeros1D M v :=
      sumRange_congr M fun i _ => by rw [Nat.zero_add]
    unfold countZeros1D countZerosRange at *
    rw [show 2 * M = M + M by omega] at htot
    omega
  exact ⟨v, hzL_eq, hzR⟩

private theorem filter_snd_eq_nil (b : Nat) :
    ∀ (l : List (Nat × Nat)), (∀ h ∈ l, b ≠ h.2) → l.filter (fun h => decide (h.2 = b)) = []
  | [], _ => rfl
  | h :: hs, hall => by
      have hne : h.2 ≠ b := Ne.symm (hall h (List.mem_cons_self ..))
      rw [List.filter_cons, if_neg_helper (by simp only [hne, decide_false, Bool.false_eq_true, not_false_eq_true])]
      exact filter_snd_eq_nil b hs fun x hx => hall x (List.mem_cons_of_mem h hx)

private theorem rightDegree_disjoint_le_one (b : Nat) :
    ∀ (K : List (Nat × Nat)), DisjointLayer K → rightDegree K b ≤ 1
  | [], _ => Nat.zero_le 1
  | g :: gs, ⟨_, hd, hr⟩ => by
      unfold rightDegree
      by_cases hgb : g.2 = b
      · subst hgb
        rw [List.filter_cons, if_pos_helper (decide_eq_true rfl),
            filter_snd_eq_nil g.2 gs (fun h hh => (hd h hh).2.2.2)]
        exact Nat.le_refl 1
      · rw [List.filter_cons, if_neg_helper (by simp only [hgb, decide_false, Bool.false_eq_true, not_false_eq_true])]
        exact rightDegree_disjoint_le_one b gs hr

private theorem rightDegree_disjointLayers_le (b : Nat) :
    ∀ (Ls : List (List (Nat × Nat))), (∀ L ∈ Ls, DisjointLayer L) →
      rightDegree Ls.flatten b ≤ Ls.length
  | [], _ => Nat.le_refl 0
  | L :: Ls, hdisj => by
      unfold rightDegree
      simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
      have h1 := rightDegree_disjoint_le_one b L (hdisj L (List.mem_cons_self ..))
      have h2 := rightDegree_disjointLayers_le b Ls fun X hX => hdisj X (List.mem_cons_of_mem L hX)
      unfold rightDegree at h1 h2
      omega

/-- **LANDMARK THEOREM 3 (Oracle-Recursive V-Cycle Impossibility Theorem):**
    For any 1-V-cycle `U ∘ (S_L ⊕ S_R) ∘ H` on `2 * M` wires where `H` consists of `d = H.length`
    disjoint bipartite matching layers from `[0, M)` to `[M, 2 * M)`, `S_L ⊕ S_R` is the
    oracle-exact half-sorter `oracleHalfSort M`, and `U` consists of `D_U = U.length` arbitrary
    disjoint matching layers on `[0, 2 * M)` with `d + 2 ^ D_U ≤ M`, there exists an input `v` and
    cutoff `zL ∈ [d, M)` whose output has `true` at `zL`, `false` at `p ∈ (zL, M]`, strict gap
    `M - d < 2 ^ D_U * (p - zL + 1)`, dirty span `≥ (M - d) / 2 ^ D_U + 1`, and is unsorted. -/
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
  have hMpos : 1 ≤ M := Nat.le_trans (Nat.one_le_pow U.length 2 (by omega)) (by omega)
  have hHbip : IsBipartiteHalverNet M H.flatten := by
    intro g hg
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    exact (hH L hL).2 g hgL
  have hdeg : rightDegree H.flatten M ≤ H.length :=
    rightDegree_disjointLayers_le M H fun L hL => (hH L hL).1
  have hres := oracle_vcycle_barrier_bipartite M H.length M (Nat.le_refl M) (by omega)
    H.flatten hHbip hdeg U hU hgap
  simpa only [applyLayers_eq_flatten] using hres

private theorem sumRange_rightDegree (M : Nat) :
    ∀ (net : List (Nat × Nat)), IsBipartiteHalverNet M net →
      sumRange (fun i => rightDegree net (M + i)) M = net.length
  | [], _ => by
      unfold rightDegree
      simp only [List.filter_nil, List.length_nil]
      exact sumRange_zero M
  | g :: gs, hb => by
      have ⟨_, hMg2, hg2M⟩ := hb g (List.mem_cons_self ..)
      have ih := sumRange_rightDegree M gs fun x hx => hb x (List.mem_cons_of_mem g hx)
      have hu := sumRange_update (fun i => rightDegree gs (M + i)) (g.2 - M)
        (rightDegree gs g.2 + 1) M (by omega)
      rw [Nat.add_sub_cancel' hMg2] at hu
      have heq : sumRange (fun i => rightDegree (g :: gs) (M + i)) M =
          sumRange (fun i => if i = g.2 - M then rightDegree gs g.2 + 1 else rightDegree gs (M + i)) M :=
        sumRange_congr M fun i _ => by
          unfold rightDegree
          by_cases h : i = g.2 - M
          · subst h
            simp only [Nat.add_sub_cancel' hMg2, List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
          · simp only [h, show g.2 ≠ M + i by omega, List.filter_cons, decide_false,
              Bool.false_eq_true, ↓reduceIte]
      rw [heq, List.length_cons]
      omega

/-- **Corollary 3A (Average-Degree Bipartite Oracle-V-Cycle Barrier):**
    Any unlayered bipartite down-network `H` on `[0, M) × [M, 2 * M)` with total comparator count
    `H.length < (d + 1) * M` (in particular, `H.length ≤ d * M`) has a right wire of degree `≤ d`,
    so `U ∘ (S_L ⊕ S_R) ∘ H` fails with dirty span `≥ (M - d) / 2 ^ U.length + 1` whenever
    `d + 2 ^ U.length ≤ M`. -/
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
  have hsum := sumRange_rightDegree M H hHbip
  have hex : ∃ i < M, rightDegree H (M + i) ≤ d := by
    by_cases h : ∃ i ∈ List.range M, rightDegree H (M + i) ≤ d
    · rcases h with ⟨i, hi, hle⟩; exact ⟨i, List.mem_range.mp hi, hle⟩
    · exfalso
      have hge : sumRange (fun _ => d + 1) M ≤ sumRange (fun i => rightDegree H (M + i)) M :=
        sumRange_mono M fun i hi => by
          have : ¬ rightDegree H (M + i) ≤ d := fun hd => h ⟨i, List.mem_range.mpr hi, hd⟩
          omega
      rw [sumRange_const, Nat.mul_comm] at hge
      omega
  rcases hex with ⟨i, hiM, hdeg⟩
  exact oracle_vcycle_barrier_bipartite M d (M + i) (Nat.le_add_right M i) (by omega) H hHbip hdeg U hU hgap

/-- **Corollary 3B (Arbitrary Non-Bipartite Down-Network Oracle-V-Cycle Barrier):**
    Even when the depth-`d` down-network `H` is an arbitrary (not necessarily bipartite) sequence
    of `d = H.length` disjoint matching layers on `[0, 2 * M)`, wire `M` admits a backward `0`-cone
    supported on `[0, M]` of size `≤ 2 ^ d`, so `U ∘ (S_L ⊕ S_R) ∘ H` fails with dirty span
    `≥ (M - (2 ^ d - 1)) / 2 ^ U.length + 1` whenever `(2 ^ d - 1) + 2 ^ U.length ≤ M`. -/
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
  dsimp only
  have hMpos : 1 ≤ M := Nat.le_trans (Nat.one_le_pow U.length 2 (by omega)) (by omega)
  have hHwf : ∀ g ∈ H.flatten, g.1 < g.2 ∧ g.2 < 2 * M := by
    intro g hg
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    exact ⟨disjointLayer_lt (hH L hL).1 g hgL, (hH L hL).2 g hgL⟩
  obtain ⟨v₀, hhi, hcnt, hMfalse⟩ := backward_zero_cone_le (2 * M) M H hH M (Nat.le_refl M)
  have hRge : 1 ≤ countZerosRange M M (applyLayers H v₀) := by
    unfold countZerosRange
    have hu := sumRange_update (fun i => if applyLayers H v₀ (M + i) = false then 1 else 0) 0 0 M hMpos
    simp only [Nat.add_zero, hMfalse, ↓reduceIte] at hu
    omega
  have hRle : countZerosRange M M (applyLayers H v₀) ≤ countZerosRange M M v₀ := by
    rw [applyLayers_eq_flatten]
    exact countZerosRange_applyCEs_ge_le M H.flatten hHwf v₀
  have hRv₀ : countZerosRange M M v₀ = if v₀ M = false then 1 else 0 := by
    unfold countZerosRange
    have hsp := sumRange_split (fun i => if v₀ (M + i) = false then 1 else 0) 1 (M - 1)
    rw [Nat.add_sub_cancel' hMpos] at hsp
    have htail : sumRange (fun i => if v₀ (M + (1 + i)) = false then 1 else 0) (M - 1) = 0 := by
      have h0 : sumRange (fun i => if v₀ (M + (1 + i)) = false then 1 else 0) (M - 1) =
          sumRange (fun _ => 0) (M - 1) :=
        sumRange_congr (M - 1) fun i _ => by rw [hhi (M + (1 + i)) (by omega)]; rfl
      rw [h0, sumRange_zero]
    simp only [sumRange, Nat.zero_add, Nat.add_zero, htail] at hsp
    exact hsp
  have hv₀M : v₀ M = false := by
    cases h : v₀ M with
    | false => rfl
    | true => rw [h] at hRv₀; simp only [Bool.true_eq_false, ↓reduceIte] at hRv₀; omega
  have hv₀L : countZeros1D M v₀ ≤ 2 ^ H.length - 1 := by
    have hsp : countZeros1D (M + 1) v₀ = countZeros1D M v₀ + 1 := by
      unfold countZeros1D
      simp only [sumRange, hv₀M, ↓reduceIte]
    omega
  apply oracle_vcycle_from_family M (2 ^ H.length - 1) (applyLayers H) U hU hgap
  intro zL hzLo hzHi
  obtain ⟨v, hle, hgeEq, hvL⟩ := pad_bool_zeros_exact M zL v₀ (Nat.le_trans hv₀L hzLo) (Nat.le_of_lt hzHi)
  have hRv : countZerosRange M M v = 1 := by
    have heq : countZerosRange M M v = countZerosRange M M v₀ :=
      sumRange_congr M fun i _ => by rw [hgeEq (M + i) (Nat.le_add_right M i)]
    rw [heq, hRv₀, hv₀M]; rfl
  have houtM : applyLayers H v M = false := vecLe_false (applyLayers_mono H hle) hMfalse
  have houtRge : 1 ≤ countZerosRange M M (applyLayers H v) := by
    unfold countZerosRange
    have hu := sumRange_update (fun i => if applyLayers H v (M + i) = false then 1 else 0) 0 0 M hMpos
    simp only [Nat.add_zero, houtM, ↓reduceIte] at hu
    omega
  have houtRle : countZerosRange M M (applyLayers H v) ≤ 1 := by
    rw [← hRv, applyLayers_eq_flatten]
    exact countZerosRange_applyCEs_ge_le M H.flatten hHwf v
  have houtR : countZerosRange M M (applyLayers H v) = 1 := by omega
  have htot : countZeros1D (2 * M) (applyLayers H v) = countZeros1D (2 * M) v := by
    rw [applyLayers_eq_flatten]
    exact countZeros1D_applyCEs (2 * M) H.flatten hHwf v
  have hsp1 := sumRange_split (fun i => if applyLayers H v i = false then 1 else 0) M M
  have hsp2 := sumRange_split (fun i => if v i = false then 1 else 0) M M
  have houtL : countZerosRange 0 M (applyLayers H v) = zL := by
    have h01 : countZerosRange 0 M (applyLayers H v) = countZeros1D M (applyLayers H v) :=
      sumRange_congr M fun i _ => by rw [Nat.zero_add]
    unfold countZeros1D countZerosRange at *
    rw [show 2 * M = M + M by omega] at htot
    omega
  exact ⟨v, houtL, houtR⟩

end PassAndVCycleBarriers

end
#print axioms PassAndVCycleBarriers.forward_zero_step
#print axioms PassAndVCycleBarriers.maxStride_monotone_turtle_barrier
#print axioms PassAndVCycleBarriers.exists_inversion_escaping_window
#print axioms PassAndVCycleBarriers.twoStageWindowFinisher_unsorted
#print axioms PassAndVCycleBarriers.dyadic_cascade_fixed_degree_barrier
#print axioms PassAndVCycleBarriers.geomStrideSchedule_sum_le
#print axioms PassAndVCycleBarriers.comb_geometric_schedule_barrier
#print axioms PassAndVCycleBarriers.leftDegreeLe_of_disjointLayers
#print axioms PassAndVCycleBarriers.skipFringe_onePass_escape_barrier
#print axioms PassAndVCycleBarriers.skipFringe_onePass_escape_barrier_general
#print axioms PassAndVCycleBarriers.oracle_vcycle_barrier_bipartite
#print axioms PassAndVCycleBarriers.oracle_vcycle_barrier
#print axioms PassAndVCycleBarriers.oracle_vcycle_barrier_avg_degree
#print axioms PassAndVCycleBarriers.oracle_vcycle_barrier_general
