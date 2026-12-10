module

/-!
# HalverCore: Exact Combinatorial Theory of Bipartite and Hourglass Halvers

Pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only) providing:
1. Core comparator-network definitions (`applyCE`, `applyCEs`, definitionally equal
   to `YoungCornerSort.applyCE` / `YoungCornerSort.applyCEs`), range counting
   (`countOnesRange`, `countZerosRange`), 0-1 monotonicity and 1-Lipschitzness
   (`net_monotone`, `net_one_lipschitz_monotone`), `IsMatchingFirstBipartite`,
   `IsCertifiedHalver`, and `firstMatching_min_ones` / `firstMatching_min_zeros`.
2. **Theorem 1 (`bipartite_stray_iff_neighborhood`):** For every pure bipartite
   `A → B` comparator network `net` (regardless of gate/layer ordering or edge
   multiplicities) and every `k ≤ 2 * m`, `net` admits a weight-`k` Boolean input
   leaving at least `s` ones in `A` iff there exists `S ⊆ A` of size `s` with
   `s + |Γ(S)| ≤ k`.
3. **Theorem 2 (`bipartite_universal_lower_bound`):** Every pure bipartite `A → B`
   comparator network on `2 * m` wires with `net.length ≤ D * m` gates admits a
   weight-`k` (`k ≤ m`) Boolean input leaving at least `k / (D + 1)` ones in `A`
   (in particular, zero-stray threshold `k₀ ≤ D`).
4. **Theorem 3 (`hourglass_stray_dp_sound` and `exists_hourglass32_beats_bipartite`):**
   Post-Hourglass composition `HG(H₁; H₂A, H₂B; H₃)` on `4 * h` wires, soundness of
   its exact integer stray recurrence and preservation of the matching-first min
   bounds, plus an unconditional pure-kernel separation on 32 wires (`m = 16`, `D = 6`,
   `96` comparators): `hg32Net` achieves 0 strays on both sides for all weights
   `k ≤ 8`, strictly beating every possible 96-comparator pure bipartite halver.
5. **Theorem 4 (`c4free_induced_stray_bound` and `tanner_induced_stray_bound`):**
   Arbitrary-subset bilateral sentinel pruning for bipartite networks, pure-`Nat`
   Cauchy–Schwarz, the unshifted white-box `C₄`-free induced-subgraph bound
   `s * dA ^ 2 ≤ (k - s) * (dA + s - 1)`, exact Top-`dA` / Bottom-`dB` zero-stray
   corollaries, and the unshifted induced-subgraph Tanner spectral stray bound.
-/

@[expose] public section

namespace HalverCore

/-! ### Section 1: Core Definitions (Definitional Match with `YoungCornerSort`) -/

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w => if w = a then (v a && v b) else if w = b then (v a || v b) else v w

/-- Sequential evaluation of a comparator list on a Boolean wire array. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- Boolean sortedness on `[0, N)`: `false`s precede `true`s. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- Standard comparator sorting network on `N` wires. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧ ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- Sum of `f 0 + f 1 + ⋯ + f (n - 1)` in `Nat`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Sum of `f 0 + f 1 + ⋯ + f (n - 1)` in `Int`. -/
def sumFinInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n f + f n

/-- Number of `true` wires of `v` in `[start, start + len)`. -/
def countOnesRange (start len : Nat) (v : Nat → Bool) : Nat :=
  sumFin len (fun i => if v (start + i) then 1 else 0)

/-- Number of `false` wires of `v` in `[start, start + len)`. -/
def countZerosRange (start len : Nat) (v : Nat → Bool) : Nat :=
  sumFin len (fun i => if v (start + i) then 0 else 1)

/-- Bijection predicate on `{0, …, m - 1}`. -/
def IsPerm (m : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < m → π i < m) ∧
  (∀ i j, i < m → j < m → π i = π j → i = j) ∧
  (∀ j, j < m → ∃ i, i < m ∧ π i = j)

/-- Parallel bipartite perfect-matching layer induced by `π` between `[0, m)` and `[m, 2 * m)`. -/
def matchingLayer (m : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, m + π i)

/-- Every gate lies strictly inside `[0, n)`. -/
def InRange (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < n ∧ g.2 < n

/-- Every gate crossing the cut `m` routes `min` to `[0, m)` and `max` to `[m, 2 * m)`. -/
def IsCrossOriented (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < 2 * m ∧ g.2 < 2 * m ∧ (m ≤ g.1 → m ≤ g.2)

/-- Pure bipartite `A → B` comparator network between `A = [0, m)` and `B = [m, 2 * m)`. -/
def IsBipartiteNet (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m

/-- Pure bipartite `A → B` comparator network starting with a perfect matching layer. -/
def IsMatchingFirstBipartite (m : Nat) (net : List (Nat × Nat)) : Prop :=
  IsBipartiteNet m net ∧ ∃ π suff, IsPerm m π ∧ net = matchingLayer m π ++ suff

/-- Bounded-stray specification on `2 * m` wires (valid for non-bipartite halvers too). -/
def IsStrayHalver (m : Nat) (s0 s1 : Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ v : Nat → Bool, ∀ k, k ≤ m →
    (countOnesRange 0 (2 * m) v ≤ k → countOnesRange 0 m (applyCEs net v) ≤ s1 k) ∧
    (countZerosRange 0 (2 * m) v ≤ k → countZerosRange m m (applyCEs net v) ≤ s0 k)

/-- Shared Wave-2 certified matching-first halver contract. -/
def IsCertifiedHalver (m deg : Nat) (sBound : Nat → Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  IsMatchingFirstBipartite m net ∧
  net.length ≤ deg * m ∧
  ∀ v : Nat → Bool, ∀ k, k ≤ m →
    (countOnesRange 0 (2 * m) v ≤ k → countOnesRange 0 m (applyCEs net v) ≤ sBound m k) ∧
    (countZerosRange 0 (2 * m) v ≤ k → countZerosRange m m (applyCEs net v) ≤ sBound m k)

/-- Translate every gate wire by `+off`. -/
def shiftNet (off : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (g.1 + off, g.2 + off)

theorem isBipartiteNet_crossOriented {m : Nat} {net : List (Nat × Nat)}
    (h : IsBipartiteNet m net) : IsCrossOriented m net := by
  intro g hg
  have ⟨h1, _, h2⟩ := h g hg
  exact ⟨by omega, h2, by omega⟩

theorem isCrossOriented_inRange {m : Nat} {net : List (Nat × Nat)}
    (h : IsCrossOriented m net) : InRange (2 * m) net := by
  intro g hg
  have ⟨h1, h2, _⟩ := h g hg
  exact ⟨h1, h2⟩

theorem isBipartiteNet_inRange {m : Nat} {net : List (Nat × Nat)}
    (h : IsBipartiteNet m net) : InRange (2 * m) net :=
  isCrossOriented_inRange (isBipartiteNet_crossOriented h)

theorem isStrayHalver_of_certified {m deg : Nat} {sBound : Nat → Nat → Nat}
    {net : List (Nat × Nat)} (h : IsCertifiedHalver m deg sBound net) :
    IsStrayHalver m (sBound m) (sBound m) net :=
  h.2.2

theorem isPerm_id (m : Nat) : IsPerm m id :=
  ⟨fun _ hi => hi, fun _ _ _ _ h => h, fun j hj => ⟨j, hj, rfl⟩⟩

theorem isPerm_add_mod (m s : Nat) : IsPerm m (fun i => (i + s) % m) := by
  refine ⟨fun i hi => Nat.mod_lt _ (by omega), ?_, ?_⟩
  · intro i j hi hj h
    have h1 : (i + s) % m = (j + s) % m := h
    have d1 := Nat.div_add_mod (i + s) m
    have d2 := Nat.div_add_mod (j + s) m
    have qeq : (i + s) / m = (j + s) / m := by
      by_cases hlt : (i + s) / m < (j + s) / m
      · have : m * ((i + s) / m + 1) ≤ m * ((j + s) / m) := Nat.mul_le_mul_left m hlt
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · by_cases hgt : (j + s) / m < (i + s) / m
        · have : m * ((j + s) / m + 1) ≤ m * ((i + s) / m) := Nat.mul_le_mul_left m hgt
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        · omega
    rw [qeq, h1] at d1; omega
  · intro j hj
    refine ⟨(j + (m - s % m)) % m, Nat.mod_lt _ (by omega), ?_⟩
    dsimp only
    have hm : 0 < m := by omega
    have hsm : s % m < m := Nat.mod_lt s hm
    rw [Nat.mod_add_mod]
    have : j + (m - s % m) + s = j + m * (s / m + 1) := by
      have hdiv := Nat.div_add_mod s m
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem matchingLayer_length (m : Nat) (π : Nat → Nat) :
    (matchingLayer m π).length = m := by
  simp [matchingLayer]

theorem matchingLayer_bipartite {m : Nat} {π : Nat → Nat} (hπ : ∀ i, i < m → π i < m) :
    IsBipartiteNet m (matchingLayer m π) := by
  intro g hg
  simp only [matchingLayer, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨i, hi, rfl⟩
  have := hπ i hi
  exact ⟨hi, by omega, by omega⟩

theorem isMatchingFirstBipartite_to_existsUnique {m : Nat} {net : List (Nat × Nat)}
    (h : IsMatchingFirstBipartite m net) :
    IsBipartiteNet m net ∧
    ∃ pref suff, net = pref ++ suff ∧ pref.length = m ∧
      (∀ i, i < m → ∃ g, g ∈ pref ∧ g.1 = i ∧ ∀ g', g' ∈ pref → g'.1 = i → g' = g) ∧
      (∀ j, j < m → ∃ g, g ∈ pref ∧ g.2 = m + j ∧ ∀ g', g' ∈ pref → g'.2 = m + j → g' = g) := by
  rcases h with ⟨hbip, π, suff, ⟨hrng, hinj, hsurj⟩, rfl⟩
  refine ⟨hbip, matchingLayer m π, suff, rfl, matchingLayer_length m π, ?_, ?_⟩
  · intro i hi
    refine ⟨(i, m + π i), ?_, rfl, ?_⟩
    · simp only [matchingLayer, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
    · intro g' hg' h1
      simp only [matchingLayer, List.mem_map, List.mem_range] at hg'
      rcases hg' with ⟨k, _, rfl⟩
      simp only at h1; subst h1; rfl
  · intro j hj
    rcases hsurj j hj with ⟨i, hi, hij⟩
    refine ⟨(i, m + π i), ?_, by omega, ?_⟩
    · simp only [matchingLayer, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
    · intro g' hg' h2
      simp only [matchingLayer, List.mem_map, List.mem_range] at hg'
      rcases hg' with ⟨k, hk, rfl⟩
      simp only at h2
      have hki : k = i := hinj k i hk hi (by omega)
      subst hki; rfl

/-! ### Section 2: Finite Sums in `Nat` and `Int` -/

theorem sumFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih, Nat.succ_mul]

theorem sumFin_add (n : Nat) (f g : Nat → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_mul_left (n c : Nat) (f : Nat → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_mul_right (n c : Nat) (f : Nat → Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    omega

theorem sumFin_lt_of_le_of_lt {n j : Nat} {f g : Nat → Nat}
    (hj : j < n) (hle : ∀ i, i < n → f i ≤ g i) (hlt : f j < g j) :
    sumFin n f < sumFin n g := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hjk : j = k
    · subst hjk
      have h1 := sumFin_le (n := j) (fun i hi => hle i (by omega))
      exact Nat.add_lt_add_of_le_of_lt h1 hlt
    · have := ih (by omega) (fun i hi => hle i (by omega))
      have := hle k (by omega)
      omega

theorem sumFin_split (a b : Nat) (f : Nat → Nat) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumFin]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [sumFin, ih]
    omega

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ k ih => simp only [sumFin, ih, sumFin_add]

theorem sumFin_update {n k : Nat} (hk : k < n) (val : Nat) (f : Nat → Nat) :
    sumFin n (fun i => if i = k then val else f i) + f k = sumFin n f + val := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    by_cases hkm : k = m
    · subst hkm
      have hc : sumFin k (fun i => if i = k then val else f i) = sumFin k f :=
        sumFin_congr fun i hi => by simp [Nat.ne_of_lt hi]
      rw [hc]; simp; omega
    · have hrec := ih (by omega)
      have : m ≠ k := fun h => hkm h.symm
      simp only [this, ↓reduceIte]
      omega

theorem sumFin_single (n k val : Nat) (hk : k < n) :
    sumFin n (fun i => if i = k then val else 0) = val := by
  have h := sumFin_update hk val (fun _ => 0)
  rw [sumFin_zero] at h
  omega

theorem sumFin_le_of_eq_zero_outside {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    f k ≤ sumFin n f := by
  have h := sumFin_le (n := n) (f := fun i => if i = k then f k else 0) (g := f) (fun i _ => by
    by_cases h : i = k <;> simp [h])
  rwa [sumFin_single n k (f k) hk] at h

theorem sumFin_perm {m : Nat} {π : Nat → Nat} (hπ : IsPerm m π) (f : Nat → Nat) :
    sumFin m (fun i => f (π i)) = sumFin m f := by
  rcases hπ with ⟨hrng, hinj, hsurj⟩
  have haux : ∀ k, k ≤ m → ∀ g : Nat → Nat,
      (∀ i, i < m → π i < k → g (π i) = f (π i)) →
      (∀ i, i < m → k ≤ π i → g (π i) = 0) →
      sumFin m (fun i => g (π i)) = sumFin k f := by
    intro k hk
    induction k with
    | zero =>
      intro g _ h0
      rw [sumFin_congr fun i hi => h0 i hi (Nat.zero_le _), sumFin_zero]; rfl
    | succ k ih =>
      intro g hlt hge
      rcases hsurj k (by omega) with ⟨i0, hi0, hpi0⟩
      let g' : Nat → Nat := fun y => if y = k then 0 else g y
      have hrec : sumFin m (fun i => g' (π i)) = sumFin k f := by
        apply ih (by omega)
        · intro i hi hpi; simp only [g', show π i ≠ k by omega, ↓reduceIte]; exact hlt i hi (by omega)
        · intro i hi hpi
          by_cases heq : π i = k
          · simp [g', heq]
          · simp only [g', heq, ↓reduceIte]; exact hge i hi (by omega)
      have hupd := sumFin_update hi0 0 (fun i => g (π i))
      have hsame' : sumFin m (fun i => g' (π i)) =
          sumFin m (fun i => if i = i0 then 0 else g (π i)) := by
        apply sumFin_congr
        intro i hi
        by_cases hii : i = i0
        · subst hii; simp [g', hpi0]
        · have hne : π i ≠ k := fun h => hii (hinj i i0 hi hi0 (h.trans hpi0.symm))
          simp [g', hii, hne]
      rw [hsame'] at hrec
      have hval : g (π i0) = f k := by rw [hlt i0 hi0 (by omega), hpi0]
      simp only [sumFin]; omega
  exact haux m (Nat.le_refl m) f (fun _ _ _ => rfl) (fun i hi hge => absurd (hrng i hi) (by omega))

theorem sumFin_indicator_le (n : Nat) (p : Nat → Bool) :
    sumFin n (fun i => if p i then 1 else 0) ≤ n := by
  have := sumFin_le (n := n) (f := fun i => if p i then 1 else 0) (g := fun _ => 1)
    (fun i _ => by cases p i <;> simp)
  simpa [sumFin_const] using this

theorem sumFin_indicator_eq_zero_iff {n : Nat} {p : Nat → Bool} :
    sumFin n (fun i => if p i then 1 else 0) = 0 ↔ ∀ i, i < n → p i = false := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    constructor
    · intro h i hi
      have h1 : sumFin k (fun i => if p i then 1 else 0) = 0 := by omega
      have h2 : (if p k = true then 1 else 0) = 0 := by omega
      by_cases hik : i = k
      · subst hik; cases hpk : p i <;> simp [hpk] at h2 ⊢
      · exact ih.mp h1 i (by omega)
    · intro h
      rw [ih.mpr fun i hi => h i (by omega), h k (by omega)]
      rfl

theorem exists_of_sumFin_indicator_lt {n : Nat} {p : Nat → Bool}
    (h : sumFin n (fun i => if p i then 1 else 0) < n) :
    ∃ i, i < n ∧ p i = false := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumFin] at h
    cases hpk : p k
    · exact ⟨k, by omega, hpk⟩
    · simp only [hpk, ↓reduceIte] at h
      rcases ih (by omega) with ⟨i, hi, hpi⟩
      exact ⟨i, by omega, hpi⟩

theorem exists_of_sumFin_indicator_pos {n : Nat} {p : Nat → Bool}
    (h : 0 < sumFin n (fun i => if p i then 1 else 0)) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [sumFin] at h
  | succ k ih =>
    simp only [sumFin] at h
    cases hpk : p k
    · simp only [hpk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rcases ih h with ⟨i, hi, hpi⟩
      exact ⟨i, by omega, hpi⟩
    · exact ⟨k, by omega, hpk⟩

theorem sumFin_rev (n : Nat) (f : Nat → Nat) :
    sumFin n (fun i => f (n - 1 - i)) = sumFin n f := by
  apply sumFin_perm
  refine ⟨fun i hi => by omega, fun i j hi hj h => by omega, fun j hj => ⟨n - 1 - j, by omega, by omega⟩⟩

theorem sumFinInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFinInt, ih]

theorem sumFinInt_const (n : Nat) (c : Int) : sumFinInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih => simp [sumFinInt, ih, Int.add_mul]

theorem sumFinInt_add (n : Nat) (f g : Nat → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; omega

theorem sumFinInt_sub (n : Nat) (f g : Nat → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; omega

theorem sumFinInt_neg (n : Nat) (f : Nat → Int) :
    sumFinInt n (fun i => -f i) = -sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; omega

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih => simp only [sumFinInt, ih, Int.mul_add]

theorem sumFinInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih => simp only [sumFinInt, ih, Int.add_mul]

theorem sumFinInt_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinInt]
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    omega

theorem sumFinInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFinInt n f := by
  have := sumFinInt_le h
  rwa [sumFinInt_zero] at this

theorem sumFinInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
      sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFinInt, sumFinInt_zero]
  | succ k ih => simp only [sumFinInt, ih, sumFinInt_add]

theorem sumFinInt_ofNat (n : Nat) (f : Nat → Nat) :
    sumFinInt n (fun i => (f i : Int)) = (sumFin n f : Int) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFinInt, sumFin, ih]

theorem sumFinInt_update {n k : Nat} (hk : k < n) (val : Int) (f : Nat → Int) :
    sumFinInt n (fun i => if i = k then val else f i) + f k = sumFinInt n f + val := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumFinInt]
    by_cases hkm : k = m
    · subst hkm
      have hc : sumFinInt k (fun i => if i = k then val else f i) = sumFinInt k f :=
        sumFinInt_congr fun i hi => by simp [Nat.ne_of_lt hi]
      rw [hc]; simp; omega
    · have hrec := ih (by omega)
      have : m ≠ k := fun h => hkm h.symm
      simp only [this, ↓reduceIte]; omega

theorem sumFinInt_single (n k : Nat) (val : Int) (hk : k < n) :
    sumFinInt n (fun i => if i = k then val else 0) = val := by
  have h := sumFinInt_update hk val (fun _ => 0)
  rw [sumFinInt_zero] at h
  omega

theorem sumFinInt_perm {m : Nat} {π : Nat → Nat} (hπ : IsPerm m π) (f : Nat → Int) :
    sumFinInt m (fun i => f (π i)) = sumFinInt m f := by
  rcases hπ with ⟨hrng, hinj, hsurj⟩
  have haux : ∀ k, k ≤ m → ∀ g : Nat → Int,
      (∀ i, i < m → π i < k → g (π i) = f (π i)) →
      (∀ i, i < m → k ≤ π i → g (π i) = 0) →
      sumFinInt m (fun i => g (π i)) = sumFinInt k f := by
    intro k hk
    induction k with
    | zero =>
      intro g _ h0
      rw [sumFinInt_congr fun i hi => h0 i hi (Nat.zero_le _), sumFinInt_zero]; rfl
    | succ k ih =>
      intro g hlt hge
      rcases hsurj k (by omega) with ⟨i0, hi0, hpi0⟩
      let g' : Nat → Int := fun y => if y = k then 0 else g y
      have hrec : sumFinInt m (fun i => g' (π i)) = sumFinInt k f := by
        apply ih (by omega)
        · intro i hi hpi; simp only [g', show π i ≠ k by omega, ↓reduceIte]; exact hlt i hi (by omega)
        · intro i hi hpi
          by_cases heq : π i = k
          · simp [g', heq]
          · simp only [g', heq, ↓reduceIte]; exact hge i hi (by omega)
      have hupd := sumFinInt_update hi0 0 (fun i => g (π i))
      have hsame : sumFinInt m (fun i => g' (π i)) =
          sumFinInt m (fun i => if i = i0 then 0 else g (π i)) := by
        apply sumFinInt_congr
        intro i hi
        by_cases hii : i = i0
        · subst hii; simp [g', hpi0]
        · have hne : π i ≠ k := fun h => hii (hinj i i0 hi hi0 (h.trans hpi0.symm))
          simp [g', hii, hne]
      rw [hsame] at hrec
      have hval : g (π i0) = f k := by rw [hlt i0 hi0 (by omega), hpi0]
      simp only [sumFinInt]; omega
  exact haux m (Nat.le_refl m) f (fun _ _ _ => rfl) (fun i hi hge => absurd (hrng i hi) (by omega))

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Pure-`Int` Cauchy–Schwarz inequality via Lagrange's identity. -/
theorem int_cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    (sumFinInt n (fun i => a i * b i)) ^ 2 ≤
      sumFinInt n (fun i => a i * a i) * sumFinInt n (fun i => b i * b i) := by
  have hnn : 0 ≤ sumFinInt n (fun i => sumFinInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumFinInt_nonneg fun i _ => sumFinInt_nonneg fun j _ => int_sq_nonneg _
  have hexp : ∀ i j,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)) := by
    intro i j
    have h1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have h2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have h3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have h4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4]
    omega
  have hnn2 : sumFinInt n (fun i => sumFinInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumFinInt n (fun i => a i * a i) * sumFinInt n (fun j => b j * b j)) -
      2 * (sumFinInt n (fun i => a i * b i) * sumFinInt n (fun j => a j * b j)) := by
    have hs1 : sumFinInt n (fun i => sumFinInt n (fun j =>
        (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        sumFinInt n (fun i => sumFinInt n (fun j =>
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)))) :=
      sumFinInt_congr fun i _ => sumFinInt_congr fun j _ => hexp i j
    rw [hs1]
    have hs2 : ∀ i, sumFinInt n (fun j =>
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j))) =
        (a i * a i) * sumFinInt n (fun j => b j * b j) +
        sumFinInt n (fun j => a j * a j) * (b i * b i) -
        2 * ((a i * b i) * sumFinInt n (fun j => a j * b j)) := by
      intro i
      rw [sumFinInt_sub, sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_right,
          sumFinInt_mul_left, sumFinInt_mul_left]
    rw [sumFinInt_congr fun i _ => hs2 i, sumFinInt_sub, sumFinInt_add,
        sumFinInt_mul_right, sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_mul_right]
    omega
  rw [hnn2] at hnn
  have hsq : (sumFinInt n (fun i => a i * b i)) ^ 2 =
      sumFinInt n (fun i => a i * b i) * sumFinInt n (fun i => a i * b i) := by
    simp [Int.pow_succ]
  rw [hsq]
  omega

/-- Pure-`Nat` Cauchy–Schwarz supported on a Boolean mask `mask`. -/
theorem nat_cauchy_schwarz_mask (n : Nat) (mask : Nat → Bool) (f : Nat → Nat)
    (hsupp : ∀ i, i < n → mask i = false → f i = 0) :
    (sumFin n f) ^ 2 ≤
      sumFin n (fun i => if mask i then 1 else 0) * sumFin n (fun i => f i * f i) := by
  let a : Nat → Int := fun i => if mask i then 1 else 0
  let b : Nat → Int := fun i => (f i : Int)
  have hcs := int_cauchy_schwarz n a b
  have hab : sumFinInt n (fun i => a i * b i) = (sumFin n f : Int) := by
    rw [← sumFinInt_ofNat]
    apply sumFinInt_congr
    intro i hi
    cases hm : mask i
    · simp [a, b, hm, hsupp i hi hm]
    · simp [a, b, hm]
  have haa : sumFinInt n (fun i => a i * a i) = (sumFin n (fun i => if mask i then 1 else 0) : Int) := by
    rw [← sumFinInt_ofNat]
    apply sumFinInt_congr
    intro i _
    cases hm : mask i <;> simp [a, hm]
  have hbb : sumFinInt n (fun i => b i * b i) = (sumFin n (fun i => f i * f i) : Int) := by
    rw [← sumFinInt_ofNat]
    apply sumFinInt_congr
    intro i _
    simp [b]
  rw [hab, haa, hbb] at hcs
  exact Int.ofNat_le.mp (by simpa [Int.natCast_pow, Int.natCast_mul] using hcs)

/-! ### Section 3: Comparator Network Algebra, Range Counting, Duality, and 1-Lipschitzness -/

theorem applyCEs_append (xs ys : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs (xs ++ ys) v = applyCEs ys (applyCEs xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (applyCE g.1 g.2 v)

theorem applyCEs_outside {net : List (Nat × Nat)} {w : Nat}
    (h : ∀ g ∈ net, g.1 ≠ w ∧ g.2 ≠ w) (v : Nat → Bool) :
    applyCEs net v w = v w := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have ⟨h1, h2⟩ := h g (List.mem_cons_self ..)
    rw [applyCEs, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    simp [applyCE, Ne.symm h1, Ne.symm h2]

theorem applyCEs_congr_on {net : List (Nat × Nat)} {lo len : Nat}
    (hrng : ∀ g ∈ net, lo ≤ g.1 ∧ g.1 < lo + len ∧ lo ≤ g.2 ∧ g.2 < lo + len)
    {u v : Nat → Bool} (huv : ∀ w, lo ≤ w → w < lo + len → u w = v w) :
    ∀ w, lo ≤ w → w < lo + len → applyCEs net u w = applyCEs net v w := by
  induction net generalizing u v with
  | nil => exact huv
  | cons g rest ih =>
    have ⟨h1l, h1r, h2l, h2r⟩ := hrng g (List.mem_cons_self ..)
    apply ih (fun g' hg' => hrng g' (List.mem_cons_of_mem _ hg'))
    intro w hwl hwr
    simp only [applyCE, huv g.1 h1l h1r, huv g.2 h2l h2r, huv w hwl hwr]

theorem applyCE_shift (off a b : Nat) (v : Nat → Bool) (w : Nat) :
    applyCE (a + off) (b + off) v (w + off) = applyCE a b (fun i => v (i + off)) w := by
  simp only [applyCE]
  by_cases h1 : w = a
  · subst h1; simp
  · by_cases h2 : w = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem applyCEs_shift (off : Nat) (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat) :
    applyCEs (shiftNet off net) v (w + off) = applyCEs net (fun i => v (i + off)) w := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    simp only [shiftNet, List.map_cons, applyCEs]
    change applyCEs (shiftNet off rest) (applyCE (g.1 + off) (g.2 + off) v) (w + off) = _
    rw [ih]
    have hfun : (fun i => applyCE (g.1 + off) (g.2 + off) v (i + off)) =
        applyCE g.1 g.2 (fun i => v (i + off)) := funext (applyCE_shift off g.1 g.2 v)
    rw [hfun]

theorem shiftNet_length (off : Nat) (net : List (Nat × Nat)) :
    (shiftNet off net).length = net.length :=
  List.length_map _

theorem countOnesRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countOnesRange start len u = countOnesRange start len v :=
  sumFin_congr fun i hi => by rw [h i hi]

theorem countZerosRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countZerosRange start len u = countZerosRange start len v :=
  sumFin_congr fun i hi => by rw [h i hi]

theorem countOnesRange_le (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v ≤ len :=
  sumFin_indicator_le len (fun i => v (start + i))

theorem countOnes_add_countZeros (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v + countZerosRange start len v = len := by
  unfold countOnesRange countZerosRange
  rw [← sumFin_add]
  have : sumFin len (fun i => (if v (start + i) = true then 1 else 0) +
      (if v (start + i) = true then 0 else 1)) = sumFin len (fun _ => 1) :=
    sumFin_congr fun i _ => by cases v (start + i) <;> rfl
  rw [this, sumFin_const, Nat.mul_one]

theorem countZerosRange_le (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v ≤ len := by
  have := countOnes_add_countZeros start len v; omega

theorem countOnesRange_add (start a b : Nat) (v : Nat → Bool) :
    countOnesRange start (a + b) v = countOnesRange start a v + countOnesRange (start + a) b v := by
  unfold countOnesRange
  rw [sumFin_split]
  congr 1
  apply sumFin_congr
  intro i _; rw [Nat.add_assoc]

theorem countZerosRange_add (start a b : Nat) (v : Nat → Bool) :
    countZerosRange start (a + b) v = countZerosRange start a v + countZerosRange (start + a) b v := by
  have h1 := countOnes_add_countZeros start (a + b) v
  have h2 := countOnes_add_countZeros start a v
  have h3 := countOnes_add_countZeros (start + a) b v
  have h4 := countOnesRange_add start a b v
  omega

theorem countOnesRange_applyCE_inside {lo len a b : Nat}
    (ha : lo ≤ a ∧ a < lo + len) (hb : lo ≤ b ∧ b < lo + len) (v : Nat → Bool) :
    countOnesRange lo len (applyCE a b v) = countOnesRange lo len v := by
  by_cases hab : a = b
  · subst hab
    exact countOnesRange_congr fun i _ => by simp only [applyCE]; split <;> simp_all
  · let ia := a - lo
    let ib := b - lo
    have hia : ia < len := by omega
    have hib : ib < len := by omega
    have hiab : ia ≠ ib := by omega
    let base : Nat → Nat := fun i =>
      if i = ia ∨ i = ib then 0 else if v (lo + i) then 1 else 0
    have hlhs : countOnesRange lo len (applyCE a b v) =
        sumFin len base + (if (v a && v b) then 1 else 0) + (if (v a || v b) then 1 else 0) := by
      let f1 : Nat → Nat := fun i =>
        if i = ia then 0 else if applyCE a b v (lo + i) then 1 else 0
      have hu1 := sumFin_update hia 0 (fun i => if applyCE a b v (lo + i) then 1 else 0)
      have hu2 := sumFin_update hib 0 f1
      have hf2 : (fun i => if i = ib then 0 else f1 i) = base := by
        funext i
        by_cases h1 : i = ia
        · simp [f1, base, h1]
        · by_cases h2 : i = ib
          · simp [f1, base, h2]
          · simp [f1, base, h1, h2, applyCE, show lo + i ≠ a by omega, show lo + i ≠ b by omega]
      rw [hf2] at hu2
      have hv1 : applyCE a b v (lo + ia) = (v a && v b) := by
        simp [applyCE, show lo + ia = a by omega]
      have hv2 : f1 ib = if (v a || v b) then 1 else 0 := by
        simp [f1, Ne.symm hiab, applyCE, show lo + ib = b by omega, Ne.symm hab]
      rw [hv1] at hu1; rw [hv2] at hu2
      have hf1eq : sumFin len f1 = sumFin len (fun i => if i = ia then 0 else if applyCE a b v (lo + i) then 1 else 0) := rfl
      unfold countOnesRange; omega
    have hrhs : countOnesRange lo len v =
        sumFin len base + (if v a then 1 else 0) + (if v b then 1 else 0) := by
      let g1 : Nat → Nat := fun i => if i = ia then 0 else if v (lo + i) then 1 else 0
      have hu1 := sumFin_update hia 0 (fun i => if v (lo + i) then 1 else 0)
      have hu2 := sumFin_update hib 0 g1
      have hg2 : (fun i => if i = ib then 0 else g1 i) = base := by
        funext i
        by_cases h1 : i = ia
        · simp [g1, base, h1]
        · by_cases h2 : i = ib
          · simp [g1, base, h2]
          · simp [g1, base, h1, h2]
      rw [hg2] at hu2
      have hv1 : lo + ia = a := by omega
      have hv2 : g1 ib = if v b then 1 else 0 := by simp [g1, Ne.symm hiab, show lo + ib = b by omega]
      rw [hv1] at hu1; rw [hv2] at hu2
      have hg1eq : sumFin len g1 = sumFin len (fun i => if i = ia then 0 else if v (lo + i) then 1 else 0) := rfl
      unfold countOnesRange; omega
    rw [hlhs, hrhs]
    cases v a <;> cases v b <;> simp

theorem countOnesRange_applyCEs_inside {lo len : Nat} {net : List (Nat × Nat)}
    (hrng : ∀ g ∈ net, lo ≤ g.1 ∧ g.1 < lo + len ∧ lo ≤ g.2 ∧ g.2 < lo + len) (v : Nat → Bool) :
    countOnesRange lo len (applyCEs net v) = countOnesRange lo len v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have ⟨h1l, h1r, h2l, h2r⟩ := hrng g (List.mem_cons_self ..)
    rw [applyCEs, ih (fun g' hg' => hrng g' (List.mem_cons_of_mem _ hg')),
        countOnesRange_applyCE_inside ⟨h1l, h1r⟩ ⟨h2l, h2r⟩]

theorem countZerosRange_applyCEs_inside {lo len : Nat} {net : List (Nat × Nat)}
    (hrng : ∀ g ∈ net, lo ≤ g.1 ∧ g.1 < lo + len ∧ lo ≤ g.2 ∧ g.2 < lo + len) (v : Nat → Bool) :
    countZerosRange lo len (applyCEs net v) = countZerosRange lo len v := by
  have h1 := countOnes_add_countZeros lo len (applyCEs net v)
  have h2 := countOnes_add_countZeros lo len v
  have h3 := countOnesRange_applyCEs_inside hrng v
  omega

theorem countOnesRange_applyCEs {n : Nat} {net : List (Nat × Nat)}
    (hrng : InRange n net) (v : Nat → Bool) :
    countOnesRange 0 n (applyCEs net v) = countOnesRange 0 n v :=
  countOnesRange_applyCEs_inside (fun g hg => by have := hrng g hg; omega) v

theorem countZerosRange_applyCEs {n : Nat} {net : List (Nat × Nat)}
    (hrng : InRange n net) (v : Nat → Bool) :
    countZerosRange 0 n (applyCEs net v) = countZerosRange 0 n v :=
  countZerosRange_applyCEs_inside (fun g hg => by have := hrng g hg; omega) v

theorem countOnesRange_applyCEs_outside {lo len : Nat} {net : List (Nat × Nat)}
    (hout : ∀ g ∈ net, (g.1 < lo ∨ lo + len ≤ g.1) ∧ (g.2 < lo ∨ lo + len ≤ g.2)) (v : Nat → Bool) :
    countOnesRange lo len (applyCEs net v) = countOnesRange lo len v :=
  countOnesRange_congr fun i hi => applyCEs_outside (fun g hg => by have := hout g hg; omega) v

theorem countZerosRange_applyCEs_outside {lo len : Nat} {net : List (Nat × Nat)}
    (hout : ∀ g ∈ net, (g.1 < lo ∨ lo + len ≤ g.1) ∧ (g.2 < lo ∨ lo + len ≤ g.2)) (v : Nat → Bool) :
    countZerosRange lo len (applyCEs net v) = countZerosRange lo len v :=
  countZerosRange_congr fun i hi => applyCEs_outside (fun g hg => by have := hout g hg; omega) v

theorem applyCE_monotone {a b : Nat} {u v : Nat → Bool}
    (ha : u a = true → v a = true) (hb : u b = true → v b = true)
    {w : Nat} (hw : u w = true → v w = true) :
    applyCE a b u w = true → applyCE a b v w = true := by
  simp only [applyCE]
  split
  · cases hua : u a <;> cases hub : u b <;> simp_all
  · split
    · cases hua : u a <;> cases hub : u b <;> simp_all
    · exact hw

/-- 0-1 coordinatewise monotonicity of comparator networks on `[0, n)`. -/
theorem net_monotone {n : Nat} {net : List (Nat × Nat)} (hrng : InRange n net)
    {u v : Nat → Bool} (huv : ∀ i, i < n → u i = true → v i = true) :
    ∀ i, i < n → applyCEs net u i = true → applyCEs net v i = true := by
  induction net generalizing u v with
  | nil => exact huv
  | cons g rest ih =>
    have ⟨h1, h2⟩ := hrng g (List.mem_cons_self ..)
    apply ih (fun g' hg' => hrng g' (List.mem_cons_of_mem _ hg'))
    intro i hi
    exact applyCE_monotone (huv g.1 h1) (huv g.2 h2) (huv i hi)

/-- 0-1 monotonicity and 1-Lipschitzness restricted to any wire subset `p : Nat → Bool`. -/
theorem net_one_lipschitz_monotone {n : Nat} {net : List (Nat × Nat)} (hrng : InRange n net)
    {u v : Nat → Bool} (huv : ∀ i, i < n → u i = true → v i = true) (p : Nat → Bool) :
    sumFin n (fun i => if p i && applyCEs net v i then 1 else 0) ≤
      sumFin n (fun i => if p i && applyCEs net u i then 1 else 0) +
        (countOnesRange 0 n v - countOnesRange 0 n u) := by
  have hm := net_monotone hrng huv
  have hdiff : ∀ i, i < n →
      (if p i && applyCEs net v i then 1 else 0) + (if applyCEs net u i then 1 else 0) ≤
        (if p i && applyCEs net u i then 1 else 0) + (if applyCEs net v i then 1 else 0) := by
    intro i hi
    cases hp : p i <;> cases hu : applyCEs net u i <;> cases hv : applyCEs net v i <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] <;>
      first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact absurd (hm i hi hu) (by simp [hv])
    all_goals simp only [Nat.zero_add, hp, hu, hv, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
  have hsum := sumFin_le hdiff
  rw [sumFin_add, sumFin_add] at hsum
  have hcu : sumFin n (fun i => if applyCEs net u i = true then 1 else 0) = countOnesRange 0 n u := by
    simpa [countOnesRange] using countOnesRange_applyCEs hrng u
  have hcv : sumFin n (fun i => if applyCEs net v i = true then 1 else 0) = countOnesRange 0 n v := by
    simpa [countOnesRange] using countOnesRange_applyCEs hrng v
  have hle : countOnesRange 0 n u ≤ countOnesRange 0 n v :=
    sumFin_le fun i hi => by
      simp only [Nat.zero_add]
      cases hu : u i <;> cases hv : v i
      · simp
      · simp
      · exact absurd (huv i hi hu) (by simp [hv])
      · simp
  omega

/-- Range-specialized 1-Lipschitz monotonicity corollary. -/
theorem net_one_lipschitz_range {n start len : Nat} {net : List (Nat × Nat)}
    (hrng : InRange n net) (hsub : start + len ≤ n)
    {u v : Nat → Bool} (huv : ∀ i, i < n → u i = true → v i = true) :
    countOnesRange start len (applyCEs net v) ≤
      countOnesRange start len (applyCEs net u) +
        (countOnesRange 0 n v - countOnesRange 0 n u) := by
  let p : Nat → Bool := fun i => decide (start ≤ i ∧ i < start + len)
  have hmask : ∀ f : Nat → Bool,
      sumFin n (fun i => if p i && f i then 1 else 0) = countOnesRange start len f := by
    intro f
    rw [show n = (start + len) + (n - (start + len)) by omega, sumFin_split, sumFin_split]
    have h1 : sumFin start (fun i => if p i && f i then 1 else 0) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) fun i hi => by simp [p, show ¬ (start ≤ i) by omega], sumFin_zero]
    have h2 : sumFin len (fun i => if p (start + i) && f (start + i) then 1 else 0) =
        countOnesRange start len f :=
      sumFin_congr fun i hi => by simp [p, hi]
    have h3 : sumFin (n - (start + len))
        (fun i => if p (start + len + i) && f (start + len + i) then 1 else 0) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) fun i _ => by simp [p, show ¬ (start + len + i < start + len) by omega], sumFin_zero]
    omega
  have hlip := net_one_lipschitz_monotone hrng huv p
  rwa [hmask, hmask] at hlip

/-- Complement-and-swap duality for a single compare-exchange gate. -/
theorem applyCE_not_swap (a b : Nat) (v : Nat → Bool) (w : Nat) :
    applyCE b a (fun i => !v i) w = !applyCE a b v w := by
  simp only [applyCE]
  by_cases h1 : w = a
  · subst h1
    by_cases h2 : w = b
    · subst h2; cases v w <;> simp
    · cases v w <;> cases v b <;> simp [h2]
  · by_cases h2 : w = b
    · subst h2; cases v a <;> cases v w <;> simp [h1]
    · simp [h1, h2]

/-- Complement-and-swap duality for an arbitrary comparator network. -/
theorem applyCEs_not_swap (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat) :
    applyCEs (net.map fun g => (g.2, g.1)) (fun i => !v i) w = !applyCEs net v w := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, applyCEs]
    have hfun : applyCE g.2 g.1 (fun i => !v i) = fun i => !applyCE g.1 g.2 v i :=
      funext (applyCE_not_swap g.1 g.2 v)
    rw [hfun, ih]

/-- Complement-and-half-swap wire map for bipartite duality. -/
def flipHalf (m w : Nat) : Nat :=
  if w < m then m + w else if w < 2 * m then w - m else w

theorem flipHalf_invol (m w : Nat) : flipHalf m (flipHalf m w) = w := by
  unfold flipHalf
  by_cases h1 : w < m
  · simp [h1, show ¬ (m + w < m) by omega, show m + w < 2 * m by omega]
  · by_cases h2 : w < 2 * m
    · simp [h1, h2, show w - m < m by omega]; omega
    · simp [h1, h2]

theorem applyCE_flipHalf {m a b : Nat} (_ha : a < 2 * m) (_hb : b < 2 * m) (v : Nat → Bool) (w : Nat) :
    applyCE (flipHalf m a) (flipHalf m b) (fun i => v (flipHalf m i)) (flipHalf m w) =
      applyCE a b v w := by
  simp only [applyCE, flipHalf_invol]
  have hinj : ∀ x y, flipHalf m x = flipHalf m y → x = y := by
    intro x y h; have := congrArg (flipHalf m) h; rwa [flipHalf_invol, flipHalf_invol] at this
  by_cases h1 : w = a
  · subst h1; simp
  · by_cases h2 : w = b
    · subst h2; simp [h1, show flipHalf m w ≠ flipHalf m a from fun h => h1 (hinj _ _ h)]
    · simp [h1, h2, show flipHalf m w ≠ flipHalf m a from fun h => h1 (hinj _ _ h),
            show flipHalf m w ≠ flipHalf m b from fun h => h2 (hinj _ _ h)]

/-- Dual pure bipartite network obtained by swapping halves and reversing gate directions. -/
def dualBipNet (m : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (g.2 - m, m + g.1)

theorem dualBipNet_bipartite {m : Nat} {net : List (Nat × Nat)} (h : IsBipartiteNet m net) :
    IsBipartiteNet m (dualBipNet m net) := by
  intro g hg
  simp only [dualBipNet, List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have ⟨h1, h2, h3⟩ := h g0 hg0
  exact ⟨by omega, by omega, by omega⟩

theorem applyCEs_dualBipNet {m : Nat} {net : List (Nat × Nat)} (h : IsBipartiteNet m net)
    (v : Nat → Bool) (w : Nat) :
    applyCEs (dualBipNet m net) (fun i => !v (flipHalf m i)) (flipHalf m w) =
      !applyCEs net v w := by
  induction net generalizing v with
  | nil => simp [dualBipNet, applyCEs, flipHalf_invol]
  | cons g rest ih =>
    have ⟨h1, h2, h3⟩ := h g (List.mem_cons_self ..)
    simp only [dualBipNet, List.map_cons, applyCEs]
    have hfg1 : g.2 - m = flipHalf m g.2 := by unfold flipHalf; simp [show ¬ (g.2 < m) by omega, h3]
    have hfg2 : m + g.1 = flipHalf m g.1 := by unfold flipHalf; simp [h1]
    have hstep : applyCE (g.2 - m) (m + g.1) (fun i => !v (flipHalf m i)) =
        fun i => !(applyCE g.1 g.2 v) (flipHalf m i) := by
      funext i
      rw [hfg1, hfg2, applyCE_not_swap,
          show i = flipHalf m (flipHalf m i) from (flipHalf_invol m i).symm,
          applyCE_flipHalf (by omega) h3 v (flipHalf m i), flipHalf_invol]
    rw [hstep]
    exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) (applyCE g.1 g.2 v)

/-! ### Section 4: Cross-Orientation Anti-Monotonicity and `firstMatching_min_ones` -/

theorem applyCEs_cross_left_count_le {m : Nat} {net : List (Nat × Nat)}
    (h : IsCrossOriented m net) (v : Nat → Bool) :
    countOnesRange 0 m (applyCEs net v) ≤ countOnesRange 0 m v := by
  induction net generalizing v with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have ⟨h1, h2, hdir⟩ := h (a, b) (List.mem_cons_self ..)
    refine Nat.le_trans (ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) _) ?_
    by_cases hg1 : a < m
    · by_cases hg2 : b < m
      · rw [countOnesRange_applyCE_inside ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩]
        exact Nat.le_refl _
      · exact sumFin_le fun i _ => by
          simp only [Nat.zero_add, applyCE]
          by_cases hi : i = a
          · subst hi; cases v i <;> cases v b <;> simp
          · simp [hi, show i ≠ b by omega]
    · have hg2 : m ≤ b := hdir (by omega)
      exact Nat.le_of_eq (countOnesRange_congr fun i hi => by
        simp [applyCE, show i ≠ a by omega, show i ≠ b by omega])

theorem applyCEs_cross_right_zero_count_le {m : Nat} {net : List (Nat × Nat)}
    (h : IsCrossOriented m net) (v : Nat → Bool) :
    countZerosRange m m (applyCEs net v) ≤ countZerosRange m m v := by
  have htot := countOnesRange_applyCEs (isCrossOriented_inRange h) v
  rw [show 2 * m = m + m by omega, countOnesRange_add, countOnesRange_add] at htot
  have hl := applyCEs_cross_left_count_le h v
  have hz1 := countOnes_add_countZeros m m (applyCEs net v)
  have hz2 := countOnes_add_countZeros m m v
  simp only [Nat.zero_add] at htot
  omega

theorem applyCEs_bip_left_anti_mono {m : Nat} {net : List (Nat × Nat)}
    (h : IsBipartiteNet m net) (v : Nat → Bool) {i : Nat} (hi : i < m)
    (ht : applyCEs net v i = true) : v i = true := by
  induction net generalizing v with
  | nil => exact ht
  | cons g rest ih =>
    have ⟨h1, h2, _⟩ := h g (List.mem_cons_self ..)
    have hprev := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) (applyCE g.1 g.2 v) ht
    simp only [applyCE, show i ≠ g.2 by omega, ↓reduceIte] at hprev
    by_cases hig : i = g.1
    · subst hig; simp_all
    · simpa [hig] using hprev

theorem applyCEs_bip_right_mono {m : Nat} {net : List (Nat × Nat)}
    (h : IsBipartiteNet m net) (v : Nat → Bool) {j : Nat} (hj : m ≤ j)
    (ht : v j = true) : applyCEs net v j = true := by
  induction net generalizing v with
  | nil => exact ht
  | cons g rest ih =>
    have ⟨h1, _, _⟩ := h g (List.mem_cons_self ..)
    apply ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [applyCE, show j ≠ g.1 by omega, ↓reduceIte]
    by_cases hjg : j = g.2
    · subst hjg; simp [ht]
    · simp [hjg, ht]

/-- Closed-form semantics of a disjoint bipartite matching layer. -/
theorem applyCEs_matchingLayer {m : Nat} {π : Nat → Nat}
    (hrng : ∀ i, i < m → π i < m)
    (hinj : ∀ i j, i < m → j < m → π i = π j → i = j)
    (v : Nat → Bool) :
    (∀ i, i < m → applyCEs (matchingLayer m π) v i = (v i && v (m + π i))) ∧
    (∀ i, i < m → applyCEs (matchingLayer m π) v (m + π i) = (v i || v (m + π i))) ∧
    (∀ w, 2 * m ≤ w → applyCEs (matchingLayer m π) v w = v w) := by
  have haux : ∀ k, k ≤ m → ∀ v : Nat → Bool,
      (∀ i, i < k → applyCEs ((List.range k).map fun t => (t, m + π t)) v i = (v i && v (m + π i))) ∧
      (∀ i, i < k → applyCEs ((List.range k).map fun t => (t, m + π t)) v (m + π i) = (v i || v (m + π i))) ∧
      (∀ i, k ≤ i → i < m → applyCEs ((List.range k).map fun t => (t, m + π t)) v i = v i) ∧
      (∀ j, j < m → (∀ i, i < k → π i ≠ j) →
        applyCEs ((List.range k).map fun t => (t, m + π t)) v (m + j) = v (m + j)) ∧
      (∀ w, 2 * m ≤ w → applyCEs ((List.range k).map fun t => (t, m + π t)) v w = v w) := by
    intro k hk
    induction k with
    | zero =>
      intro v; exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      intro v
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, applyCEs_append]
      rcases ih (by omega) v with ⟨hl, hr, hlu, hru, hout⟩
      have hpk : π k < m := hrng k (by omega)
      simp only [applyCEs]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hik : i = k
        · subst hik
          simp only [applyCE, ↓reduceIte, hlu i (Nat.le_refl _) (by omega)]
          rw [hru (π i) hpk (fun t ht hpt => absurd (hinj t i (by omega) (by omega) hpt) (by omega))]
        · simp only [applyCE, hik, show i ≠ m + π k by omega, ↓reduceIte]
          exact hl i (by omega)
      · intro i hi
        by_cases hik : i = k
        · subst hik
          simp only [applyCE, show m + π i ≠ i by omega, ↓reduceIte, hlu i (Nat.le_refl _) (by omega)]
          rw [hru (π i) hpk (fun t ht hpt => absurd (hinj t i (by omega) (by omega) hpt) (by omega))]
        · have hne : m + π i ≠ m + π k := fun h => hik (hinj i k (by omega) (by omega) (by omega))
          simp only [applyCE, show m + π i ≠ k by omega, hne, ↓reduceIte]
          exact hr i (by omega)
      · intro i hik him
        simp only [applyCE, show i ≠ k by omega, show i ≠ m + π k by omega, ↓reduceIte]
        exact hlu i (by omega) him
      · intro j hj hnone
        have hne : m + j ≠ m + π k := fun h => hnone k (by omega) (by omega)
        simp only [applyCE, show m + j ≠ k by omega, hne, ↓reduceIte]
        exact hru j hj fun t ht => hnone t (by omega)
      · intro w hw
        simp only [applyCE, show w ≠ k by omega, show w ≠ m + π k by omega, ↓reduceIte]
        exact hout w hw
  rcases haux m (Nat.le_refl m) v with ⟨hl, hr, _, _, hout⟩
  exact ⟨hl, hr, hout⟩

/-- Matching-first bipartite 1-count bound: left output ones are at most `min(ones_L, ones_R)`. -/
theorem firstMatching_min_ones {m : Nat} {net : List (Nat × Nat)}
    (h : IsMatchingFirstBipartite m net) (v : Nat → Bool) :
    countOnesRange 0 m (applyCEs net v) ≤
      min (countOnesRange 0 m v) (countOnesRange m m v) := by
  rcases h with ⟨hbip, π, suff, hπ, rfl⟩
  have hsuff : IsBipartiteNet m suff := fun g hg => hbip g (List.mem_append_right _ hg)
  rw [applyCEs_append]
  refine Nat.le_trans (applyCEs_cross_left_count_le (isBipartiteNet_crossOriented hsuff) _) ?_
  have ⟨hl, _, _⟩ := applyCEs_matchingLayer hπ.1 hπ.2.1 v
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · exact sumFin_le fun i hi => by
      simp only [Nat.zero_add, hl i hi]
      cases v i <;> cases v (m + π i) <;> simp
  · calc
      countOnesRange 0 m (applyCEs (matchingLayer m π) v)
          ≤ sumFin m (fun i => if v (m + π i) then 1 else 0) :=
            sumFin_le fun i hi => by
              simp only [Nat.zero_add, hl i hi]
              cases v i <;> cases v (m + π i) <;> simp
      _ = countOnesRange m m v := sumFin_perm hπ (fun j => if v (m + j) then 1 else 0)

/-- Dual matching-first bipartite 0-count bound: right output zeros are at most `min(zeros_L, zeros_R)`. -/
theorem firstMatching_min_zeros {m : Nat} {net : List (Nat × Nat)}
    (h : IsMatchingFirstBipartite m net) (v : Nat → Bool) :
    countZerosRange m m (applyCEs net v) ≤
      min (countZerosRange 0 m v) (countZerosRange m m v) := by
  rcases h with ⟨hbip, π, suff, hπ, rfl⟩
  have hsuff : IsBipartiteNet m suff := fun g hg => hbip g (List.mem_append_right _ hg)
  rw [applyCEs_append]
  refine Nat.le_trans (applyCEs_cross_right_zero_count_le (isBipartiteNet_crossOriented hsuff) _) ?_
  have ⟨_, hr, _⟩ := applyCEs_matchingLayer hπ.1 hπ.2.1 v
  have hperm : countZerosRange m m (applyCEs (matchingLayer m π) v) =
      sumFin m (fun i => if (v i || v (m + π i)) then 0 else 1) := by
    unfold countZerosRange
    rw [← sumFin_perm hπ (fun j => if applyCEs (matchingLayer m π) v (m + j) then 0 else 1)]
    exact sumFin_congr fun i hi => by rw [hr i hi]
  rw [hperm]
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · exact sumFin_le fun i _ => by simp only [Nat.zero_add]; cases v i <;> cases v (m + π i) <;> decide
  · calc
      sumFin m (fun i => if (v i || v (m + π i)) then 0 else 1)
          ≤ sumFin m (fun i => if v (m + π i) then 0 else 1) :=
            sumFin_le fun i _ => by cases v i <;> cases v (m + π i) <;> decide
      _ = countZerosRange m m v := sumFin_perm hπ (fun j => if v (m + j) then 0 else 1)

/-! ### Section 5: Theorem 1 — Exact Static Neighborhood Equivalence for Pure Bipartite Halvers -/

/-- Underlying simple biadjacency indicator `i ∈ [0, m)` connected to `m + j ∈ [m, 2 * m)`. -/
def hasEdge (m : Nat) (net : List (Nat × Nat)) (i j : Nat) : Bool :=
  net.any fun g => g.1 == i && g.2 == m + j

/-- Neighborhood indicator `j ∈ Γ(S)` in `B` for `S ⊆ A`. -/
def inNbrhood (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) (j : Nat) : Bool :=
  (List.range m).any fun i => S i && hasEdge m net i j

/-- Reverse neighborhood indicator `i ∈ Γ⁻¹(T)` in `A` for `T ⊆ B`. -/
def inRevNbrhood (m : Nat) (net : List (Nat × Nat)) (T : Nat → Bool) (i : Nat) : Bool :=
  (List.range m).any fun j => T j && hasEdge m net i j

/-- Cardinality `|Γ(S)|` of the neighborhood of `S` in `B`. -/
def nbrCount (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) : Nat :=
  sumFin m (fun j => if inNbrhood m net S j then 1 else 0)

/-- Cardinality `|Γ⁻¹(T)|` of the neighborhood of `T` in `A`. -/
def revNbrCount (m : Nat) (net : List (Nat × Nat)) (T : Nat → Bool) : Nat :=
  sumFin m (fun i => if inRevNbrhood m net T i then 1 else 0)

theorem hasEdge_iff {m i j : Nat} {net : List (Nat × Nat)} :
    hasEdge m net i j = true ↔ (i, m + j) ∈ net := by
  simp only [hasEdge, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hg, rfl, rfl⟩; exact hg
  · intro h; exact ⟨(i, m + j), h, rfl, rfl⟩

theorem inNbrhood_iff {m j : Nat} {net : List (Nat × Nat)} {S : Nat → Bool} :
    inNbrhood m net S j = true ↔ ∃ i, i < m ∧ S i = true ∧ hasEdge m net i j = true := by
  simp [inNbrhood]

theorem inRevNbrhood_iff {m i : Nat} {net : List (Nat × Nat)} {T : Nat → Bool} :
    inRevNbrhood m net T i = true ↔ ∃ j, j < m ∧ T j = true ∧ hasEdge m net i j = true := by
  simp [inRevNbrhood]

/-- Neighbor-forcing: if a pure bipartite network outputs `true` at `i < m`, every neighbor
    `m + j` in the underlying graph also outputs `true`. -/
theorem bip_left_true_forces_right {m i j : Nat} {net : List (Nat × Nat)}
    (hbip : IsBipartiteNet m net) (hedge : (i, m + j) ∈ net) (v : Nat → Bool)
    (hi : applyCEs net v i = true) : applyCEs net v (m + j) = true := by
  induction net generalizing v with
  | nil => cases hedge
  | cons g rest ih =>
    have ⟨h1, h2, _⟩ := hbip g (List.mem_cons_self ..)
    have hrest : IsBipartiteNet m rest := fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    simp only [List.mem_cons] at hedge
    rcases hedge with rfl | hmem
    · have hmid : applyCE i (m + j) v i = true := applyCEs_bip_left_anti_mono hrest _ h1 hi
      simp only [applyCE, ↓reduceIte, Bool.and_eq_true] at hmid
      apply applyCEs_bip_right_mono hrest _ (Nat.le_add_right m j)
      simp [applyCE, hmid.1, hmid.2]
    · exact ih hrest hmem (applyCE g.1 g.2 v) hi

/-- Converse helper: if `S ⊆ A` and all of `Γ(S)` begin at `true`, `S` stays `true`. -/
theorem bip_left_stays_true {m : Nat} {net : List (Nat × Nat)}
    (hbip : IsBipartiteNet m net) {S v : Nat → Bool}
    (hS : ∀ i, i < m → S i = true → v i = true)
    (hN : ∀ j, j < m → inNbrhood m net S j = true → v (m + j) = true) :
    ∀ i, i < m → S i = true → applyCEs net v i = true := by
  induction net generalizing v with
  | nil => exact hS
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have ⟨h1, h2, h3⟩ := hbip (a, b) (List.mem_cons_self ..)
    have hrest : IsBipartiteNet m rest := fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    apply ih hrest
    · intro i hi hSi
      simp only [applyCE, show i ≠ b by omega, ↓reduceIte]
      by_cases hig : i = a
      · subst hig
        have hn : inNbrhood m ((i, b) :: rest) S (b - m) = true :=
          inNbrhood_iff.mpr ⟨i, hi, hSi, hasEdge_iff.mpr (by rw [show m + (b - m) = b by omega]; simp)⟩
        have hvg2 := hN (b - m) (by omega) hn
        rw [show m + (b - m) = b by omega] at hvg2
        simp [hS i hi hSi, hvg2]
      · simp [hig, hS i hi hSi]
    · intro j hj hNj
      have hNj' : inNbrhood m ((a, b) :: rest) S j = true := by
        rcases inNbrhood_iff.mp hNj with ⟨i, hi, hSi, he⟩
        exact inNbrhood_iff.mpr ⟨i, hi, hSi, hasEdge_iff.mpr (List.mem_cons_of_mem _ (hasEdge_iff.mp he))⟩
      simp only [applyCE, show m + j ≠ a by omega, ↓reduceIte]
      by_cases hjg : m + j = b
      · rw [hjg]; simp [← hjg, hN j hj hNj']
      · simp [hjg, hN j hj hNj']

/-- Any Boolean vector on `[0, n)` with `countOnesRange 0 n v ≤ k ≤ n` can be inflated
    coordinatewise to exact weight `k`. -/
theorem exists_superset_weight {n k : Nat} (hk : k ≤ n) (v : Nat → Bool)
    (hv : countOnesRange 0 n v ≤ k) :
    ∃ v' : Nat → Bool, countOnesRange 0 n v' = k ∧ ∀ i, i < n → v i = true → v' i = true := by
  obtain ⟨d, hd⟩ : ∃ d, k = countOnesRange 0 n v + d := ⟨k - countOnesRange 0 n v, by omega⟩
  induction d generalizing v k with
  | zero => exact ⟨v, by omega, fun _ _ h => h⟩
  | succ d ih =>
    have hlt : countOnesRange 0 n v < n := by omega
    rcases exists_of_sumFin_indicator_lt hlt with ⟨idx, hidx, hfalse⟩
    let v1 : Nat → Bool := fun i => if i = idx then true else v i
    have hc1 : countOnesRange 0 n v1 = countOnesRange 0 n v + 1 := by
      have hu := sumFin_update hidx 1 (fun i => if v i = true then 1 else 0)
      have heq : (fun i => if v1 i = true then 1 else 0) =
          (fun i => if i = idx then 1 else if v i = true then 1 else 0) := by
        funext i; by_cases h : i = idx <;> simp [v1, h]
      simp only [countOnesRange, Nat.zero_add] at hfalse hu ⊢
      rw [heq]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu
      exact hu
    rcases ih (k := k) hk v1 (by omega) (by omega) with ⟨v', hcv', hmono⟩
    refine ⟨v', hcv', fun i hi hvi => hmono i hi ?_⟩
    by_cases h : i = idx <;> simp [v1, h, hvi]

/-- **Theorem 1 (No Multi-Hop Bonus for Pure Bipartite Halvers):**
    For any pure bipartite `A → B` comparator network `net` on `2 * m` wires (regardless of
    gate/layer ordering or repeated edges) and any weight `k ≤ 2 * m`, `net` leaves at least
    `s` ones in `A` on some weight-`k` input iff some `S ⊆ A` of size `s` satisfies
    `s + |Γ(S)| ≤ k`. -/
theorem bipartite_stray_iff_neighborhood (m k s : Nat) (hk : k ≤ 2 * m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) :
    (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧ s ≤ countOnesRange 0 m (applyCEs net v)) ↔
    (∃ S : Nat → Bool, sumFin m (fun i => if S i then 1 else 0) = s ∧ s + nbrCount m net S ≤ k) := by
  constructor
  · rintro ⟨v, hvk, hs⟩
    let y := applyCEs net v
    let Sfull : Nat → Bool := fun i => y i
    -- Trim `Sfull` down to an exact subset `S` of size `s`
    have htrim : ∀ r, r ≤ countOnesRange 0 m y →
        ∃ S : Nat → Bool, sumFin m (fun i => if S i then 1 else 0) = r ∧
          ∀ i, i < m → S i = true → y i = true := by
      intro r hr
      induction r with
      | zero => exact ⟨fun _ => false, by simp [sumFin_zero], fun _ _ h => by simp at h⟩
      | succ r ih =>
        rcases ih (by omega) with ⟨S0, hS0, hsub⟩
        have hlt : sumFin m (fun i => if y i && !S0 i then 1 else 0) > 0 := by
          have hadd : sumFin m (fun i => if S0 i then 1 else 0) +
              sumFin m (fun i => if y i && !S0 i then 1 else 0) = countOnesRange 0 m y := by
            rw [← sumFin_add]
            apply sumFin_congr
            intro i hi
            simp only [Nat.zero_add]
            cases h1 : S0 i <;> cases h2 : y i
            · rfl
            · rfl
            · exact absurd (hsub i hi h1) (by simp [h2])
            · rfl
          omega
        rcases exists_of_sumFin_indicator_pos hlt with ⟨idx, hidx, hpick⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpick
        let S1 : Nat → Bool := fun i => if i = idx then true else S0 i
        have hu := sumFin_update hidx 1 (fun i => if S0 i then 1 else 0)
        have hcnt : sumFin m (fun i => if S1 i then 1 else 0) = r + 1 := by
          have : (fun i => if S1 i then 1 else 0) =
              (fun i => if i = idx then 1 else if S0 i then 1 else 0) := by
            funext i; by_cases h : i = idx <;> simp [S1, h]
          rw [this]; simp only [hpick.2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu; omega
        refine ⟨S1, hcnt, fun i hi hSi => ?_⟩
        by_cases h : i = idx
        · subst h; exact hpick.1
        · simp only [S1, h, ↓reduceIte] at hSi; exact hsub i hi hSi
    rcases htrim s hs with ⟨S, hSlen, hSsub⟩
    refine ⟨S, hSlen, ?_⟩
    have hnb : nbrCount m net S ≤ countOnesRange m m y := by
      apply sumFin_le
      intro j hj
      cases hnj : inNbrhood m net S j
      · simp
      · rcases inNbrhood_iff.mp hnj with ⟨i, hi, hSi, he⟩
        have hyt := bip_left_true_forces_right hbip (hasEdge_iff.mp he) v (hSsub i hi hSi)
        simp [y, hyt]
    have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hbip) v
    have hsplit : countOnesRange 0 (2 * m) y = countOnesRange 0 m y + countOnesRange m m y := by
      have := countOnesRange_add 0 m m y; simpa [show m + m = 2 * m by omega] using this
    exact Nat.le_trans (Nat.add_le_add hs hnb) (by rw [← hsplit]; exact Nat.le_of_eq (htot.trans hvk))
  · rintro ⟨S, hSlen, hbound⟩
    let v0 : Nat → Bool := fun w =>
      if w < m then S w else if w < 2 * m then inNbrhood m net S (w - m) else false
    have hv0_cnt : countOnesRange 0 (2 * m) v0 = s + nbrCount m net S := by
      rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add]
      have hl : countOnesRange 0 m v0 = s := by
        rw [← hSlen]
        exact sumFin_congr fun i hi => by simp [v0, hi]
      have hr : countOnesRange m m v0 = nbrCount m net S :=
        sumFin_congr fun j _ => by simp [v0, show ¬ (m + j < m) by omega, show m + j < 2 * m by omega]
      rw [hl, hr]
    rcases exists_superset_weight hk v0 (by omega) with ⟨v, hvk, hmono⟩
    refine ⟨v, hvk, ?_⟩
    have hstay := bip_left_stays_true hbip (S := S) (v := v)
      (fun i hi hSi => hmono i (by omega) (by simp [v0, hi, hSi]))
      (fun j hj hNj => hmono (m + j) (by omega) (by simp [v0, show ¬ (m + j < m) by omega, show m + j < 2 * m by omega, hNj]))
    rw [← hSlen]
    exact sumFin_le fun i hi => by
      cases hSi : S i
      · simp
      · simp [hstay i hi hSi]

/-- Direct upper-bound wrapper for 1-strays from neighborhood size of the output support. -/
theorem bipartite_ones_plus_nbr_le {m : Nat} {net : List (Nat × Nat)}
    (hbip : IsBipartiteNet m net) (v : Nat → Bool) :
    countOnesRange 0 m (applyCEs net v) + nbrCount m net (applyCEs net v) ≤
      countOnesRange 0 (2 * m) v := by
  let y := applyCEs net v
  have hnb : nbrCount m net y ≤ countOnesRange m m y :=
    sumFin_le fun j hj => by
      cases hnj : inNbrhood m net y j
      · simp
      · rcases inNbrhood_iff.mp hnj with ⟨i, hi, hyi, he⟩
        simp [y, bip_left_true_forces_right hbip (hasEdge_iff.mp he) v hyi]
  have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hbip) v
  have hsplit : countOnesRange 0 (2 * m) y = countOnesRange 0 m y + countOnesRange m m y := by
    have := countOnesRange_add 0 m m y; simpa [show m + m = 2 * m by omega] using this
  exact Nat.le_trans (Nat.add_le_add_left hnb _) (by rw [← hsplit]; exact Nat.le_of_eq htot)

theorem hasEdge_dualBipNet {m i j : Nat} (_hi : i < m) (_hj : j < m)
    {net : List (Nat × Nat)} (hbip : IsBipartiteNet m net) :
    hasEdge m (dualBipNet m net) j i = hasEdge m net i j := by
  cases h1 : hasEdge m net i j
  · cases h2 : hasEdge m (dualBipNet m net) j i
    · rfl
    · have hm := hasEdge_iff.mp h2
      simp only [dualBipNet, List.mem_map] at hm
      rcases hm with ⟨⟨a, b⟩, hg, heq⟩
      have ⟨ha, hb1, hb2⟩ := hbip (a, b) hg
      simp only [Prod.mk.injEq] at heq
      have hab : (i, m + j) = (a, b) := Prod.ext (by omega) (by omega)
      have him : (i, m + j) ∈ net := hab ▸ hg
      exact absurd (hasEdge_iff.mpr him) (by simp [h1])
  · apply hasEdge_iff.mpr
    simp only [dualBipNet, List.mem_map]
    exact ⟨(i, m + j), hasEdge_iff.mp h1, Prod.ext (by omega) (by omega)⟩

/-- Dual neighbor-forcing upper-bound wrapper for 0-strays in `B = [m, 2 * m)`. -/
theorem bipartite_zeros_plus_revNbr_le {m : Nat} {net : List (Nat × Nat)}
    (hbip : IsBipartiteNet m net) (v : Nat → Bool) :
    countZerosRange m m (applyCEs net v) +
        revNbrCount m net (fun j => !(applyCEs net v (m + j))) ≤
      countZerosRange 0 (2 * m) v := by
  let v' : Nat → Bool := fun i => !v (flipHalf m i)
  have hd := bipartite_ones_plus_nbr_le (dualBipNet_bipartite hbip) v'
  have hfl : ∀ j, j < m → applyCEs (dualBipNet m net) v' j = !(applyCEs net v (m + j)) := by
    intro j hj
    have hd1 := applyCEs_dualBipNet hbip v (m + j)
    have hfm : flipHalf m (m + j) = j := by unfold flipHalf; simp [show ¬ (m + j < m) by omega, show m + j < 2 * m by omega]
    rwa [hfm] at hd1
  have h1 : countOnesRange 0 m (applyCEs (dualBipNet m net) v') =
      countZerosRange m m (applyCEs net v) :=
    sumFin_congr fun j hj => by rw [Nat.zero_add, hfl j hj]; cases applyCEs net v (m + j) <;> rfl
  have h2 : nbrCount m (dualBipNet m net) (applyCEs (dualBipNet m net) v') =
      revNbrCount m net (fun j => !(applyCEs net v (m + j))) := by
    apply sumFin_congr
    intro i hi
    have hiff : inNbrhood m (dualBipNet m net) (applyCEs (dualBipNet m net) v') i =
        inRevNbrhood m net (fun j => !(applyCEs net v (m + j))) i := by
      apply Bool.eq_iff_iff.mpr
      rw [inNbrhood_iff, inRevNbrhood_iff]
      constructor
      · rintro ⟨j, hj, hvt, he⟩
        exact ⟨j, hj, by rwa [← hfl j hj], by rwa [← hasEdge_dualBipNet hi hj hbip]⟩
      · rintro ⟨j, hj, hvt, he⟩
        exact ⟨j, hj, by rwa [hfl j hj], by rwa [hasEdge_dualBipNet hi hj hbip]⟩
    rw [hiff]
  have h3 : countOnesRange 0 (2 * m) v' = countZerosRange 0 (2 * m) v := by
    rw [show 2 * m = m + m by omega, countOnesRange_add, countZerosRange_add, Nat.zero_add]
    have ha : countOnesRange 0 m v' = countZerosRange m m v :=
      sumFin_congr fun i hi => by
        simp only [v', Nat.zero_add, flipHalf, hi, ↓reduceIte]; cases v (m + i) <;> rfl
    have hb : countOnesRange m m v' = countZerosRange 0 m v :=
      sumFin_congr fun i hi => by
        simp only [v', Nat.zero_add, flipHalf, show ¬ (m + i < m) by omega, show m + i < 2 * m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        cases v i <;> rfl
    omega
  omega

/-! ### Section 6: Theorem 2 — Universal `1 / (D + 1)` Pure-Bipartite Lower Bound -/

/-- Simple left degree of `i < m` in a bipartite network. -/
def leftDeg (m : Nat) (net : List (Nat × Nat)) (i : Nat) : Nat :=
  sumFin m (fun j => if hasEdge m net i j then 1 else 0)

theorem sumFin_leftDeg_le_length (m : Nat) (net : List (Nat × Nat)) :
    sumFin m (leftDeg m net) ≤ net.length := by
  induction net with
  | nil =>
    have h0 : sumFin m (leftDeg m []) = 0 :=
      (sumFin_congr (g := fun _ => 0) fun _ _ => sumFin_zero m).trans (sumFin_zero m)
    rw [h0]; exact Nat.zero_le _
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    simp only [List.length_cons]
    have hstep : ∀ i, leftDeg m ((a, b) :: rest) i ≤ leftDeg m rest i + if i = a then 1 else 0 := by
      intro i
      unfold leftDeg
      by_cases hi : i = a
      · subst hi
        by_cases hg2 : m ≤ b ∧ b < 2 * m
        · let j0 := b - m
          have hle : sumFin m (fun j => if hasEdge m ((i, b) :: rest) i j then 1 else 0) ≤
              sumFin m (fun j => (if hasEdge m rest i j then 1 else 0) + if j = j0 then 1 else 0) :=
            sumFin_le fun j _ => by
              simp only [hasEdge, List.any_cons, beq_self_eq_true, Bool.true_and]
              by_cases hj : j = j0
              · subst hj
                have hbeq : (b == m + j0) = true := beq_iff_eq.mpr (by omega)
                simp only [hbeq, Bool.true_or, ↓reduceIte]
                exact Nat.le_add_left 1 _
              · have hne : (b == m + j) = false := beq_false_of_ne (by omega)
                simp [hne]
          rw [sumFin_add, sumFin_single m j0 1 (by omega)] at hle
          simpa using hle
        · have hle : sumFin m (fun j => if hasEdge m ((i, b) :: rest) i j then 1 else 0) ≤
              sumFin m (fun j => if hasEdge m rest i j then 1 else 0) :=
            sumFin_le fun j hj => by
              have hne : (b == m + j) = false := beq_false_of_ne (by omega)
              simp only [hasEdge, List.any_cons, beq_self_eq_true, Bool.true_and, hne, Bool.false_or]
              exact Nat.le_refl _
          omega
      · have heq : sumFin m (fun j => if hasEdge m ((a, b) :: rest) i j then 1 else 0) =
            sumFin m (fun j => if hasEdge m rest i j then 1 else 0) :=
          sumFin_congr fun j _ => by
            have hne : (a == i) = false := beq_false_of_ne (Ne.symm hi)
            simp only [hasEdge, List.any_cons, hne, Bool.false_and, Bool.false_or]
            rfl
        omega
    have htot := sumFin_le (n := m) (fun i _ => hstep i)
    rw [sumFin_add] at htot
    have hone : sumFin m (fun i => if i = a then 1 else 0) ≤ 1 := by
      by_cases hg1 : a < m
      · rw [sumFin_single m a 1 hg1]; exact Nat.le_refl 1
      · rw [sumFin_congr (g := fun _ => 0) fun i hi => by simp [show i ≠ a by omega], sumFin_zero]; omega
    omega

theorem nbrCount_le_sum_leftDeg (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) :
    nbrCount m net S ≤ sumFin m (fun i => if S i then leftDeg m net i else 0) := by
  have h1 : nbrCount m net S ≤
      sumFin m (fun j => sumFin m (fun i => if S i && hasEdge m net i j then 1 else 0)) := by
    apply sumFin_le
    intro j _
    cases hnj : inNbrhood m net S j
    · simp
    · rcases inNbrhood_iff.mp hnj with ⟨i, hi, hSi, he⟩
      simpa [hSi, he] using
        sumFin_le_of_eq_zero_outside hi (fun i => if S i && hasEdge m net i j then 1 else 0)
  refine Nat.le_trans h1 ?_
  rw [sumFin_swap]
  exact Nat.le_of_eq (sumFin_congr fun i _ => by cases S i <;> simp [leftDeg, sumFin_zero])

/-- Averaging deletion: given any `deg : Nat → Nat` on `[0, m)` and `s ≤ m`, there exists a
    subset `S` of size `s` whose degree sum satisfies `sum(S) * m ≤ s * sum([0, m))`. -/
private theorem exists_low_deg_subset (m : Nat) (deg : Nat → Nat) :
    ∀ s, s ≤ m → ∃ S : Nat → Bool,
      sumFin m (fun i => if S i then 1 else 0) = s ∧
      sumFin m (fun i => if S i then deg i else 0) * m ≤ s * sumFin m deg := by
  intro s hs
  obtain ⟨r, rfl, hrm⟩ : ∃ r, s = m - r ∧ r ≤ m := ⟨m - s, by omega, by omega⟩
  clear hs
  revert hrm
  induction r with
  | zero =>
    intro _
    refine ⟨fun _ => true, by simp [sumFin_const], ?_⟩
    simp [Nat.mul_comm]
  | succ r ih =>
    intro hrm
    have ⟨S, hScnt, hSsum⟩ := ih (by omega)
    have hpos : 0 < m - r := by omega
    -- Find a maximum-degree element inside `S`
    have hmax : ∀ k, k ≤ m → 0 < sumFin k (fun i => if S i then 1 else 0) →
        ∃ idx, idx < k ∧ S idx = true ∧ ∀ i, i < k → S i = true → deg i ≤ deg idx := by
      intro k hk hkp
      induction k with
      | zero => simp [sumFin] at hkp
      | succ k ihk =>
        simp only [sumFin] at hkp
        cases hSk : S k
        · simp only [hSk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hkp
          rcases ihk (by omega) hkp with ⟨idx, hidx, hSi, hge⟩
          refine ⟨idx, by omega, hSi, fun i hi hS => ?_⟩
          by_cases hik : i = k
          · subst hik; simp [hSk] at hS
          · exact hge i (by omega) hS
        · by_cases hp0 : 0 < sumFin k (fun i => if S i then 1 else 0)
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
          · have hzero := sumFin_indicator_eq_zero_iff.mp (by omega : sumFin k (fun i => if S i then 1 else 0) = 0)
            refine ⟨k, by omega, hSk, fun i hi hS => ?_⟩
            by_cases hik : i = k
            · subst hik; exact Nat.le_refl _
            · exact absurd hS (by simp [hzero i (by omega)])
    rcases hmax m (Nat.le_refl m) (by omega) with ⟨idx, hidx, hSidx, hge⟩
    let S' : Nat → Bool := fun i => if i = idx then false else S i
    have hcnt' : sumFin m (fun i => if S' i then 1 else 0) = m - (r + 1) := by
      have hu := sumFin_update hidx 0 (fun i => if S i then 1 else 0)
      have heq : (fun i => if S' i then 1 else 0) =
          (fun i => if i = idx then 0 else if S i then 1 else 0) := by
        funext i; by_cases h : i = idx <;> simp [S', h]
      rw [heq]; simp only [hSidx, ↓reduceIte] at hu; omega
    have hsum_drop : sumFin m (fun i => if S' i then deg i else 0) + deg idx =
        sumFin m (fun i => if S i then deg i else 0) := by
      have hu := sumFin_update hidx 0 (fun i => if S i then deg i else 0)
      have heq : (fun i => if S' i then deg i else 0) =
          (fun i => if i = idx then 0 else if S i then deg i else 0) := by
        funext i; by_cases h : i = idx <;> simp [S', h]
      rw [heq]; simp only [hSidx, ↓reduceIte] at hu; omega
    have hdom : sumFin m (fun i => if S i then deg i else 0) ≤ (m - r) * deg idx := by
      calc
        sumFin m (fun i => if S i then deg i else 0)
            ≤ sumFin m (fun i => (if S i then 1 else 0) * deg i) :=
              sumFin_le fun i _ => by cases S i <;> simp
        _ ≤ sumFin m (fun i => (if S i then 1 else 0) * deg idx) :=
              sumFin_le fun i hi => by
                cases hSi : S i
                · simp
                · simpa using hge i hi hSi
        _ = (m - r) * deg idx := by rw [sumFin_mul_right, hScnt]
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

/-- **Theorem 2 (Universal Pure-Bipartite `1 / (D + 1)` Barrier):**
    Every pure bipartite `A → B` comparator network on `2 * m` wires with at most `D * m`
    comparators admits, for every `k ≤ m`, a weight-`k` Boolean input leaving at least
    `k / (D + 1)` ones in `A`. -/
theorem bipartite_universal_lower_bound (m D k : Nat) (hk : k ≤ m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ D * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧
      k / (D + 1) ≤ countOnesRange 0 m (applyCEs net v) := by
  by_cases hm : m = 0
  · subst hm
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨fun _ => false, rfl, by simp⟩
  · let s := k / (D + 1)
    have hsm : s ≤ m := Nat.le_trans (Nat.div_le_self k (D + 1)) hk
    rcases exists_low_deg_subset m (leftDeg m net) s hsm with ⟨S, hSlen, hSsum⟩
    have htot := Nat.le_trans (sumFin_leftDeg_le_length m net) hlen
    have hdeg_le : sumFin m (fun i => if S i then leftDeg m net i else 0) ≤ s * D := by
      have : sumFin m (fun i => if S i then leftDeg m net i else 0) * m ≤ (s * D) * m := by
        calc
          _ ≤ s * sumFin m (leftDeg m net) := hSsum
          _ ≤ s * (D * m) := Nat.mul_le_mul_left s htot
          _ = (s * D) * m := (Nat.mul_assoc s D m).symm
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hnb := Nat.le_trans (nbrCount_le_sum_leftDeg m net S) hdeg_le
    have hsk : s * (D + 1) ≤ k := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le k (D + 1)
    exact (bipartite_stray_iff_neighborhood m k s (by omega) net hbip).mpr
      ⟨S, hSlen, by rw [Nat.mul_add, Nat.mul_one] at hsk; omega⟩

/-- Corollary: no pure bipartite halver on `2 * m` wires with `≤ D * m` gates (`D < m`) can be
    zero-stray at weight `D + 1`. -/
theorem bipartite_zero_stray_threshold_le (m D : Nat) (hDm : D < m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ D * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = D + 1 ∧
      1 ≤ countOnesRange 0 m (applyCEs net v) := by
  have := bipartite_universal_lower_bound m D (D + 1) (by omega) net hbip hlen
  simpa [Nat.div_self (Nat.succ_pos D)] using this

/-! ### Section 7: Theorem 3 — Post-Hourglass Composition and 32-Wire Separation -/

/-- Post-Hourglass network `HG(H₁; H₂A, H₂B; H₃) = H₃(A₁, B₀) ∘ (H₂A(A₀, A₁) ∥ H₂B(B₀, B₁)) ∘ H₁(A, B)`
    on `4 * h` wires divided into four quarters of size `h`. -/
def hourglassNet (h : Nat) (h1 h2a h2b h3 : List (Nat × Nat)) : List (Nat × Nat) :=
  h1 ++ h2a ++ shiftNet (2 * h) h2b ++ shiftNet h h3

theorem hourglassNet_length (h : Nat) (h1 h2a h2b h3 : List (Nat × Nat)) :
    (hourglassNet h h1 h2a h2b h3).length = h1.length + h2a.length + h2b.length + h3.length := by
  simp [hourglassNet, shiftNet_length, Nat.add_assoc]

theorem hourglassNet_crossOriented {h : Nat} {h1 h2a h2b h3 : List (Nat × Nat)}
    (hh1 : IsCrossOriented (2 * h) h1) (hh2a : InRange (2 * h) h2a)
    (hh2b : InRange (2 * h) h2b) (hh3 : IsCrossOriented h h3) :
    IsCrossOriented (2 * h) (hourglassNet h h1 h2a h2b h3) := by
  intro g hg
  simp only [hourglassNet, shiftNet, List.mem_append, List.mem_map] at hg
  rcases hg with ((hg1 | hg2a) | ⟨g0, hg2b, rfl⟩) | ⟨g0, hg3, rfl⟩
  · exact hh1 g hg1
  · have := hh2a g hg2a; omega
  · have := hh2b g0 hg2b; simp only; omega
  · have := hh3 g0 hg3; simp only; omega

theorem hourglassNet_firstMatching_min_ones {h : Nat} {h1 h2a h2b h3 : List (Nat × Nat)}
    (hh1 : IsMatchingFirstBipartite (2 * h) h1) (hh2a : InRange (2 * h) h2a)
    (hh2b : InRange (2 * h) h2b) (hh3 : IsCrossOriented h h3) (v : Nat → Bool) :
    countOnesRange 0 (2 * h) (applyCEs (hourglassNet h h1 h2a h2b h3) v) ≤
      min (countOnesRange 0 (2 * h) v) (countOnesRange (2 * h) (2 * h) v) := by
  have htail : IsCrossOriented (2 * h) (h2a ++ shiftNet (2 * h) h2b ++ shiftNet h h3) := by
    intro g hg
    simp only [shiftNet, List.mem_append, List.mem_map] at hg
    rcases hg with (hg2a | ⟨g0, hg2b, rfl⟩) | ⟨g0, hg3, rfl⟩
    · have := hh2a g hg2a; omega
    · have := hh2b g0 hg2b; simp only; omega
    · have := hh3 g0 hg3; simp only; omega
  rw [show hourglassNet h h1 h2a h2b h3 = h1 ++ (h2a ++ shiftNet (2 * h) h2b ++ shiftNet h h3) by
    simp [hourglassNet, List.append_assoc], applyCEs_append]
  exact Nat.le_trans (applyCEs_cross_left_count_le htail _) (firstMatching_min_ones hh1 v)

theorem hourglassNet_firstMatching_min_zeros {h : Nat} {h1 h2a h2b h3 : List (Nat × Nat)}
    (hh1 : IsMatchingFirstBipartite (2 * h) h1) (hh2a : InRange (2 * h) h2a)
    (hh2b : InRange (2 * h) h2b) (hh3 : IsCrossOriented h h3) (v : Nat → Bool) :
    countZerosRange (2 * h) (2 * h) (applyCEs (hourglassNet h h1 h2a h2b h3) v) ≤
      min (countZerosRange 0 (2 * h) v) (countZerosRange (2 * h) (2 * h) v) := by
  have htail : IsCrossOriented (2 * h) (h2a ++ shiftNet (2 * h) h2b ++ shiftNet h h3) := by
    intro g hg
    simp only [shiftNet, List.mem_append, List.mem_map] at hg
    rcases hg with (hg2a | ⟨g0, hg2b, rfl⟩) | ⟨g0, hg3, rfl⟩
    · have := hh2a g hg2a; omega
    · have := hh2b g0 hg2b; simp only; omega
    · have := hh3 g0 hg3; simp only; omega
  rw [show hourglassNet h h1 h2a h2b h3 = h1 ++ (h2a ++ shiftNet (2 * h) h2b ++ shiftNet h h3) by
    simp [hourglassNet, List.append_assoc], applyCEs_append]
  exact Nat.le_trans (applyCEs_cross_right_zero_count_le htail _) (firstMatching_min_zeros hh1 v)

/-- Maximum of `f 0, …, f (len - 1)` (or `0` if `len = 0`). -/
def maxRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (maxRange n f) (f n)

theorem le_maxRange {len i : Nat} (hi : i < len) (f : Nat → Nat) :
    f i ≤ maxRange len f := by
  induction len with
  | zero => omega
  | succ n ih =>
    simp only [maxRange]
    by_cases h : i = n
    · subst h; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem maxRange_le {len bound : Nat} {f : Nat → Nat} (h : ∀ i, i < len → f i ≤ bound) :
    maxRange len f ≤ bound := by
  induction len with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [maxRange]
    exact Nat.max_le.mpr ⟨ih fun i hi => h i (by omega), h n (by omega)⟩

/-- Symmetric extension of a halver stray curve `s` from `[0, h]` to all `k : Nat`. -/
def extCurve (h : Nat) (s : Nat → Nat) (k : Nat) : Nat :=
  if k ≤ h then s k else if k ≤ 2 * h then (k - h) + s (2 * h - k) else h

theorem extCurve_ones_sound {h : Nat} {s : Nat → Nat} {net : List (Nat × Nat)}
    (hrng : InRange (2 * h) net) (hs : IsStrayHalver h s s net) (v : Nat → Bool) :
    countOnesRange 0 h (applyCEs net v) ≤ extCurve h s (countOnesRange 0 (2 * h) v) := by
  let k := countOnesRange 0 (2 * h) v
  unfold extCurve
  split
  · exact (hs v k (by assumption)).1 (Nat.le_refl k)
  · rename_i hgt
    split
    · rename_i hle2
      have hzm := countOnes_add_countZeros 0 (2 * h) v
      have hzb := (hs v (2 * h - k) (by omega)).2 (by omega)
      have htot := countOnesRange_applyCEs hrng v
      have hsplit : countOnesRange 0 (2 * h) (applyCEs net v) =
          countOnesRange 0 h (applyCEs net v) + countOnesRange h h (applyCEs net v) := by
        have := countOnesRange_add 0 h h (applyCEs net v); simpa [show h + h = 2 * h by omega] using this
      have hrb := countOnes_add_countZeros h h (applyCEs net v)
      have hge : h < k := Nat.lt_of_not_ge hgt
      show countOnesRange 0 h (applyCEs net v) ≤ (k - h) + s (2 * h - k)
      omega
    · exact countOnesRange_le 0 h _

theorem extCurve_zeros_sound {h : Nat} {s : Nat → Nat} {net : List (Nat × Nat)}
    (hrng : InRange (2 * h) net) (hs : IsStrayHalver h s s net) (v : Nat → Bool) :
    countZerosRange h h (applyCEs net v) ≤ extCurve h s (countZerosRange 0 (2 * h) v) := by
  let k := countZerosRange 0 (2 * h) v
  unfold extCurve
  split
  · exact (hs v k (by assumption)).2 (Nat.le_refl k)
  · rename_i hgt
    split
    · rename_i hle2
      have hzm := countOnes_add_countZeros 0 (2 * h) v
      have hob := (hs v (2 * h - k) (by omega)).1 (by omega)
      have htot := countZerosRange_applyCEs hrng v
      have hsplit : countZerosRange 0 (2 * h) (applyCEs net v) =
          countZerosRange 0 h (applyCEs net v) + countZerosRange h h (applyCEs net v) := by
        have := countZerosRange_add 0 h h (applyCEs net v); simpa [show h + h = 2 * h by omega] using this
      have hla := countOnes_add_countZeros 0 h (applyCEs net v)
      have hge : h < k := Nat.lt_of_not_ge hgt
      show countZerosRange h h (applyCEs net v) ≤ (k - h) + s (2 * h - k)
      omega
    · exact countZerosRange_le h h _

/-- Exact unconditional integer DP stray recurrence for `HG(H₁; H₂A, H₂B; H₃)` on `4 * h` wires. -/
def hgStepBound (h : Nat) (s1 s2 s3 : Nat → Nat) (k : Nat) : Nat :=
  maxRange (min k (s1 k) + 1) fun kA =>
    let kB := k - kA
    let b0Hi := min h (min kB (extCurve h s2 kB))
    let a0Lo := kA - h
    let a0Hi := min kA (extCurve h s2 kA)
    maxRange (a0Hi + 1) fun a0 =>
      if a0Lo ≤ a0 then
        let a1 := kA - a0
        maxRange (b0Hi + 1) fun b0 =>
          a0 + min a1 (extCurve h s3 (a1 + b0))
      else 0

/-- Tighter 2-loop DP recurrence matching `hg_fast.cpp` whenever `extCurve h s3` is monotone. -/
def hgStepBoundFast (h : Nat) (s1 s2 s3 : Nat → Nat) (k : Nat) : Nat :=
  maxRange (min k (s1 k) + 1) fun kA =>
    let kB := k - kA
    let b0Hi := min h (min kB (extCurve h s2 kB))
    let a0Lo := kA - h
    let a0Hi := min kA (extCurve h s2 kA)
    maxRange (a0Hi + 1) fun a0 =>
      if a0Lo ≤ a0 then
        let a1 := kA - a0
        a0 + min a1 (extCurve h s3 (a1 + b0Hi))
      else 0

theorem hgStepBound_le_fast (h : Nat) (s1 s2 s3 : Nat → Nat)
    (hmono : ∀ x y, x ≤ y → extCurve h s3 x ≤ extCurve h s3 y) (k : Nat) :
    hgStepBound h s1 s2 s3 k ≤ hgStepBoundFast h s1 s2 s3 k := by
  refine maxRange_le fun kA hkA => Nat.le_trans ?_ (le_maxRange hkA _)
  refine maxRange_le fun a0 ha0 => Nat.le_trans ?_ (le_maxRange ha0 _)
  split
  · refine maxRange_le fun b0 hb0 => ?_
    have hle := hmono (kA - a0 + b0) (kA - a0 + min h (min (k - kA) (extCurve h s2 (k - kA)))) (by omega)
    exact Nat.add_le_add_left (Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hle⟩) a0
  · exact Nat.le_refl 0

/-- **Theorem 3a (Post-Hourglass Integer DP Recurrence Soundness):**
    If `s1, s2, s3` are symmetric stray bounds for cross-oriented `H₁` (on `4 * h`) and `H₃`
    (on `2 * h`), and in-range `H₂A, H₂B` (on `2 * h`), then `HG(H₁; H₂A, H₂B; H₃)` obeys the
    symmetric stray bound `hgStepBound h s1 s2 s3` (assuming monotonicity of `s1` and `s2`). -/
theorem hourglass_stray_dp_sound {h : Nat} {s1 s2 s3 : Nat → Nat}
    (hs2_ext_mono : ∀ x y, x ≤ y → extCurve h s2 x ≤ extCurve h s2 y)
    {h1 h2a h2b h3 : List (Nat × Nat)}
    (hh1_r : InRange (4 * h) h1) (hh2a_r : InRange (2 * h) h2a)
    (hh2b_r : InRange (2 * h) h2b) (hh3_c : IsCrossOriented h h3)
    (hs1 : IsStrayHalver (2 * h) s1 s1 h1) (hs2a : IsStrayHalver h s2 s2 h2a)
    (hs2b : IsStrayHalver h s2 s2 h2b) (hs3 : IsStrayHalver h s3 s3 h3) :
    IsStrayHalver (2 * h) (hgStepBound h s1 s2 s3) (hgStepBound h s1 s2 s3)
      (hourglassNet h h1 h2a h2b h3) := by
  have hh3_r : InRange (2 * h) h3 := isCrossOriented_inRange hh3_c
  intro v k hk
  simp only [hourglassNet, applyCEs_append]
  let u := applyCEs h1 v
  let w1 := applyCEs h2a u
  let w2 := applyCEs (shiftNet (2 * h) h2b) w1
  let y := applyCEs (shiftNet h h3) w2
  constructor
  · intro hvk
    have hu_tot : countOnesRange 0 (4 * h) u = countOnesRange 0 (4 * h) v :=
      countOnesRange_applyCEs hh1_r v
    have hu_sum : countOnesRange 0 (2 * h) u + countOnesRange (2 * h) (2 * h) u =
        countOnesRange 0 (4 * h) v := by
      have hs := countOnesRange_add 0 (2 * h) (2 * h) u
      rw [show 2 * h + 2 * h = 4 * h by omega, Nat.zero_add] at hs
      rw [← hs, hu_tot]
    let kA := countOnesRange 0 (2 * h) u
    let kB := countOnesRange (2 * h) (2 * h) u
    have hkA_def : kA = countOnesRange 0 (2 * h) u := rfl
    have hkB_def : kB = countOnesRange (2 * h) (2 * h) u := rfl
    have hvk' : countOnesRange 0 (4 * h) v ≤ k := by simpa [show 2 * (2 * h) = 4 * h by omega] using hvk
    have hkA_le : kA ≤ min k (s1 k) :=
      Nat.le_min.mpr ⟨by omega, (hs1 v k hk).1 hvk⟩
    have hw2_A : ∀ i, i < 2 * h → w2 i = w1 i := fun i hi =>
      applyCEs_outside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g0, _, rfl⟩; simp; omega) w1
    have hw1_B : ∀ i, i < 2 * h → w1 (2 * h + i) = u (2 * h + i) := fun i hi =>
      applyCEs_outside (fun g hg => by have := hh2a_r g hg; omega) u
    have hw2_A_tot : countOnesRange 0 (2 * h) w2 = kA := by
      rw [countOnesRange_congr (fun i hi => by simpa using hw2_A i hi)]
      exact countOnesRange_applyCEs hh2a_r u
    rw [show 2 * h = h + h by omega, countOnesRange_add, Nat.zero_add] at hw2_A_tot
    let a0 := countOnesRange 0 h w2
    let a1 := countOnesRange h h w2
    have ha_sum : a0 + a1 = kA := hw2_A_tot
    have ha0_eq : a0 = countOnesRange 0 h w1 :=
      countOnesRange_congr fun i hi => by simpa using hw2_A i (by omega)
    have ha0_hi : a0 ≤ min kA (extCurve h s2 kA) :=
      Nat.le_min.mpr ⟨by omega, by rw [ha0_eq]; exact extCurve_ones_sound hh2a_r hs2a u⟩
    have ha0_lo : kA - h ≤ a0 := by
      have := countOnesRange_le h h w2; omega
    let b0 := countOnesRange (2 * h) h w2
    have hb0_eq : b0 = countOnesRange 0 h (applyCEs h2b (fun i => u (i + 2 * h))) := by
      apply sumFin_congr
      intro i hi
      simp only [Nat.zero_add, w2, show 2 * h + i = i + 2 * h by omega, applyCEs_shift]
      have hcc := applyCEs_congr_on (lo := 0) (len := 2 * h) (net := h2b)
        (u := fun j => w1 (j + 2 * h)) (v := fun j => u (j + 2 * h))
        (fun g hg => by have := hh2b_r g hg; omega)
        (fun w _ hw => by rw [show w + 2 * h = 2 * h + w by omega]; exact hw1_B w (by omega))
        i (Nat.zero_le _) (by omega)
      rw [hcc]
    have hb0_hi : b0 ≤ min h (min (k - kA) (extCurve h s2 (k - kA))) := by
      have huB : countOnesRange 0 (2 * h) (fun i => u (i + 2 * h)) = kB :=
        sumFin_congr fun i _ => by simp only [Nat.zero_add, show i + 2 * h = 2 * h + i by omega]
      have h1 : b0 ≤ h := countOnesRange_le (2 * h) h w2
      have h3 : b0 ≤ kB := by
        have htotb := countOnesRange_applyCEs hh2b_r (fun i => u (i + 2 * h))
        rw [huB] at htotb
        have hsb := countOnesRange_add 0 h h (applyCEs h2b (fun i => u (i + 2 * h)))
        rw [show h + h = 2 * h by omega, Nat.zero_add] at hsb
        omega
      have h4 : b0 ≤ extCurve h s2 (k - kA) := by
        rw [hb0_eq]
        refine Nat.le_trans (extCurve_ones_sound hh2b_r hs2b _) ?_
        rw [huB]; exact hs2_ext_mono kB (k - kA) (by omega)
      exact Nat.le_min.mpr ⟨h1, Nat.le_min.mpr ⟨by omega, h4⟩⟩
    have hy_A0 : countOnesRange 0 h y = a0 :=
      countOnesRange_applyCEs_outside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g0, _, rfl⟩; simp) w2
    have hy_A1_eq : countOnesRange h h y = countOnesRange 0 h (applyCEs h3 (fun i => w2 (i + h))) :=
      sumFin_congr fun i _ => by
        simp only [Nat.zero_add, y, show h + i = i + h by omega, applyCEs_shift]
    have hy_A1_le1 : countOnesRange h h y ≤ a1 := by
      rw [hy_A1_eq]
      refine Nat.le_trans (applyCEs_cross_left_count_le hh3_c _) ?_
      exact Nat.le_of_eq (sumFin_congr fun i _ => by simp only [Nat.zero_add, show i + h = h + i by omega])
    have hy_A1_le2 : countOnesRange h h y ≤ extCurve h s3 (a1 + b0) := by
      rw [hy_A1_eq]
      have hsum : countOnesRange 0 (2 * h) (fun i => w2 (i + h)) = a1 + b0 := by
        have hss := countOnesRange_add 0 h h (fun i => w2 (i + h))
        rw [show h + h = 2 * h by omega, Nat.zero_add] at hss
        rw [hss]
        have p1 : countOnesRange 0 h (fun i => w2 (i + h)) = a1 :=
          sumFin_congr fun i _ => by simp only [Nat.zero_add, show i + h = h + i by omega]
        have p2 : countOnesRange h h (fun i => w2 (i + h)) = b0 :=
          sumFin_congr fun i _ => by simp only [show h + i + h = 2 * h + i by omega]
        omega
      rw [← hsum]
      exact extCurve_ones_sound hh3_r hs3 _
    have hsplit : countOnesRange 0 (2 * h) y = countOnesRange 0 h y + countOnesRange h h y := by
      have hs := countOnesRange_add 0 h h y
      simpa [show h + h = 2 * h by omega] using hs
    have hgoal_le : countOnesRange 0 (2 * h) y ≤ a0 + min (kA - a0) (extCurve h s3 (kA - a0 + b0)) := by
      rw [hsplit, hy_A0]
      have ha1_eq : a1 = kA - a0 := by omega
      rw [ha1_eq] at hy_A1_le1 hy_A1_le2
      exact Nat.add_le_add_left (Nat.le_min.mpr ⟨hy_A1_le1, hy_A1_le2⟩) a0
    refine Nat.le_trans hgoal_le ?_
    refine Nat.le_trans (le_maxRange (by omega : b0 < min h (min (k - kA) (extCurve h s2 (k - kA))) + 1)
      (fun b => a0 + min (kA - a0) (extCurve h s3 (kA - a0 + b)))) ?_
    refine Nat.le_trans ?_ (le_maxRange (by omega : kA < min k (s1 k) + 1) _)
    have hinner := le_maxRange (by omega : a0 < min kA (extCurve h s2 kA) + 1)
      (fun a => if kA - h ≤ a then
        maxRange (min h (min (k - kA) (extCurve h s2 (k - kA))) + 1)
          (fun b => a + min (kA - a) (extCurve h s3 (kA - a + b))) else 0)
    simpa [ha0_lo] using hinner
  · intro hvk
    have hu_tot : countZerosRange 0 (4 * h) u = countZerosRange 0 (4 * h) v :=
      countZerosRange_applyCEs hh1_r v
    have hu_sum : countZerosRange 0 (2 * h) u + countZerosRange (2 * h) (2 * h) u =
        countZerosRange 0 (4 * h) v := by
      have hs := countZerosRange_add 0 (2 * h) (2 * h) u
      rw [show 2 * h + 2 * h = 4 * h by omega, Nat.zero_add] at hs
      rw [← hs, hu_tot]
    let kA := countZerosRange 0 (2 * h) u
    let kB := countZerosRange (2 * h) (2 * h) u
    have hkA_def : kA = countZerosRange 0 (2 * h) u := rfl
    have hkB_def : kB = countZerosRange (2 * h) (2 * h) u := rfl
    have hvk' : countZerosRange 0 (4 * h) v ≤ k := by simpa [show 2 * (2 * h) = 4 * h by omega] using hvk
    have hkB_le : kB ≤ min k (s1 k) :=
      Nat.le_min.mpr ⟨by omega, (hs1 v k hk).2 hvk⟩
    have hw2_A : ∀ i, i < 2 * h → w2 i = w1 i := fun i hi =>
      applyCEs_outside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g0, _, rfl⟩; simp; omega) w1
    have hw1_B : ∀ i, i < 2 * h → w1 (2 * h + i) = u (2 * h + i) := fun i hi =>
      applyCEs_outside (fun g hg => by have := hh2a_r g hg; omega) u
    have hw2_B_tot : countZerosRange (2 * h) (2 * h) w2 = kB := by
      rw [countZerosRange_applyCEs_inside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g0, hg0, rfl⟩; have := hh2b_r g0 hg0; simp; omega)]
      exact countZerosRange_congr fun i hi => hw1_B i hi
    have hw2_B_sum : countZerosRange (2 * h) h w2 + countZerosRange (3 * h) h w2 = kB := by
      have hs := countZerosRange_add (2 * h) h h w2
      rw [show h + h = 2 * h by omega, show 2 * h + h = 3 * h by omega] at hs
      rw [← hs, hw2_B_tot]
    let b0 := countZerosRange (2 * h) h w2
    let b1 := countZerosRange (3 * h) h w2
    have hb1_eq : b1 = countZerosRange h h (applyCEs h2b (fun i => u (i + 2 * h))) := by
      apply sumFin_congr
      intro i hi
      simp only [w2, show 3 * h + i = (h + i) + 2 * h by omega, applyCEs_shift]
      have hcc := applyCEs_congr_on (lo := 0) (len := 2 * h) (net := h2b)
        (u := fun j => w1 (j + 2 * h)) (v := fun j => u (j + 2 * h))
        (fun g hg => by have := hh2b_r g hg; omega)
        (fun w _ hw => by rw [show w + 2 * h = 2 * h + w by omega]; exact hw1_B w (by omega))
        (h + i) (by omega) (by omega)
      rw [hcc]
    have huB : countZerosRange 0 (2 * h) (fun i => u (i + 2 * h)) = kB :=
      sumFin_congr fun i _ => by simp only [Nat.zero_add, show i + 2 * h = 2 * h + i by omega]
    have hb1_hi : b1 ≤ min kB (extCurve h s2 kB) :=
      Nat.le_min.mpr ⟨by omega, by rw [hb1_eq, ← huB]; exact extCurve_zeros_sound hh2b_r hs2b _⟩
    have hb1_lo : kB - h ≤ b1 := by
      have := countZerosRange_le (2 * h) h w2; omega
    let a1 := countZerosRange h h w2
    have ha1_eq : a1 = countZerosRange h h w1 :=
      countZerosRange_congr fun i hi => by simpa using hw2_A (h + i) (by omega)
    have ha1_hi : a1 ≤ min h (min (k - kB) (extCurve h s2 (k - kB))) := by
      have h1 : a1 ≤ h := countZerosRange_le h h w2
      have h3 : a1 ≤ kA := by
        have htota : countZerosRange 0 (2 * h) w1 = kA := countZerosRange_applyCEs hh2a_r u
        have hsa : countZerosRange 0 (2 * h) w1 = countZerosRange 0 h w1 + countZerosRange h h w1 := by
          have := countZerosRange_add 0 h h w1; simpa [show h + h = 2 * h by omega] using this
        omega
      have h4 : a1 ≤ extCurve h s2 (k - kB) := by
        rw [ha1_eq]
        exact Nat.le_trans (extCurve_zeros_sound hh2a_r hs2a u) (hs2_ext_mono kA (k - kB) (by omega))
      exact Nat.le_min.mpr ⟨h1, Nat.le_min.mpr ⟨by omega, h4⟩⟩
    have hy_B1 : countZerosRange (3 * h) h y = b1 :=
      countZerosRange_applyCEs_outside (fun g hg => by
        simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g0, hg0, rfl⟩; have := hh3_r g0 hg0; simp; omega) w2
    have hy_B0_eq : countZerosRange (2 * h) h y = countZerosRange h h (applyCEs h3 (fun i => w2 (i + h))) :=
      sumFin_congr fun i _ => by simp only [y, show 2 * h + i = (h + i) + h by omega, applyCEs_shift]
    have hy_B0_le1 : countZerosRange (2 * h) h y ≤ b0 := by
      rw [hy_B0_eq]
      refine Nat.le_trans (applyCEs_cross_right_zero_count_le hh3_c _) ?_
      exact Nat.le_of_eq (sumFin_congr fun i _ => by simp only [show h + i + h = 2 * h + i by omega])
    have hy_B0_le2 : countZerosRange (2 * h) h y ≤ extCurve h s3 (b0 + a1) := by
      rw [hy_B0_eq]
      have hsum : countZerosRange 0 (2 * h) (fun i => w2 (i + h)) = b0 + a1 := by
        have hss := countZerosRange_add 0 h h (fun i => w2 (i + h))
        rw [show h + h = 2 * h by omega, Nat.zero_add] at hss
        rw [hss]
        have hxa : countZerosRange 0 h (fun i => w2 (i + h)) = a1 :=
          sumFin_congr fun i _ => by simp only [Nat.zero_add, show i + h = h + i by omega]
        have hxb : countZerosRange h h (fun i => w2 (i + h)) = b0 :=
          sumFin_congr fun i _ => by simp only [show h + i + h = 2 * h + i by omega]
        omega
      rw [← hsum]
      exact extCurve_zeros_sound hh3_r hs3 _
    have hsplit : countZerosRange (2 * h) (2 * h) y =
        countZerosRange (2 * h) h y + countZerosRange (3 * h) h y := by
      have hs := countZerosRange_add (2 * h) h h y
      simpa [show h + h = 2 * h by omega, show 2 * h + h = 3 * h by omega] using hs
    have hgoal_le : countZerosRange (2 * h) (2 * h) y ≤ b1 + min (kB - b1) (extCurve h s3 (kB - b1 + a1)) := by
      rw [hsplit, hy_B1]
      have hb0_eq' : b0 = kB - b1 := by omega
      rw [hb0_eq'] at hy_B0_le1 hy_B0_le2
      rw [Nat.add_comm]
      exact Nat.add_le_add_left (Nat.le_min.mpr ⟨hy_B0_le1, hy_B0_le2⟩) b1
    refine Nat.le_trans hgoal_le ?_
    refine Nat.le_trans (le_maxRange (by omega : a1 < min h (min (k - kB) (extCurve h s2 (k - kB))) + 1)
      (fun b => b1 + min (kB - b1) (extCurve h s3 (kB - b1 + b)))) ?_
    refine Nat.le_trans ?_ (le_maxRange (by omega : kB < min k (s1 k) + 1) _)
    have hinner := le_maxRange (by omega : b1 < min kB (extCurve h s2 kB) + 1)
      (fun a => if kB - h ≤ a then
        maxRange (min h (min (k - kB) (extCurve h s2 (k - kB))) + 1)
          (fun b => a + min (kB - a) (extCurve h s3 (kB - a + b))) else 0)
    simpa [hb1_lo] using hinner

/-! #### Concrete 32-Wire (`m = 16`), 96-CE (`D = 6`) Hourglass Halver `HG(2, 2, 4)` (`k₀ = 8 > 6`) -/

/-- Bipartite circulant network on `2 * m` wires built from cyclic shift list `shifts`. -/
def bipCircNet (m : Nat) (shifts : List Nat) : List (Nat × Nat) :=
  shifts.flatMap fun s => matchingLayer m (fun i => (i + s) % m)

def hg32H1 : List (Nat × Nat) := bipCircNet 16 [0, 10]
def hg32H2 : List (Nat × Nat) := bipCircNet 8 [0, 5]
def hg32H3 : List (Nat × Nat) := bipCircNet 8 [0, 2, 5, 7]

/-- Exact 32-wire, 96-comparator post-Hourglass halver `HG(2, 2, 4)`. -/
def hg32Net : List (Nat × Nat) := hourglassNet 8 hg32H1 hg32H2 hg32H2 hg32H3

theorem hg32Net_length : hg32Net.length = 96 := rfl

theorem hg32H1_bipartite : IsBipartiteNet 16 hg32H1 := by
  intro g hg
  simp only [hg32H1, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨s, _, i, hi, rfl⟩
  omega

theorem hg32H2_bipartite : IsBipartiteNet 8 hg32H2 := by
  intro g hg
  simp only [hg32H2, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨s, _, i, hi, rfl⟩
  omega

theorem hg32H3_bipartite : IsBipartiteNet 8 hg32H3 := by
  intro g hg
  simp only [hg32H3, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨s, _, i, hi, rfl⟩
  omega

theorem hg32H1_matchingFirst : IsMatchingFirstBipartite 16 hg32H1 :=
  ⟨hg32H1_bipartite, id, matchingLayer 16 (fun i => (i + 10) % 16), isPerm_id 16, rfl⟩

theorem hg32Net_standard : ∀ g ∈ hg32Net, g.1 < g.2 ∧ g.2 < 32 := by
  intro g hg
  simp only [hg32Net, hourglassNet, shiftNet, List.mem_append, List.mem_map] at hg
  rcases hg with ((h | h) | ⟨g0, h, rfl⟩) | ⟨g0, h, rfl⟩
  · have := hg32H1_bipartite g h; omega
  · have := hg32H2_bipartite g h; omega
  · have := hg32H2_bipartite g0 h; simp; omega
  · have := hg32H3_bipartite g0 h; simp; omega

private def pop8 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1)

private def pop16 (x : Nat) : Nat :=
  pop8 (x &&& 255) + pop8 (x >>> 8)

private def nb1Bit (i : Nat) : Nat :=
  (1 <<< i) ||| (1 <<< ((i + 10) % 16))

private def ceBit (a b x : Nat) : Nat :=
  let va := (x >>> a) &&& 1
  let vb := (x >>> b) &&& 1
  if va == 1 && vb == 0 then eagerReduce ((x ^^^ (1 <<< a)) ||| (1 <<< b)) else x

private def simGates : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (a, b) :: rest, x => simGates rest (ceBit a b x)

private def allUnder (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => if p k then allUnder k p else false

private theorem eagerReduce_eq {α : Type} (x : α) : eagerReduce x = x := rfl

private def hg32Case3Item (i j k : Nat) : Bool :=
  let maskA := eagerReduce ((1 <<< i) ||| (1 <<< j) ||| (1 <<< k))
  let nb := eagerReduce (nb1Bit i ||| nb1Bit j ||| nb1Bit k)
  let pc := pop16 nb
  if pc ≤ 5 then
    (4 ≤ pc) &&
    ((simGates hg32H2 maskA &&& 255) == 0) &&
    (pop8 (simGates hg32H2 nb &&& 255) ≤ 1) &&
    (if pc == 4 then
      allUnder 16 fun e =>
        pop8 (simGates hg32H2 (eagerReduce (nb ||| (1 <<< e))) &&& 255) ≤ 1
    else true)
  else true

private def checkHg32Case3 : Bool :=
  allUnder 16 fun i => allUnder i fun j => allUnder j fun k => hg32Case3Item i j k

private theorem checkHg32Case3_true : checkHg32Case3 = true := rfl

private theorem allUnder_true {n : Nat} {p : Nat → Bool} (h : allUnder n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; omega
  | succ k ih =>
    simp only [allUnder] at h
    split at h
    · intro i hi
      by_cases hik : i = k
      · subst hik; assumption
      · exact ih h i (by omega)
    · cases h

private theorem hg32Case3Item_true {i j k : Nat} (hi : i < 16) (hj : j < i) (hk : k < j) :
    hg32Case3Item i j k = true :=
  allUnder_true (allUnder_true (allUnder_true checkHg32Case3_true i hi) j hj) k hk

private theorem hg32Case3Item_spec {i j k : Nat} (h : hg32Case3Item i j k = true)
    (hpc5 : pop16 (nb1Bit i ||| nb1Bit j ||| nb1Bit k) ≤ 5) :
    let maskA := (1 <<< i) ||| (1 <<< j) ||| (1 <<< k)
    let nb := nb1Bit i ||| nb1Bit j ||| nb1Bit k
    4 ≤ pop16 nb ∧
    (simGates hg32H2 maskA &&& 255) = 0 ∧
    pop8 (simGates hg32H2 nb &&& 255) ≤ 1 ∧
    (pop16 nb = 4 → ∀ e, e < 16 → pop8 (simGates hg32H2 (nb ||| (1 <<< e)) &&& 255) ≤ 1) := by
  unfold hg32Case3Item at h
  rw [eagerReduce_eq, eagerReduce_eq] at h
  simp only [hpc5, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun h4 e he => ?_⟩
  have h4b := h.2
  simp only [h4, ↓reduceIte] at h4b
  have he' := allUnder_true h4b e he
  rw [eagerReduce_eq] at he'
  exact decide_eq_true_eq.mp he'

private def pack16 (f : Nat → Bool) : Nat :=
  sumFin 16 fun i => if f i then 1 <<< i else 0

private theorem bit_shift_and_one (x k : Nat) :
    ((x >>> k) &&& 1) = if x.testBit k = true then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  match (x / 2 ^ k) % 2, hlt with
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, h => omega

private theorem testBit_packAux (n : Nat) (f : Nat → Bool) (w : Nat) :
    Nat.testBit (sumFin n fun i => if f i then 1 <<< i else 0) w = (decide (w < n) && f w) := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have hlt : (sumFin k fun i => if f i then 1 <<< i else 0) < 2 ^ k := by
      clear ih w
      induction k with
      | zero => simp [sumFin]
      | succ m ihm =>
        simp only [sumFin, Nat.pow_succ]
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        cases f m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    cases hfk : f k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hwk : w = k
      · subst hwk; simp [hfk]
      · have : (w < k + 1) ↔ (w < k) := by omega
        simp [this]
    · simp only [↓reduceIte]
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hadd : Nat.testBit ((sumFin k fun i => if f i then 1 <<< i else 0) + 2 ^ k) w =
          decide (((sumFin k fun i => if f i then 1 <<< i else 0) + 2 ^ k) / 2 ^ w % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      rw [hadd]
      by_cases hwk : w = k
      · subst hwk
        rw [Nat.add_div_right _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt]
        simp [hfk]
      · by_cases hwl : w < k
        · have hdvd : 2 ^ w ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
          rcases hdvd with ⟨q, hq⟩
          have hqeven : q % 2 = 0 := by
            have : 2 ^ w * 2 ∣ 2 ^ k := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
            rcases this with ⟨q', hq'⟩
            have hpos := Nat.two_pow_pos w
            have : q = 2 * q' := Nat.eq_of_mul_eq_mul_left hpos (by rw [← hq, hq', Nat.mul_assoc])
            omega
          rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w)]
          have hmod : ((sumFin k fun i => if f i then 1 <<< i else 0) / 2 ^ w + q) % 2 =
              (sumFin k fun i => if f i then 1 <<< i else 0) / 2 ^ w % 2 := by omega
          rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq, ih]
          simp [hwl, show w < k + 1 by omega]
        · have hbig : (sumFin k fun i => if f i then 1 <<< i else 0) + 2 ^ k < 2 ^ w := by
            have : 2 ^ (k + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.pow_succ] at this; omega
          rw [Nat.div_eq_of_lt hbig]
          simp [show ¬ (w < k + 1) by omega]

private theorem testBit_pack16 (f : Nat → Bool) {w : Nat} (hw : w < 16) :
    Nat.testBit (pack16 f) w = f w := by
  simp [pack16, testBit_packAux, hw]

private theorem pack16_lt (f : Nat → Bool) : pack16 f < 2 ^ 16 := by
  unfold pack16
  have : ∀ n, (sumFin n fun i => if f i then 1 <<< i else 0) < 2 ^ n := by
    intro n
    induction n with
    | zero => simp [sumFin]
    | succ m ihm =>
      simp only [sumFin, Nat.pow_succ]
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      cases f m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  exact this 16

private theorem testBit_ceBit {a b x w : Nat} (hab : a ≠ b) :
    Nat.testBit (ceBit a b x) w = applyCE a b (Nat.testBit x) w := by
  unfold ceBit applyCE
  rw [bit_shift_and_one, bit_shift_and_one]
  cases ha : x.testBit a <;> cases hb : x.testBit b
  · by_cases h1 : w = a
    · subst h1; simp [ha]
    · by_cases h2 : w = b
      · subst h2; simp [h1, hb]
      · simp [h1, h2]
  · by_cases h1 : w = a
    · subst h1; simp [ha]
    · by_cases h2 : w = b
      · subst h2; simp [h1, hb]
      · simp [h1, h2]
  · simp only [↓reduceIte, beq_self_eq_true]
    change Nat.testBit ((x ^^^ (1 <<< a)) ||| (1 <<< b)) w = _
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h1 : w = a
    · subst h1; simp [ha, Ne.symm hab]
    · by_cases h2 : w = b
      · subst h2; simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · by_cases h1 : w = a
    · subst h1; simp [ha]
    · by_cases h2 : w = b
      · subst h2; simp [h1, hb]
      · simp [h1, h2]

private theorem testBit_simGates {gs : List (Nat × Nat)} (hne : ∀ g ∈ gs, g.1 ≠ g.2)
    (x w : Nat) : Nat.testBit (simGates gs x) w = applyCEs gs (Nat.testBit x) w := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    simp only [simGates, applyCEs]
    rw [ih (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'))]
    have hfun : Nat.testBit (ceBit g.1 g.2 x) = applyCE g.1 g.2 (Nat.testBit x) :=
      funext fun t => testBit_ceBit (hne g (List.mem_cons_self ..))
    rw [hfun]

private theorem pop8_eq_countOnes (x : Nat) :
    pop8 x = countOnesRange 0 8 (Nat.testBit x) := by
  unfold pop8 countOnesRange
  simp only [sumFin, Nat.zero_add]
  have h0 := bit_shift_and_one x 0
  rw [Nat.shiftRight_zero] at h0
  rw [h0, bit_shift_and_one x 1, bit_shift_and_one x 2, bit_shift_and_one x 3,
      bit_shift_and_one x 4, bit_shift_and_one x 5, bit_shift_and_one x 6, bit_shift_and_one x 7]

private theorem testBit_255 : ∀ i, i < 8 → (255 : Nat).testBit i = true := by decide

private theorem pop16_eq_countOnes (x : Nat) :
    pop16 x = countOnesRange 0 16 (Nat.testBit x) := by
  rw [pop16, pop8_eq_countOnes, pop8_eq_countOnes, show 16 = 8 + 8 by rfl, countOnesRange_add]
  have ha : countOnesRange 0 8 (Nat.testBit (x &&& 255)) = countOnesRange 0 8 (Nat.testBit x) :=
    countOnesRange_congr fun i hi => by simp [Nat.testBit_and, testBit_255 i hi]
  have hb : countOnesRange 0 8 (Nat.testBit (x >>> 8)) = countOnesRange 8 8 (Nat.testBit x) :=
    sumFin_congr fun i _ => by simp only [Nat.zero_add, Nat.testBit_shiftRight]
  rw [ha, hb, Nat.zero_add]

private theorem pop8_and255 (x : Nat) : pop8 (x &&& 255) = countOnesRange 0 8 (Nat.testBit x) := by
  rw [pop8_eq_countOnes]
  exact countOnesRange_congr fun i hi => by simp [Nat.testBit_and, testBit_255 i hi]

/-- Cycle expansion lemma for `hg32H1`: `countOnesRange 0 16 (applyCEs hg32H1 v) ≤ 3` whenever
    total weight is at most `8`. -/
private theorem hg32H1_stray_le_3 (v : Nat → Bool) (hv : countOnesRange 0 32 v ≤ 8) :
    countOnesRange 0 16 (applyCEs hg32H1 v) ≤ 3 := by
  let u := applyCEs hg32H1 v
  have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hg32H1_bipartite) v
  rw [show 2 * 16 = 16 + 16 by rfl, countOnesRange_add, Nat.zero_add] at htot
  have htot' : countOnesRange 0 16 u + countOnesRange 16 16 u = countOnesRange 0 32 v := htot
  have h0 : ∀ i, i < 16 → u i = true → u (16 + i) = true := fun i hi ht =>
    bip_left_true_forces_right hg32H1_bipartite
      (by simp only [hg32H1, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨0, by simp, i, hi, by simp [Nat.mod_eq_of_lt hi]⟩) v ht
  have h10 : ∀ i, i < 16 → u i = true → u (16 + (i + 10) % 16) = true := fun i hi ht =>
    bip_left_true_forces_right hg32H1_bipartite
      (by simp only [hg32H1, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨10, by simp, i, hi, rfl⟩) v ht
  have hle : countOnesRange 0 16 u ≤ countOnesRange 16 16 u :=
    sumFin_le fun i hi => by
      simp only [Nat.zero_add]
      cases hui : u i
      · exact Nat.zero_le _
      · simp [h0 i hi hui]
  by_cases hc : countOnesRange 0 16 u ≤ 3
  · exact hc
  · have hc4 : countOnesRange 0 16 u = 4 := by omega
    by_cases hstep : ∃ i, i < 16 ∧ u i = true ∧ u ((i + 10) % 16) = false
    · rcases hstep with ⟨i, hi, hui, huf⟩
      have hj : (i + 10) % 16 < 16 := Nat.mod_lt _ (by omega)
      have hlt : countOnesRange 0 16 u < countOnesRange 16 16 u :=
        sumFin_lt_of_le_of_lt hj
          (fun t ht => by
            simp only [Nat.zero_add]
            cases hut : u t
            · exact Nat.zero_le _
            · simp [h0 t ht hut])
          (by simp [huf, h10 i hi hui])
      omega
    · rcases exists_of_sumFin_indicator_pos (by omega : 0 < countOnesRange 0 16 u) with ⟨i0, hi0, hui0⟩
      simp only [Nat.zero_add] at hui0
      have hclosed : ∀ t, u ((i0 + 10 * t) % 16) = true := by
        intro t
        induction t with
        | zero => simpa [Nat.mod_eq_of_lt hi0] using hui0
        | succ t iht =>
          have hidx : (i0 + 10 * t) % 16 < 16 := Nat.mod_lt _ (by omega)
          have htr : u (((i0 + 10 * t) % 16 + 10) % 16) = true := by
            cases h : u (((i0 + 10 * t) % 16 + 10) % 16)
            · exact absurd ⟨_, hidx, iht, h⟩ hstep
            · rfl
          rwa [Nat.mod_add_mod, show i0 + 10 * t + 10 = i0 + 10 * (t + 1) by omega] at htr
      have hpar : ∀ q, q < 8 → u (i0 % 2 + 2 * q) = true := by
        intro q hq
        have ⟨t, ht⟩ : ∃ t, (i0 + 10 * t) % 16 = i0 % 2 + 2 * q := by
          refine ⟨(5 * (q + 8 - i0 / 2)) % 8, ?_⟩
          have : i0 = 2 * (i0 / 2) + i0 % 2 := (Nat.div_add_mod i0 2).symm
          have hlt2 : i0 % 2 < 2 := Nat.mod_lt i0 (by omega)
          have hq8 : i0 / 2 < 8 := by omega
          omega
        rw [← ht]; exact hclosed t
      have hge8 : 8 ≤ countOnesRange 0 16 u := by
        have h8 : sumFin 8 (fun q => if u (i0 % 2 + 2 * q) = true then 1 else 0) = 8 := by
          rw [sumFin_congr (g := fun _ => 1) fun q hq => by simp [hpar q hq], sumFin_const, Nat.mul_one]
        rw [← h8]
        calc
          sumFin 8 (fun q => if u (i0 % 2 + 2 * q) = true then 1 else 0)
              ≤ sumFin 8 (fun q => (if u (2 * q) = true then 1 else 0) +
                  (if u (2 * q + 1) = true then 1 else 0)) :=
                sumFin_le fun q _ => by
                  have hlt2 : i0 % 2 < 2 := Nat.mod_lt i0 (by omega)
                  by_cases hp : i0 % 2 = 0
                  · rw [hp, Nat.zero_add]; exact Nat.le_add_right _ _
                  · rw [show i0 % 2 + 2 * q = 2 * q + 1 by omega]; exact Nat.le_add_left _ _
          _ = countOnesRange 0 16 u := by
                have hdouble : ∀ k, sumFin k (fun q => (if u (2 * q) = true then 1 else 0) +
                    (if u (2 * q + 1) = true then 1 else 0)) = countOnesRange 0 (2 * k) u := by
                  intro k
                  induction k with
                  | zero => rfl
                  | succ k ihk =>
                    rw [sumFin, ihk, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
                    simp only [countOnesRange, sumFin, Nat.zero_add, Nat.add_assoc]
                exact hdouble 8
      omega

/-- Cycle expansion lemma for `hg32H2` (`C₁₆` on `8 + 8`): nonempty proper left output forces
    strictly more ones on the right half. -/
private theorem hg32H2_cycle_gap (z : Nat → Bool) :
    let a := countOnesRange 0 8 (applyCEs hg32H2 z)
    let b := countOnesRange 8 8 (applyCEs hg32H2 z)
    a = 0 ∨ a = 8 ∨ a + 1 ≤ b := by
  let y := applyCEs hg32H2 z
  have h0 : ∀ i, i < 8 → y i = true → y (8 + i) = true := fun i hi ht =>
    bip_left_true_forces_right hg32H2_bipartite
      (by simp only [hg32H2, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨0, by simp, i, hi, by simp [Nat.mod_eq_of_lt hi]⟩) z ht
  have h5 : ∀ i, i < 8 → y i = true → y (8 + (i + 5) % 8) = true := fun i hi ht =>
    bip_left_true_forces_right hg32H2_bipartite
      (by simp only [hg32H2, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨5, by simp, i, hi, rfl⟩) z ht
  by_cases ha0 : countOnesRange 0 8 y = 0
  · exact Or.inl ha0
  · by_cases ha8 : countOnesRange 0 8 y = 8
    · exact Or.inr (Or.inl ha8)
    · right; right
      by_cases hstep : ∃ i, i < 8 ∧ y i = true ∧ y ((i + 5) % 8) = false
      · rcases hstep with ⟨i, hi, hyi, hyf⟩
        exact sumFin_lt_of_le_of_lt (Nat.mod_lt _ (by omega : 0 < 8))
          (fun t ht => by
            cases hyt : y t
            · simp only [Nat.zero_add]; change (if y t = true then 1 else 0) ≤ _; rw [hyt]; exact Nat.zero_le _
            · simp only [Nat.zero_add]; change (if y t = true then 1 else 0) ≤ (if y (8 + t) = true then 1 else 0); rw [hyt, h0 t ht hyt]; exact Nat.le_refl _)
          (by simp only [Nat.zero_add]; change (if y _ = true then 1 else 0) < (if y _ = true then 1 else 0); rw [hyf, h5 i hi hyi]; decide)
      · rcases exists_of_sumFin_indicator_pos (by omega : 0 < countOnesRange 0 8 y) with ⟨i0, hi0, hyi0⟩
        simp only [Nat.zero_add] at hyi0
        have hclosed : ∀ t, y ((i0 + 5 * t) % 8) = true := by
          intro t
          induction t with
          | zero => simpa [Nat.mod_eq_of_lt hi0] using hyi0
          | succ t iht =>
            have htr : y (((i0 + 5 * t) % 8 + 5) % 8) = true := by
              cases h : y (((i0 + 5 * t) % 8 + 5) % 8)
              · exact absurd ⟨_, Nat.mod_lt _ (by omega), iht, h⟩ hstep
              · rfl
            rwa [Nat.mod_add_mod, show i0 + 5 * t + 5 = i0 + 5 * (t + 1) by omega] at htr
        have hall : ∀ q, q < 8 → y q = true := by
          intro q hq
          have ⟨t, ht⟩ : ∃ t, (i0 + 5 * t) % 8 = q := ⟨(5 * (q + 8 - i0)) % 8, by omega⟩
          rw [← ht]; exact hclosed t
        have : countOnesRange 0 8 y = 8 := by
          unfold countOnesRange
          rw [sumFin_congr (g := fun _ => 1) fun q hq => by simp [hall q hq], sumFin_const, Nat.mul_one]
        omega

/-- Degree-4 zero-stray property of `hg32H3` for weight `≤ 4`. -/
private theorem hg32H3_zero_stray_4 (z : Nat → Bool) (hz : countOnesRange 0 16 z ≤ 4) :
    countOnesRange 0 8 (applyCEs hg32H3 z) = 0 :=
  Classical.byContradiction fun hne => by
  rcases exists_of_sumFin_indicator_pos (by omega : 0 < countOnesRange 0 8 (applyCEs hg32H3 z)) with
    ⟨i, hi, hit⟩
  have hnbr : ∀ s ∈ ([0, 2, 5, 7] : List Nat), applyCEs hg32H3 z (8 + (i + s) % 8) = true := by
    intro s hs
    exact bip_left_true_forces_right hg32H3_bipartite
      (by simp only [hg32H3, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨s, hs, i, hi, by rfl⟩) z (by simpa [Nat.zero_add] using hit)
  let y := applyCEs hg32H3 z
  let b0 := (i + 0) % 8
  let b1 := (i + 2) % 8
  let b2 := (i + 5) % 8
  let b3 := (i + 7) % 8
  have h4 : ∀ i, i < 8 →
      sumFin 8 (fun j => if j = (i + 0) % 8 ∨ j = (i + 2) % 8 ∨ j = (i + 5) % 8 ∨ j = (i + 7) % 8 then 1 else 0) = 4 := by
    decide
  have hr : 4 ≤ countOnesRange 8 8 y := by
    rw [← h4 i hi]
    refine sumFin_le fun j _ => ?_
    split
    · rename_i hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · change 1 ≤ if applyCEs hg32H3 z (8 + (i + 0) % 8) = true then 1 else 0; rw [hnbr 0 (by simp)]; exact Nat.le_refl 1
      · change 1 ≤ if applyCEs hg32H3 z (8 + (i + 2) % 8) = true then 1 else 0; rw [hnbr 2 (by simp)]; exact Nat.le_refl 1
      · change 1 ≤ if applyCEs hg32H3 z (8 + (i + 5) % 8) = true then 1 else 0; rw [hnbr 5 (by simp)]; exact Nat.le_refl 1
      · change 1 ≤ if applyCEs hg32H3 z (8 + (i + 7) % 8) = true then 1 else 0; rw [hnbr 7 (by simp)]; exact Nat.le_refl 1
    · exact Nat.zero_le _
  have htot : countOnesRange 0 16 y = countOnesRange 0 16 z :=
    countOnesRange_applyCEs (isBipartiteNet_inRange hg32H3_bipartite) z
  have hsplit : countOnesRange 0 16 y = countOnesRange 0 8 y + countOnesRange 8 8 y :=
    countOnesRange_add 0 8 8 y
  have hpos : 0 < countOnesRange 0 8 y := Nat.pos_of_ne_zero hne
  omega

/-- Extract the 3 strictly decreasing set bit positions from a Boolean predicate of weight 3. -/
private theorem exists_three_of_count3 (n : Nat) (p : Nat → Bool)
    (h : sumFin n (fun i => if p i then 1 else 0) = 3) :
    ∃ i j k, k < j ∧ j < i ∧ i < n ∧ ∀ t, t < n → (p t = true ↔ t = i ∨ t = j ∨ t = k) := by
  have h1 : ∀ n (p : Nat → Bool), sumFin n (fun i => if p i then 1 else 0) = 1 →
      ∃ k, k < n ∧ ∀ t, t < n → (p t = true ↔ t = k) := by
    intro n p hp
    rcases exists_of_sumFin_indicator_pos (by omega : 0 < sumFin n (fun i => if p i then 1 else 0)) with
      ⟨k, hk, hpk⟩
    refine ⟨k, hk, fun t ht => ⟨fun hpt => Classical.byContradiction fun hne => by
      have hu := sumFin_update hk 0 (fun i => if p i then 1 else 0)
      have hpos := sumFin_le_of_eq_zero_outside ht (fun i => if i = k then 0 else if p i then 1 else 0)
      simp [hne, hpt, hpk] at hu hpos
      omega, fun htk => htk ▸ hpk⟩⟩
  have hpop : ∀ m n (p : Nat → Bool), sumFin n (fun i => if p i then 1 else 0) = m + 1 →
      ∃ hi, hi < n ∧ p hi = true ∧ (∀ t, hi < t → t < n → p t = false) ∧
        sumFin hi (fun i => if p i then 1 else 0) = m := by
    intro m n
    induction n with
    | zero => intro _ h; simp [sumFin] at h
    | succ n ihn =>
      intro p hp
      simp only [sumFin] at hp
      cases hpn : p n
      · simp only [hpn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp
        rcases ihn p hp with ⟨hi, hlt, hphi, htop, hsum⟩
        refine ⟨hi, by omega, hphi, fun t ht1 ht2 => ?_, hsum⟩
        by_cases htn : t = n
        · exact htn ▸ hpn
        · exact htop t ht1 (by omega)
      · simp only [hpn, ↓reduceIte] at hp
        exact ⟨n, by omega, hpn, fun _ ht1 ht2 => by omega, by omega⟩
  rcases hpop 2 n p h with ⟨i, hi, hpi, hti, hsumi⟩
  rcases hpop 1 i p hsumi with ⟨j, hj, hpj, htj, hsumj⟩
  rcases h1 j p hsumj with ⟨k0, hk, htk⟩
  refine ⟨i, j, k0, hk, hj, hi, fun t ht => ?_⟩
  constructor
  · intro hpt
    by_cases h1 : t = i
    · exact Or.inl h1
    · by_cases h2 : i < t
      · exact absurd hpt (by simp [hti t h2 ht])
      · by_cases h3 : t = j
        · exact Or.inr (Or.inl h3)
        · by_cases h4 : j < t
          · exact absurd hpt (by simp [htj t h4 (by omega)])
          · exact Or.inr (Or.inr ((htk t (by omega)).mp hpt))
  · rintro (rfl | rfl | rfl)
    · exact hpi
    · exact hpj
    · exact (htk t hk).mpr rfl

private theorem hg32Net_eq :
    hg32Net = ((hg32H1 ++ hg32H2) ++ shiftNet 16 hg32H2) ++ shiftNet 8 hg32H3 := rfl

set_option maxHeartbeats 800000 in
private theorem hg32Net_zero_stray_8_left (v : Nat → Bool) (hv : countOnesRange 0 32 v ≤ 8) :
    countOnesRange 0 16 (applyCEs hg32Net v) = 0 := by
  rw [hg32Net_eq,
      applyCEs_append ((hg32H1 ++ hg32H2) ++ shiftNet 16 hg32H2) (shiftNet 8 hg32H3) v,
      applyCEs_append (hg32H1 ++ hg32H2) (shiftNet 16 hg32H2) v,
      applyCEs_append hg32H1 hg32H2 v]
  let u := applyCEs hg32H1 v
  let w1 := applyCEs hg32H2 u
  let w2 := applyCEs (shiftNet 16 hg32H2) w1
  let y := applyCEs (shiftNet 8 hg32H3) w2
  have hu_tot : countOnesRange 0 16 u + countOnesRange 16 16 u ≤ 8 := by
    have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hg32H1_bipartite) v
    have hsp : countOnesRange 0 32 u = countOnesRange 0 16 u + countOnesRange 16 16 u :=
      countOnesRange_add 0 16 16 u
    rw [← hsp]
    exact Nat.le_trans (Nat.le_of_eq htot) hv
  let kA := countOnesRange 0 16 u
  let kB := countOnesRange 16 16 u
  have hkA3 : kA ≤ 3 := hg32H1_stray_le_3 v hv
  have hw2_A : ∀ i, i < 16 → w2 i = w1 i := fun i hi =>
    applyCEs_outside (fun g hg => by
      simp only [shiftNet, List.mem_map] at hg
      rcases hg with ⟨g0, _, rfl⟩; simp; omega) w1
  have hw1_B : ∀ i, i < 16 → w1 (16 + i) = u (16 + i) := fun i hi =>
    applyCEs_outside (fun g hg => by have := hg32H2_bipartite g hg; omega) u
  have hw1_tot : countOnesRange 0 8 w1 + countOnesRange 8 8 w1 = kA := by
    rw [← countOnesRange_add]
    exact countOnesRange_applyCEs (isBipartiteNet_inRange hg32H2_bipartite) u
  let uB : Nat → Bool := fun i => u (16 + i)
  have hw2_B_eq : ∀ i, i < 16 → w2 (16 + i) = applyCEs hg32H2 uB i := by
    intro i hi
    simp only [w2, show 16 + i = i + 16 by omega, applyCEs_shift]
    exact applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H2_bipartite g hg; omega)
      (fun t _ ht => by dsimp only [uB]; rw [show t + 16 = 16 + t by omega]; exact hw1_B t (by omega)) i (Nat.zero_le _) hi
  have huB_cnt : countOnesRange 0 16 uB = kB := sumFin_congr fun i _ => by simp [uB]
  have hw2B_tot : countOnesRange 0 8 (applyCEs hg32H2 uB) +
      countOnesRange 8 8 (applyCEs hg32H2 uB) = kB := by
    rw [← countOnesRange_add, ← huB_cnt]
    exact countOnesRange_applyCEs (isBipartiteNet_inRange hg32H2_bipartite) uB
  suffices hgoal : countOnesRange 0 8 w1 = 0 ∧
      countOnesRange 8 8 w1 + countOnesRange 0 8 (applyCEs hg32H2 uB) ≤ 4 by
    have hy0 : countOnesRange 0 8 y = 0 := by
      rw [countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg
            rcases hg with ⟨g0, _, rfl⟩; simp),
          countOnesRange_congr fun i hi => by simpa using hw2_A i (by omega)]
      exact hgoal.1
    have hy1 : countOnesRange 8 8 y = 0 := by
      have heq : countOnesRange 8 8 y = countOnesRange 0 8 (applyCEs hg32H3 (fun i => w2 (i + 8))) :=
        sumFin_congr fun i _ => by simp [y, Nat.add_comm, applyCEs_shift]
      rw [heq]
      apply hg32H3_zero_stray_4
      rw [show 16 = 8 + 8 by rfl, countOnesRange_add, Nat.zero_add]
      have ha : countOnesRange 0 8 (fun i => w2 (i + 8)) = countOnesRange 8 8 w1 :=
        sumFin_congr fun i hi => by simp only [Nat.zero_add, Nat.add_comm 8 i, hw2_A (i + 8) (by omega)]
      have hb : countOnesRange 8 8 (fun i => w2 (i + 8)) = countOnesRange 0 8 (applyCEs hg32H2 uB) :=
        sumFin_congr fun i hi => by
          have h := hw2_B_eq i (by omega)
          simp only [Nat.zero_add, show 8 + i + 8 = 16 + i by omega, h]
      omega
    rw [show 16 = 8 + 8 by rfl, countOnesRange_add, hy0, hy1]
  have hgapA : countOnesRange 0 8 w1 = 0 ∨ countOnesRange 0 8 w1 = 8 ∨
      countOnesRange 0 8 w1 + 1 ≤ countOnesRange 8 8 w1 := hg32H2_cycle_gap u
  have hgapB := hg32H2_cycle_gap uB
  dsimp only at hgapB
  by_cases hkA2 : kA ≤ 2
  · have hne8 : countOnesRange 0 8 (applyCEs hg32H2 uB) ≠ 8 := by
      intro h8
      have h0 : applyCEs hg32H2 uB 0 = true := by
        cases hf : applyCEs hg32H2 uB 0
        · exfalso
          have hlt := sumFin_lt_of_le_of_lt (n := 8) (j := 0)
            (f := fun i => if applyCEs hg32H2 uB (0 + i) then 1 else 0) (g := fun _ => 1)
            (by omega) (fun i _ => by simp only [Nat.zero_add]; cases applyCEs hg32H2 uB i <;> decide) (by simp [hf])
          rw [sumFin_const, Nat.mul_one] at hlt; unfold countOnesRange at h8; omega
        · rfl
      have h8r : applyCEs hg32H2 uB (8 + 0) = true :=
        bip_left_true_forces_right hg32H2_bipartite
          (by simp only [hg32H2, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
              exact ⟨0, by simp, 0, by omega, by simp⟩) uB h0
      have hge1 := sumFin_le_of_eq_zero_outside (n := 8) (k := 0) (by omega)
        (fun i => if applyCEs hg32H2 uB (8 + i) then 1 else 0)
      simp only [h8r, ↓reduceIte] at hge1; unfold countOnesRange at h8 hw2B_tot; omega
    omega
  · have hkAeq : kA = 3 := by omega
    rcases exists_three_of_count3 16 u (by simpa [kA, countOnesRange] using hkAeq) with
      ⟨i, j, k, hkj, hji, hi16, hiff⟩
    have hchk := hg32Case3Item_true hi16 hji hkj
    let maskA := (1 <<< i) ||| (1 <<< j) ||| (1 <<< k)
    let nb := nb1Bit i ||| nb1Bit j ||| nb1Bit k
    have hmaskA : pack16 u = maskA := by
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < 16
      · rw [testBit_pack16 u ht]
        simp only [maskA, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        apply Bool.eq_iff_iff.mpr
        rw [hiff t ht]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
               fun h => by rcases h with (h | h) | h <;> simp [h]⟩
      · have h1 : (pack16 u).testBit t = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack16_lt u) (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2 : maskA.testBit t = false := by
          simp only [maskA, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          simp [show i ≠ t by omega, show j ≠ t by omega, show k ≠ t by omega]
        rw [h1, h2]
    have hnb_sub : ∀ t, t < 16 → nb.testBit t = true → uB t = true := by
      intro t ht hnt
      have hforce : ∀ x, x < 16 → u x = true → (nb1Bit x).testBit t = true → uB t = true := by
        intro x hx hux hxt
        simp only [nb1Bit, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hxt
        rcases hxt with rfl | rfl
        · exact bip_left_true_forces_right hg32H1_bipartite
            (by simp only [hg32H1, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
                exact ⟨0, by simp, x, hx, by simp [Nat.mod_eq_of_lt hx]⟩) v hux
        · exact bip_left_true_forces_right hg32H1_bipartite
            (by simp only [hg32H1, bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range]
                exact ⟨10, by simp, x, hx, rfl⟩) v hux
      simp only [nb, Nat.testBit_or, Bool.or_eq_true] at hnt
      rcases hnt with (h1 | h2) | h3
      · exact hforce i hi16 ((hiff i hi16).mpr (Or.inl rfl)) h1
      · exact hforce j (by omega) ((hiff j (by omega)).mpr (Or.inr (Or.inl rfl))) h2
      · exact hforce k (by omega) ((hiff k (by omega)).mpr (Or.inr (Or.inr rfl))) h3
    have hnb_le_kB : pop16 nb ≤ kB := by
      rw [pop16_eq_countOnes, ← huB_cnt]
      exact sumFin_le fun t ht => by
        simp only [Nat.zero_add]
        cases hnt : nb.testBit t
        · exact Nat.zero_le _
        · simp [hnb_sub t ht hnt]
    have hpc5 : pop16 nb ≤ 5 := by omega
    have hnb_lt : nb < 2 ^ 16 := by
      have hblt : ∀ x, x < 16 → nb1Bit x < 2 ^ 16 := fun x hx =>
        Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hx)
          (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega)))
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (hblt i hi16) (hblt j (by omega))) (hblt k (by omega))
    have hchk' := hg32Case3Item_spec hchk hpc5
    have hnb4 : 4 ≤ pop16 nb := hchk'.1
    have hmask0 : simGates hg32H2 maskA &&& 255 = 0 := hchk'.2.1
    have hnb_le1 : pop8 (simGates hg32H2 nb &&& 255) ≤ 1 := hchk'.2.2.1
    have hnb_ext : pop16 nb = 4 → ∀ e, e < 16 → pop8 (simGates hg32H2 (nb ||| (1 <<< e)) &&& 255) ≤ 1 := hchk'.2.2.2
    have hh2_ne : ∀ g ∈ hg32H2, g.1 ≠ g.2 := fun g hg => by have := hg32H2_bipartite g hg; omega
    have hw1_zero : countOnesRange 0 8 w1 = 0 := by
      have heq : countOnesRange 0 8 w1 = countOnesRange 0 8 (Nat.testBit (simGates hg32H2 maskA)) := by
        apply countOnesRange_congr
        intro t ht
        rw [Nat.zero_add, testBit_simGates hh2_ne]
        exact applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H2_bipartite g hg; omega)
          (fun x _ hx => by rw [← hmaskA, testBit_pack16 u (by omega)]) t (Nat.zero_le _) (by omega)
      rw [heq, ← pop8_and255, hmask0]; rfl
    have hw2B_le1 : countOnesRange 0 8 (applyCEs hg32H2 uB) ≤ 1 := by
      have hpack_match : ∀ x : Nat, (∀ t, t < 16 → uB t = x.testBit t) →
          countOnesRange 0 8 (applyCEs hg32H2 uB) = pop8 (simGates hg32H2 x &&& 255) := by
        intro x hx
        rw [pop8_and255]
        apply countOnesRange_congr
        intro t ht
        rw [Nat.zero_add, testBit_simGates hh2_ne]
        exact applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H2_bipartite g hg; omega)
          (fun w _ hw => hx w (by omega)) t (Nat.zero_le _) (by omega)
      by_cases heq : pop16 nb = kB
      · rw [hpack_match nb (fun t ht => by
          cases hnt : nb.testBit t
          · cases hub : uB t
            · rfl
            · have := sumFin_lt_of_le_of_lt (f := fun r => if nb.testBit r then 1 else 0)
                (g := fun r => if uB r then 1 else 0) ht
                (fun r hr => by
                  cases hnr : nb.testBit r
                  · exact Nat.zero_le _
                  · simp [hnb_sub r hr hnr])
                (by simp [hnt, hub])
              rw [pop16_eq_countOnes, ← huB_cnt] at heq
              unfold countOnesRange at heq; simp only [Nat.zero_add] at heq; omega
          · exact hnb_sub t ht hnt)]
        exact hnb_le1
      · have h4 : pop16 nb = 4 := by omega
        have hkB5 : kB = 5 := by omega
        have hdiff_pos : 0 < sumFin 16 (fun t => if uB t && !nb.testBit t then 1 else 0) := by
          have hadd : sumFin 16 (fun t => if nb.testBit t then 1 else 0) +
              sumFin 16 (fun t => if uB t && !nb.testBit t then 1 else 0) = kB := by
            rw [← sumFin_add, ← huB_cnt]
            apply sumFin_congr
            intro t ht
            simp only [Nat.zero_add]
            cases hnt : nb.testBit t
            · cases hub : uB t <;> rfl
            · cases hub : uB t
              · exact absurd (hnb_sub t ht hnt) (by simp [hub])
              · rfl
          rw [pop16_eq_countOnes] at h4
          unfold countOnesRange at h4; simp only [Nat.zero_add] at h4; omega
        rcases exists_of_sumFin_indicator_pos hdiff_pos with ⟨e, he16, hpe⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpe
        let nb' := nb ||| (1 <<< e)
        have hsub' : ∀ t, t < 16 → nb'.testBit t = true → uB t = true := by
          intro t ht hnt
          simp only [nb', Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq] at hnt
          rcases hnt with h1 | rfl
          · exact hnb_sub t ht h1
          · exact hpe.1
        have hcnt' : sumFin 16 (fun t => if nb'.testBit t then 1 else 0) = 5 := by
          have hu := sumFin_update he16 1 (fun t => if nb.testBit t then 1 else 0)
          have hsame : (fun t => if nb'.testBit t then 1 else 0) =
              (fun t => if t = e then 1 else if nb.testBit t then 1 else 0) := by
            funext t
            simp only [nb', Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            by_cases hte : t = e <;> simp [hte, Ne.symm]
          rw [hsame]
          simp only [hpe.2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu
          rw [pop16_eq_countOnes] at h4
          unfold countOnesRange at h4; simp only [Nat.zero_add] at h4; omega
        rw [hpack_match nb' (fun t ht => by
          cases hnt : nb'.testBit t
          · cases hub : uB t
            · rfl
            · have := sumFin_lt_of_le_of_lt (f := fun r => if nb'.testBit r then 1 else 0)
                (g := fun r => if uB r then 1 else 0) ht
                (fun r hr => by
                  cases hnr : nb'.testBit r
                  · exact Nat.zero_le _
                  · simp [hsub' r hr hnr])
                (by simp [hnt, hub])
              rw [← huB_cnt] at hkB5
              unfold countOnesRange at hkB5; simp only [Nat.zero_add] at hkB5; omega
          · exact hsub' t ht hnt)]
        exact hnb_ext h4 e he16
    exact ⟨hw1_zero, by omega⟩

private theorem applyCEs_circLayer_not_rev (m s : Nat) (v : Nat → Bool) {w : Nat} (hw : w < 2 * m) :
    applyCEs (matchingLayer m (fun i => (i + s) % m)) (fun t => !v (2 * m - 1 - t)) w =
      !applyCEs (matchingLayer m (fun i => (i + s) % m)) v (2 * m - 1 - w) := by
  have hπ := isPerm_add_mod m s
  have ⟨hl1, hr1, _⟩ := applyCEs_matchingLayer hπ.1 hπ.2.1 (fun t => !v (2 * m - 1 - t))
  have ⟨hl2, hr2, _⟩ := applyCEs_matchingLayer hπ.1 hπ.2.1 v
  by_cases hwm : w < m
  · rw [hl1 w hwm]
    let i := (m - 1 - w + (m - s % m)) % m
    have hi : i < m := Nat.mod_lt _ (by omega)
    have hsm : s % m < m := Nat.mod_lt s (by omega)
    have hdiv := Nat.div_add_mod s m
    have him : (i + s) % m = m - 1 - w := by
      simp only [i, Nat.mod_add_mod]
      rw [show m - 1 - w + (m - s % m) + s = (m - 1 - w) + m * (s / m + 1) by
            rw [Nat.mul_add, Nat.mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hwi : 2 * m - 1 - (m + (w + s) % m) = i := by
      have hws : (w + s) % m < m := Nat.mod_lt _ (by omega)
      have hsum : (m - 1 - (w + s) % m + s) % m = m - 1 - w := by
        have hmod2 := Nat.div_add_mod (w + s) m
        rw [show m - 1 - (w + s) % m + s = (m - 1 - w) + m * ((w + s) / m) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hEq := hπ.2.1 (m - 1 - (w + s) % m) i (by omega) hi (hsum.trans him.symm)
      omega
    have hrw : 2 * m - 1 - w = m + (i + s) % m := by omega
    rw [hrw, hr2 i hi, hwi, him]
    cases v (m + (m - 1 - w)) <;> cases v i <;> rfl
  · let j := w - m
    have hj : j < m := by omega
    let i := (j + (m - s % m)) % m
    have hi : i < m := Nat.mod_lt _ (by omega)
    have hsm : s % m < m := Nat.mod_lt s (by omega)
    have hdiv := Nat.div_add_mod s m
    have him : (i + s) % m = j := by
      simp only [i, Nat.mod_add_mod]
      rw [show j + (m - s % m) + s = j + m * (s / m + 1) by
            rw [Nat.mul_add, Nat.mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hidx : 2 * m - 1 - i = m + (m - 1 - j + s) % m := by
      have hws : ((m - 1 - j) + s) % m = m - 1 - i := by
        have hmul := Nat.div_add_mod (i + s) m
        rw [show m - 1 - j + s = (m - 1 - i) + m * ((i + s) / m) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hwm' : w = m + (i + s) % m := by omega
    rw [hwm', hr1 i hi, show 2 * m - 1 - (m + (i + s) % m) = m - 1 - j by omega, hl2 (m - 1 - j) (by omega)]
    rw [hidx]
    cases v (m - 1 - j) <;> cases v (m + (m - 1 - j + s) % m) <;> rfl

private theorem applyCEs_bipCircNet_not_rev (m : Nat) (shifts : List Nat) (v : Nat → Bool)
    {w : Nat} (hw : w < 2 * m) :
    applyCEs (bipCircNet m shifts) (fun t => !v (2 * m - 1 - t)) w =
      !applyCEs (bipCircNet m shifts) v (2 * m - 1 - w) := by
  induction shifts generalizing v with
  | nil => simp [bipCircNet, applyCEs]
  | cons s rest ih =>
    simp only [bipCircNet, List.flatMap_cons, applyCEs_append]
    have hhr : InRange (2 * m) (bipCircNet m rest) := fun g hg => by
      simp only [bipCircNet, matchingLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
      rcases hg with ⟨sh, _, i, hi, rfl⟩
      exact ⟨by omega, by have := Nat.mod_lt (i + sh) (by omega : 0 < m); omega⟩
    have hcongr := applyCEs_congr_on (lo := 0) (len := 2 * m) (net := bipCircNet m rest)
      (u := applyCEs (matchingLayer m (fun i => (i + s) % m)) (fun t => !v (2 * m - 1 - t)))
      (v := fun t => !applyCEs (matchingLayer m (fun i => (i + s) % m)) v (2 * m - 1 - t))
      (fun g hg => by have := hhr g hg; omega)
      (fun t _ ht => applyCEs_circLayer_not_rev m s v (by omega)) w (Nat.zero_le _) (by omega)
    exact hcongr.trans (ih (applyCEs (matchingLayer m (fun i => (i + s) % m)) v))

private theorem applyCEs_hg32Net_not_rev (v : Nat → Bool) {w : Nat} (hw : w < 32) :
    applyCEs hg32Net (fun t => !v (31 - t)) w = !applyCEs hg32Net v (31 - w) := by
  unfold hg32Net hourglassNet
  rw [applyCEs_append, applyCEs_append, applyCEs_append,
      applyCEs_append, applyCEs_append, applyCEs_append]
  let v' : Nat → Bool := fun t => !v (31 - t)
  let u := applyCEs hg32H1 v
  let u' := applyCEs hg32H1 v'
  have h1 : ∀ t, t < 32 → u' t = !u (31 - t) :=
    fun t ht => applyCEs_bipCircNet_not_rev 16 [0, 10] v ht
  have h2 : ∀ t, t < 32 →
      applyCEs (shiftNet 16 hg32H2) (applyCEs hg32H2 u') t =
        !applyCEs (shiftNet 16 hg32H2) (applyCEs hg32H2 u) (31 - t) := by
    intro t ht
    by_cases ht16 : t < 16
    · rw [applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; simp; omega)]
      rw [show 31 - t = (15 - t) + 16 by omega, applyCEs_shift]
      have hl : applyCEs hg32H2 u' t = applyCEs hg32H2 (fun x => !u (15 - x + 16)) t :=
        applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H2_bipartite g hg; omega)
          (fun x _ hx => by rw [h1 x (by omega), show 31 - x = 15 - x + 16 by omega]) t (Nat.zero_le _) ht16
      have hr : applyCEs hg32H2 (fun i => applyCEs hg32H2 u (i + 16)) (15 - t) =
          applyCEs hg32H2 (fun i => u (i + 16)) (15 - t) :=
        applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H2_bipartite g hg; omega)
          (fun x _ _ => applyCEs_outside (fun g hg => by have := hg32H2_bipartite g hg; omega) u)
          (15 - t) (Nat.zero_le _) (by omega)
      rw [hl, hr]
      exact applyCEs_bipCircNet_not_rev 8 [0, 5] (fun i => u (i + 16)) ht16
    · rw [show t = (t - 16) + 16 by omega, applyCEs_shift,
          applyCEs_outside (net := shiftNet 16 hg32H2) (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; simp; omega)]
      have hl : applyCEs hg32H2 (fun i => applyCEs hg32H2 u' (i + 16)) (t - 16) =
          applyCEs hg32H2 (fun i => !u (15 - i)) (t - 16) :=
        applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H2_bipartite g hg; omega)
          (fun x _ hx => by
            rw [applyCEs_outside (fun g hg => by have := hg32H2_bipartite g hg; omega) u',
                h1 (x + 16) (by omega), show 31 - (x + 16) = 15 - x by omega])
          (t - 16) (Nat.zero_le _) (by omega)
      have hr : applyCEs hg32H2 (fun i => applyCEs hg32H2 u' (i + 16)) (t - 16) =
          !applyCEs hg32H2 u (2 * 8 - 1 - (t - 16)) :=
        hl.trans (applyCEs_bipCircNet_not_rev 8 [0, 5] u (by omega : t - 16 < 2 * 8))
      rw [show 2 * 8 - 1 - (t - 16) = 31 - t by omega] at hr
      rw [show 31 - (t - 16 + 16) = 31 - t by omega]
      exact hr
  let w2 := applyCEs (shiftNet 16 hg32H2) (applyCEs hg32H2 u)
  let w2' := applyCEs (shiftNet 16 hg32H2) (applyCEs hg32H2 u')
  have h2' : ∀ t, t < 32 → w2' t = !w2 (31 - t) := h2
  by_cases hmid : 8 ≤ w ∧ w < 24
  · rw [show w = (w - 8) + 8 by omega, applyCEs_shift,
        show 31 - (w - 8 + 8) = (15 - (w - 8)) + 8 by omega, applyCEs_shift]
    have hl : applyCEs hg32H3 (fun i => w2' (i + 8)) (w - 8) =
        applyCEs hg32H3 (fun i => !w2 ((15 - i) + 8)) (w - 8) :=
      applyCEs_congr_on (lo := 0) (len := 16) (fun g hg => by have := hg32H3_bipartite g hg; omega)
        (fun x _ hx => by rw [h2' (x + 8) (by omega), show 31 - (x + 8) = 15 - x + 8 by omega])
        (w - 8) (Nat.zero_le _) (by omega)
    exact hl.trans (applyCEs_bipCircNet_not_rev 8 [0, 2, 5, 7] (fun i => w2 (i + 8)) (by omega))
  · rw [applyCEs_outside (net := shiftNet 8 hg32H3) (fun g hg => by
          simp only [shiftNet, List.mem_map] at hg
          rcases hg with ⟨g0, hg0, rfl⟩; have := hg32H3_bipartite g0 hg0; simp; omega),
        applyCEs_outside (net := shiftNet 8 hg32H3) (fun g hg => by
          simp only [shiftNet, List.mem_map] at hg
          rcases hg with ⟨g0, hg0, rfl⟩; have := hg32H3_bipartite g0 hg0; simp; omega)]
    exact h2 w hw

/-- Complete zero-stray certification of the 32-wire, 96-comparator Hourglass halver `hg32Net`
    up to weight `k = 8` on both halves (strictly exceeding `D = 6`). -/
theorem hg32Net_zero_stray_8 :
    hg32Net.length = 96 ∧
    (∀ g ∈ hg32Net, g.1 < g.2 ∧ g.2 < 32) ∧
    (∀ v : Nat → Bool, countOnesRange 0 32 v ≤ 8 →
      countOnesRange 0 16 (applyCEs hg32Net v) = 0) ∧
    (∀ v : Nat → Bool, countZerosRange 0 32 v ≤ 8 →
      countZerosRange 16 16 (applyCEs hg32Net v) = 0) := by
  refine ⟨hg32Net_length, hg32Net_standard, hg32Net_zero_stray_8_left, ?_⟩
  intro v hv
  let v' : Nat → Bool := fun t => !v (31 - t)
  have hv' : countOnesRange 0 32 v' ≤ 8 := by
    have heq : countOnesRange 0 32 v' = countZerosRange 0 32 v := by
      unfold countOnesRange countZerosRange
      simp only [Nat.zero_add]
      rw [← sumFin_rev 32 (fun i => if v i = true then 0 else 1)]
      exact sumFin_congr fun i _ => by
        change (if !v (31 - i) = true then 1 else 0) = if v (32 - 1 - i) = true then 0 else 1
        rw [show 32 - 1 - i = 31 - i by omega]
        cases v (31 - i) <;> rfl
    omega
  have hl := hg32Net_zero_stray_8_left v' hv'
  have hr : countZerosRange 16 16 (applyCEs hg32Net v) = countOnesRange 0 16 (applyCEs hg32Net v') := by
    unfold countZerosRange countOnesRange
    simp only [Nat.zero_add]
    rw [← sumFin_rev 16 (fun i => if applyCEs hg32Net v (16 + i) = true then 0 else 1)]
    exact sumFin_congr fun i hi => by
      have hrw := applyCEs_hg32Net_not_rev v (show i < 32 by omega)
      simp only [show 16 + (16 - 1 - i) = 31 - i by omega, v', hrw]
      cases applyCEs hg32Net v (31 - i) <;> rfl
  omega

/-- **Theorem 3b (Unconditional Machine-Checked Barrier-Breaking Separation on 32 Wires):**
    There exists a standard 96-comparator (`D = 6`) network on 32 wires (`hg32Net`) that is
    0-stray on both sides for every Boolean input of weight `≤ 8` (and preserves matching-first
    min bounds), whereas **every** pure bipartite `A → B` comparator network on `16 + 16 = 32`
    wires with `≤ 96` comparators fails at both `k = 7` and `k = 8`. -/
theorem exists_hourglass32_beats_bipartite :
    ∃ hg : List (Nat × Nat),
      hg.length = 96 ∧
      (∀ g ∈ hg, g.1 < g.2 ∧ g.2 < 32) ∧
      (∀ v : Nat → Bool, countOnesRange 0 32 v ≤ 8 →
        countOnesRange 0 16 (applyCEs hg v) = 0) ∧
      (∀ v : Nat → Bool, countZerosRange 0 32 v ≤ 8 →
        countZerosRange 16 16 (applyCEs hg v) = 0) ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 16 (applyCEs hg v) ≤ min (countOnesRange 0 16 v) (countOnesRange 16 16 v)) ∧
      (∀ bip : List (Nat × Nat), IsBipartiteNet 16 bip → bip.length ≤ 96 →
        (∃ v, countOnesRange 0 32 v = 7 ∧ 1 ≤ countOnesRange 0 16 (applyCEs bip v)) ∧
        (∃ v, countOnesRange 0 32 v = 8 ∧ 1 ≤ countOnesRange 0 16 (applyCEs bip v))) := by
  refine ⟨hg32Net, hg32Net_length, hg32Net_standard, hg32Net_zero_stray_8_left, hg32Net_zero_stray_8.2.2.2, ?_, ?_⟩
  · intro v
    rw [show hg32Net = hourglassNet 8 hg32H1 hg32H2 hg32H2 hg32H3 from rfl]
    exact hourglassNet_firstMatching_min_ones hg32H1_matchingFirst
      (isBipartiteNet_inRange hg32H2_bipartite)
      (isBipartiteNet_inRange hg32H2_bipartite)
      (isBipartiteNet_crossOriented hg32H3_bipartite) v
  · intro bip hbip hlen
    have hlen' : bip.length ≤ 6 * 16 := hlen
    refine ⟨bipartite_zero_stray_threshold_le 16 6 (by omega) bip hbip hlen', ?_⟩
    have h8 := bipartite_universal_lower_bound 16 6 8 (by omega) bip hbip hlen'
    rwa [show 8 / (6 + 1) = 1 by decide] at h8

/-! ### Section 8: Theorem 4 — Bilateral Sentinel Pruning, `C₄`-Free & Tanner Induced Bounds -/

/-- Induced bipartite network obtained by keeping `keepA ⊆ A` and `keepB ⊆ B` and deleting all
    comparators touching pinned sentinel wires. -/
def pruneBipartite (m : Nat) (keepA keepB : Nat → Bool) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter fun g => keepA g.1 && keepB (g.2 - m)

theorem pruneBipartite_length_le (m : Nat) (keepA keepB : Nat → Bool) (net : List (Nat × Nat)) :
    (pruneBipartite m keepA keepB net).length ≤ net.length :=
  List.length_filter_le _ _

theorem pruneBipartite_bipartite {m : Nat} {keepA keepB : Nat → Bool} {net : List (Nat × Nat)}
    (hbip : IsBipartiteNet m net) : IsBipartiteNet m (pruneBipartite m keepA keepB net) :=
  fun g hg => hbip g (List.mem_filter.mp hg).1

/-- Bilateral sentinel pruning soundness: for arbitrary subsets `keepA, keepB`, pinning dropped
    left wires to `false` (`-∞`) and dropped right wires to `true` (`+∞`) makes `net` and
    `pruneBipartite m keepA keepB net` produce identical outputs on every wire. -/
theorem pruneBipartite_sound {m : Nat} (keepA keepB : Nat → Bool) {net : List (Nat × Nat)}
    (hbip : IsBipartiteNet m net) (v : Nat → Bool)
    (hpinA : ∀ a, a < m → keepA a = false → v a = false)
    (hpinB : ∀ b, b < m → keepB b = false → v (m + b) = true) :
    applyCEs net v = applyCEs (pruneBipartite m keepA keepB net) v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have ⟨h1, h2, h3⟩ := hbip g (List.mem_cons_self ..)
    have hrest : IsBipartiteNet m rest := fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    simp only [pruneBipartite, List.filter_cons, applyCEs]
    cases hka : keepA g.1 <;> cases hkb : keepB (g.2 - m)
    · have hva := hpinA g.1 h1 hka
      have hnoop : applyCE g.1 g.2 v = v := funext fun w => by
        unfold applyCE
        by_cases w1 : w = g.1
        · subst w1; simp [hva]
        · by_cases w2 : w = g.2
          · subst w2; simp [hva, w1]
          · simp [w1, w2]
      simp only [Bool.false_and, hnoop]
      exact ih hrest v hpinA hpinB
    · have hva := hpinA g.1 h1 hka
      have hnoop : applyCE g.1 g.2 v = v := funext fun w => by
        unfold applyCE
        by_cases w1 : w = g.1
        · subst w1; simp [hva]
        · by_cases w2 : w = g.2
          · subst w2; simp [hva, w1]
          · simp [w1, w2]
      simp only [Bool.false_and, hnoop]
      exact ih hrest v hpinA hpinB
    · have hvb : v g.2 = true := by simpa [show m + (g.2 - m) = g.2 by omega] using hpinB (g.2 - m) (by omega) hkb
      have hnoop : applyCE g.1 g.2 v = v := funext fun w => by
        unfold applyCE
        by_cases w1 : w = g.1
        · subst w1; simp [hvb]
        · by_cases w2 : w = g.2
          · subst w2; simp [hvb, w1]
          · simp [w1, w2]
      simp only [Bool.and_false, hnoop]
      exact ih hrest v hpinA hpinB
    · simp only [Bool.and_self, ↓reduceIte, applyCEs]
      apply ih hrest
      · intro a ha hfa
        have hne : a ≠ g.1 := fun h => by rw [h, hka] at hfa; cases hfa
        simp [applyCE, hne, show a ≠ g.2 by omega, hpinA a ha hfa]
      · intro b hb hfb
        have hne : m + b ≠ g.2 := fun h => by
          have : b = g.2 - m := by omega
          rw [this, hkb] at hfb; cases hfb
        simp [applyCE, show m + b ≠ g.1 by omega, hne, hpinB b hb hfb]

/-- `C₄`-freeness of a biadjacency predicate: distinct left vertices share at most 1 neighbor. -/
def IsC4Free (m : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∀ a1 a2, a1 < m → a2 < m → a1 ≠ a2 →
    sumFin m (fun b => if adj a1 b && adj a2 b then 1 else 0) ≤ 1

/-- `C₄`-freeness is hereditary under arbitrary vertex deletion. -/
theorem c4free_induced_hereditary {m : Nat} {adj : Nat → Nat → Bool} {keepA keepB : Nat → Bool}
    (hc4 : IsC4Free m adj) :
    IsC4Free m (fun a b => keepA a && keepB b && adj a b) := by
  intro a1 a2 h1 h2 hne
  refine Nat.le_trans (sumFin_le fun b _ => ?_) (hc4 a1 a2 h1 h2 hne)
  cases h1 : keepA a1 <;> cases h2 : keepA a2 <;> cases h3 : keepB b <;>
    cases h4 : adj a1 b <;> cases h5 : adj a2 b <;>
    simp only [h1, h2, h3, h4, h5, Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;>
    first | exact Nat.le_refl _ | exact Nat.zero_le _

/-- Degree of right vertex `b` into a left subset `S` under biadjacency `adj`. -/
def codegFrom (m : Nat) (adj : Nat → Nat → Bool) (S : Nat → Bool) (b : Nat) : Nat :=
  sumFin m (fun a => if S a && adj a b then 1 else 0)

theorem sumFin_codegFrom_sq_le_c4free {m : Nat} {adj : Nat → Nat → Bool}
    (hc4 : IsC4Free m adj) (S : Nat → Bool) :
    let s := sumFin m (fun a => if S a then 1 else 0)
    let E := sumFin m (codegFrom m adj S)
    sumFin m (fun b => codegFrom m adj S b * codegFrom m adj S b) ≤ E + s * (s - 1) := by
  intro s E
  have hexp : sumFin m (fun b => codegFrom m adj S b * codegFrom m adj S b) =
      sumFin m (fun a1 => sumFin m (fun a2 =>
        if S a1 && S a2 then sumFin m (fun b => if adj a1 b && adj a2 b then 1 else 0) else 0)) := by
    have hsq : ∀ b, codegFrom m adj S b * codegFrom m adj S b =
        sumFin m (fun a1 => sumFin m (fun a2 =>
          if S a1 && S a2 then (if adj a1 b && adj a2 b then 1 else 0) else 0)) := by
      intro b
      unfold codegFrom
      rw [← sumFin_mul_right]
      apply sumFin_congr
      intro a1 _
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro a2 _
      cases S a1 <;> cases S a2 <;> cases adj a1 b <;> cases adj a2 b <;> simp
    rw [sumFin_congr fun b _ => hsq b]
    rw [sumFin_swap]
    exact sumFin_congr fun a1 _ => by
      rw [sumFin_swap]
      exact sumFin_congr fun a2 _ => by cases S a1 && S a2 <;> simp [sumFin_zero]
  have hbound : sumFin m (fun a1 => sumFin m (fun a2 =>
      if S a1 && S a2 then sumFin m (fun b => if adj a1 b && adj a2 b then 1 else 0) else 0)) ≤
      sumFin m (fun a1 => sumFin m (fun a2 =>
        if a1 = a2 then (if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0)
        else if S a1 && S a2 then 1 else 0)) := by
    apply sumFin_le; intro a1 h1
    apply sumFin_le; intro a2 h2
    by_cases h12 : a1 = a2
    · subst h12; cases S a1 <;> simp
    · simp only [h12, ↓reduceIte]
      cases hss : S a1 && S a2
      · simp
      · simpa using hc4 a1 a2 h1 h2 h12
  rw [hexp]
  refine Nat.le_trans hbound ?_
  have hsplit : ∀ a1, a1 < m →
      sumFin m (fun a2 =>
        if a1 = a2 then (if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0)
        else if S a1 && S a2 then 1 else 0) =
      (if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0) +
        (if S a1 then s - 1 else 0) := by
    intro a1 h1
    have hu := sumFin_update h1
      (if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0)
      (fun a2 => if S a1 && S a2 then 1 else 0)
    have hsame : sumFin m (fun a2 =>
        if a1 = a2 then (if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0)
        else if S a1 && S a2 then 1 else 0) =
        sumFin m (fun a2 =>
          if a2 = a1 then (if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0)
          else if S a1 && S a2 then 1 else 0) :=
      sumFin_congr fun a2 _ => by by_cases h : a1 = a2 <;> simp [h, Ne.symm]
    rw [hsame]
    cases hSa1 : S a1
    · simp only [hSa1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFin_zero, Nat.add_zero] at hu ⊢
      exact hu
    · simp only [hSa1, Bool.true_and, ↓reduceIte] at hu ⊢
      have hspos : 1 ≤ s := by
        simpa [hSa1] using sumFin_le_of_eq_zero_outside h1 (fun a => if S a then 1 else 0)
      change _ + 1 = s + _ at hu
      omega
  rw [sumFin_congr hsplit, sumFin_add]
  have hE : sumFin m (fun a1 => if S a1 then sumFin m (fun b => if adj a1 b then 1 else 0) else 0) = E := by
    unfold E codegFrom
    rw [sumFin_swap]
    exact sumFin_congr fun a1 _ => by cases S a1 <;> simp [sumFin_zero]
  rw [hE, sumFin_congr (fun a1 _ => show (if S a1 then s - 1 else 0) = (if S a1 then 1 else 0) * (s - 1) by
    cases S a1 <;> simp), sumFin_mul_right]
  exact Nat.le_refl _

/-- **Theorem 4a (Unshifted White-Box `C₄`-Free Induced-Subgraph Stray Bound):**
    For any `C₄`-free pure bipartite network `net`, arbitrary active subsets `keepA, keepB`,
    minimum surviving left degree `dA` on `keepA`, and any Boolean input `v` routed through
    `H' := pruneBipartite m keepA keepB net` (with active-wire 1-count `k` and surviving left
    active 1-count `s ≥ 1`), zero `+δ` sentinel shift occurs:
      `s * dA ^ 2 ≤ (k - s) * (dA + s - 1)`. -/
theorem c4free_induced_stray_bound {m dA : Nat} {keepA keepB : Nat → Bool}
    {net : List (Nat × Nat)} (hbip : IsBipartiteNet m net)
    (hc4 : IsC4Free m (hasEdge m net))
    (hdegA : ∀ a, a < m → keepA a = true →
      dA ≤ sumFin m (fun b => if keepB b && hasEdge m net a b then 1 else 0))
    (v : Nat → Bool) :
    let H' := pruneBipartite m keepA keepB net
    let y := applyCEs H' v
    let k := sumFin m (fun a => if keepA a && v a then 1 else 0) +
             sumFin m (fun b => if keepB b && v (m + b) then 1 else 0)
    let s := sumFin m (fun a => if keepA a && y a then 1 else 0)
    1 ≤ s → s * dA ^ 2 ≤ (k - s) * (dA + s - 1) := by
  intro H' y k s hs
  let vAct : Nat → Bool := fun w =>
    if w < m then keepA w && v w else if w < 2 * m then keepB (w - m) && v w else false
  have hH'bip : IsBipartiteNet m H' := pruneBipartite_bipartite hbip
  have hyeq : ∀ w, (w < m ∧ keepA w = true) ∨ (m ≤ w ∧ w < 2 * m ∧ keepB (w - m) = true) →
      applyCEs H' vAct w = y w := by
    have hinv : ∀ (L : List (Nat × Nat)),
        (∀ g ∈ L, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m ∧ keepA g.1 = true ∧ keepB (g.2 - m) = true) →
        ∀ u1 u2 : Nat → Bool,
          (∀ w, (w < m ∧ keepA w = true) ∨ (m ≤ w ∧ w < 2 * m ∧ keepB (w - m) = true) → u1 w = u2 w) →
          ∀ w, (w < m ∧ keepA w = true) ∨ (m ≤ w ∧ w < 2 * m ∧ keepB (w - m) = true) →
            applyCEs L u1 w = applyCEs L u2 w := by
      intro L hL
      induction L with
      | nil => intro _ _ h; exact h
      | cons g rest ih =>
        have ⟨h1, h2, h3, hka, hkb⟩ := hL g (List.mem_cons_self ..)
        intro u1 u2 hu
        apply ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
        intro w hw
        have he1 := hu g.1 (Or.inl ⟨h1, hka⟩)
        have he2 := hu g.2 (Or.inr ⟨h2, h3, hkb⟩)
        simp only [applyCE, he1, he2, hu w hw]
    exact hinv H' (fun g hg => by
      have ⟨hm, hf⟩ := List.mem_filter.mp hg
      have ⟨h1, h2, h3⟩ := hbip g hm
      simp only [Bool.and_eq_true] at hf
      exact ⟨h1, h2, h3, hf.1, hf.2⟩) vAct v (fun w hw => by
      rcases hw with ⟨h1, hka⟩ | ⟨h2, h3, hkb⟩
      · simp [vAct, h1, hka]
      · simp [vAct, show ¬ (w < m) by omega, h3, hkb])
  let S : Nat → Bool := fun a => keepA a && y a
  let adj' : Nat → Nat → Bool := fun a b => keepA a && keepB b && hasEdge m net a b
  have hedge' : ∀ a b, a < m → b < m → adj' a b = true → hasEdge m H' a b = true := by
    intro a b ha hb h
    simp only [adj', Bool.and_eq_true] at h
    apply hasEdge_iff.mpr
    exact List.mem_filter.mpr ⟨hasEdge_iff.mp h.2, by simp [h.1.1, h.1.2]⟩
  let Nmask : Nat → Bool := fun b => decide (0 < codegFrom m adj' S b)
  let N := sumFin m (fun b => if Nmask b then 1 else 0)
  let E := sumFin m (codegFrom m adj' S)
  let Q := sumFin m (fun b => codegFrom m adj' S b * codegFrom m adj' S b)
  have hE_ge : s * dA ≤ E := by
    have hE_eq : E = sumFin m (fun a => if S a then
        sumFin m (fun b => if keepB b && hasEdge m net a b then 1 else 0) else 0) := by
      unfold E codegFrom
      rw [sumFin_swap]
      exact sumFin_congr fun a _ => by
        cases hka : keepA a <;> cases hya : y a <;> simp [S, adj', hka, hya, sumFin_zero]
    rw [hE_eq]
    calc
      s * dA = sumFin m (fun a => (if S a then 1 else 0) * dA) := (sumFin_mul_right ..).symm
      _ ≤ _ := sumFin_le fun a ha => by
        cases hka : keepA a <;> cases hya : y a <;>
          simp only [S, hka, hya, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul]
        · exact Nat.le_refl 0
        · exact Nat.le_refl 0
        · exact Nat.le_refl 0
        · exact hdegA a ha hka
  have hQ_le : Q ≤ E + s * (s - 1) :=
    sumFin_codegFrom_sq_le_c4free (c4free_induced_hereditary hc4) S
  have hcs : E ^ 2 ≤ N * Q :=
    nat_cauchy_schwarz_mask m Nmask (codegFrom m adj' S) (fun b _ h0 => by
      simp only [Nmask, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at h0; exact h0)
  have hN_le : N ≤ k - s := by
    have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hH'bip) vAct
    have hvAct_cnt : countOnesRange 0 (2 * m) vAct = k := by
      have hss := countOnesRange_add 0 m m vAct
      rw [show m + m = 2 * m by omega, Nat.zero_add] at hss
      rw [hss]
      have p1 : countOnesRange 0 m vAct = sumFin m (fun a => if keepA a && v a then 1 else 0) :=
        sumFin_congr fun a ha => by simp [vAct, ha]
      have p2 : countOnesRange m m vAct = sumFin m (fun b => if keepB b && v (m + b) then 1 else 0) :=
        sumFin_congr fun b hb => by simp [vAct, show ¬ (m + b < m) by omega, show m + b < 2 * m by omega]
      rw [p1, p2]
    have hsplit_out := countOnesRange_add 0 m m (applyCEs H' vAct)
    rw [show m + m = 2 * m by omega, Nat.zero_add] at hsplit_out
    have hleft : s ≤ countOnesRange 0 m (applyCEs H' vAct) :=
      sumFin_le fun a ha => by
        cases hka : keepA a <;> simp
        rw [hyeq a (Or.inl ⟨ha, hka⟩)]
        exact Nat.le_refl _
    have hright : N ≤ countOnesRange m m (applyCEs H' vAct) :=
      sumFin_le fun b hb => by
        cases hnb : Nmask b
        · simp
        · simp only [Nmask, decide_eq_true_eq] at hnb
          rcases exists_of_sumFin_indicator_pos hnb with ⟨a, ha, hat⟩
          simp only [Bool.and_eq_true] at hat
          have hka : keepA a = true := (Bool.and_eq_true _ _ |>.mp hat.1).1
          have hya : y a = true := (Bool.and_eq_true _ _ |>.mp hat.1).2
          have hya' : applyCEs H' vAct a = true := by rwa [hyeq a (Or.inl ⟨ha, hka⟩)]
          have hyb' := bip_left_true_forces_right hH'bip (hasEdge_iff.mp (hedge' a b ha hb hat.2)) vAct hya'
          simp [hyb']
    omega
  by_cases hdA0 : dA = 0
  · subst hdA0; simp
  · have hEpos : 0 < E := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hE_ge
    have h1 : E * (s * dA ^ 2) ≤ E * (N * (dA + s - 1)) := by
      have h2 : dA * Q ≤ E * (dA + s - 1) := by
        have h2a : dA * Q ≤ dA * E + dA * (s * (s - 1)) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left dA hQ_le
        have h2b : dA * (s * (s - 1)) ≤ E * (s - 1) := by
          rw [show dA * (s * (s - 1)) = (s * dA) * (s - 1) by
            simp [Nat.mul_assoc, Nat.mul_comm]]
          exact Nat.mul_le_mul_right (s - 1) hE_ge
        rw [show dA + s - 1 = dA + (s - 1) by omega, Nat.mul_add]
        rw [Nat.mul_comm dA E] at h2a
        omega
      calc
        E * (s * dA ^ 2) = (E * (s * dA)) * dA := by
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
        _ ≤ (E * E) * dA := Nat.mul_le_mul_right dA (Nat.mul_le_mul_left E hE_ge)
        _ = E ^ 2 * dA := by simp [Nat.pow_succ]
        _ ≤ (N * Q) * dA := Nat.mul_le_mul_right dA hcs
        _ = N * (dA * Q) := by rw [Nat.mul_assoc, Nat.mul_comm Q dA]
        _ ≤ N * (E * (dA + s - 1)) := Nat.mul_le_mul_left N h2
        _ = E * (N * (dA + s - 1)) := by rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left h1 hEpos) (Nat.mul_le_mul_right _ hN_le)

/-- Immediate corollary of Theorem 4a: exact unshifted 0-stray Top-`dA` separation under arbitrary
    subset bilateral pruning of a `C₄`-free bipartite halver. -/
theorem c4free_induced_zero_stray {m dA : Nat} {keepA keepB : Nat → Bool}
    {net : List (Nat × Nat)} (hbip : IsBipartiteNet m net)
    (hc4 : IsC4Free m (hasEdge m net))
    (hdegA : ∀ a, a < m → keepA a = true →
      dA ≤ sumFin m (fun b => if keepB b && hasEdge m net a b then 1 else 0))
    (v : Nat → Bool)
    (hk : sumFin m (fun a => if keepA a && v a then 1 else 0) +
          sumFin m (fun b => if keepB b && v (m + b) then 1 else 0) ≤ dA) :
    sumFin m (fun a => if keepA a && applyCEs (pruneBipartite m keepA keepB net) v a then 1 else 0) = 0 :=
  Classical.byContradiction fun hne => by
  have hs : 1 ≤ sumFin m (fun a =>
      if keepA a && applyCEs (pruneBipartite m keepA keepB net) v a then 1 else 0) := by omega
  have hb := c4free_induced_stray_bound hbip hc4 hdegA v hs
  let s := sumFin m (fun a =>
    if keepA a && applyCEs (pruneBipartite m keepA keepB net) v a then 1 else 0)
  by_cases hd0 : dA = 0
  · subst hd0
    have ha0 : ∀ a, a < m → (keepA a && v a) = false :=
      sumFin_indicator_eq_zero_iff.mp (by omega)
    have hb0 : ∀ b, b < m → (keepB b && v (m + b)) = false :=
      sumFin_indicator_eq_zero_iff.mp (by omega)
    let H' := pruneBipartite m keepA keepB net
    have hinv : ∀ (L : List (Nat × Nat)),
        (∀ g ∈ L, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m ∧ keepA g.1 = true ∧ keepB (g.2 - m) = true) →
        ∀ u : Nat → Bool,
          (∀ a, a < m → keepA a = true → u a = false) →
          (∀ b, b < m → keepB b = true → u (m + b) = false) →
          ∀ a, a < m → keepA a = true → applyCEs L u a = false := by
      intro L hL
      induction L with
      | nil => intro _ hua _ a ha hka; exact hua a ha hka
      | cons g rest ih =>
        have ⟨h1, h2, h3, hka, hkb⟩ := hL g (List.mem_cons_self ..)
        intro u hua hub
        apply ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
        · intro a ha hk
          have hu1 := hua g.1 h1 hka
          have hu2 : u g.2 = false := by simpa [show m + (g.2 - m) = g.2 by omega] using hub (g.2 - m) (by omega) hkb
          simp only [applyCE, hu1, hu2, Bool.and_self, Bool.or_self, hua a ha hk]
          by_cases h1' : a = g.1
          · simp [h1']
          · by_cases h2' : a = g.2 <;> simp [h1', h2']
        · intro b hb hk
          have hu1 := hua g.1 h1 hka
          have hu2 : u g.2 = false := by simpa [show m + (g.2 - m) = g.2 by omega] using hub (g.2 - m) (by omega) hkb
          simp only [applyCE, hu1, hu2, Bool.and_self, Bool.or_self, hub b hb hk]
          by_cases h1' : m + b = g.1
          · simp [h1']
          · by_cases h2' : m + b = g.2 <;> simp [h1', h2']
    have hall : ∀ a, a < m → (keepA a && applyCEs H' v a) = false := fun a ha => by
      cases hka : keepA a
      · rfl
      · simp only [Bool.true_and]
        exact hinv H' (fun g hg => by
          have ⟨hm, hf⟩ := List.mem_filter.mp hg
          have ⟨h1, h2, h3⟩ := hbip g hm
          simp only [Bool.and_eq_true] at hf
          exact ⟨h1, h2, h3, hf.1, hf.2⟩) v
          (fun x hx hkx => by simpa [hkx] using ha0 x hx)
          (fun x hx hkx => by simpa [hkx] using hb0 x hx) a ha hka
    exact hne (sumFin_indicator_eq_zero_iff.mpr hall)
  have h1 : (dA - s) * (dA + s - 1) < s * dA ^ 2 := by
    by_cases hsd : s ≤ dA
    · have ha : (dA - s) * (dA + s - 1) + s * (s - 1) + dA = dA * dA := by
        let u := dA - s
        let s1 := s - 1
        have hdu : dA = u + s1 + 1 := by omega
        have h1s : s = s1 + 1 := by omega
        have hadd : dA + s - 1 = u + s1 + s1 + 1 := by omega
        change u * (dA + s - 1) + s * s1 + dA = dA * dA
        rw [hadd, hdu, h1s]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        have hc : s1 * u = u * s1 := Nat.mul_comm s1 u
        omega
      have hsq : dA * dA ≤ s * dA ^ 2 := by
        rw [show dA ^ 2 = dA * dA by simp [Nat.pow_succ]]
        exact Nat.le_mul_of_pos_left _ hs
      omega
    · have hz : dA - s = 0 := by omega
      rw [hz, Nat.zero_mul]
      exact Nat.mul_pos hs (Nat.pow_pos (by omega))
  have h2 : (sumFin m (fun a => if keepA a && v a then 1 else 0) +
      sumFin m (fun b => if keepB b && v (m + b) then 1 else 0) - s) * (dA + s - 1) ≤
      (dA - s) * (dA + s - 1) := Nat.mul_le_mul_right _ (by omega)
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hb h2) h1) (Nat.lt_irrefl _)

/-- Dual `C₄`-free induced-subgraph bound for 0-strays in `B` (derived via `dualBipNet`). -/
theorem c4free_induced_zero_stray_bound {m dB : Nat} {keepA keepB : Nat → Bool}
    {net : List (Nat × Nat)} (hbip : IsBipartiteNet m net)
    (hc4_rev : IsC4Free m (fun b a => hasEdge m net a b))
    (hdegB : ∀ b, b < m → keepB b = true →
      dB ≤ sumFin m (fun a => if keepA a && hasEdge m net a b then 1 else 0))
    (v : Nat → Bool) :
    let H' := pruneBipartite m keepA keepB net
    let y := applyCEs H' v
    let z := sumFin m (fun a => if keepA a && !v a then 1 else 0) +
             sumFin m (fun b => if keepB b && !v (m + b) then 1 else 0)
    let t := sumFin m (fun b => if keepB b && !y (m + b) then 1 else 0)
    1 ≤ t → t * dB ^ 2 ≤ (z - t) * (dB + t - 1) := by
  intro H' y z t ht
  let v' : Nat → Bool := fun w => !v (flipHalf m w)
  have hdual_eq : pruneBipartite m keepB keepA (dualBipNet m net) = dualBipNet m H' := by
    have haux : ∀ l, pruneBipartite m keepB keepA (dualBipNet m l) =
        dualBipNet m (pruneBipartite m keepA keepB l) := by
      intro l
      induction l with
      | nil => rfl
      | cons g rest ih =>
        rcases g with ⟨ga, gb⟩
        dsimp only [pruneBipartite, dualBipNet] at ih ⊢
        simp only [List.map_cons, List.filter_cons, Nat.add_sub_cancel_left]
        cases keepA ga <;> cases keepB (gb - m) <;> simp [ih]
    exact haux net
  have hc4' : IsC4Free m (hasEdge m (dualBipNet m net)) := by
    intro b1 b2 h1 h2 hne
    have hcongr : sumFin m (fun a => if hasEdge m (dualBipNet m net) b1 a &&
        hasEdge m (dualBipNet m net) b2 a then 1 else 0) =
        sumFin m (fun a => if hasEdge m net a b1 && hasEdge m net a b2 then 1 else 0) :=
      sumFin_congr fun a ha => by rw [hasEdge_dualBipNet ha h1 hbip, hasEdge_dualBipNet ha h2 hbip]
    rw [hcongr]
    exact hc4_rev b1 b2 h1 h2 hne
  have hdeg' : ∀ b, b < m → keepB b = true →
      dB ≤ sumFin m (fun a => if keepA a && hasEdge m (dualBipNet m net) b a then 1 else 0) := by
    intro b hb hkb
    have hcongr : sumFin m (fun a => if keepA a && hasEdge m (dualBipNet m net) b a then 1 else 0) =
        sumFin m (fun a => if keepA a && hasEdge m net a b then 1 else 0) :=
      sumFin_congr fun a ha => by rw [hasEdge_dualBipNet ha hb hbip]
    rw [hcongr]
    exact hdegB b hb hkb
  have hmain := c4free_induced_stray_bound (dualBipNet_bipartite hbip) hc4' hdeg' v'
  dsimp only at hmain
  rw [hdual_eq] at hmain
  have hk_eq : sumFin m (fun b => if keepB b && v' b then 1 else 0) +
      sumFin m (fun a => if keepA a && v' (m + a) then 1 else 0) = z := by
    have h1 : sumFin m (fun b => if keepB b && v' b then 1 else 0) =
        sumFin m (fun b => if keepB b && !v (m + b) then 1 else 0) :=
      sumFin_congr fun b hb => by simp [v', flipHalf, hb]
    have h2 : sumFin m (fun a => if keepA a && v' (m + a) then 1 else 0) =
        sumFin m (fun a => if keepA a && !v a then 1 else 0) :=
      sumFin_congr fun a ha => by simp [v', flipHalf, show ¬ (m + a < m) by omega, show m + a < 2 * m by omega]
    omega
  have hs_eq : sumFin m (fun b => if keepB b && applyCEs (dualBipNet m H') v' b then 1 else 0) = t := by
    apply sumFin_congr
    intro b hb
    have hd := applyCEs_dualBipNet (pruneBipartite_bipartite (keepA := keepA) (keepB := keepB) hbip) v (m + b)
    have hfm : flipHalf m (m + b) = b := by unfold flipHalf; simp [show ¬ (m + b < m) by omega, show m + b < 2 * m by omega]
    rw [hfm] at hd
    change (if keepB b && applyCEs (dualBipNet m H') v' b then 1 else 0) = if keepB b && !y (m + b) then 1 else 0
    rw [hd]
  rw [hk_eq, hs_eq] at hmain
  exact hmain ht

/-- **Theorem 4b (Unshifted White-Box Spectral Tanner Induced-Subgraph Stray Bound):**
    Given a pure bipartite network `net` whose full biadjacency satisfies the pure-`Nat` Tanner
    second-moment inequality `m * ∑_b deg_S(b)² ≤ m * sig2Sq * |S| + (d² - sig2Sq) * |S|²`
    (`sig2Sq ≤ d²`), arbitrary-subset bilateral pruning preserving minimum left degree `dA`
    satisfies `m * dA² * s ≤ (k - s) * (m * sig2Sq + (d² - sig2Sq) * s)` with zero `+δ` shift. -/
theorem tanner_induced_stray_bound {m d dA sig2Sq : Nat} (hsig : sig2Sq ≤ d ^ 2)
    {keepA keepB : Nat → Bool} {net : List (Nat × Nat)} (hbip : IsBipartiteNet m net)
    (htanner : ∀ S : Nat → Bool,
      let s := sumFin m (fun a => if S a then 1 else 0)
      m * sumFin m (fun b => codegFrom m (hasEdge m net) S b * codegFrom m (hasEdge m net) S b) ≤
        m * sig2Sq * s + (d ^ 2 - sig2Sq) * s * s)
    (hdegA : ∀ a, a < m → keepA a = true →
      dA ≤ sumFin m (fun b => if keepB b && hasEdge m net a b then 1 else 0))
    (v : Nat → Bool) :
    let H' := pruneBipartite m keepA keepB net
    let y := applyCEs H' v
    let k := sumFin m (fun a => if keepA a && v a then 1 else 0) +
             sumFin m (fun b => if keepB b && v (m + b) then 1 else 0)
    let s := sumFin m (fun a => if keepA a && y a then 1 else 0)
    m * dA ^ 2 * s ≤ (k - s) * (m * sig2Sq + (d ^ 2 - sig2Sq) * s) := by
  intro H' y k s
  by_cases hs0 : s = 0
  · simp [hs0]
  · let vAct : Nat → Bool := fun w =>
      if w < m then keepA w && v w else if w < 2 * m then keepB (w - m) && v w else false
    have hH'bip : IsBipartiteNet m H' := pruneBipartite_bipartite hbip
    have hyeq : ∀ w, (w < m ∧ keepA w = true) ∨ (m ≤ w ∧ w < 2 * m ∧ keepB (w - m) = true) →
        applyCEs H' vAct w = y w := by
      have hinv : ∀ (L : List (Nat × Nat)),
          (∀ g ∈ L, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m ∧ keepA g.1 = true ∧ keepB (g.2 - m) = true) →
          ∀ u1 u2 : Nat → Bool,
            (∀ w, (w < m ∧ keepA w = true) ∨ (m ≤ w ∧ w < 2 * m ∧ keepB (w - m) = true) → u1 w = u2 w) →
            ∀ w, (w < m ∧ keepA w = true) ∨ (m ≤ w ∧ w < 2 * m ∧ keepB (w - m) = true) →
              applyCEs L u1 w = applyCEs L u2 w := by
        intro L hL
        induction L with
        | nil => intro _ _ h; exact h
        | cons g rest ih =>
          have ⟨h1, h2, h3, hka, hkb⟩ := hL g (List.mem_cons_self ..)
          intro u1 u2 hu
          apply ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
          intro w hw
          simp only [applyCE, hu g.1 (Or.inl ⟨h1, hka⟩), hu g.2 (Or.inr ⟨h2, h3, hkb⟩), hu w hw]
      exact hinv H' (fun g hg => by
        have ⟨hm, hf⟩ := List.mem_filter.mp hg
        have ⟨h1, h2, h3⟩ := hbip g hm
        simp only [Bool.and_eq_true] at hf
        exact ⟨h1, h2, h3, hf.1, hf.2⟩) vAct v (fun w hw => by
        rcases hw with ⟨h1, hka⟩ | ⟨h2, h3, hkb⟩
        · simp [vAct, h1, hka]
        · simp [vAct, show ¬ (w < m) by omega, h3, hkb])
    let S : Nat → Bool := fun a => keepA a && y a
    let adj' : Nat → Nat → Bool := fun a b => keepA a && keepB b && hasEdge m net a b
    let Nmask : Nat → Bool := fun b => decide (0 < codegFrom m adj' S b)
    let N := sumFin m (fun b => if Nmask b then 1 else 0)
    let E := sumFin m (codegFrom m adj' S)
    let Q' := sumFin m (fun b => codegFrom m adj' S b * codegFrom m adj' S b)
    let Qfull := sumFin m (fun b => codegFrom m (hasEdge m net) S b * codegFrom m (hasEdge m net) S b)
    have hE_ge : s * dA ≤ E := by
      have hE_eq : E = sumFin m (fun a => if S a then
          sumFin m (fun b => if keepB b && hasEdge m net a b then 1 else 0) else 0) := by
        unfold E codegFrom
        rw [sumFin_swap]
        exact sumFin_congr fun a _ => by
          cases hka : keepA a <;> cases hya : y a <;> simp [S, adj', hka, hya, sumFin_zero]
      rw [hE_eq]
      calc
        s * dA = sumFin m (fun a => (if S a then 1 else 0) * dA) := (sumFin_mul_right ..).symm
        _ ≤ _ := sumFin_le fun a ha => by
          cases hka : keepA a <;> cases hya : y a <;>
            simp only [S, hka, hya, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul]
          · exact Nat.le_refl 0
          · exact Nat.le_refl 0
          · exact Nat.le_refl 0
          · exact hdegA a ha hka
    have hQ_mono : Q' ≤ Qfull :=
      sumFin_le fun b _ => by
        have hle : codegFrom m adj' S b ≤ codegFrom m (hasEdge m net) S b :=
          sumFin_le fun a _ => by
            by_cases h : (S a && adj' a b) = true
            · simp only [h, ↓reduceIte]
              have h' : (S a && hasEdge m net a b) = true := by
                simp only [S, adj', Bool.and_eq_true] at h ⊢
                exact ⟨h.1, h.2.2⟩
              simp [h']
            · simp only [h]; exact Nat.zero_le _
        exact Nat.mul_le_mul hle hle
    have hcs : E ^ 2 ≤ N * Q' :=
      nat_cauchy_schwarz_mask m Nmask (codegFrom m adj' S) (fun b _ h0 => by
        simp only [Nmask, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at h0; exact h0)
    have hN_le : N ≤ k - s := by
      have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hH'bip) vAct
      have hvAct_cnt : countOnesRange 0 (2 * m) vAct = k := by
        have hss := countOnesRange_add 0 m m vAct
        rw [show m + m = 2 * m by omega, Nat.zero_add] at hss
        rw [hss]
        have p1 : countOnesRange 0 m vAct = sumFin m (fun a => if keepA a && v a then 1 else 0) :=
          sumFin_congr fun a ha => by simp [vAct, ha]
        have p2 : countOnesRange m m vAct = sumFin m (fun b => if keepB b && v (m + b) then 1 else 0) :=
          sumFin_congr fun b hb => by simp [vAct, show ¬ (m + b < m) by omega, show m + b < 2 * m by omega]
        rw [p1, p2]
      have hsplit_out := countOnesRange_add 0 m m (applyCEs H' vAct)
      rw [show m + m = 2 * m by omega, Nat.zero_add] at hsplit_out
      have hleft : s ≤ countOnesRange 0 m (applyCEs H' vAct) :=
        sumFin_le fun a ha => by
          cases hka : keepA a
          · exact Nat.zero_le _
          · simp only [Nat.zero_add, Bool.true_and, hyeq a (Or.inl ⟨ha, hka⟩)]; exact Nat.le_refl _
      have hright : N ≤ countOnesRange m m (applyCEs H' vAct) :=
        sumFin_le fun b hb => by
          cases hnb : Nmask b
          · simp
          · simp only [Nmask, decide_eq_true_eq] at hnb
            rcases exists_of_sumFin_indicator_pos hnb with ⟨a, ha, hat⟩
            simp only [S, adj', Bool.and_eq_true] at hat
            have hya' : applyCEs H' vAct a = true := (hyeq a (Or.inl ⟨ha, hat.1.1⟩)).trans hat.1.2
            have hmem : (a, m + b) ∈ H' :=
              List.mem_filter.mpr ⟨hasEdge_iff.mp hat.2.2, by simp [hat.2.1.1, hat.2.1.2]⟩
            simp [bip_left_true_forces_right hH'bip hmem vAct hya']
      omega
    have htan := htanner S
    have hmul : s * (m * dA ^ 2 * s) ≤ s * (N * (m * sig2Sq + (d ^ 2 - sig2Sq) * s)) := by
      calc
        s * (m * dA ^ 2 * s) = m * (s * dA) ^ 2 := by
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ m * E ^ 2 := Nat.mul_le_mul_left m (by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact Nat.mul_le_mul hE_ge hE_ge)
        _ ≤ m * (N * Q') := Nat.mul_le_mul_left m hcs
        _ = N * (m * Q') := Nat.mul_left_comm m N Q'
        _ ≤ N * (m * Qfull) := Nat.mul_le_mul_left N (Nat.mul_le_mul_left m hQ_mono)
        _ ≤ N * (m * sig2Sq * s + (d ^ 2 - sig2Sq) * s * s) := Nat.mul_le_mul_left N htan
        _ = s * (N * (m * sig2Sq + (d ^ 2 - sig2Sq) * s)) := by
          simp [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have _ := hsig
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left hmul (by omega)) (Nat.mul_le_mul_right _ hN_le)

end HalverCore
