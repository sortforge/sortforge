module

/-!
# WengerHalvers: Bipartite Halver Characterization, Hourglass Separation, Power-of-2 Projected Wenger Towers & All-`m` Pinsker Halvers

Trusted statement surface for `WengerHalvers` (Anton Totomanov, *SortForge*, 2026).
Pure core Lean 4.35.0 (zero external dependencies) matching `proofs/WengerHalvers.lean`.
-/

@[expose] public section

namespace WengerHalvers

/-! ### Core Comparator Network & Halver Definitions -/

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w => if w = a then (v a && v b) else if w = b then (v a || v b) else v w

/-- Sequential evaluation of a comparator list on a Boolean wire array. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- Sum `f 0 + f 1 + ⋯ + f (n - 1)` in `Nat`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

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

/-- Pure bipartite `A → B` comparator network between `A = [0, m)` and `B = [m, 2 * m)`. -/
def IsBipartiteNet (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m

/-- Matching layer `{(i, m + π i) | i < m}`. -/
def matchingLayer (m : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, m + π i)

/-- Pure bipartite network starting with a perfect matching layer. -/
def IsMatchingFirstBipartite (m : Nat) (net : List (Nat × Nat)) : Prop :=
  IsBipartiteNet m net ∧ ∃ π suff, IsPerm m π ∧ net = matchingLayer m π ++ suff

/-- Certified two-sided matching-first bipartite halver on `2 * m` wires with an initial perfect
    matching and total comparator budget at most `deg * m`. -/
def IsCertifiedHalver (m deg : Nat) (sBound : Nat → Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  IsMatchingFirstBipartite m net ∧
  net.length ≤ deg * m ∧
  ∀ v : Nat → Bool, ∀ k, k ≤ m →
    (countOnesRange 0 (2 * m) v ≤ k → countOnesRange 0 m (applyCEs net v) ≤ sBound m k) ∧
    (countZerosRange 0 (2 * m) v ≤ k → countZerosRange m m (applyCEs net v) ≤ sBound m k)

/-- Bipartite adjacency indicator for `(i, m + j) ∈ net`. -/
def hasEdge (m : Nat) (net : List (Nat × Nat)) (i j : Nat) : Bool :=
  net.any fun g => g.1 == i && g.2 == m + j

/-- Membership of right vertex `j < m` in the neighborhood `Γ(S)` of `S ⊆ [0, m)`. -/
def inNbrhood (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) (j : Nat) : Bool :=
  (List.range m).any fun i => S i && hasEdge m net i j

/-- Neighborhood size `|Γ(S)|` of `S ⊆ [0, m)` in a bipartite network `net`. -/
def nbrCount (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) : Nat :=
  sumFin m (fun j => if inNbrhood m net S j then 1 else 0)

/-- `C₄`-freeness of a bipartite adjacency predicate on `m × m`. -/
def IsC4Free (m : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∀ a1 a2, a1 < m → a2 < m → a1 ≠ a2 →
    sumFin m (fun b => if adj a1 b && adj a2 b then 1 else 0) ≤ 1

/-! ### Explicit Power-of-2 Projected Wenger Tower Definitions -/

/-- Finite field `GF(2^r)` represented on `{0, …, 2^r - 1}` with bitwise XOR addition. -/
structure BinaryField (r : Nat) where
  hr : 1 ≤ r
  mul : Nat → Nat → Nat
  inv : Nat → Nat
  mul_lt : ∀ a b, a < 2 ^ r → b < 2 ^ r → mul a b < 2 ^ r
  inv_lt : ∀ a, a < 2 ^ r → inv a < 2 ^ r
  mul_zero : ∀ a, a < 2 ^ r → mul a 0 = 0
  mul_one : ∀ a, a < 2 ^ r → mul a 1 = a
  mul_comm : ∀ a b, a < 2 ^ r → b < 2 ^ r → mul a b = mul b a
  mul_assoc : ∀ a b c, a < 2 ^ r → b < 2 ^ r → c < 2 ^ r → mul (mul a b) c = mul a (mul b c)
  mul_xor_left : ∀ a b c, a < 2 ^ r → b < 2 ^ r → c < 2 ^ r →
    mul a (b ^^^ c) = mul a b ^^^ mul a c
  mul_inv_cancel : ∀ a, a < 2 ^ r → a ≠ 0 → mul a (inv a) = 1

/-- Field power `a^k` in `BinaryField r`. -/
def BinaryField.fpow {r : Nat} (F : BinaryField r) (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => F.mul (F.fpow a k) a

/-- Least-significant bit `x &&& 1 == 1`. -/
def bit0 (x : Nat) : Bool := (x &&& 1) == 1

/-- Extract the `k`-th `r`-bit coordinate of `x`. -/
def coord (r x k : Nat) : Nat := (x >>> (r * k)) % 2 ^ r

/-- Pack polynomial coordinates `(a, a u, …, a u^k)` into `(k + 1) * r` bits. -/
def wengerPolyPack {r : Nat} (F : BinaryField r) (a u : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => wengerPolyPack F a u k + F.mul a (F.fpow u (k + 1)) * 2 ^ (r * (k + 1))

/-- Bit-packed `t`-bit projection of `x ∈ GF(2^r)` (an `F₂`-linear projection for `t ≤ r`,
    where each `2^j` lies in the field carrier `{0, …, 2^r - 1}`). -/
def projBits {r : Nat} (F : BinaryField r) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, x => projBits F j x + (if bit0 (F.mul (2 ^ j) x) then 1 else 0) * 2 ^ j

/-- Offset map for the `F₂`-projected Wenger graph `W'_{m,t}(2^r)`. -/
def wengerOffset {r : Nat} (F : BinaryField r) (m t a u : Nat) : Nat :=
  wengerPolyPack F a u m + projBits F t (F.mul a (F.fpow u (m + 1))) * 2 ^ (r * (m + 1))

/-- Half-size `M = 2^(r * (m + 1) + t)` of `W'_{m,t}(2^r)`. -/
def wengerHalfSize (r m t : Nat) : Nat := 2 ^ (r * (m + 1) + t)

/-- Spectral multiplicity parameter `μ = m` (`t = 0`) or `m + 1` (`t > 0`). -/
def wengerMu (m t : Nat) : Nat := if t = 0 then m else m + 1

/-- Matching permutation `c` of `W'_{m,t}(2^r)` on `[0, wengerHalfSize r m t)`. -/
def wengerPerm {r : Nat} (F : BinaryField r) (m t c p : Nat) : Nat :=
  p ^^^ wengerOffset F m t c (coord r p 0)

/-- Explicit matching-first Wenger halver `W'_{m,t}(2^r)` on `2 * 2^(r*(m+1)+t)` wires formed by
    concatenating `2^r` perfect matching layers (total size `2^r * wengerHalfSize r m t`). -/
def wengerNet {r : Nat} (F : BinaryField r) (m t : Nat) : List (Nat × Nat) :=
  (List.range (2 ^ r)).flatMap fun c => matchingLayer (wengerHalfSize r m t) (wengerPerm F m t c)

/-- Largest `s ≤ k` obeying the division-free Tanner inequality `M q s ≤ (k - s)(μ M + (q - μ) s)`. -/
def wengerStrayAux (q μ M k : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if M * q * (s + 1) ≤ (k - (s + 1)) * (μ * M + (q - μ) * (s + 1)) then s + 1
             else wengerStrayAux q μ M k s

/-- Division-free Tanner stray upper bound for `W'_{m,t}(q)`. -/
def wengerStrayBound (q μ M k : Nat) : Nat :=
  wengerStrayAux q μ M k k

/-! ### Pure-`Nat` Pinsker Counting Definitions -/

/-- Factorial `n!` in `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient `C(n, k)` in `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Falling factorial `n * (n - 1) * ⋯ * (n - k + 1)` in `Nat`. -/
def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fallFact (n - 1) k

/-- Largest `t = k - s` across `k ≤ m` where `sb k < s`. -/
def maxBadTAux (sb : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if sb (k + 1) < s then (k + 1) - s else maxBadTAux sb s k

/-- Worst-case forbidden neighborhood size `t` for left-set size `s`. -/
def maxBadT (m : Nat) (sb : Nat → Nat) (s : Nat) : Nat :=
  maxBadTAux sb s m

/-- Exact finite-counting Pinsker summand for `(m, d, s, t)`. -/
def pinskerTerm (m d s t : Nat) : Nat :=
  if s ≤ t ∧ s + t ≤ m then
    choose m t * choose t s * (fallFact t s * fact (m - s)) ^ (d - 1)
  else 0

/-- Exact finite-counting union-bound sufficient condition for a matching-first halver with
    total comparator budget at most `d * m`. -/
def PinskerExactCond (m d : Nat) (sBound : Nat → Nat → Nat) : Prop :=
  2 * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) < (fact m) ^ (d - 1)

/-- Binomial sufficient condition for a matching-first halver on `2 * m` wires with total
    comparator budget at most `d * m`. -/
def PinskerBinomCond (m d : Nat) (sBound : Nat → Nat → Nat) : Prop :=
  ∀ s, 1 ≤ s → s ≤ m →
    let t := maxBadT m (sBound m) s
    s ≤ t → s + t ≤ m →
      m * choose m t * (choose t s) ^ d < (choose m s) ^ (d - 1)

/-- Pure-`Nat` binary-entropy sufficient condition (used with `d ≥ 2`) for a matching-first halver
    with total comparator budget at most `d * m`. -/
def PinskerEntropyCond (m d : Nat) (sBound : Nat → Nat → Nat) : Prop :=
  ∀ s, 1 ≤ s → s ≤ m →
    let t := maxBadT m (sBound m) s
    s ≤ t → s + t ≤ m →
      m * choose m t * (choose t s) ^ d < (choose m s) ^ (d - 1) ∨
      m * (m + 1) ^ (d - 1) * t ^ ((d - 1) * t) * (m - s) ^ ((d - 1) * (m - s)) <
        s ^ s * (t - s) ^ (d * (t - s)) * (m - t) ^ (m - t) * m ^ ((d - 2) * m)

/-! ### Headline Challenge Theorems -/

/-- Exact necessary-and-sufficient neighborhood characterization of strays in any pure bipartite
    comparator network, independent of gate ordering or edge multiplicities. -/
theorem bipartite_stray_iff_neighborhood (m k s : Nat) (hk : k ≤ 2 * m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) :
    (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧ s ≤ countOnesRange 0 m (applyCEs net v)) ↔
    (∃ S : Nat → Bool, sumFin m (fun i => if S i then 1 else 0) = s ∧ s + nbrCount m net S ≤ k) := by
  sorry

/-- Universal `k / (D + 1)` stray lower bound for all pure bipartite networks of size `≤ D * m`. -/
theorem bipartite_universal_lower_bound (m D k : Nat) (hk : k ≤ m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ D * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧
      k / (D + 1) ≤ countOnesRange 0 m (applyCEs net v) := by
  sorry

/-- Every pure bipartite network of size `≤ D * m` (`D < m`) leaks a stray at weight `D + 1`. -/
theorem bipartite_zero_stray_threshold_le (m D : Nat) (hDm : D < m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ D * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = D + 1 ∧
      1 ≤ countOnesRange 0 m (applyCEs net v) := by
  sorry

/-- Unconditional 32-wire (`m = 16`, `96` comparators) non-bipartite Hourglass separation:
    achieves 0 strays on both sides for all weights `k ≤ 8`, strictly beating every
    96-comparator pure bipartite halver. -/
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
  sorry

/-- Explicit power-of-2 `F₂`-projected Wenger tower `W'_{m,t}(2^r)` Tanner-certified halver theorem
    (pure-`Int` Walsh–Hadamard spectral bound `σ₂² ≤ μ * 2^r`). -/
theorem wengerNet_certified {r : Nat} (F : BinaryField r) {m t : Nat}
    (ht : t ≤ r) (hμ : wengerMu m t ≤ 2 ^ r) :
    IsCertifiedHalver (wengerHalfSize r m t) (2 ^ r)
      (wengerStrayBound (2 ^ r) (wengerMu m t)) (wengerNet F m t) ∧
    (wengerNet F m t).length = 2 ^ r * wengerHalfSize r m t := by
  sorry

/-- `C₄`-freeness of all `m = 1` Wenger halvers `W'_{1,t}(2^r)` (for `t = 0`, the incidence graph
    of affine points and nonvertical affine lines over `GF(2^r)`; for `0 < t ≤ r`, its `F₂`-linear
    projection; and also covering the unrestricted bit-packed extension `t > r`). -/
theorem wenger1_c4free {r : Nat} (F : BinaryField r) {t : Nat} :
    IsC4Free (wengerHalfSize r 1 t) (hasEdge (wengerHalfSize r 1 t) (wengerNet F 1 t)) := by
  sorry

/-- Concrete certified power-of-2 Wenger halver instances across 32, 128, 512, 1024, 2048, and
    8192 wires (`C₄`-free unprojected `m = 1` incidence graphs of affine points and nonvertical
    affine lines over `GF(4)`, `GF(8)`, `GF(16)`, plus `W'_2(4)`, `W'_2(8)`, `W'_{2,1}(8)`,
    and `W'_2(16)`). -/
theorem exists_concrete_wenger_halvers :
    (∃ net, IsCertifiedHalver 16 4 (wengerStrayBound 4 1) net ∧ net.length = 64 ∧ IsC4Free 16 (hasEdge 16 net)) ∧
    (∃ net, IsCertifiedHalver 64 8 (wengerStrayBound 8 1) net ∧ net.length = 512 ∧ IsC4Free 64 (hasEdge 64 net)) ∧
    (∃ net, IsCertifiedHalver 64 4 (wengerStrayBound 4 2) net ∧ net.length = 256) ∧
    (∃ net, IsCertifiedHalver 256 16 (wengerStrayBound 16 1) net ∧ net.length = 4096 ∧ IsC4Free 256 (hasEdge 256 net)) ∧
    (∃ net, IsCertifiedHalver 512 8 (wengerStrayBound 8 2) net ∧ net.length = 4096) ∧
    (∃ net, IsCertifiedHalver 1024 8 (wengerStrayBound 8 3) net ∧ net.length = 8192) ∧
    (∃ net, IsCertifiedHalver 4096 16 (wengerStrayBound 16 2) net ∧ net.length = 65536) := by
  sorry

/-- Unconditional all-`m` (`m ≥ 1`, `d ≥ 1`) existence of a matching-first halver with total
    comparator budget `≤ d * m` under `PinskerExactCond` (witnessed in the proof by a union of `d`
    perfect matchings, counting repeated edges toward comparator budget). -/
theorem exists_pinsker_halver_exact_nat (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerExactCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  sorry

/-- Unconditional all-`m` (`m ≥ 1`, `d ≥ 1`) existence of a matching-first halver with total
    comparator budget `≤ d * m` under the binomial criterion `PinskerBinomCond`. -/
theorem exists_pinsker_halver_nat (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerBinomCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  sorry

/-- Unconditional all-`m` (`m ≥ 1`, `d ≥ 2`) existence of a matching-first halver with total
    comparator budget `≤ d * m` under the pure-`Nat` entropy criterion `PinskerEntropyCond`. -/
theorem exists_pinsker_halver_entropy_nat (m d : Nat) (hm : 0 < m) (hd : 2 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerEntropyCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  sorry

/-- Unconditional all-`m` (`m ≥ 1`) existence of a matching-first linear `ε`-halver with stray
    bound `k / (r + 1)` and total comparator budget `≤ d * m`, under `r ≥ 1`, `d ≥ r + 1`, and
    the numerical inequality `hconst : 4 * 3^(r + 1) * r * r^(d - 1 - r) ≤ (r + 1)^(d - 1 - r)`. -/
theorem exists_linear_eps_halver_nat (m r d : Nat) (hm : 0 < m) (hr : 1 ≤ r) (hd : r + 1 ≤ d)
    (hconst : 4 * 3 ^ (r + 1) * r * r ^ (d - 1 - r) ≤ (r + 1) ^ (d - 1 - r)) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d (fun _ k => k / (r + 1)) net := by
  sorry

end WengerHalvers

end
