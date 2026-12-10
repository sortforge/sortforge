module

import HalverCore
import AlgebraicHalvers

/-!
# WengerHalvers: Bipartite Halver Characterization, Hourglass Separation, Power-of-2 Projected Wenger Towers & All-`m` Pinsker Halvers

Zero-external-dependency Palomar facade matching `proofs/palomar/WengerHalvers/Challenge.lean`
verbatim, delegating all 11 headline theorems to the internal proof modules `HalverCore` and
`AlgebraicHalvers`.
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

/-! ### Private Bridge Lemmas -/

private def toCoreField {r : Nat} (F : BinaryField r) : AlgebraicHalvers.BinaryField r where
  hr := F.hr
  mul := F.mul
  inv := F.inv
  mul_lt := F.mul_lt
  inv_lt := F.inv_lt
  mul_zero := F.mul_zero
  mul_one := F.mul_one
  mul_comm := F.mul_comm
  mul_assoc := F.mul_assoc
  mul_xor_left := F.mul_xor_left
  mul_inv_cancel := F.mul_inv_cancel

private theorem applyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = HalverCore.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem sumFin_eq (n : Nat) (f : Nat → Nat) :
    sumFin n f = HalverCore.sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, HalverCore.sumFin, ih]

private theorem countOnesRange_eq (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = HalverCore.countOnesRange start len v :=
  sumFin_eq len _

private theorem countZerosRange_eq (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v = HalverCore.countZerosRange start len v :=
  sumFin_eq len _

private theorem nbrCount_eq (m : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) :
    nbrCount m net S = HalverCore.nbrCount m net S :=
  sumFin_eq m _

private theorem hasEdge_eq (m : Nat) (net : List (Nat × Nat)) :
    hasEdge m net = HalverCore.hasEdge m net := rfl

private theorem isC4Free_iff (m : Nat) (adj : Nat → Nat → Bool) :
    IsC4Free m adj ↔ HalverCore.IsC4Free m adj := by
  simp only [IsC4Free, HalverCore.IsC4Free, sumFin_eq]

private theorem isCertifiedHalver_iff (m deg : Nat) (sBound : Nat → Nat → Nat) (net : List (Nat × Nat)) :
    IsCertifiedHalver m deg sBound net ↔ HalverCore.IsCertifiedHalver m deg sBound net := by
  simp only [IsCertifiedHalver, HalverCore.IsCertifiedHalver, IsMatchingFirstBipartite,
    HalverCore.IsMatchingFirstBipartite, IsBipartiteNet, HalverCore.IsBipartiteNet,
    IsPerm, HalverCore.IsPerm, matchingLayer, HalverCore.matchingLayer,
    countOnesRange_eq, countZerosRange_eq, applyCEs_eq]

private theorem fpow_eq {r : Nat} (F : BinaryField r) (a k : Nat) :
    F.fpow a k = (toCoreField F).fpow a k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [BinaryField.fpow, AlgebraicHalvers.BinaryField.fpow, toCoreField, ih]

private theorem wengerPolyPack_eq {r : Nat} (F : BinaryField r) (a u k : Nat) :
    wengerPolyPack F a u k = AlgebraicHalvers.wengerPolyPack (toCoreField F) a u k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [wengerPolyPack, AlgebraicHalvers.wengerPolyPack, toCoreField, fpow_eq, ih]

private theorem projBits_eq {r : Nat} (F : BinaryField r) (j x : Nat) :
    projBits F j x = AlgebraicHalvers.projBits (toCoreField F) j x := by
  induction j with
  | zero => rfl
  | succ n ih => simp [projBits, AlgebraicHalvers.projBits, bit0, AlgebraicHalvers.bit0, toCoreField, ih]

private theorem wengerNet_eq {r : Nat} (F : BinaryField r) (m t : Nat) :
    wengerNet F m t = AlgebraicHalvers.wengerNet (toCoreField F) m t := by
  simp only [wengerNet, AlgebraicHalvers.wengerNet, matchingLayer, HalverCore.matchingLayer,
    wengerHalfSize, AlgebraicHalvers.wengerHalfSize, wengerPerm, AlgebraicHalvers.wengerPerm,
    wengerOffset, AlgebraicHalvers.wengerOffset, coord, AlgebraicHalvers.coord,
    wengerPolyPack_eq, projBits_eq, fpow_eq, toCoreField]

private theorem wengerStrayAux_eq (q μ M k s : Nat) :
    wengerStrayAux q μ M k s = AlgebraicHalvers.wengerStrayAux q μ M k s := by
  induction s with
  | zero => rfl
  | succ n ih => simp [wengerStrayAux, AlgebraicHalvers.wengerStrayAux, ih]

private theorem wengerStrayBound_eq (q μ : Nat) :
    wengerStrayBound q μ = AlgebraicHalvers.wengerStrayBound q μ := by
  funext M k
  exact wengerStrayAux_eq q μ M k k

private theorem fact_eq (n : Nat) : fact n = AlgebraicHalvers.fact n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [fact, AlgebraicHalvers.fact, ih]

private theorem choose_eq (n k : Nat) : choose n k = AlgebraicHalvers.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k with | zero => rfl | succ k => simp [choose, AlgebraicHalvers.choose, ih]

private theorem fallFact_eq (n k : Nat) : fallFact n k = AlgebraicHalvers.fallFact n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [fallFact, AlgebraicHalvers.fallFact, ih]

private theorem maxBadTAux_eq (sb : Nat → Nat) (s k : Nat) :
    maxBadTAux sb s k = AlgebraicHalvers.maxBadTAux sb s k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [maxBadTAux, AlgebraicHalvers.maxBadTAux, ih]

private theorem pinskerTerm_eq (m d s t : Nat) :
    pinskerTerm m d s t = AlgebraicHalvers.pinskerTerm m d s t := by
  simp only [pinskerTerm, AlgebraicHalvers.pinskerTerm, choose_eq, fallFact_eq, fact_eq]

private theorem pinskerExactCond_iff (m d : Nat) (sBound : Nat → Nat → Nat) :
    PinskerExactCond m d sBound ↔ AlgebraicHalvers.PinskerExactCond m d sBound := by
  simp only [PinskerExactCond, AlgebraicHalvers.PinskerExactCond, sumFin_eq, fact_eq,
    maxBadT, AlgebraicHalvers.maxBadT, maxBadTAux_eq, pinskerTerm_eq]

private theorem pinskerBinomCond_iff (m d : Nat) (sBound : Nat → Nat → Nat) :
    PinskerBinomCond m d sBound ↔ AlgebraicHalvers.PinskerBinomCond m d sBound := by
  simp only [PinskerBinomCond, AlgebraicHalvers.PinskerBinomCond, choose_eq,
    maxBadT, AlgebraicHalvers.maxBadT, maxBadTAux_eq]

private theorem pinskerEntropyCond_iff (m d : Nat) (sBound : Nat → Nat → Nat) :
    PinskerEntropyCond m d sBound ↔ AlgebraicHalvers.PinskerEntropyCond m d sBound := by
  simp only [PinskerEntropyCond, AlgebraicHalvers.PinskerEntropyCond, choose_eq,
    maxBadT, AlgebraicHalvers.maxBadT, maxBadTAux_eq]

/-! ### Headline Challenge Theorems -/

theorem bipartite_stray_iff_neighborhood (m k s : Nat) (hk : k ≤ 2 * m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) :
    (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧ s ≤ countOnesRange 0 m (applyCEs net v)) ↔
    (∃ S : Nat → Bool, sumFin m (fun i => if S i then 1 else 0) = s ∧ s + nbrCount m net S ≤ k) := by
  simpa only [countOnesRange_eq, applyCEs_eq, sumFin_eq, nbrCount_eq] using
    HalverCore.bipartite_stray_iff_neighborhood m k s hk net hbip

theorem bipartite_universal_lower_bound (m D k : Nat) (hk : k ≤ m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ D * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧
      k / (D + 1) ≤ countOnesRange 0 m (applyCEs net v) := by
  simpa only [countOnesRange_eq, applyCEs_eq] using
    HalverCore.bipartite_universal_lower_bound m D k hk net hbip hlen

theorem bipartite_zero_stray_threshold_le (m D : Nat) (hDm : D < m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ D * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = D + 1 ∧
      1 ≤ countOnesRange 0 m (applyCEs net v) := by
  simpa only [countOnesRange_eq, applyCEs_eq] using
    HalverCore.bipartite_zero_stray_threshold_le m D hDm net hbip hlen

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
  simpa only [countOnesRange_eq, countZerosRange_eq, applyCEs_eq, IsBipartiteNet, HalverCore.IsBipartiteNet] using
    HalverCore.exists_hourglass32_beats_bipartite

theorem wengerNet_certified {r : Nat} (F : BinaryField r) {m t : Nat}
    (ht : t ≤ r) (hμ : wengerMu m t ≤ 2 ^ r) :
    IsCertifiedHalver (wengerHalfSize r m t) (2 ^ r)
      (wengerStrayBound (2 ^ r) (wengerMu m t)) (wengerNet F m t) ∧
    (wengerNet F m t).length = 2 ^ r * wengerHalfSize r m t := by
  rw [wengerNet_eq, isCertifiedHalver_iff, wengerStrayBound_eq]
  exact ⟨AlgebraicHalvers.wengerNet_certified (toCoreField F) ht hμ,
         AlgebraicHalvers.wengerNet_length (toCoreField F) m t⟩

theorem wenger1_c4free {r : Nat} (F : BinaryField r) {t : Nat} :
    IsC4Free (wengerHalfSize r 1 t) (hasEdge (wengerHalfSize r 1 t) (wengerNet F 1 t)) := by
  rw [wengerNet_eq, isC4Free_iff]
  exact AlgebraicHalvers.wenger1_c4free (toCoreField F) (t := t)

theorem exists_concrete_wenger_halvers :
    (∃ net, IsCertifiedHalver 16 4 (wengerStrayBound 4 1) net ∧ net.length = 64 ∧ IsC4Free 16 (hasEdge 16 net)) ∧
    (∃ net, IsCertifiedHalver 64 8 (wengerStrayBound 8 1) net ∧ net.length = 512 ∧ IsC4Free 64 (hasEdge 64 net)) ∧
    (∃ net, IsCertifiedHalver 64 4 (wengerStrayBound 4 2) net ∧ net.length = 256) ∧
    (∃ net, IsCertifiedHalver 256 16 (wengerStrayBound 16 1) net ∧ net.length = 4096 ∧ IsC4Free 256 (hasEdge 256 net)) ∧
    (∃ net, IsCertifiedHalver 512 8 (wengerStrayBound 8 2) net ∧ net.length = 4096) ∧
    (∃ net, IsCertifiedHalver 1024 8 (wengerStrayBound 8 3) net ∧ net.length = 8192) ∧
    (∃ net, IsCertifiedHalver 4096 16 (wengerStrayBound 16 2) net ∧ net.length = 65536) := by
  refine ⟨⟨AlgebraicHalvers.affinePlaneNet AlgebraicHalvers.gf4, ?_⟩,
          ⟨AlgebraicHalvers.affinePlaneNet AlgebraicHalvers.gf8, ?_⟩,
          ⟨AlgebraicHalvers.wengerNet AlgebraicHalvers.gf4 2 0, ?_⟩,
          ⟨AlgebraicHalvers.affinePlaneNet AlgebraicHalvers.gf16, ?_⟩,
          ⟨AlgebraicHalvers.wengerNet AlgebraicHalvers.gf8 2 0, ?_⟩,
          ⟨AlgebraicHalvers.wengerNet AlgebraicHalvers.gf8 2 1, ?_⟩,
          ⟨AlgebraicHalvers.wengerNet AlgebraicHalvers.gf16 2 0, ?_⟩⟩
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq, isC4Free_iff, hasEdge_eq] using AlgebraicHalvers.ag2_4_halver_certified
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq, isC4Free_iff, hasEdge_eq] using AlgebraicHalvers.ag2_8_halver_certified
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq] using AlgebraicHalvers.wenger_W2_4_certified
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq, isC4Free_iff, hasEdge_eq] using AlgebraicHalvers.ag2_16_halver_certified
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq] using AlgebraicHalvers.wenger_W2_8_certified
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq] using AlgebraicHalvers.wenger_W2_1_8_certified
  · simpa only [isCertifiedHalver_iff, wengerStrayBound_eq] using AlgebraicHalvers.wenger_W2_16_certified

theorem exists_pinsker_halver_exact_nat (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerExactCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  rcases AlgebraicHalvers.exists_pinsker_halver_exact_nat m d hm hd sBound
      ((pinskerExactCond_iff _ _ _).mp hcond) with ⟨net, hnet⟩
  exact ⟨net, (isCertifiedHalver_iff _ _ _ _).mpr hnet⟩

theorem exists_pinsker_halver_nat (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerBinomCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  rcases AlgebraicHalvers.exists_pinsker_halver_nat m d hm hd sBound
      ((pinskerBinomCond_iff _ _ _).mp hcond) with ⟨net, hnet⟩
  exact ⟨net, (isCertifiedHalver_iff _ _ _ _).mpr hnet⟩

theorem exists_pinsker_halver_entropy_nat (m d : Nat) (hm : 0 < m) (hd : 2 ≤ d)
    (sBound : Nat → Nat → Nat) (hcond : PinskerEntropyCond m d sBound) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  rcases AlgebraicHalvers.exists_pinsker_halver_entropy_nat m d hm hd sBound
      ((pinskerEntropyCond_iff _ _ _).mp hcond) with ⟨net, hnet⟩
  exact ⟨net, (isCertifiedHalver_iff _ _ _ _).mpr hnet⟩

theorem exists_linear_eps_halver_nat (m r d : Nat) (hm : 0 < m) (hr : 1 ≤ r) (hd : r + 1 ≤ d)
    (hconst : 4 * 3 ^ (r + 1) * r * r ^ (d - 1 - r) ≤ (r + 1) ^ (d - 1 - r)) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d (fun _ k => k / (r + 1)) net := by
  rcases AlgebraicHalvers.exists_linear_eps_halver_nat m r d hm hr hd hconst with ⟨net, hnet⟩
  exact ⟨net, (isCertifiedHalver_iff _ _ _ _).mpr hnet⟩

#print axioms bipartite_stray_iff_neighborhood
#print axioms bipartite_universal_lower_bound
#print axioms bipartite_zero_stray_threshold_le
#print axioms exists_hourglass32_beats_bipartite
#print axioms wengerNet_certified
#print axioms wenger1_c4free
#print axioms exists_concrete_wenger_halvers
#print axioms exists_pinsker_halver_exact_nat
#print axioms exists_pinsker_halver_nat
#print axioms exists_pinsker_halver_entropy_nat
#print axioms exists_linear_eps_halver_nat

end WengerHalvers

end
