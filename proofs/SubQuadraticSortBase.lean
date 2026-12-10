module

public import HalverCore
public import AlgebraicHalvers
public import SubQuadraticSortCert

/-!
# SubQuadraticSortBase: Core Combinatorial, Bitonic, AM-GM `log₂`, Chernoff-Pinsker & Spectral Foundations

Pure core Lean 4.35.0 (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`,
standard axioms only) establishing the shared mathematical foundations for `SubQuadraticSortCore`:
1. Bridge lemmas for `SubQuadraticSortCert` (`ceilDiv`, `muSC`, `allRange`, `QTree.get`, `getCol`).
2. All-`2^k` Bitonic sorting network + top-sentinel pruning to arbitrary `n ≤ 2^k`.
3. 180°-reversal + Boolean-complement duality (`revNet`) for `rzag`.
4. Power-of-2 AM-GM (`amgm_pow2`) and certified soundness of `log2Dn` / `log2Up`.
5. Deterministic `K_{1, k}` star peel, balanced 2-sided (`33/100`) and asymmetric `(d_L, d_R)`-biregular
   1-sided (`199/400`) Chernoff-Pinsker halver existence, plus soundness of `chEntryOk`, `chTinyAOk`,
   `verifySlopeBoxes`, `verifyCurveChunk`, and `verifyCorePeelB`.
6. Exact division-free spectral Tanner soundness (`specEntryOk`, `specEvalTab`, `specSlopeOk`,
   `bpSlopeWithWits`, `bpLeak`, `bpSpill`, `checkSpecPeelB`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SubQuadraticSortBase

open HalverCore AlgebraicHalvers SubQuadraticSortCert

/-! ### Section 1: Primitive `SubQuadraticSortCert` Bridge Lemmas -/

theorem eagerReduce_eq {α : Type} (x : α) : eagerReduce x = x := rfl

private theorem ble_eq_false {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]
    have : ¬ a ≤ b := by simpa [h] using (Nat.ble_eq (x := a) (y := b))
    omega
  · simp only [Bool.true_eq_false, false_iff]
    have : a ≤ b := Nat.ble_eq.mp h; omega

private theorem blt_eq_false {a b : Nat} : Nat.blt a b = false ↔ b ≤ a := by
  cases h : Nat.blt a b
  · simp only [true_iff]
    have : ¬ a < b := by simpa [h] using (Nat.blt_eq (x := a) (y := b))
    omega
  · simp only [Bool.true_eq_false, false_iff]
    have : a < b := Nat.blt_eq.mp h; omega

private theorem beq_eq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]; intro he; subst he; simp at h
  · simp [Nat.eq_of_beq_eq_true h]

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

theorem natMin_eq_min (a b : Nat) : natMin a b = min a b := by
  unfold natMin
  cases h : Nat.ble a b
  · exact (Nat.min_eq_right (Nat.le_of_lt (ble_eq_false.mp h))).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm

theorem natMax_eq_max (a b : Nat) : natMax a b = max a b := by
  unfold natMax
  cases h : Nat.ble a b
  · exact (Nat.max_eq_left (Nat.le_of_lt (ble_eq_false.mp h))).symm
  · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm

theorem ceilDiv_zero (b : Nat) : ceilDiv 0 b = 0 := rfl

theorem ceilDiv_eq_div {a b : Nat} (ha : 0 < a) : ceilDiv a b = (a + b - 1) / b := by
  cases a with
  | zero => omega
  | succ n => rfl

theorem ceilDiv_spec {a b : Nat} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  cases a with
  | zero => simp [ceilDiv]
  | succ n =>
    rw [ceilDiv_eq_div (Nat.succ_pos n)]
    have hdm := Nat.div_add_mod (n + 1 + b - 1) b
    have hmod := Nat.mod_lt (n + 1 + b - 1) hb
    simp only [Nat.succ_eq_add_one]
    omega

theorem ceilDiv_le_iff {a b c : Nat} (hb : 0 < b) : ceilDiv a b ≤ c ↔ a ≤ b * c := by
  constructor
  · intro h
    exact Nat.le_trans (ceilDiv_spec hb) (Nat.mul_le_mul_left b h)
  · intro h
    cases a with
    | zero => simp [ceilDiv]
    | succ n =>
      rw [ceilDiv_eq_div (Nat.succ_pos n)]
      have hle : n + 1 + b - 1 < b * (c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hdiv := Nat.div_lt_of_lt_mul hle
      simp only [Nat.succ_eq_add_one]
      omega

theorem ceilDiv_mono_left {a1 a2 b : Nat} (hb : 0 < b) (h : a1 ≤ a2) :
    ceilDiv a1 b ≤ ceilDiv a2 b :=
  (ceilDiv_le_iff hb).mpr (Nat.le_trans h (ceilDiv_spec hb))

theorem muSC_spec (a b : Nat) : a * b ≤ SC * muSC a b :=
  ceilDiv_spec (by decide : 0 < SC)

theorem muSC_le_iff (a b c : Nat) : muSC a b ≤ c ↔ a * b ≤ SC * c :=
  ceilDiv_le_iff (by decide : 0 < SC)

theorem muSC_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    muSC a1 b1 ≤ muSC a2 b2 :=
  ceilDiv_mono_left (by decide : 0 < SC) (Nat.mul_le_mul ha hb)

theorem allRangeAux_true {fuel lo hi : Nat} {p : Nat → Bool}
    (h : allRangeAux fuel lo hi p = true) :
    ∀ i, lo ≤ i → i < hi → p i = true := by
  induction fuel generalizing lo hi with
  | zero => simp [allRangeAux] at h
  | succ k ih =>
    intro i hlo hhi
    simp only [allRangeAux] at h
    have h1 : Nat.ble hi lo = false := by
      cases hb : Nat.ble hi lo
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    rw [h1] at h
    cases heq : Nat.beq (Nat.add lo 1) hi
    · rw [heq, eagerReduce_eq] at h
      have hne : lo + 1 ≠ hi := by
        intro he; rw [show Nat.add lo 1 = hi from he] at heq; simp at heq
      let mid := Nat.shiftRight (Nat.add lo hi) 1
      have hmid_eq : mid = (lo + hi) / 2 := Nat.shiftRight_eq_div_pow (lo + hi) 1
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      cases hl : allRangeAux k lo mid p
      · change (match allRangeAux k lo mid p with | true => allRangeAux k mid hi p | false => false) = true at h
        rw [hl] at h; cases h
      · change (match allRangeAux k lo mid p with | true => allRangeAux k mid hi p | false => false) = true at h
        rw [hl] at h
        by_cases him : i < mid
        · exact ih hl i hlo him
        · exact ih h i (by omega) hhi
    · rw [heq] at h
      have he : lo + 1 = hi := Nat.eq_of_beq_eq_true heq
      have hil : i = lo := by omega
      subst hil
      simpa [eagerReduce_eq] using h

theorem allRange_true {lo hi : Nat} {p : Nat → Bool} (h : allRange lo hi p = true) :
    ∀ i, lo ≤ i → i < hi → p i = true :=
  allRangeAux_true h

/-! ### Section 2: All-`2^k` Bitonic Sorting Network & Top-Sentinel Pruning -/

/-- Mirrored butterfly layer `(off + i, off + 2 * half - 1 - i)` for `i < half`. -/
def bitonicMirror (off half : Nat) : List (Nat × Nat) :=
  (List.range half).map fun i => (off + i, off + 2 * half - 1 - i)

/-- Half-cleaner layer `(off + i, off + half + i)` for `i < half`. -/
def bitonicHalfClean (off half : Nat) : List (Nat × Nat) :=
  (List.range half).map fun i => (off + i, off + half + i)

/-- Bitonic merge network on `[off, off + 2^k)`. -/
def bitonicMerge (off : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => bitonicHalfClean off (2 ^ k) ++ bitonicMerge off k ++ bitonicMerge (off + 2 ^ k) k

/-- Full Batcher Bitonic sorting network on `[off, off + 2^k)` using mirrored butterflies. -/
def bitonicSort (off : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 =>
    bitonicSort off k ++ bitonicSort (off + 2 ^ k) k ++
    bitonicMirror off (2 ^ k) ++ bitonicMerge off k ++ bitonicMerge (off + 2 ^ k) k

theorem bitonicMirror_length (off half : Nat) : (bitonicMirror off half).length = half := by
  simp [bitonicMirror]

theorem bitonicHalfClean_length (off half : Nat) : (bitonicHalfClean off half).length = half := by
  simp [bitonicHalfClean]

theorem bitonicMerge_length (off k : Nat) : 2 * (bitonicMerge off k).length = k * 2 ^ k := by
  induction k generalizing off with
  | zero => simp [bitonicMerge]
  | succ k ih =>
    simp only [bitonicMerge, List.length_append, bitonicHalfClean_length]
    have h1 := ih off
    have h2 := ih (off + 2 ^ k)
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (k * 2 ^ k) 2]
    omega

theorem bitonicSort_length (off k : Nat) : 4 * (bitonicSort off k).length = k * (k + 1) * 2 ^ k := by
  induction k generalizing off with
  | zero => simp [bitonicSort]
  | succ k ih =>
    simp only [bitonicSort, List.length_append, bitonicMirror_length]
    have hs1 := ih off
    have hs2 := ih (off + 2 ^ k)
    have hm1 := bitonicMerge_length off k
    have hm2 := bitonicMerge_length (off + 2 ^ k) k
    have hmul : (k + 1) * (k + 1 + 1) * 2 ^ (k + 1) =
        2 * (k * (k + 1) * 2 ^ k) + 4 * 2 ^ k + 4 * (k * 2 ^ k) := by
      have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * k + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
      rw [h1, Nat.pow_succ, Nat.add_mul, Nat.add_mul]
      have e1 : k * (k + 1) * (2 ^ k * 2) = 2 * (k * (k + 1) * 2 ^ k) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have h4eq : ∀ a, 2 * (2 * a) = 4 * a := fun a => by omega
      have e2 : 2 * k * (2 ^ k * 2) = 4 * (k * 2 ^ k) := by
        calc 2 * k * (2 ^ k * 2) = 2 * (2 * (k * 2 ^ k)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 4 * (k * 2 ^ k) := h4eq _
      have e3 : 2 * (2 ^ k * 2) = 4 * 2 ^ k := by
        calc 2 * (2 ^ k * 2) = 2 * (2 * 2 ^ k) := by simp [Nat.mul_left_comm, Nat.mul_comm]
          _ = 4 * 2 ^ k := h4eq _
      rw [e1, e2, e3]; omega
    omega

theorem bitonicMirror_valid (off half : Nat) :
    ∀ g ∈ bitonicMirror off half, off ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < off + 2 * half := by
  intro g hg
  simp only [bitonicMirror, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨i, hi, rfl⟩
  omega

theorem bitonicHalfClean_valid (off half : Nat) :
    ∀ g ∈ bitonicHalfClean off half, off ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < off + 2 * half := by
  intro g hg
  simp only [bitonicHalfClean, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨i, hi, rfl⟩
  omega

theorem bitonicMerge_valid (off k : Nat) :
    ∀ g ∈ bitonicMerge off k, off ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < off + 2 ^ k := by
  induction k generalizing off with
  | zero => intro g hg; simp [bitonicMerge] at hg
  | succ k ih =>
    intro g hg
    simp only [bitonicMerge, List.mem_append] at hg
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases hg with (h1 | h2) | h3
    · have := bitonicHalfClean_valid off (2 ^ k) g h1; omega
    · have := ih off g h2; omega
    · have := ih (off + 2 ^ k) g h3; omega

theorem bitonicSort_valid (off k : Nat) :
    ∀ g ∈ bitonicSort off k, off ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < off + 2 ^ k := by
  induction k generalizing off with
  | zero => intro g hg; simp [bitonicSort] at hg
  | succ k ih =>
    intro g hg
    simp only [bitonicSort, List.mem_append] at hg
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases hg with (((h1 | h2) | h3) | h4) | h5
    · have := ih off g h1; omega
    · have := ih (off + 2 ^ k) g h2; omega
    · have := bitonicMirror_valid off (2 ^ k) g h3; omega
    · have := bitonicMerge_valid off k g h4; omega
    · have := bitonicMerge_valid (off + 2 ^ k) k g h5; omega

/-- Helper: applying a list of disjoint gates `g i = (f1 i, f2 i)` for `i < n`. -/
private theorem applyCEs_disjoint_layer (n : Nat) (f1 f2 : Nat → Nat)
    (h11 : ∀ i j, i < n → j < n → f1 i = f1 j → i = j)
    (h22 : ∀ i j, i < n → j < n → f2 i = f2 j → i = j)
    (h12 : ∀ i j, i < n → j < n → f1 i ≠ f2 j)
    (v : Nat → Bool) :
    let net := (List.range n).map fun i => (f1 i, f2 i)
    (∀ i, i < n → applyCEs net v (f1 i) = (v (f1 i) && v (f2 i))) ∧
    (∀ i, i < n → applyCEs net v (f2 i) = (v (f1 i) || v (f2 i))) ∧
    (∀ w, (∀ i, i < n → w ≠ f1 i ∧ w ≠ f2 i) → applyCEs net v w = v w) := by
  induction n generalizing v with
  | zero =>
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | succ m ih =>
    have h11' : ∀ i j, i < m → j < m → f1 i = f1 j → i = j := fun i j hi hj => h11 i j (by omega) (by omega)
    have h22' : ∀ i j, i < m → j < m → f2 i = f2 j → i = j := fun i j hi hj => h22 i j (by omega) (by omega)
    have h12' : ∀ i j, i < m → j < m → f1 i ≠ f2 j := fun i j hi hj => h12 i j (by omega) (by omega)
    have hrec := ih h11' h22' h12' v
    have hsplit : (List.range (m + 1)).map (fun i => (f1 i, f2 i)) =
        (List.range m).map (fun i => (f1 i, f2 i)) ++ [(f1 m, f2 m)] := by
      rw [List.range_succ, List.map_append]; rfl
    have hstep : ∀ w, applyCEs ((List.range (m + 1)).map fun i => (f1 i, f2 i)) v w =
        applyCE (f1 m) (f2 m) (applyCEs ((List.range m).map fun i => (f1 i, f2 i)) v) w := by
      intro w; rw [hsplit, applyCEs_append]; rfl
    have hfm1 : applyCEs ((List.range m).map fun i => (f1 i, f2 i)) v (f1 m) = v (f1 m) :=
      hrec.2.2 (f1 m) fun i hi => ⟨fun h => absurd (h11 m i (by omega) (by omega) h) (by omega),
                                   fun h => h12 m i (by omega) (by omega) h⟩
    have hfm2 : applyCEs ((List.range m).map fun i => (f1 i, f2 i)) v (f2 m) = v (f2 m) :=
      hrec.2.2 (f2 m) fun i hi => ⟨fun h => (h12 i m (by omega) (by omega) h.symm).elim,
                                   fun h => absurd (h22 m i (by omega) (by omega) h) (by omega)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [hstep]
      by_cases him : i = m
      · subst him; unfold applyCE; simp [hfm1, hfm2]
      · have hne1 : f1 i ≠ f1 m := fun h => him (h11 i m hi (by omega) h)
        have hne2 : f1 i ≠ f2 m := h12 i m hi (by omega)
        unfold applyCE; simp [hne1, hne2, hrec.1 i (by omega)]
    · intro i hi
      rw [hstep]
      by_cases him : i = m
      · subst i
        have hne : f2 m ≠ f1 m := fun h => h12 m m (by omega) (by omega) h.symm
        unfold applyCE; simp [hne, hfm1, hfm2]
      · have hne1 : f2 i ≠ f1 m := fun h => h12 m i (by omega) hi h.symm
        have hne2 : f2 i ≠ f2 m := fun h => him (h22 i m hi (by omega) h)
        unfold applyCE; simp [hne1, hne2, hrec.2.1 i (by omega)]
    · intro w hw
      rw [hstep]
      have hne1 := (hw m (by omega)).1
      have hne2 := (hw m (by omega)).2
      unfold applyCE; simp [hne1, hne2, hrec.2.2 w fun i hi => hw i (by omega)]

/-- A Boolean slice `[off, off + n)` is bitonic iff it is `0^* 1^* 0^*` or `1^* 0^* 1^*`. -/
def IsBitonicSlice (off n : Nat) (v : Nat → Bool) : Prop :=
  (∃ a b, a ≤ b ∧ b ≤ n ∧ ∀ i, i < n → v (off + i) = decide (a ≤ i ∧ i < b)) ∨
  (∃ a b, a ≤ b ∧ b ≤ n ∧ ∀ i, i < n → v (off + i) = decide (i < a ∨ b ≤ i))

/-- Sorted slice on `[off, off + n)`. -/
def IsSortedSlice (off n : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < n → v (off + i) = true → v (off + j) = true

private theorem bitonic_const_false (off n : Nat) (v : Nat → Bool)
    (h : ∀ i, i < n → v (off + i) = false) : IsBitonicSlice off n v :=
  Or.inl ⟨0, 0, Nat.le_refl 0, Nat.zero_le n, fun i hi => by simp [h i hi]⟩

private theorem bitonic_const_true (off n : Nat) (v : Nat → Bool)
    (h : ∀ i, i < n → v (off + i) = true) : IsBitonicSlice off n v :=
  Or.inl ⟨0, n, Nat.zero_le n, Nat.le_refl n, fun i hi => by simp [h i hi, hi]⟩

private theorem applyCEs_outside_slice (lo hi : Nat) (net : List (Nat × Nat))
    (hnet : ∀ g ∈ net, lo ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < hi) (v : Nat → Bool) :
    ∀ w, (w < lo ∨ hi ≤ w) → applyCEs net v w = v w := by
  induction net generalizing v with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    intro w hw
    have hg := hnet g (List.mem_cons_self ..)
    rw [applyCEs, ih (fun x hx => hnet x (List.mem_cons_of_mem _ hx)) _ w hw]
    unfold applyCE
    have h1 : w ≠ g.1 := by omega
    have h2 : w ≠ g.2 := by omega
    simp [h1, h2]

private theorem bitonicHalfClean_step (off half : Nat) (v : Nat → Bool)
    (hb : IsBitonicSlice off (2 * half) v) :
    let v' := applyCEs (bitonicHalfClean off half) v
    IsBitonicSlice off half v' ∧
    IsBitonicSlice (off + half) half v' ∧
    ((∀ i, i < half → v' (off + i) = false) ∨ (∀ i, i < half → v' (off + half + i) = true)) := by
  have hlayer := applyCEs_disjoint_layer half (fun i => off + i) (fun i => off + half + i)
    (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) (fun _ _ hi _ => by omega) v
  intro v'
  have hl : ∀ i, i < half → v' (off + i) = (v (off + i) && v (off + half + i)) := hlayer.1
  have hr : ∀ i, i < half → v' (off + half + i) = (v (off + i) || v (off + half + i)) := hlayer.2.1
  rcases hb with ⟨a, b, hab, hbn, hval⟩ | ⟨a, b, hab, hbn, hval⟩
  · -- Case 1: v = 1 on [a, b) inside [0, 2*half)
    by_cases hlen : b - a ≤ half
    · -- Total ones ≤ half => left half is all `false`!
      have hL : ∀ i, i < half → v' (off + i) = false := by
        intro i hi
        rw [hl i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
        cases h1 : decide (a ≤ i ∧ i < b) <;> cases h2 : decide (a ≤ half + i ∧ half + i < b) <;> simp_all <;> omega
      refine ⟨bitonic_const_false off half v' hL, ?_, Or.inl hL⟩
      -- Right half `v' (off + half + i) = (a ≤ i < b) ∨ (a ≤ half + i < b)`
      by_cases hb1 : b ≤ half
      · exact Or.inl ⟨a, b, hab, hb1, fun i hi => by
          rw [hr i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
          by_cases h : a ≤ i ∧ i < b <;> simp [h, show ¬ (a ≤ half + i ∧ half + i < b) by omega]⟩
      · by_cases ha1 : half ≤ a
        · exact Or.inl ⟨a - half, b - half, by omega, by omega, fun i hi => by
            rw [hr i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
            by_cases h : a - half ≤ i ∧ i < b - half
            · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true h]; rfl
            · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false h]; rfl⟩
        · exact Or.inr ⟨b - half, a, by omega, by omega, fun i hi => by
            rw [hr i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
            by_cases h1 : i < b - half
            · simp [h1, show a ≤ half + i ∧ half + i < b by omega]
            · by_cases h2 : a ≤ i
              · simp [h1, h2, show a ≤ i ∧ i < b by omega]
              · simp [h1, h2, show ¬ (a ≤ half + i ∧ half + i < b) by omega]⟩
    · -- Total ones > half => right half is all `true`!
      have hR : ∀ i, i < half → v' (off + half + i) = true := by
        intro i hi
        rw [hr i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
        by_cases h1 : a ≤ i ∧ i < b
        · simp [h1]
        · simp [h1, show a ≤ half + i ∧ half + i < b by omega]
      refine ⟨?_, bitonic_const_true (off + half) half v' hR, Or.inr hR⟩
      exact Or.inl ⟨a, b - half, by omega, by omega, fun i hi => by
        rw [hl i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
        by_cases h : a ≤ i ∧ i < b - half
        · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true h]; rfl
        · by_cases h1 : a ≤ i ∧ i < b
          · rw [decide_eq_true h1, decide_eq_false (by omega), decide_eq_false h]; rfl
          · rw [decide_eq_false h1, decide_eq_false h]; rfl⟩
  · -- Case 2: v = 0 on [a, b) inside [0, 2*half) (exact dual!)
    by_cases hlen : b - a ≤ half
    · -- Total zeros ≤ half => right half is all `true`!
      have hR : ∀ i, i < half → v' (off + half + i) = true := by
        intro i hi
        rw [hr i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
        by_cases h1 : i < a ∨ b ≤ i
        · simp [h1]
        · simp [h1, show half + i < a ∨ b ≤ half + i by omega]
      refine ⟨?_, bitonic_const_true (off + half) half v' hR, Or.inr hR⟩
      by_cases hb1 : b ≤ half
      · exact Or.inr ⟨a, b, hab, hb1, fun i hi => by
          rw [hl i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
          simp [show half + i < a ∨ b ≤ half + i by omega]⟩
      · by_cases ha1 : half ≤ a
        · exact Or.inr ⟨a - half, b - half, by omega, by omega, fun i hi => by
            rw [hl i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
            by_cases h : i < a - half ∨ b - half ≤ i
            · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true h]; rfl
            · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_false h]; rfl⟩
        · exact Or.inl ⟨b - half, a, by omega, by omega, fun i hi => by
            rw [hl i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
            by_cases h : b - half ≤ i ∧ i < a
            · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true h]; rfl
            · by_cases h1 : i < a ∨ b ≤ i
              · rw [decide_eq_true h1, decide_eq_false (by omega), decide_eq_false h]; rfl
              · rw [decide_eq_false h1, decide_eq_false h]; rfl⟩
    · -- Total zeros > half => left half is all `false`!
      have hL : ∀ i, i < half → v' (off + i) = false := by
        intro i hi
        rw [hl i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
        by_cases h1 : i < a ∨ b ≤ i
        · simp [h1, show ¬ (half + i < a ∨ b ≤ half + i) by omega]
        · simp [h1]
      refine ⟨bitonic_const_false off half v' hL, ?_, Or.inl hL⟩
      exact Or.inr ⟨a, b - half, by omega, by omega, fun i hi => by
        rw [hr i hi, hval i (by omega), show off + half + i = off + (half + i) by omega, hval (half + i) (by omega)]
        by_cases h : i < a ∨ b - half ≤ i
        · rcases h with h1 | h2
          · rw [decide_eq_true (Or.inl h1), decide_eq_true (Or.inl h1)]; rfl
          · have hb_gt : half < b := by omega
            have h2' : half + i < a ∨ b ≤ half + i := Or.inr (by omega)
            rw [decide_eq_true h2', decide_eq_true (Or.inr h2)]; simp
        · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false h]; rfl⟩

private theorem applyCEs_preserves_const_slice (off n : Nat) (net : List (Nat × Nat))
    (hnet : ∀ g ∈ net, off ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < off + n) (c : Bool) (v : Nat → Bool)
    (hc : ∀ i, i < n → v (off + i) = c) :
    ∀ i, i < n → applyCEs net v (off + i) = c := by
  induction net generalizing v with
  | nil => exact hc
  | cons g rest ih =>
    have hg := hnet g (List.mem_cons_self ..)
    apply ih (fun x hx => hnet x (List.mem_cons_of_mem _ hx))
    intro i hi
    unfold applyCE
    have ha : v g.1 = c := by have := hc (g.1 - off) (by omega); rwa [show off + (g.1 - off) = g.1 by omega] at this
    have hb : v g.2 = c := by have := hc (g.2 - off) (by omega); rwa [show off + (g.2 - off) = g.2 by omega] at this
    split
    · rw [ha, hb]; cases c <;> rfl
    · split
      · rw [ha, hb]; cases c <;> rfl
      · exact hc i hi

theorem bitonicMerge_sorts (off k : Nat) (v : Nat → Bool) (hb : IsBitonicSlice off (2 ^ k) v) :
    IsSortedSlice off (2 ^ k) (applyCEs (bitonicMerge off k) v) := by
  induction k generalizing off v with
  | zero =>
    intro i j hij hj hi
    have : i = j := by omega
    subst this; exact hi
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hb ⊢
    simp only [bitonicMerge, applyCEs_append]
    let v1 := applyCEs (bitonicHalfClean off (2 ^ k)) v
    have ⟨hbL, hbR, hclean⟩ := bitonicHalfClean_step off (2 ^ k) v hb
    let v2 := applyCEs (bitonicMerge off k) v1
    let v3 := applyCEs (bitonicMerge (off + 2 ^ k) k) v2
    have hL_sort : IsSortedSlice off (2 ^ k) v2 := ih off v1 hbL
    have hv2_R : ∀ i, i < 2 ^ k → v2 (off + 2 ^ k + i) = v1 (off + 2 ^ k + i) := fun i hi =>
      applyCEs_outside_slice off (off + 2 ^ k) (bitonicMerge off k) (bitonicMerge_valid off k) v1 _ (Or.inr (by omega))
    have hbR2 : IsBitonicSlice (off + 2 ^ k) (2 ^ k) v2 := by
      rcases hbR with ⟨a, b, h1, h2, hv⟩ | ⟨a, b, h1, h2, hv⟩
      · exact Or.inl ⟨a, b, h1, h2, fun i hi => (hv2_R i hi).trans (hv i hi)⟩
      · exact Or.inr ⟨a, b, h1, h2, fun i hi => (hv2_R i hi).trans (hv i hi)⟩
    have hR_sort : IsSortedSlice (off + 2 ^ k) (2 ^ k) v3 := ih (off + 2 ^ k) v2 hbR2
    have hv3_L : ∀ i, i < 2 ^ k → v3 (off + i) = v2 (off + i) := fun i hi =>
      applyCEs_outside_slice (off + 2 ^ k) (off + 2 ^ k + 2 ^ k) (bitonicMerge (off + 2 ^ k) k)
        (bitonicMerge_valid (off + 2 ^ k) k) v2 _ (Or.inl (by omega))
    intro i j hij hj hi
    change v3 (off + i) = true at hi
    change v3 (off + j) = true
    by_cases hiL : i < 2 ^ k
    · by_cases hjL : j < 2 ^ k
      · rw [hv3_L j hjL]; rw [hv3_L i hiL] at hi; exact hL_sort i j hij hjL hi
      · rcases hclean with hL0 | hR1
        · have hfalse := applyCEs_preserves_const_slice off (2 ^ k) (bitonicMerge off k)
            (bitonicMerge_valid off k) false v1 hL0 i hiL
          rw [hv3_L i hiL] at hi; exact absurd (hi.symm.trans hfalse) (by decide)
        · have hR1' : ∀ idx, idx < 2 ^ k → v2 (off + 2 ^ k + idx) = true :=
            fun idx hidx => (hv2_R idx hidx).trans (hR1 idx hidx)
          have htrue := applyCEs_preserves_const_slice (off + 2 ^ k) (2 ^ k) (bitonicMerge (off + 2 ^ k) k)
            (bitonicMerge_valid (off + 2 ^ k) k) true v2 hR1' (j - 2 ^ k) (by omega)
          rwa [show off + 2 ^ k + (j - 2 ^ k) = off + j by omega] at htrue
    · have := hR_sort (i - 2 ^ k) (j - 2 ^ k) (by omega) (by omega)
        (by rwa [show off + 2 ^ k + (i - 2 ^ k) = off + i by omega])
      rwa [show off + 2 ^ k + (j - 2 ^ k) = off + j by omega] at this

private theorem sorted_slice_iff_threshold (off n : Nat) (v : Nat → Bool) (hs : IsSortedSlice off n v) :
    ∃ z, z ≤ n ∧ ∀ i, i < n → v (off + i) = decide (z ≤ i) := by
  let z := countZerosRange off n v
  have hle : z ≤ n := countZerosRange_le off n v
  refine ⟨z, hle, ?_⟩
  have haux : ∀ m, IsSortedSlice off m v →
      ∀ i, i < m → v (off + i) = decide (countZerosRange off m v ≤ i) := by
    intro m
    induction m with
    | zero => intro _ _ hi; omega
    | succ m ihm =>
      intro hsm i hi
      have hm : IsSortedSlice off m v := fun a b hab hb ha => hsm a b hab (by omega) ha
      have hcnt : countZerosRange off (m + 1) v = countZerosRange off m v + (if v (off + m) then 0 else 1) := by
        unfold countZerosRange; rfl
      cases hvm : v (off + m)
      · have hall0 : ∀ j, j < m → v (off + j) = false := by
          intro j hj
          cases hvj : v (off + j)
          · rfl
          · have := hsm j m (by omega) (by omega) hvj; rw [hvm] at this; cases this
        have hzm : countZerosRange off m v = m := by
          unfold countZerosRange
          exact (sumFin_congr (g := fun _ => 1) fun j hj => by simp [hall0 j hj]).trans (by rw [sumFin_const, Nat.mul_one])
        rw [hcnt, hvm, hzm]
        by_cases him : i < m
        · rw [hall0 i him]; simp [show ¬ (m + 1 ≤ i) by omega]
        · have : i = m := by omega
          subst this; rw [hvm]; simp
      · rw [hcnt, hvm]
        by_cases him : i < m
        · simpa using ihm hm i him
        · have : i = m := by omega
          subst i
          have hle_m := countZerosRange_le off m v
          simp [hvm, hle_m]
  exact haux n hs

private theorem bitonicMirror_of_sorted (off half : Nat) (v : Nat → Bool)
    (hsL : IsSortedSlice off half v) (hsR : IsSortedSlice (off + half) half v) :
    let v' := applyCEs (bitonicMirror off half) v
    IsBitonicSlice off half v' ∧
    IsBitonicSlice (off + half) half v' ∧
    ((∀ i, i < half → v' (off + i) = false) ∨ (∀ i, i < half → v' (off + half + i) = true)) := by
  -- Reversing the right half turns two sorted halves into a bitonic sequence; mirrored butterfly = half-cleaner on reversed right!
  have hlayer := applyCEs_disjoint_layer half (fun i => off + i) (fun i => off + 2 * half - 1 - i)
    (fun _ _ _ _ h => by omega) (fun _ _ hi hj h => by omega) (fun _ _ hi hj => by omega) v
  rcases sorted_slice_iff_threshold off half v hsL with ⟨z1, hz1, hv1⟩
  rcases sorted_slice_iff_threshold (off + half) half v hsR with ⟨z2, hz2, hv2⟩
  intro v'
  have hl : ∀ i, i < half → v' (off + i) = (decide (z1 ≤ i) && decide (z2 ≤ half - 1 - i)) := by
    intro i hi
    change applyCEs ((List.range half).map fun i => (off + i, off + 2 * half - 1 - i)) v (off + i) = _
    rw [hlayer.1 i hi, hv1 i hi]
    have hidx : off + 2 * half - 1 - i = off + half + (half - 1 - i) := by omega
    rw [hidx, hv2 (half - 1 - i) (by omega)]
  have hr : ∀ j, j < half → v' (off + half + j) = (decide (z1 ≤ half - 1 - j) || decide (z2 ≤ j)) := by
    intro j hj
    change applyCEs ((List.range half).map fun i => (off + i, off + 2 * half - 1 - i)) v (off + half + j) = _
    have hidx : off + half + j = off + 2 * half - 1 - (half - 1 - j) := by omega
    rw [hidx, hlayer.2.1 (half - 1 - j) (by omega), hv1 (half - 1 - j) (by omega),
        show off + 2 * half - 1 - (half - 1 - j) = off + half + j by omega, hv2 j hj]
  by_cases hsum : half ≤ z1 + z2
  · -- Total zeros ≥ half => left half is all `false`!
    have hL : ∀ i, i < half → v' (off + i) = false := by
      intro i hi; rw [hl i hi]
      by_cases h1 : z1 ≤ i <;> simp [h1] <;> omega
    refine ⟨bitonic_const_false off half v' hL, ?_, Or.inl hL⟩
    exact Or.inr ⟨half - z1, z2, by omega, hz2, fun j hj => by
      rw [hr j hj]
      by_cases h1 : j < half - z1 <;> by_cases h2 : z2 ≤ j <;> simp [h1, h2] <;> omega⟩
  · -- Total zeros < half => right half is all `true`!
    have hR : ∀ j, j < half → v' (off + half + j) = true := by
      intro j hj; rw [hr j hj]
      by_cases h1 : z1 ≤ half - 1 - j <;> simp [h1] <;> omega
    refine ⟨?_, bitonic_const_true (off + half) half v' hR, Or.inr hR⟩
    exact Or.inl ⟨z1, half - z2, by omega, by omega, fun i hi => by
      rw [hl i hi]
      by_cases h1 : z1 ≤ i <;> by_cases h2 : i < half - z2 <;> simp [h1, h2] <;> omega⟩

theorem bitonicSort_sorts (off k : Nat) (v : Nat → Bool) :
    IsSortedSlice off (2 ^ k) (applyCEs (bitonicSort off k) v) := by
  induction k generalizing off v with
  | zero =>
    intro i j hij hj hi
    have : i = j := by omega
    subst this; exact hi
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    simp only [bitonicSort, applyCEs_append]
    let v1 := applyCEs (bitonicSort off k) v
    let v2 := applyCEs (bitonicSort (off + 2 ^ k) k) v1
    have hsL1 : IsSortedSlice off (2 ^ k) v1 := ih off v
    have hv2_L : ∀ i, i < 2 ^ k → v2 (off + i) = v1 (off + i) := fun i hi =>
      applyCEs_outside_slice (off + 2 ^ k) (off + 2 ^ k + 2 ^ k) (bitonicSort (off + 2 ^ k) k)
        (bitonicSort_valid (off + 2 ^ k) k) v1 _ (Or.inl (by omega))
    have hsL2 : IsSortedSlice off (2 ^ k) v2 := fun i j hij hj hi => by
      rw [hv2_L j hj]; rw [hv2_L i (by omega)] at hi; exact hsL1 i j hij hj hi
    have hsR2 : IsSortedSlice (off + 2 ^ k) (2 ^ k) v2 := ih (off + 2 ^ k) v1
    let v3 := applyCEs (bitonicMirror off (2 ^ k)) v2
    have ⟨hbL, hbR, hclean⟩ := bitonicMirror_of_sorted off (2 ^ k) v2 hsL2 hsR2
    let v4 := applyCEs (bitonicMerge off k) v3
    let v5 := applyCEs (bitonicMerge (off + 2 ^ k) k) v4
    have hL_sort : IsSortedSlice off (2 ^ k) v4 := bitonicMerge_sorts off k v3 hbL
    have hv4_R : ∀ i, i < 2 ^ k → v4 (off + 2 ^ k + i) = v3 (off + 2 ^ k + i) := fun i hi =>
      applyCEs_outside_slice off (off + 2 ^ k) (bitonicMerge off k) (bitonicMerge_valid off k) v3 _ (Or.inr (by omega))
    have hbR4 : IsBitonicSlice (off + 2 ^ k) (2 ^ k) v4 := by
      rcases hbR with ⟨a, b, h1, h2, hv⟩ | ⟨a, b, h1, h2, hv⟩
      · exact Or.inl ⟨a, b, h1, h2, fun i hi => (hv4_R i hi).trans (hv i hi)⟩
      · exact Or.inr ⟨a, b, h1, h2, fun i hi => (hv4_R i hi).trans (hv i hi)⟩
    have hR_sort : IsSortedSlice (off + 2 ^ k) (2 ^ k) v5 := bitonicMerge_sorts (off + 2 ^ k) k v4 hbR4
    have hv5_L : ∀ i, i < 2 ^ k → v5 (off + i) = v4 (off + i) := fun i hi =>
      applyCEs_outside_slice (off + 2 ^ k) (off + 2 ^ k + 2 ^ k) (bitonicMerge (off + 2 ^ k) k)
        (bitonicMerge_valid (off + 2 ^ k) k) v4 _ (Or.inl (by omega))
    intro i j hij hj hi
    change v5 (off + i) = true at hi
    change v5 (off + j) = true
    by_cases hiL : i < 2 ^ k
    · by_cases hjL : j < 2 ^ k
      · rw [hv5_L j hjL]; rw [hv5_L i hiL] at hi; exact hL_sort i j hij hjL hi
      · rcases hclean with hL0 | hR1
        · have hfalse := applyCEs_preserves_const_slice off (2 ^ k) (bitonicMerge off k)
            (bitonicMerge_valid off k) false v3 hL0 i hiL
          rw [hv5_L i hiL] at hi; exact absurd (hi.symm.trans hfalse) (by decide)
        · have hR1' : ∀ idx, idx < 2 ^ k → v4 (off + 2 ^ k + idx) = true :=
            fun idx hidx => (hv4_R idx hidx).trans (hR1 idx hidx)
          have htrue := applyCEs_preserves_const_slice (off + 2 ^ k) (2 ^ k) (bitonicMerge (off + 2 ^ k) k)
            (bitonicMerge_valid (off + 2 ^ k) k) true v4 hR1' (j - 2 ^ k) (by omega)
          rwa [show off + 2 ^ k + (j - 2 ^ k) = off + j by omega] at htrue
    · have := hR_sort (i - 2 ^ k) (j - 2 ^ k) (by omega) (by omega)
        (by rwa [show off + 2 ^ k + (i - 2 ^ k) = off + i by omega])
      rwa [show off + 2 ^ k + (j - 2 ^ k) = off + j by omega] at this

theorem bitonicSort_isSortingNet (k : Nat) : IsSortingNet (2 ^ k) (bitonicSort 0 k) := by
  refine ⟨fun g hg => ?_, fun v i j hij hj hi => ?_⟩
  · have := bitonicSort_valid 0 k g hg; omega
  · have := bitonicSort_sorts 0 k v i j hij hj (by simpa using hi); simpa using this

/-- Top-sentinel pruning of a standard comparator network to `[0, n)`. -/
def pruneNet (n : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter fun g => decide (g.2 < n)

theorem pruneNet_length_le (n : Nat) (net : List (Nat × Nat)) :
    (pruneNet n net).length ≤ net.length :=
  List.length_filter_le _ _

theorem pruneNet_isSortingNet {N n : Nat} (hn : n ≤ N) {net : List (Nat × Nat)}
    (hs : IsSortingNet N net) : IsSortingNet n (pruneNet n net) := by
  refine ⟨fun g hg => ?_, fun v => ?_⟩
  · have ⟨hm, hlt⟩ := List.mem_filter.mp hg
    exact ⟨(hs.1 g hm).1, decide_eq_true_eq.mp hlt⟩
  · let vPad : Nat → Bool := fun w => if w < n then v w else true
    have heq : ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
        (∀ g ∈ gs, g.1 < g.2) →
        (∀ w, w < n → u1 w = u2 w) →
        (∀ w, n ≤ w → u2 w = true) →
        ∀ w, w < n → applyCEs (pruneNet n gs) u1 w = applyCEs gs u2 w := by
      intro gs
      induction gs with
      | nil => intro u1 u2 _ h1 _ w hw; exact h1 w hw
      | cons g rest ih =>
        intro u1 u2 hstd h1 h2 w hw
        have hg := hstd g (List.mem_cons_self ..)
        have hrest := fun x hx => hstd x (List.mem_cons_of_mem _ hx)
        simp only [pruneNet, List.filter_cons]
        by_cases hgn : g.2 < n
        · simp only [decide_eq_true hgn, applyCEs]
          apply ih _ _ hrest
          · intro x hx
            unfold applyCE
            have hga := h1 g.1 (by omega)
            have hgb := h1 g.2 hgn
            by_cases hx1 : x = g.1
            · simp [hx1, hga, hgb]
            · by_cases hx2 : x = g.2
              · simp [hx1, hx2, hga, hgb]
              · simp [hx1, hx2, h1 x hx]
          · intro x hx
            unfold applyCE
            have hx1 : x ≠ g.1 := by omega
            have hx2 : x ≠ g.2 := by omega
            simp [hx1, hx2, h2 x hx]
          · exact hw
        · simp only [decide_eq_false hgn]
          apply ih _ _ hrest
          · intro x hx
            unfold applyCE
            have hgb : u2 g.2 = true := h2 g.2 (by omega)
            by_cases hx1 : x = g.1
            · rw [hx1]; simp [hgb, h1 g.1 (by omega)]
            · have hx2 : x ≠ g.2 := by omega
              simp [hx1, hx2, h1 x hx]
          · intro x hx
            unfold applyCE
            have hgb : u2 g.2 = true := h2 g.2 (by omega)
            by_cases hx1 : x = g.1
            · rw [hx1]; simp [hgb, h2 g.1 (by omega)]
            · by_cases hx2 : x = g.2
              · rw [hx2]; simp [Ne.symm (by omega : g.1 ≠ g.2), hgb]
              · simp [hx1, hx2, h2 x hx]
          · exact hw
    intro i j hij hj hi
    rw [heq net v vPad (fun g hg => (hs.1 g hg).1) (fun w hw => by simp [vPad, hw])
          (fun w hw => by simp [vPad, show ¬ w < n by omega]) i (by omega)] at hi
    rw [heq net v vPad (fun g hg => (hs.1 g hg).1) (fun w hw => by simp [vPad, hw])
          (fun w hw => by simp [vPad, show ¬ w < n by omega]) j hj]
    exact hs.2 vPad i j hij (by omega) hi

theorem exists_sortingNet_any_le_pow2 {n k : Nat} (hn : n ≤ 2 ^ k) :
    ∃ net : List (Nat × Nat), IsSortingNet n net ∧ 4 * net.length ≤ k * (k + 1) * 2 ^ k := by
  refine ⟨pruneNet n (bitonicSort 0 k), pruneNet_isSortingNet hn (bitonicSort_isSortingNet k), ?_⟩
  have h1 := pruneNet_length_le n (bitonicSort 0 k)
  have h2 := bitonicSort_length 0 k
  omega

/-! ### Section 3: 180°-Reversal + Boolean-Complement Duality (`revNet`) -/

/-- Reverse wire indices on `[0, N)` while keeping standard orientation `a' < b'`. -/
def revNet (N : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (N - 1 - g.2, N - 1 - g.1)

/-- 180°-reversed Boolean complement vector on `[0, N)`. -/
def revVec (N : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun i => !(v (N - 1 - i))

theorem revNet_length (N : Nat) (net : List (Nat × Nat)) :
    (revNet N net).length = net.length := by
  simp [revNet]

theorem revNet_valid {N : Nat} {net : List (Nat × Nat)}
    (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) :
    ∀ g ∈ revNet N net, g.1 < g.2 ∧ g.2 < N := by
  intro g hg
  simp only [revNet, List.mem_map] at hg
  rcases hg with ⟨⟨a, b⟩, hab, rfl⟩
  have ⟨h1, h2⟩ := h (a, b) hab
  exact ⟨by omega, by omega⟩

theorem revNet_inRange {N : Nat} {net : List (Nat × Nat)} (h : InRange N net) :
    InRange N (revNet N net) := by
  intro g hg
  simp only [revNet, List.mem_map] at hg
  rcases hg with ⟨⟨a, b⟩, hab, rfl⟩
  have ⟨h1, h2⟩ := h (a, b) hab
  exact ⟨by omega, by omega⟩

theorem applyCE_revNet {N a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (v : Nat → Bool) {i : Nat} (hi : i < N) :
    applyCE (N - 1 - b) (N - 1 - a) v i = !(applyCE a b (revVec N v) (N - 1 - i)) := by
  unfold applyCE revVec
  by_cases h1 : i = N - 1 - b
  · have h1' : N - 1 - i = b := by omega
    have h2' : b ≠ a := hab.symm
    subst i
    simp [h1', h2', show N - 1 - (N - 1 - a) = a by omega, show N - 1 - (N - 1 - b) = b by omega]
    cases v (N - 1 - a) <;> cases v (N - 1 - b) <;> rfl
  · by_cases h2 : i = N - 1 - a
    · have h2' : N - 1 - i = a := by omega
      subst i
      simp [h1, h2', show N - 1 - (N - 1 - a) = a by omega, show N - 1 - (N - 1 - b) = b by omega]
      cases v (N - 1 - a) <;> cases v (N - 1 - b) <;> rfl
    · have h1' : N - 1 - i ≠ a := by omega
      have h2' : N - 1 - i ≠ b := by omega
      simp [h1, h2, h1', h2', show N - 1 - (N - 1 - i) = i by omega, Bool.not_not]

theorem applyCEs_revNet {N : Nat} {net : List (Nat × Nat)}
    (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    ∀ i, i < N → applyCEs (revNet N net) v i = !(applyCEs net (revVec N v) (N - 1 - i)) := by
  induction net generalizing v with
  | nil =>
    intro i hi
    simp [revNet, revVec, applyCEs, show N - 1 - (N - 1 - i) = i by omega, Bool.not_not]
  | cons g rest ih =>
    intro i hi
    have ⟨h1, h2⟩ := h g (List.mem_cons_self ..)
    have hrest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [revNet, List.map_cons, applyCEs]
    change applyCEs (revNet N rest) (applyCE (N - 1 - g.2) (N - 1 - g.1) v) i = _
    rw [ih hrest (applyCE (N - 1 - g.2) (N - 1 - g.1) v) i hi]
    congr 1
    have hcongr : ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
        InRange N gs → (∀ w, w < N → u1 w = u2 w) →
        ∀ w, w < N → applyCEs gs u1 w = applyCEs gs u2 w := by
      intro gs
      induction gs with
      | nil => intro _ _ _ heq w hw; exact heq w hw
      | cons g' rs ihr =>
        intro u1 u2 hr heq w hw
        have ⟨ha', hb'⟩ := hr g' (List.mem_cons_self ..)
        apply ihr _ _ (fun x hx => hr x (List.mem_cons_of_mem _ hx)) _ w hw
        intro x hx; unfold applyCE
        rw [heq g'.1 ha', heq g'.2 hb', heq x hx]
    apply hcongr rest _ _ (fun x hx => ⟨Nat.lt_trans (hrest x hx).1 (hrest x hx).2, (hrest x hx).2⟩) _ (N - 1 - i) (by omega)
    intro w hw
    unfold revVec
    rw [applyCE_revNet (by omega) h2 (by omega) v (by omega)]
    simp only [Bool.not_not, show N - 1 - (N - 1 - w) = w by omega]
    rfl

theorem countZerosRange_revVec {N start len : Nat} (h : start + len ≤ N) (v : Nat → Bool) :
    countZerosRange start len (revVec N v) = countOnesRange (N - (start + len)) len v := by
  unfold countZerosRange countOnesRange
  rw [← sumFin_rev]
  apply sumFin_congr
  intro i hi
  unfold revVec
  rw [show N - 1 - (start + (len - 1 - i)) = N - (start + len) + i by omega]
  cases v (N - (start + len) + i) <;> rfl

theorem countOnesRange_revVec {N start len : Nat} (h : start + len ≤ N) (v : Nat → Bool) :
    countOnesRange start len (revVec N v) = countZerosRange (N - (start + len)) len v := by
  unfold countOnesRange countZerosRange
  rw [← sumFin_rev]
  apply sumFin_congr
  intro i hi
  unfold revVec
  rw [show N - 1 - (start + (len - 1 - i)) = N - (start + len) + i by omega]
  cases v (N - (start + len) + i) <;> rfl

theorem countZerosRange_applyCEs_revNet {N start len : Nat} (hsub : start + len ≤ N)
    {net : List (Nat × Nat)} (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    countZerosRange start len (applyCEs (revNet N net) v) =
      countOnesRange (N - (start + len)) len (applyCEs net (revVec N v)) := by
  unfold countZerosRange countOnesRange
  rw [← sumFin_rev]
  apply sumFin_congr
  intro i hi
  rw [applyCEs_revNet h v (start + (len - 1 - i)) (by omega)]
  rw [show N - 1 - (start + (len - 1 - i)) = N - (start + len) + i by omega]
  cases applyCEs net (revVec N v) (N - (start + len) + i) <;> rfl

/-! ### Section 4: Power-of-2 AM-GM & Certified `log2Dn` / `log2Up` Soundness -/

/-- Product `f 0 * f 1 * ⋯ * f (n - 1)` in `Nat`. -/
def prodFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodFin n f * f n

theorem prodFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFin, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prodFin_const (n c : Nat) : prodFin n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prodFin, ih, Nat.pow_succ]

theorem prodFin_split (a b : Nat) (f : Nat → Nat) :
    prodFin (a + b) f = prodFin a f * prodFin b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [prodFin]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [prodFin, ih, Nat.mul_assoc]

theorem four_mul_le_sq_add (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  have hsq : (a + b) ^ 2 = (a + b) * (a + b) := Nat.pow_two _
  rw [hsq]
  by_cases h : a ≤ b
  · let d := b - a
    have hd : b = a + d := (Nat.add_sub_cancel' h).symm
    rw [hd]
    have hexp : (a + (a + d)) * (a + (a + d)) = 4 * a * (a + d) + d * d := by
      have h1 : a + (a + d) = 2 * a + d := by omega
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : 2 * a * (2 * a) = 4 * a * a := by
        calc 2 * a * (2 * a) = (2 * 2) * (a * a) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 4 * a * a := by simp [Nat.mul_assoc]
      have h3 : 4 * a * (a + d) = 4 * a * a + 4 * a * d := Nat.mul_add _ _ _
      have h4 : d * (2 * a) = 2 * a * d := by simp [Nat.mul_assoc, Nat.mul_comm]
      have h5 : 2 * a * d + 2 * a * d = 4 * a * d := by
        rw [← Nat.add_mul, show 2 * a + 2 * a = 4 * a by omega]
      omega
    omega
  · have h' : b ≤ a := by omega
    let d := a - b
    have hd : a = b + d := (Nat.add_sub_cancel' h').symm
    rw [hd]
    have hexp : (b + d + b) * (b + d + b) = 4 * (b + d) * b + d * d := by
      have h1 : b + d + b = 2 * b + d := by omega
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : 2 * b * (2 * b) = 4 * b * b := by
        rw [show (4 : Nat) = 2 * 2 by rfl]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have h3 : 4 * (b + d) * b = 4 * b * b + 4 * d * b := by
        rw [Nat.mul_add, Nat.add_mul]
      have h4 : 2 * b * d = 2 * d * b := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have h5 : d * (2 * b) = 2 * d * b := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have h6 : 2 * d * b + 2 * d * b = 4 * d * b := by
        rw [← Nat.add_mul, show 2 * d + 2 * d = 4 * d by omega]
      omega
    omega

/-- Exact pure-`Nat` power-of-2 AM-GM inequality (`N = 2 ^ k`). -/
theorem amgm_pow2 (k : Nat) (f : Nat → Nat) :
    (2 ^ k) ^ (2 ^ k) * prodFin (2 ^ k) f ≤ (sumFin (2 ^ k) f) ^ (2 ^ k) := by
  induction k generalizing f with
  | zero => simp [prodFin, sumFin]
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hp, prodFin_split, sumFin_split]
    let n := 2 ^ k
    let S1 := sumFin n f
    let S2 := sumFin n (fun i => f (n + i))
    let P1 := prodFin n f
    let P2 := prodFin n (fun i => f (n + i))
    have h1 : n ^ n * P1 ≤ S1 ^ n := ih f
    have h2 : n ^ n * P2 ≤ S2 ^ n := ih (fun i => f (n + i))
    have hmul : (n ^ n * P1) * (n ^ n * P2) ≤ S1 ^ n * S2 ^ n := Nat.mul_le_mul h1 h2
    have h4 : 4 * (S1 * S2) ≤ (S1 + S2) ^ 2 := by
      rw [← Nat.mul_assoc]; exact four_mul_le_sq_add S1 S2
    have h4n : (4 * (S1 * S2)) ^ n ≤ ((S1 + S2) ^ 2) ^ n := Nat.pow_le_pow_left h4 n
    have hpow2 : ((S1 + S2) ^ 2) ^ n = (S1 + S2) ^ (n + n) := by
      rw [← Nat.pow_mul, show 2 * n = n + n by omega]
    rw [hpow2] at h4n
    have hleft : (n + n) ^ (n + n) * (P1 * P2) = 4 ^ n * ((n ^ n * P1) * (n ^ n * P2)) := by
      have hnn : (n + n) ^ (n + n) = (2 * n) ^ (2 * n) := by
        rw [show n + n = 2 * n by omega]
      rw [hnn, Nat.mul_pow 2 n (2 * n), Nat.pow_mul 2 2 n, show 2 ^ 2 = 4 by decide,
          show 2 * n = n + n by omega, Nat.pow_add n n n]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hleft]
    calc
      4 ^ n * ((n ^ n * P1) * (n ^ n * P2))
          ≤ 4 ^ n * (S1 ^ n * S2 ^ n) := Nat.mul_le_mul_left (4 ^ n) hmul
      _ = (4 * (S1 * S2)) ^ n := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ (S1 + S2) ^ (n + n) := h4n

theorem pow_le_of_pow_le {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hlt (by omega)
    omega

/-- Exact bit-length characterization for `0 < x < 2 ^ 128`. -/
theorem bitLen_spec {x : Nat} (hpos : 0 < x) (hlt : x < 2 ^ 128) :
    2 ^ (bitLen x - 1) ≤ x ∧ x < 2 ^ (bitLen x) := by
  unfold bitLen
  -- Each binary-search step halves the exponent range cleanly!
  have hstep : ∀ (s r y : Nat), 0 < y → y < 2 ^ (2 * s) →
      let (r', y') := match Nat.ble (2 ^ s) y with
        | true => (r + s, Nat.shiftRight y s)
        | false => (r, y)
      0 < y' ∧ y' < 2 ^ s ∧ 2 ^ (r' - r) * y' ≤ y ∧ y < 2 ^ (r' - r) * (y' + 1) ∧ r ≤ r' := by
    intro s r y hypos hylt
    cases hb : Nat.ble (2 ^ s) y
    · have hlt' : y < 2 ^ s := ble_eq_false.mp hb
      refine ⟨hypos, hlt', ?_, ?_, Nat.le_refl r⟩ <;> simp <;> omega
    · have hge : 2 ^ s ≤ y := Nat.ble_eq.mp hb
      have hsr : Nat.shiftRight y s = y / 2 ^ s := Nat.shiftRight_eq_div_pow y s
      have hdm := Nat.div_add_mod y (2 ^ s)
      have hmd := Nat.mod_lt y (Nat.two_pow_pos s)
      have hy'pos : 0 < y / 2 ^ s := Nat.div_pos hge (Nat.two_pow_pos s)
      have hy'lt : y / 2 ^ s < 2 ^ s := by
        apply Nat.div_lt_of_lt_mul
        rwa [← Nat.pow_add, show s + s = 2 * s by omega]
      simp only [hsr, show r + s - r = s by omega]
      refine ⟨hy'pos, hy'lt, ?_, ?_, by omega⟩
      · omega
      · rw [Nat.mul_add, Nat.mul_one]; omega
  -- Apply hstep 7 times: 128 -> 64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1!
  have h64 := hstep 64 0 x hpos hlt
  let p64 := match Nat.ble (2 ^ 64) x with | true => (0 + 64, Nat.shiftRight x 64) | false => (0, x)
  have h32 := hstep 32 p64.1 p64.2 h64.1 h64.2.1
  let p32 := match Nat.ble (2 ^ 32) p64.2 with | true => (p64.1 + 32, Nat.shiftRight p64.2 32) | false => (p64.1, p64.2)
  have h16 := hstep 16 p32.1 p32.2 h32.1 h32.2.1
  let p16 := match Nat.ble (2 ^ 16) p32.2 with | true => (p32.1 + 16, Nat.shiftRight p32.2 16) | false => (p32.1, p32.2)
  have h8 := hstep 8 p16.1 p16.2 h16.1 h16.2.1
  let p8 := match Nat.ble (2 ^ 8) p16.2 with | true => (p16.1 + 8, Nat.shiftRight p16.2 8) | false => (p16.1, p16.2)
  have h4 := hstep 4 p8.1 p8.2 h8.1 h8.2.1
  let p4 := match Nat.ble (2 ^ 4) p8.2 with | true => (p8.1 + 4, Nat.shiftRight p8.2 4) | false => (p8.1, p8.2)
  have h2 := hstep 2 p4.1 p4.2 h4.1 h4.2.1
  let p2 := match Nat.ble (2 ^ 2) p4.2 with | true => (p4.1 + 2, Nat.shiftRight p4.2 2) | false => (p4.1, p4.2)
  have h1 := hstep 1 p2.1 p2.2 h2.1 h2.2.1
  let p1 := match Nat.ble (2 ^ 1) p2.2 with | true => (p2.1 + 1, Nat.shiftRight p2.2 1) | false => (p2.1, p2.2)
  have hp1_eq : p1.2 = 1 := by
    have h1a : 0 < p1.2 := h1.1
    have h1b : p1.2 < 2 ^ 1 := h1.2.1
    omega
  have hcomb : 2 ^ p1.1 * p1.2 ≤ x ∧ x < 2 ^ p1.1 * (p1.2 + 1) := by
    have hle_chain : ∀ (b c d e : Nat), b ≤ c → 2 ^ (c - b) * d ≤ e → 2 ^ b * e ≤ x →
        2 ^ c * d ≤ x := fun b c d e hbc h1 h2 => by
      have : 2 ^ c * d = 2 ^ b * (2 ^ (c - b) * d) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hbc]
      rw [this]; exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
    have hlt_chain : ∀ (b c d e : Nat), b ≤ c → e < 2 ^ (c - b) * (d + 1) → x < 2 ^ b * (e + 1) →
        x < 2 ^ c * (d + 1) := fun b c d e hbc h1 h2 => by
      have he1 : e + 1 ≤ 2 ^ (c - b) * (d + 1) := h1
      have : 2 ^ c * (d + 1) = 2 ^ b * (2 ^ (c - b) * (d + 1)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hbc]
      rw [this]; exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ he1)
    have c64 : 2 ^ p64.1 * p64.2 ≤ x ∧ x < 2 ^ p64.1 * (p64.2 + 1) := by
      have ha := h64.2.2.1; have hb := h64.2.2.2.1; simpa [p64] using And.intro ha hb
    have c32 : 2 ^ p32.1 * p32.2 ≤ x ∧ x < 2 ^ p32.1 * (p32.2 + 1) :=
      ⟨hle_chain _ _ _ _ h32.2.2.2.2 h32.2.2.1 c64.1, hlt_chain _ _ _ _ h32.2.2.2.2 h32.2.2.2.1 c64.2⟩
    have c16 : 2 ^ p16.1 * p16.2 ≤ x ∧ x < 2 ^ p16.1 * (p16.2 + 1) :=
      ⟨hle_chain _ _ _ _ h16.2.2.2.2 h16.2.2.1 c32.1, hlt_chain _ _ _ _ h16.2.2.2.2 h16.2.2.2.1 c32.2⟩
    have c8 : 2 ^ p8.1 * p8.2 ≤ x ∧ x < 2 ^ p8.1 * (p8.2 + 1) :=
      ⟨hle_chain _ _ _ _ h8.2.2.2.2 h8.2.2.1 c16.1, hlt_chain _ _ _ _ h8.2.2.2.2 h8.2.2.2.1 c16.2⟩
    have c4 : 2 ^ p4.1 * p4.2 ≤ x ∧ x < 2 ^ p4.1 * (p4.2 + 1) :=
      ⟨hle_chain _ _ _ _ h4.2.2.2.2 h4.2.2.1 c8.1, hlt_chain _ _ _ _ h4.2.2.2.2 h4.2.2.2.1 c8.2⟩
    have c2 : 2 ^ p2.1 * p2.2 ≤ x ∧ x < 2 ^ p2.1 * (p2.2 + 1) :=
      ⟨hle_chain _ _ _ _ h2.2.2.2.2 h2.2.2.1 c4.1, hlt_chain _ _ _ _ h2.2.2.2.2 h2.2.2.2.1 c4.2⟩
    exact ⟨hle_chain _ _ _ _ h1.2.2.2.2 h1.2.2.1 c2.1, hlt_chain _ _ _ _ h1.2.2.2.2 h1.2.2.2.1 c2.2⟩
  have heq_p1 :
      (let (r, x) := match Nat.ble (nat_lit 18446744073709551616) x with
        | true => (nat_lit 64, Nat.shiftRight x (nat_lit 64)) | false => (0, x)
       let (r, x) := match Nat.ble (nat_lit 4294967296) x with
        | true => (Nat.add r (nat_lit 32), Nat.shiftRight x (nat_lit 32)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 65536) x with
        | true => (Nat.add r (nat_lit 16), Nat.shiftRight x (nat_lit 16)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 256) x with
        | true => (Nat.add r (nat_lit 8), Nat.shiftRight x (nat_lit 8)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 16) x with
        | true => (Nat.add r (nat_lit 4), Nat.shiftRight x (nat_lit 4)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 4) x with
        | true => (Nat.add r (nat_lit 2), Nat.shiftRight x (nat_lit 2)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 2) x with
        | true => (Nat.add r (nat_lit 1), Nat.shiftRight x (nat_lit 1)) | false => (r, x)
       (r, x)) = p1 := rfl
  change let p := (let (r, x) := match Nat.ble (nat_lit 18446744073709551616) x with
        | true => (nat_lit 64, Nat.shiftRight x (nat_lit 64)) | false => (0, x)
       let (r, x) := match Nat.ble (nat_lit 4294967296) x with
        | true => (Nat.add r (nat_lit 32), Nat.shiftRight x (nat_lit 32)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 65536) x with
        | true => (Nat.add r (nat_lit 16), Nat.shiftRight x (nat_lit 16)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 256) x with
        | true => (Nat.add r (nat_lit 8), Nat.shiftRight x (nat_lit 8)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 16) x with
        | true => (Nat.add r (nat_lit 4), Nat.shiftRight x (nat_lit 4)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 4) x with
        | true => (Nat.add r (nat_lit 2), Nat.shiftRight x (nat_lit 2)) | false => (r, x)
       let (r, x) := match Nat.ble (nat_lit 2) x with
        | true => (Nat.add r (nat_lit 1), Nat.shiftRight x (nat_lit 1)) | false => (r, x)
       (r, x))
    2 ^ ((match Nat.beq p.2 0 with | true => p.1 | false => Nat.add p.1 1) - 1) ≤ x ∧
    x < 2 ^ (match Nat.beq p.2 0 with | true => p.1 | false => Nat.add p.1 1)
  rw [heq_p1]
  dsimp only
  rw [hp1_eq]
  change 2 ^ (p1.1 + 1 - 1) ≤ x ∧ x < 2 ^ (p1.1 + 1)
  rw [Nat.add_sub_cancel]
  rw [hp1_eq, Nat.mul_one] at hcomb
  exact ⟨hcomb.1, by rw [Nat.pow_succ]; exact hcomb.2⟩

private theorem log2StepUp_spec : ∀ (k x j m e : Nat),
    m < 2 ^ 41 → x ^ (2 ^ j) ≤ m * 2 ^ e →
    x ^ (2 ^ (j + k)) ≤ 2 ^ (log2StepUp k m e) := by
  intro k
  induction k with
  | zero =>
    intro x j m e hm hle
    simp only [Nat.add_zero, log2StepUp]
    cases hb : Nat.ble m 1
    · have hm1 : 2 ≤ m := ble_eq_false.mp hb
      have hm128 : m - 1 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.sub_le m 1) (Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega)))
      have hbl := (bitLen_spec (x := m - 1) (by omega) hm128).2
      have hm_le : m ≤ 2 ^ (bitLen (m - 1)) := by omega
      change x ^ 2 ^ j ≤ 2 ^ (e + bitLen (m - 1))
      rw [Nat.pow_add]
      exact Nat.le_trans hle (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm_le)
    · have hm1 : m ≤ 1 := Nat.ble_eq.mp hb
      change x ^ 2 ^ j ≤ 2 ^ (e + 0)
      rw [Nat.add_zero]
      exact Nat.le_trans hle (by calc m * 2 ^ e ≤ 1 * 2 ^ e := Nat.mul_le_mul_right _ hm1
                                     _ = 2 ^ e := Nat.one_mul _)
  | succ k ih =>
    intro x j m e hm hle
    have hsq_lt : m * m < 2 ^ 128 := by
      have h1 : m * m < 2 ^ 41 * 2 ^ 41 := Nat.mul_lt_mul_of_lt_of_lt hm hm
      have h2 : 2 ^ 41 * 2 ^ 41 = 2 ^ 82 := (Nat.pow_add 2 41 41).symm
      have h3 : 2 ^ 82 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hsq_ge : x ^ (2 ^ (j + 1)) ≤ (m * m) * 2 ^ (e * 2) := by
      rw [Nat.pow_succ, Nat.pow_mul]
      calc (x ^ (2 ^ j)) ^ 2 ≤ (m * 2 ^ e) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = (m * m) * 2 ^ (e * 2) := by rw [Nat.mul_pow, Nat.pow_two m, ← Nat.pow_mul]
    simp only [log2StepUp, eagerReduce_eq]
    cases hbl : Nat.blt 40 (bitLen (m * m))
    · have hle40 : bitLen (m * m) ≤ 40 := blt_eq_false.mp hbl
      have hmsq_lt : m * m < 2 ^ 41 := by
        by_cases h0 : m * m = 0
        · omega
        · have h1 := (bitLen_spec (Nat.pos_of_ne_zero h0) hsq_lt).2
          have h2 : 2 ^ bitLen (m * m) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hle40
          have h3 : 2 ^ 40 < 2 ^ 41 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
      rw [show j + (k + 1) = (j + 1) + k by omega]
      exact ih x (j + 1) (m * m) (e * 2) hmsq_lt hsq_ge
    · have hgt40 : 40 < bitLen (m * m) := Nat.blt_eq.mp hbl
      have hpos_sq : 0 < m * m := by
        by_cases h0 : m * m = 0
        · rw [h0] at hgt40; simp [bitLen] at hgt40
        · omega
      have hbl_s := bitLen_spec hpos_sq hsq_lt
      let sh := bitLen (m * m) - 40
      let addv := Nat.shiftLeft 1 sh - 1
      let m' := Nat.shiftRight (m * m + addv) sh
      have hshl : Nat.shiftLeft 1 sh = 2 ^ sh := by simp [Nat.shiftLeft_eq]
      have haddv : addv = 2 ^ sh - 1 := by dsimp only [addv]; rw [hshl]
      have hm'_eq : m' = (m * m + (2 ^ sh - 1)) / 2 ^ sh := by
        dsimp only [m']; rw [haddv]; exact Nat.shiftRight_eq_div_pow _ sh
      have hm'_bound : m * m ≤ m' * 2 ^ sh := by
        rw [hm'_eq]
        have hdm := Nat.div_add_mod (m * m + (2 ^ sh - 1)) (2 ^ sh)
        have hmd := Nat.mod_lt (m * m + (2 ^ sh - 1)) (Nat.two_pow_pos sh)
        have hpow_pos := Nat.two_pow_pos sh
        rw [Nat.mul_comm] at hdm; omega
      have hm'_lt : m' < 2 ^ 41 := by
        rw [hm'_eq]
        apply Nat.div_lt_of_lt_mul
        have h1 : m * m < 2 ^ 40 * 2 ^ sh := by
          rw [← Nat.pow_add, show 40 + sh = bitLen (m * m) by omega]; exact hbl_s.2
        have h2 : 2 ^ 40 * 2 ^ sh + 2 ^ sh ≤ 2 ^ 41 * 2 ^ sh := by
          rw [show (2 : Nat) ^ 41 = 2 ^ 40 + 2 ^ 40 by rw [Nat.pow_succ, Nat.mul_two], Nat.add_mul]
          have h40 : 1 ≤ 2 ^ 40 := Nat.two_pow_pos 40
          have h40m := Nat.mul_le_mul_right (2 ^ sh) h40
          rw [Nat.one_mul] at h40m; omega
        omega
      have hsq_ge' : x ^ (2 ^ (j + 1)) ≤ m' * 2 ^ (e * 2 + sh) := by
        rw [Nat.add_comm (e * 2) sh, Nat.pow_add 2 sh (e * 2), ← Nat.mul_assoc]
        exact Nat.le_trans hsq_ge (Nat.mul_le_mul_right (2 ^ (e * 2)) hm'_bound)
      rw [show j + (k + 1) = (j + 1) + k by omega]
      exact ih x (j + 1) m' (e * 2 + sh) hm'_lt hsq_ge'

private theorem log2StepDn_spec : ∀ (k x j m e : Nat),
    0 < m → m < 2 ^ 41 → m * 2 ^ e ≤ x ^ (2 ^ j) →
    2 ^ (log2StepDn k m e) ≤ x ^ (2 ^ (j + k)) := by
  intro k
  induction k with
  | zero =>
    intro x j m e hmpos hm hle
    simp only [Nat.add_zero, log2StepDn]
    have hm128 : m < 2 ^ 128 := Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega))
    have hbl := (bitLen_spec hmpos hm128).1
    change 2 ^ (e + (bitLen m - 1)) ≤ x ^ 2 ^ j
    rw [Nat.pow_add]
    exact Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hbl) hle
  | succ k ih =>
    intro x j m e hmpos hm hle
    have hsq_lt : m * m < 2 ^ 128 := by
      have h1 : m * m < 2 ^ 41 * 2 ^ 41 := Nat.mul_lt_mul_of_lt_of_lt hm hm
      have h2 : 2 ^ 41 * 2 ^ 41 = 2 ^ 82 := (Nat.pow_add 2 41 41).symm
      have h3 : 2 ^ 82 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hpos_sq : 0 < m * m := Nat.mul_pos hmpos hmpos
    have hsq_le : (m * m) * 2 ^ (e * 2) ≤ x ^ (2 ^ (j + 1)) := by
      rw [Nat.pow_succ 2 j, Nat.pow_mul x]
      calc (m * m) * 2 ^ (e * 2) = (m * 2 ^ e) ^ 2 := by rw [Nat.mul_pow, Nat.pow_two m, ← Nat.pow_mul]
        _ ≤ (x ^ (2 ^ j)) ^ 2 := Nat.pow_le_pow_left hle 2
    simp only [log2StepDn, eagerReduce_eq]
    cases hbl : Nat.blt 40 (bitLen (m * m))
    · have hle40 : bitLen (m * m) ≤ 40 := blt_eq_false.mp hbl
      have hmsq_lt : m * m < 2 ^ 41 := by
        have h1 := (bitLen_spec hpos_sq hsq_lt).2
        have h2 : 2 ^ bitLen (m * m) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hle40
        have h3 : 2 ^ 40 < 2 ^ 41 := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      rw [show j + (k + 1) = (j + 1) + k by omega]
      exact ih x (j + 1) (m * m) (e * 2) hpos_sq hmsq_lt hsq_le
    · have hgt40 : 40 < bitLen (m * m) := Nat.blt_eq.mp hbl
      have hbl_s := bitLen_spec hpos_sq hsq_lt
      let sh := bitLen (m * m) - 40
      let m' := Nat.shiftRight (m * m) sh
      have hm'_eq : m' = (m * m) / 2 ^ sh := Nat.shiftRight_eq_div_pow (m * m) sh
      have hm'_pos : 0 < m' := by
        rw [hm'_eq]
        apply Nat.div_pos _ (Nat.two_pow_pos sh)
        have : 2 ^ sh ≤ 2 ^ (bitLen (m * m) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.le_trans this hbl_s.1
      have hm'_lt : m' < 2 ^ 41 := by
        rw [hm'_eq]
        apply Nat.div_lt_of_lt_mul
        have h1 : m * m < 2 ^ 40 * 2 ^ sh := by
          rw [← Nat.pow_add, show 40 + sh = bitLen (m * m) by omega]; exact hbl_s.2
        have h2 : 2 ^ 40 * 2 ^ sh ≤ 2 ^ 41 * 2 ^ sh := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : 2 ^ sh * 2 ^ 41 = 2 ^ 41 * 2 ^ sh := Nat.mul_comm ..
        omega
      have hm'_bound : m' * 2 ^ sh ≤ m * m := by
        rw [hm'_eq, Nat.mul_comm]; exact Nat.mul_div_le (m * m) (2 ^ sh)
      have hsq_le' : m' * 2 ^ (e * 2 + sh) ≤ x ^ (2 ^ (j + 1)) := by
        rw [Nat.add_comm (e * 2) sh, Nat.pow_add 2 sh (e * 2), ← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ (e * 2)) hm'_bound) hsq_le
      rw [show j + (k + 1) = (j + 1) + k by omega]
      exact ih x (j + 1) m' (e * 2 + sh) hm'_pos hm'_lt hsq_le'

theorem log2Tab_spec {K m : Nat} (hK : K = 2 ^ 16) (h1 : 255 ≤ m) (h2 : m ≤ 512) :
    2 ^ (l2DnM m) ≤ m ^ K ∧ m ^ K ≤ 2 ^ (l2UpM m) ∧ l2DnM m ≤ l2UpM m := by
  have hchk : ∀ idx, idx < 258 →
      let mm := 255 + idx
      Nat.ble (getCol BITS_L2 MASK_L2 log2DnTab idx) (log2DnExact mm) = true ∧
      Nat.ble (log2UpExact mm) (getCol BITS_L2 MASK_L2 log2UpTab idx) = true ∧
      Nat.ble (getCol BITS_L2 MASK_L2 log2DnTab idx) (getCol BITS_L2 MASK_L2 log2UpTab idx) = true := by
    intro idx hidx
    have hok : verifyLog2TabChunk 0 65 = true ∧ verifyLog2TabChunk 65 130 = true ∧
               verifyLog2TabChunk 130 195 = true ∧ verifyLog2TabChunk 195 258 = true :=
      ⟨log2Tab_ok_0, log2Tab_ok_65, log2Tab_ok_130, log2Tab_ok_195⟩
    have hpt : (Nat.ble (getCol BITS_L2 MASK_L2 log2DnTab idx) (log2DnExact (255 + idx)) &&
                Nat.ble (log2UpExact (255 + idx)) (getCol BITS_L2 MASK_L2 log2UpTab idx) &&
                Nat.ble (getCol BITS_L2 MASK_L2 log2DnTab idx) (getCol BITS_L2 MASK_L2 log2UpTab idx)) = true := by
      by_cases c1 : idx < 65
      · exact allRange_true hok.1 idx (Nat.zero_le _) c1
      · by_cases c2 : idx < 130
        · exact allRange_true hok.2.1 idx (by omega) c2
        · by_cases c3 : idx < 195
          · exact allRange_true hok.2.2.1 idx (by omega) c3
          · exact allRange_true hok.2.2.2 idx (by omega) hidx
    simp only [Bool.and_eq_true] at hpt
    exact ⟨hpt.1.1, hpt.1.2, hpt.2⟩
  have ⟨hdn_b, hup_b, hord_b⟩ := hchk (m - 255) (by omega)
  have hmeq : 255 + (m - 255) = m := by omega
  rw [hmeq] at hdn_b hup_b
  have hdn_le : l2DnM m ≤ log2DnExact m := Nat.ble_eq.mp hdn_b
  have hup_ge : log2UpExact m ≤ l2UpM m := Nat.ble_eq.mp hup_b
  have hord : l2DnM m ≤ l2UpM m := Nat.ble_eq.mp hord_b
  have hm_lt41 : m < 2 ^ 41 := Nat.lt_of_le_of_lt h2 (by decide)
  have hm_gt1 : Nat.ble m 1 = false := by
    cases hb : Nat.ble m 1
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  have hdn_ex : 2 ^ log2DnExact m ≤ m ^ K := by
    unfold log2DnExact; rw [hm_gt1, hK]
    have h := log2StepDn_spec 16 m 0 m 0 (by omega) hm_lt41 (by simp only [Nat.pow_zero, Nat.mul_one, Nat.pow_one]; exact Nat.le_refl m)
    rwa [Nat.zero_add] at h
  have hup_ex : m ^ K ≤ 2 ^ log2UpExact m := by
    unfold log2UpExact; rw [hm_gt1, hK]
    have h := log2StepUp_spec 16 m 0 m 0 hm_lt41 (by simp only [Nat.pow_zero, Nat.mul_one, Nat.pow_one]; exact Nat.le_refl m)
    rwa [Nat.zero_add] at h
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) hdn_le) hdn_ex,
         Nat.le_trans hup_ex (Nat.pow_le_pow_right (by omega) hup_ge), hord⟩

private theorem l2DnM_mono {m : Nat} (h1 : 255 ≤ m) (h2 : m < 512) :
    l2DnM m ≤ l2DnM (m + 1) := by
  have hcheck : allRange 0 257 (fun i =>
      Nat.ble (getCol BITS_L2 MASK_L2 log2DnTab i) (getCol BITS_L2 MASK_L2 log2DnTab (i + 1))) = true := by decide +kernel
  have h := allRange_true hcheck (m - 255) (Nat.zero_le _) (by omega)
  have hle := Nat.ble_eq.mp h
  simpa [l2DnM, show m + 1 - 255 = m - 255 + 1 by omega] using hle

private theorem l2DnM_ge_8 {K m : Nat} (hK : K = 2 ^ 16) (h1 : 256 ≤ m) (h2 : m ≤ 512) :
    8 * K ≤ l2DnM m := by
  rw [hK]
  have hcheck : allRange 1 258 (fun i =>
      Nat.ble (8 * 2 ^ 16) (getCol BITS_L2 MASK_L2 log2DnTab i)) = true := by decide +kernel
  have h := allRange_true hcheck (m - 255) (by omega) (by omega)
  exact Nat.ble_eq.mp h

/-- Exact 256-term AM-GM interpolation lower bound: `2^(log2Dn x) ≤ x^K` for `K = 2^16` and all `1 ≤ x < 2^128`. -/
theorem log2Dn_spec {K x : Nat} (hK : K = 2 ^ 16) (h1 : 1 ≤ x) (h2 : x < 2 ^ 128) :
    2 ^ (log2Dn x) ≤ x ^ K := by
  by_cases hx1 : x = 1
  · subst hx1; simp [log2Dn]
  · have hble : Nat.ble x 1 = false := by
      cases hb : Nat.ble x 1
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    let bl := bitLen x
    have hbl : 2 ^ (bl - 1) ≤ x ∧ x < 2 ^ bl := bitLen_spec (by omega : 0 < x) h2
    have hbl2 : 2 ≤ bl := by
      apply Classical.byContradiction; intro hlt
      have hbl1 : bl ≤ 1 := by omega
      have h2bl : 2 ^ bl ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hbl1
      have hlt2 : x < 2 ^ bl := hbl.2
      omega
    -- Normalize y into [2^16, 2^17)
    let y := match Nat.ble 17 bl with
      | true => Nat.shiftRight x (bl - 17)
      | false => Nat.shiftLeft x (17 - bl)
    have hy_range : 2 ^ 16 ≤ y ∧ y < 2 ^ 17 := by
      cases h17 : Nat.ble 17 bl
      · have hlt17 : bl < 17 := ble_eq_false.mp h17
        dsimp only [y]; rw [h17, nat_shl_eq, Nat.shiftLeft_eq]
        constructor
        · calc 2 ^ 16 = 2 ^ (bl - 1) * 2 ^ (17 - bl) := by rw [← Nat.pow_add, show bl - 1 + (17 - bl) = 16 by omega]
            _ ≤ x * 2 ^ (17 - bl) := Nat.mul_le_mul_right _ hbl.1
        · calc x * 2 ^ (17 - bl) < 2 ^ bl * 2 ^ (17 - bl) := Nat.mul_lt_mul_of_pos_right hbl.2 (Nat.two_pow_pos _)
            _ = 2 ^ 17 := by rw [← Nat.pow_add, show bl + (17 - bl) = 17 by omega]
      · have hge17 : 17 ≤ bl := Nat.ble_eq.mp h17
        dsimp only [y]; rw [h17, nat_shr_eq, Nat.shiftRight_eq_div_pow]
        constructor
        · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, show 16 + (bl - 17) = bl - 1 by omega]
          exact hbl.1
        · apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, show (bl - 17) + 17 = bl by omega]; exact hbl.2
    let m := Nat.shiftRight y 8
    let t := Nat.land y 255
    have hm_eq : m = y / 256 := Nat.shiftRight_eq_div_pow y 8
    have ht_eq : t = y % 256 := Nat.and_two_pow_sub_one_eq_mod y 8
    have hy_decomp : y = 256 * m + t := by
      rw [hm_eq, ht_eq]; exact (Nat.div_add_mod y 256).symm
    have hm_range : 256 ≤ m ∧ m ≤ 511 := by rw [hm_eq]; omega
    have ht_lt : t < 256 := by rw [ht_eq]; exact Nat.mod_lt y (by omega)
    -- Apply 256-term AM-GM: 256^256 * m^(256 - t) * (m + 1)^t ≤ (256 * m + t)^256 = y^256!
    have hamgm : 256 ^ 256 * (m ^ (256 - t) * (m + 1) ^ t) ≤ y ^ 256 := by
      let f : Nat → Nat := fun i => if i < 256 - t then m else m + 1
      have hsum : sumFin 256 f = y := by
        rw [show (256 : Nat) = (256 - t) + t by omega, sumFin_split]
        have hs1 : sumFin (256 - t) f = (256 - t) * m := by
          rw [sumFin_congr (g := fun _ => m) fun i hi => by simp [f, hi], sumFin_const]
        have hs2 : sumFin t (fun i => f ((256 - t) + i)) = t * (m + 1) := by
          rw [sumFin_congr (g := fun _ => m + 1) fun i _ => by simp [f, show ¬ ((256 - t) + i < 256 - t) by omega], sumFin_const]
        rw [hs1, hs2, hy_decomp, Nat.mul_add, Nat.mul_one, Nat.sub_mul]
        have : t * m ≤ 256 * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hprod : prodFin 256 f = m ^ (256 - t) * (m + 1) ^ t := by
        have h256 : prodFin 256 f = prodFin ((256 - t) + t) f := by congr 1; omega
        rw [h256, prodFin_split]
        have hp1 : prodFin (256 - t) f = m ^ (256 - t) := by
          rw [prodFin_congr (g := fun _ => m) fun i hi => by simp [f, hi], prodFin_const]
        have hp2 : prodFin t (fun i => f ((256 - t) + i)) = (m + 1) ^ t := by
          rw [prodFin_congr (g := fun _ => m + 1) fun i _ => by simp [f, show ¬ ((256 - t) + i < 256 - t) by omega], prodFin_const]
        rw [hp1, hp2]
      have h8 := amgm_pow2 8 f
      simpa [show 2 ^ 8 = 256 by decide, hsum, hprod] using h8
    let lm := l2DnM m
    let lm1 := l2DnM (m + 1)
    have hlm_mono : lm ≤ lm1 := l2DnM_mono (by omega) (by omega)
    have hlm_s := (log2Tab_spec hK (by omega : 255 ≤ m) (by omega : m ≤ 512)).1
    have hlm1_s := (log2Tab_spec hK (by omega : 255 ≤ m + 1) (by omega : m + 1 ≤ 512)).1
    let base := lm + Nat.shiftRight (t * (lm1 - lm)) 8
    have hbase_le : 256 * base ≤ (256 - t) * lm + t * lm1 := by
      have hsr : Nat.shiftRight (t * (lm1 - lm)) 8 = (t * (lm1 - lm)) / 256 := Nat.shiftRight_eq_div_pow _ 8
      have hdiv : 256 * ((t * (lm1 - lm)) / 256) ≤ t * (lm1 - lm) := Nat.mul_div_le _ 256
      have hsub : (256 - t) * lm + t * lm1 = 256 * lm + t * (lm1 - lm) := by
        rw [Nat.sub_mul, Nat.mul_sub]
        have : t * lm ≤ 256 * lm := Nat.mul_le_mul_right lm (by omega)
        have : t * lm ≤ t * lm1 := Nat.mul_le_mul_left t hlm_mono
        omega
      dsimp only [base]; rw [hsr, Nat.mul_add, hsub]; omega
    -- Raise 2^base to 256: 2^(256 * base) * 2^(256 * 8 * K) ≤ y^(256 * K)
    have hpow_y : 2 ^ (256 * (base + 8 * K)) ≤ y ^ (256 * K) := by
      have h1' : 2 ^ (256 * base) ≤ (m ^ (256 - t) * (m + 1) ^ t) ^ K := by
        calc 2 ^ (256 * base) ≤ 2 ^ ((256 - t) * lm + t * lm1) := Nat.pow_le_pow_right (by omega) hbase_le
          _ = (2 ^ lm) ^ (256 - t) * (2 ^ lm1) ^ t := by
                rw [Nat.pow_add, Nat.mul_comm (256 - t) lm, Nat.mul_comm t lm1, Nat.pow_mul, Nat.pow_mul]
          _ ≤ (m ^ K) ^ (256 - t) * ((m + 1) ^ K) ^ t :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hlm_s _) (Nat.pow_le_pow_left hlm1_s _)
          _ = (m ^ (256 - t) * (m + 1) ^ t) ^ K := by
                rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
                    Nat.mul_comm K, Nat.mul_comm K]
      have h2' : 2 ^ (256 * (8 * K)) = (256 ^ 256) ^ K := by
        calc 2 ^ (256 * (8 * K))
            = (2 ^ 8) ^ (256 * K) := by
                rw [← Nat.pow_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 256 ^ (256 * K) := rfl
          _ = (256 ^ 256) ^ K := by rw [Nat.pow_mul]
      rw [Nat.mul_add, Nat.pow_add, h2']
      calc 2 ^ (256 * base) * (256 ^ 256) ^ K
          ≤ (m ^ (256 - t) * (m + 1) ^ t) ^ K * (256 ^ 256) ^ K := Nat.mul_le_mul_right _ h1'
        _ = (256 ^ 256 * (m ^ (256 - t) * (m + 1) ^ t)) ^ K := by rw [Nat.mul_comm, ← Nat.mul_pow]
        _ ≤ (y ^ 256) ^ K := Nat.pow_le_pow_left hamgm _
        _ = y ^ (256 * K) := by rw [← Nat.pow_mul]
    have hbase_y : 2 ^ (base + 8 * K) ≤ y ^ K := by
      apply pow_le_of_pow_le (k := 256) (by omega)
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 256, Nat.mul_comm _ 256]
      exact hpow_y
    have hbase_ge8 : 8 * K ≤ base := Nat.le_trans (l2DnM_ge_8 hK hm_range.1 (by omega)) (Nat.le_add_right _ _)
    have hlog_dn : log2Dn x = match Nat.ble 9 bl with
        | true => base + Nat.shiftLeft (bl - 9) 16
        | false => base - Nat.shiftLeft (9 - bl) 16 := by
      unfold log2Dn
      simp only [hble, eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
      rfl
    rw [hlog_dn]
    -- Relate y to x via bl
    cases h9 : Nat.ble 9 bl
    · have hlt9 : bl < 9 := ble_eq_false.mp h9
      have h17 : Nat.ble 17 bl = false := ble_eq_false.mpr (by omega)
      have hy_eq : y = x * 2 ^ (17 - bl) := by simp [y, h17, Nat.shiftLeft_eq]
      have hsh : Nat.shiftLeft (9 - bl) 16 = (9 - bl) * K := by rw [nat_shl_eq, Nat.shiftLeft_eq, ← hK]
      dsimp only
      rw [hsh]
      apply Nat.le_of_mul_le_mul_right (c := (2 ^ (17 - bl)) ^ K) _ (Nat.pow_pos (Nat.two_pow_pos _))
      rw [← Nat.mul_pow, ← hy_eq, ← Nat.pow_mul, ← Nat.pow_add]
      have hexp : base - (9 - bl) * K + (17 - bl) * K = base + 8 * K := by
        have h9b : (9 - bl) * K ≤ 8 * K := Nat.mul_le_mul_right K (by omega)
        have hsub_add : (9 - bl) * K + 8 * K = (17 - bl) * K := by
          rw [← Nat.add_mul, show (9 - bl) + 8 = 17 - bl by omega]
        omega
      rw [hexp]; exact hbase_y
    · have hge9 : 9 ≤ bl := Nat.ble_eq.mp h9
      have hsh : Nat.shiftLeft (bl - 9) 16 = (bl - 9) * K := by rw [nat_shl_eq, Nat.shiftLeft_eq, ← hK]
      dsimp only
      rw [hsh]
      cases h17 : Nat.ble 17 bl
      · have hlt17 : bl < 17 := ble_eq_false.mp h17
        have hy_eq : y = x * 2 ^ (17 - bl) := by simp [y, h17, Nat.shiftLeft_eq]
        apply Nat.le_of_mul_le_mul_right (c := (2 ^ (17 - bl)) ^ K) _ (Nat.pow_pos (Nat.two_pow_pos _))
        rw [← Nat.mul_pow, ← hy_eq, ← Nat.pow_mul, ← Nat.pow_add]
        have hexp : base + (bl - 9) * K + (17 - bl) * K = base + 8 * K := by
          rw [Nat.add_assoc, ← Nat.add_mul, show (bl - 9) + (17 - bl) = 8 by omega]
        rw [hexp]; exact hbase_y
      · have hge17 : 17 ≤ bl := Nat.ble_eq.mp h17
        have hy_le : y * 2 ^ (bl - 17) ≤ x := by
          simp only [y, h17, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
          exact Nat.mul_div_le x (2 ^ (bl - 17))
        have hexp : base + (bl - 9) * K = (base + 8 * K) + (bl - 17) * K := by
          calc base + (bl - 9) * K = base + (8 + (bl - 17)) * K := by rw [show 8 + (bl - 17) = bl - 9 by omega]
            _ = base + (8 * K + (bl - 17) * K) := by rw [Nat.add_mul]
            _ = (base + 8 * K) + (bl - 17) * K := (Nat.add_assoc ..).symm
        rw [hexp, Nat.pow_add, Nat.pow_mul]
        calc 2 ^ (base + 8 * K) * (2 ^ (bl - 17)) ^ K
            ≤ y ^ K * (2 ^ (bl - 17)) ^ K := Nat.mul_le_mul_right _ hbase_y
          _ = (y * 2 ^ (bl - 17)) ^ K := by rw [← Nat.mul_pow]
          _ ≤ x ^ K := Nat.pow_le_pow_left hy_le _

/-- Exact 512-term AM-GM interpolation upper bound: `x^K ≤ 2^(log2Up x)` for `K = 2^16` and all `1 ≤ x < 2^128`. -/
theorem log2Up_spec {K x : Nat} (hK : K = 2 ^ 16) (h1 : 1 ≤ x) (h2 : x < 2 ^ 128) :
    x ^ K ≤ 2 ^ (log2Up x) := by
  -- Helper lemma: for 256 ≤ m ≤ 511 and 0 ≤ tp ≤ 256,
  -- (256 * m + tp)^K ≤ 2^(um + ceilDiv (tp * (um - dm1)) 256 + 8 * K)
  have hinterp : ∀ (m tp : Nat), 256 ≤ m → m ≤ 511 → tp ≤ 256 →
      let um := l2UpM m
      let dm1 := l2DnM (m - 1)
      let base := um + ceilDiv (tp * (um - dm1)) 256
      (256 * m + tp) ^ K ≤ 2 ^ (base + 8 * K) := by
    intro m tp hm1 hm2 htp um dm1 base
    have hdm1_s := (log2Tab_spec hK (by omega : 255 ≤ m - 1) (by omega : m - 1 ≤ 512)).1
    have hum_s := (log2Tab_spec hK (by omega : 255 ≤ m) (by omega : m ≤ 512)).2.1
    have hdm1_le_um : dm1 ≤ um := by
      have h1' := l2DnM_mono (by omega : 255 ≤ m - 1) (by omega : m - 1 < 512)
      have h2' := (log2Tab_spec hK (by omega : 255 ≤ m) (by omega : m ≤ 512)).2.2
      rw [show m - 1 + 1 = m by omega] at h1'
      exact Nat.le_trans h1' h2'
    have hbase_ge : (256 + tp) * um ≤ 256 * base + tp * dm1 := by
      have hcd := ceilDiv_spec (a := tp * (um - dm1)) (b := 256) (by omega)
      dsimp only [base]; rw [Nat.mul_add, Nat.add_mul]
      have h1' : tp * dm1 ≤ tp * um := Nat.mul_le_mul_left tp hdm1_le_um
      have h2' : tp * (um - dm1) = tp * um - tp * dm1 := Nat.mul_sub ..
      have h3' : tp * um - tp * dm1 + tp * dm1 = tp * um := Nat.sub_add_cancel h1'
      omega
    -- 512-term AM-GM: 256 copies of (256*m + tp), tp copies of (256*(m-1)), (256-tp) copies of (256*m)
    -- Sum = 512 * (256 * m)!
    have hamgm512 : (256 * m + tp) ^ 256 * (256 * (m - 1)) ^ tp ≤ (256 * m) ^ (256 + tp) := by
      let f : Nat → Nat := fun i =>
        if i < 256 then 256 * m + tp
        else if i < 256 + tp then 256 * (m - 1)
        else 256 * m
      have hsum : sumFin 512 f = 512 * (256 * m) := by
        rw [show (512 : Nat) = 256 + (tp + (256 - tp)) by omega, sumFin_split, sumFin_split]
        have hs1 : sumFin 256 f = 256 * (256 * m + tp) := by
          rw [sumFin_congr (g := fun _ => 256 * m + tp) fun i hi => by simp [f, hi], sumFin_const]
        have hs2 : sumFin tp (fun i => f (256 + i)) = tp * (256 * (m - 1)) := by
          rw [sumFin_congr (g := fun _ => 256 * (m - 1)) fun i hi => by
            simp [f, show ¬ (256 + i < 256) by omega, show 256 + i < 256 + tp by omega], sumFin_const]
        have hs3 : sumFin (256 - tp) (fun i => f (256 + (tp + i))) = (256 - tp) * (256 * m) := by
          rw [sumFin_congr (g := fun _ => 256 * m) fun i _ => by
            simp [f, show ¬ (256 + (tp + i) < 256) by omega, show ¬ (256 + (tp + i) < 256 + tp) by omega], sumFin_const]
        rw [hs1, hs2, hs3]
        have hsub1 : 256 * (m - 1) = 256 * m - 256 := by rw [Nat.mul_sub, Nat.mul_one]
        rw [hsub1, Nat.mul_sub, Nat.mul_add, Nat.sub_mul]
        have hM : 256 ≤ 256 * m := by omega
        have h2' : tp * 256 ≤ tp * (256 * m) := Nat.mul_le_mul_left tp hM
        have h3' : tp * (256 * m) ≤ 256 * (256 * m) := Nat.mul_le_mul_right (256 * m) htp
        have h4' : 256 + (tp + (256 - tp)) = 512 := by omega
        rw [h4']
        have h5' : 256 * (256 * m) + 256 * (256 * m) = 512 * (256 * m) := by rw [← Nat.add_mul]
        have h6' : 256 * tp = tp * 256 := Nat.mul_comm ..
        omega
      have hprod : prodFin 512 f = (256 * m + tp) ^ 256 * ((256 * (m - 1)) ^ tp * (256 * m) ^ (256 - tp)) := by
        rw [show (512 : Nat) = 256 + (tp + (256 - tp)) by omega, prodFin_split, prodFin_split]
        have hp1 : prodFin 256 f = (256 * m + tp) ^ 256 := by
          rw [prodFin_congr (g := fun _ => 256 * m + tp) fun i hi => by simp [f, hi], prodFin_const]
        have hp2 : prodFin tp (fun i => f (256 + i)) = (256 * (m - 1)) ^ tp := by
          rw [prodFin_congr (g := fun _ => 256 * (m - 1)) fun i hi => by
            simp [f, show ¬ (256 + i < 256) by omega, show 256 + i < 256 + tp by omega], prodFin_const]
        have hp3 : prodFin (256 - tp) (fun i => f (256 + (tp + i))) = (256 * m) ^ (256 - tp) := by
          rw [prodFin_congr (g := fun _ => 256 * m) fun i _ => by
            simp [f, show ¬ (256 + (tp + i) < 256) by omega, show ¬ (256 + (tp + i) < 256 + tp) by omega], prodFin_const]
        rw [hp1, hp2, hp3]
      have h9 := amgm_pow2 9 f
      rw [show 2 ^ 9 = 512 by decide, hsum, hprod] at h9
      have hcancel : ∀ n : Nat, 0 < n →
          n ^ n * ((256 * m + tp) ^ 256 * ((256 * (m - 1)) ^ tp * (256 * m) ^ (256 - tp))) ≤ (n * (256 * m)) ^ n →
          (256 * m + tp) ^ 256 * ((256 * (m - 1)) ^ tp * (256 * m) ^ (256 - tp)) ≤ (256 * m) ^ n := by
        intro n hn hle
        rw [Nat.mul_pow n (256 * m) n] at hle
        exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos hn)
      have h9' := hcancel 512 (by omega) h9
      rw [show (512 : Nat) = (256 + tp) + (256 - tp) by omega, Nat.pow_add] at h9'
      have hpos_m : 0 < (256 * m) ^ (256 - tp) := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_right _ hpos_m
      rwa [Nat.mul_assoc]
    -- Cancel 256^tp from both sides: (256*m + tp)^256 * (m-1)^tp ≤ 256^256 * m^(256 + tp)
    have hcore : (256 * m + tp) ^ 256 * (m - 1) ^ tp ≤ 256 ^ 256 * m ^ (256 + tp) := by
      have hpos256 : 0 < 256 ^ tp := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_right _ hpos256
      calc (256 * m + tp) ^ 256 * (m - 1) ^ tp * 256 ^ tp
          = (256 * m + tp) ^ 256 * (256 * (m - 1)) ^ tp := by rw [Nat.mul_assoc, Nat.mul_comm ((m - 1) ^ tp), ← Nat.mul_pow]
        _ ≤ (256 * m) ^ (256 + tp) := hamgm512
        _ = 256 ^ 256 * m ^ (256 + tp) * 256 ^ tp := by
            rw [Nat.mul_pow, Nat.pow_add 256 256 tp]; simp [Nat.mul_left_comm, Nat.mul_comm]
    -- Raise to K and apply log2Tab_spec!
    apply pow_le_of_pow_le (k := 256) (by omega)
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm K 256, Nat.mul_comm _ 256]
    have hpos_d : 0 < 2 ^ (tp * dm1) := Nat.two_pow_pos _
    apply Nat.le_of_mul_le_mul_right _ hpos_d
    calc (256 * m + tp) ^ (256 * K) * 2 ^ (tp * dm1)
        ≤ (256 * m + tp) ^ (256 * K) * ((m - 1) ^ K) ^ tp := by
            apply Nat.mul_le_mul_left
            rw [Nat.mul_comm tp dm1, Nat.pow_mul]
            exact Nat.pow_le_pow_left hdm1_s tp
      _ = ((256 * m + tp) ^ 256 * (m - 1) ^ tp) ^ K := by
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm K tp]
      _ ≤ (256 ^ 256 * m ^ (256 + tp)) ^ K := Nat.pow_le_pow_left hcore _
      _ = 2 ^ (256 * (8 * K)) * (m ^ K) ^ (256 + tp) := by
            rw [Nat.mul_pow]
            congr 1
            · calc (256 ^ 256) ^ K = (2 ^ 8) ^ (256 * K) := by rw [← Nat.pow_mul]
                _ = 2 ^ (256 * (8 * K)) := by
                    rw [← Nat.pow_mul]; congr 1; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            · rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (256 * (8 * K)) * (2 ^ um) ^ (256 + tp) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hum_s _)
      _ = 2 ^ (256 * (8 * K) + (256 + tp) * um) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm um]
      _ ≤ 2 ^ (256 * (8 * K) + (256 * base + tp * dm1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left hbase_ge _)
      _ = 2 ^ (256 * (base + 8 * K)) * 2 ^ (tp * dm1) := by
            rw [← Nat.pow_add, Nat.mul_add 256 base (8 * K)]; congr 1; omega
  -- Now dispatch on x = 1 vs x ≥ 2!
  by_cases hx1 : x = 1
  · subst hx1; rw [Nat.one_pow]; simp [log2Up]
  · have hble : Nat.ble x 1 = false := by
      cases hb : Nat.ble x 1
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    let bl := bitLen x
    have hbl : 2 ^ (bl - 1) ≤ x ∧ x < 2 ^ bl := bitLen_spec (by omega : 0 < x) h2
    have hbl2 : 2 ≤ bl := by
      apply Classical.byContradiction; intro hlt
      have hbl1 : bl ≤ 1 := by omega
      have h2bl : 2 ^ bl ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hbl1
      have hlt2 : x < 2 ^ bl := hbl.2
      omega
    cases h17 : Nat.ble 17 bl
    · -- bl < 17: exact left shift y = x * 2^(17 - bl)
      have hlt17 : bl < 17 := ble_eq_false.mp h17
      let y := Nat.shiftLeft x (17 - bl)
      have hy_eq : y = x * 2 ^ (17 - bl) := by dsimp only [y]; rw [nat_shl_eq, Nat.shiftLeft_eq]
      have hy_range : 2 ^ 16 ≤ y ∧ y < 2 ^ 17 := by
        rw [hy_eq]
        constructor
        · calc 2 ^ 16 = 2 ^ (bl - 1) * 2 ^ (17 - bl) := by rw [← Nat.pow_add, show bl - 1 + (17 - bl) = 16 by omega]
            _ ≤ x * 2 ^ (17 - bl) := Nat.mul_le_mul_right _ hbl.1
        · calc x * 2 ^ (17 - bl) < 2 ^ bl * 2 ^ (17 - bl) := Nat.mul_lt_mul_of_pos_right hbl.2 (Nat.two_pow_pos _)
            _ = 2 ^ 17 := by rw [← Nat.pow_add, show bl + (17 - bl) = 17 by omega]
      let m := Nat.shiftRight y 8
      let t := Nat.land y 255
      have hm_eq : m = y / 256 := Nat.shiftRight_eq_div_pow y 8
      have ht_eq : t = y % 256 := Nat.and_two_pow_sub_one_eq_mod y 8
      have hy_dec : y = 256 * m + t := by rw [hm_eq, ht_eq]; exact (Nat.div_add_mod y 256).symm
      have hm_r : 256 ≤ m ∧ m ≤ 511 := by rw [hm_eq]; omega
      have ht_le : t ≤ 256 := by rw [ht_eq]; have := Nat.mod_lt y (by omega : 0 < 256); omega
      have hbase_y := hinterp m t hm_r.1 hm_r.2 ht_le
      rw [← hy_dec] at hbase_y
      let base := l2UpM m + ceilDiv (t * (l2UpM m - l2DnM (m - 1))) 256
      have hbase_ge8 : 8 * K ≤ base := by
        have h1' := l2DnM_ge_8 hK hm_r.1 (by omega)
        have h2' := (log2Tab_spec hK (by omega : 255 ≤ m) (by omega : m ≤ 512)).2.2
        omega
      have hlog_up1 : log2Up x = match Nat.ble 9 bl with
          | true => base + Nat.shiftLeft (bl - 9) 16
          | false => base - Nat.shiftLeft (9 - bl) 16 := by
        have h17' : Nat.ble 17 (bitLen x) = false := h17
        unfold log2Up
        simp only [hble, h17', eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
        rfl
      rw [hlog_up1]
      cases h9 : Nat.ble 9 bl
      · have hlt9 : bl < 9 := ble_eq_false.mp h9
        have hsh : Nat.shiftLeft (9 - bl) 16 = (9 - bl) * K := by rw [nat_shl_eq, Nat.shiftLeft_eq, ← hK]
        dsimp only
        rw [hsh]
        apply Nat.le_of_mul_le_mul_right (c := (2 ^ (17 - bl)) ^ K) _ (Nat.pow_pos (Nat.two_pow_pos _))
        rw [← Nat.mul_pow, ← hy_eq, ← Nat.pow_mul, ← Nat.pow_add]
        have hexp : base - (9 - bl) * K + (17 - bl) * K = base + 8 * K := by
          have h9b : (9 - bl) * K ≤ 8 * K := Nat.mul_le_mul_right K (by omega)
          have hsub_add : (9 - bl) * K + 8 * K = (17 - bl) * K := by
            rw [← Nat.add_mul, show (9 - bl) + 8 = 17 - bl by omega]
          omega
        rw [hexp]; exact hbase_y
      · have hge9 : 9 ≤ bl := Nat.ble_eq.mp h9
        have hsh : Nat.shiftLeft (bl - 9) 16 = (bl - 9) * K := by rw [nat_shl_eq, Nat.shiftLeft_eq, ← hK]
        dsimp only
        rw [hsh]
        apply Nat.le_of_mul_le_mul_right (c := (2 ^ (17 - bl)) ^ K) _ (Nat.pow_pos (Nat.two_pow_pos _))
        rw [← Nat.mul_pow, ← hy_eq, ← Nat.pow_mul, ← Nat.pow_add]
        have hexp : base + (bl - 9) * K + (17 - bl) * K = base + 8 * K := by
          rw [Nat.add_assoc, ← Nat.add_mul, show (bl - 9) + (17 - bl) = 8 by omega]
        rw [hexp]; exact hbase_y
    · -- bl ≥ 17: right shift y0 = x >>> (bl - 17)
      have hge17 : 17 ≤ bl := Nat.ble_eq.mp h17
      let sh := bl - 17
      let y0 := Nat.shiftRight x sh
      have hy0_eq : y0 = x / 2 ^ sh := Nat.shiftRight_eq_div_pow x sh
      have hy0_r : 2 ^ 16 ≤ y0 ∧ y0 < 2 ^ 17 := by
        rw [hy0_eq]
        constructor
        · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, show 16 + sh = bl - 1 by omega]; exact hbl.1
        · apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add, show sh + 17 = bl by omega]; exact hbl.2
      let m := Nat.shiftRight y0 8
      let t := Nat.land y0 255
      have hm_eq : m = y0 / 256 := Nat.shiftRight_eq_div_pow y0 8
      have ht_eq : t = y0 % 256 := Nat.and_two_pow_sub_one_eq_mod y0 8
      have hy0_dec : y0 = 256 * m + t := by rw [hm_eq, ht_eq]; exact (Nat.div_add_mod y0 256).symm
      have hm_r : 256 ≤ m ∧ m ≤ 511 := by rw [hm_eq]; omega
      have ht_lt : t < 256 := by rw [ht_eq]; exact Nat.mod_lt y0 (by omega)
      let exact := Nat.beq (Nat.shiftLeft y0 sh) x
      let tp := match exact with | true => t | false => t + 1
      have htp_le : tp ≤ 256 := by dsimp only [tp]; cases exact <;> simp <;> omega
      have hx_le : x ≤ (256 * m + tp) * 2 ^ sh := by
        cases hex : exact
        · simp only [tp, hex]
          have hdm := Nat.div_add_mod x (2 ^ sh)
          have hmd := Nat.mod_lt x (Nat.two_pow_pos sh)
          rw [← hy0_eq, Nat.mul_comm] at hdm
          rw [show 256 * m + (t + 1) = y0 + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
        · simp only [tp, hex]
          have heq : Nat.shiftLeft y0 sh = x := Nat.eq_of_beq_eq_true hex
          rw [nat_shl_eq, Nat.shiftLeft_eq] at heq
          rw [hy0_dec] at heq; omega
      have hbase_y := hinterp m tp hm_r.1 hm_r.2 htp_le
      let base := l2UpM m + ceilDiv (tp * (l2UpM m - l2DnM (m - 1))) 256
      have hsh16 : Nat.shiftLeft (bl - 9) 16 = (bl - 9) * K := by rw [nat_shl_eq, Nat.shiftLeft_eq, ← hK]
      have hlog_up2 : log2Up x = base + Nat.shiftLeft (bl - 9) 16 := by
        have h17' : Nat.ble 17 (bitLen x) = true := h17
        unfold log2Up
        simp only [hble, h17', eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
        rfl
      rw [hlog_up2, hsh16]
      have hexp : base + (bl - 9) * K = (base + 8 * K) + sh * K := by
        calc base + (bl - 9) * K = base + (8 + sh) * K := by rw [show 8 + sh = bl - 9 by omega]
          _ = base + (8 * K + sh * K) := by rw [Nat.add_mul]
          _ = (base + 8 * K) + sh * K := (Nat.add_assoc ..).symm
      rw [hexp, Nat.pow_add, Nat.pow_mul]
      calc x ^ K ≤ ((256 * m + tp) * 2 ^ sh) ^ K := Nat.pow_le_pow_left hx_le _
        _ = (256 * m + tp) ^ K * (2 ^ sh) ^ K := Nat.mul_pow _ _ _
        _ ≤ 2 ^ (base + 8 * K) * (2 ^ sh) ^ K := Nat.mul_le_mul_right _ hbase_y

/-! ### Section 5A: Asymmetric Pure Bipartite Halvers & Deterministic `K_{1, k}` Star Peel -/

/-- Pure bipartite `A → B` comparator network between `A = [0, nL)` and `B = [nL, nL + nR)`. -/
def IsAsymBipNet (nL nR : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < nL ∧ nL ≤ g.2 ∧ g.2 < nL + nR

theorem isAsymBipNet_valid {nL nR : Nat} {net : List (Nat × Nat)} (h : IsAsymBipNet nL nR net) :
    ∀ g ∈ net, g.1 < g.2 ∧ g.2 < nL + nR := by
  intro g hg; have ⟨h1, h2, h3⟩ := h g hg; exact ⟨by omega, h3⟩

theorem isAsymBipNet_inRange {nL nR : Nat} {net : List (Nat × Nat)} (h : IsAsymBipNet nL nR net) :
    InRange (nL + nR) net := by
  intro g hg; have ⟨h1, _, h3⟩ := h g hg; exact ⟨by omega, h3⟩

theorem asymBip_left_anti_mono {nL nR : Nat} {net : List (Nat × Nat)}
    (h : IsAsymBipNet nL nR net) (v : Nat → Bool) {i : Nat} (hi : i < nL)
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

theorem asymBip_ones_le_left {nL nR : Nat} {net : List (Nat × Nat)}
    (h : IsAsymBipNet nL nR net) (v : Nat → Bool) :
    countOnesRange 0 nL (applyCEs net v) ≤ countOnesRange 0 nL v := by
  unfold countOnesRange
  apply sumFin_le
  intro i hi
  simp only [Nat.zero_add]
  cases hy : applyCEs net v i
  · simp
  · simp [asymBip_left_anti_mono h v hi hy]

theorem asymBip_right_mono {nL nR : Nat} {net : List (Nat × Nat)}
    (h : IsAsymBipNet nL nR net) (v : Nat → Bool) {j : Nat} (hj : nL ≤ j)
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

theorem asymBip_left_true_forces_right {nL nR a b : Nat} {net : List (Nat × Nat)}
    (h : IsAsymBipNet nL nR net) (hedge : (a, nL + b) ∈ net) (v : Nat → Bool)
    (ha : applyCEs net v a = true) : applyCEs net v (nL + b) = true := by
  induction net generalizing v with
  | nil => cases hedge
  | cons g rest ih =>
    have ⟨h1, h2, _⟩ := h g (List.mem_cons_self ..)
    have hrest : IsAsymBipNet nL nR rest := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    simp only [List.mem_cons] at hedge
    rcases hedge with rfl | hmem
    · have hmid : applyCE a (nL + b) v a = true := asymBip_left_anti_mono hrest _ h1 ha
      simp only [applyCE, ↓reduceIte, Bool.and_eq_true] at hmid
      apply asymBip_right_mono hrest _ (Nat.le_add_right nL b)
      simp [applyCE, hmid.1, hmid.2]
    · exact ih hrest hmem (applyCE g.1 g.2 v) ha

/-- Neighborhood indicator in `[0, nR)` of `S ⊆ [0, nL)` for an asymmetric bipartite network. -/
def asymNbr (nL : Nat) (net : List (Nat × Nat)) (S : Nat → Bool) (j : Nat) : Bool :=
  (List.range nL).any fun i => S i && net.any fun g => g.1 == i && g.2 == nL + j

theorem asymNbr_iff {nL j : Nat} {net : List (Nat × Nat)} {S : Nat → Bool} :
    asymNbr nL net S j = true ↔ ∃ i, i < nL ∧ S i = true ∧ (i, nL + j) ∈ net := by
  simp only [asymNbr, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hSi, ⟨a, b⟩, hg, ha, hb⟩
    simp only at ha hb
    subst ha; subst hb
    exact ⟨a, hi, hSi, hg⟩
  · rintro ⟨i, hi, hSi, hg⟩; exact ⟨i, hi, hSi, (i, nL + j), hg, rfl, rfl⟩

theorem asymBip_ones_plus_nbr_le {nL nR : Nat} {net : List (Nat × Nat)}
    (h : IsAsymBipNet nL nR net) (v : Nat → Bool) :
    let y := applyCEs net v
    countOnesRange 0 nL y + sumFin nR (fun j => if asymNbr nL net y j then 1 else 0) ≤
      countOnesRange 0 (nL + nR) v := by
  intro y
  have htot := countOnesRange_applyCEs (isAsymBipNet_inRange h) v
  rw [countOnesRange_add, Nat.zero_add] at htot
  have hnbr : sumFin nR (fun j => if asymNbr nL net y j then 1 else 0) ≤ countOnesRange nL nR y := by
    unfold countOnesRange
    apply sumFin_le
    intro j _
    cases hnj : asymNbr nL net y j
    · simp
    · rcases asymNbr_iff.mp hnj with ⟨i, _, hyi, hmem⟩
      have htr : y (nL + j) = true := asymBip_left_true_forces_right h hmem v hyi
      simp [htr]
  change countOnesRange 0 nL y + sumFin nR (fun j => if asymNbr nL net y j then 1 else 0) ≤
      countOnesRange 0 (nL + nR) v
  have htot' : countOnesRange 0 nL y + countOnesRange nL nR y = countOnesRange 0 (nL + nR) v := htot
  omega

/-- Asymmetric 1-sided `(nL, nR)` pure bipartite halver contract (`≤ deg * nL` comparators). -/
def IsAsym1SHalver (nL nR deg : Nat) (sBound : Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  IsAsymBipNet nL nR net ∧
  net.length ≤ deg * nL ∧
  ∀ v : Nat → Bool,
    countOnesRange 0 nL (applyCEs net v) ≤ sBound (countOnesRange 0 (nL + nR) v)

/-- Deterministic `K_{1, k}` disjoint-star peel on `[0, m)` vs `[m, (k + 1) * m)`. -/
def starPeelNet (m k : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range k).map fun j => (i, m + k * i + j)

theorem starPeelNet_length (m k : Nat) : (starPeelNet m k).length = k * m := by
  have haux : ∀ n, ((List.range n).flatMap fun i => (List.range k).map fun j => (i, m + k * i + j)).length = k * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, ih, List.length_map, List.length_range, Nat.mul_succ]
  exact haux m

theorem starPeelNet_bip (m k : Nat) : IsAsymBipNet m (k * m) (starPeelNet m k) := by
  intro g hg
  simp only [starPeelNet, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨i, hi, j, hj, rfl⟩
  have hle : k * (i + 1) ≤ k * m := Nat.mul_le_mul_left k hi
  rw [Nat.mul_succ] at hle
  exact ⟨hi, by omega, by omega⟩

theorem starPeelNet_ones_bound (m k : Nat) (v : Nat → Bool) :
    (k + 1) * countOnesRange 0 m (applyCEs (starPeelNet m k) v) ≤
      countOnesRange 0 ((k + 1) * m) v := by
  let net := starPeelNet m k
  let y := applyCEs net v
  have hbip : IsAsymBipNet m (k * m) net := starPeelNet_bip m k
  have htot := countOnesRange_applyCEs (isAsymBipNet_inRange hbip) v
  rw [show m + k * m = (k + 1) * m by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at htot
  have hsplit : countOnesRange 0 ((k + 1) * m) y = countOnesRange 0 m y + countOnesRange m (k * m) y := by
    rw [show (k + 1) * m = m + k * m by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm], countOnesRange_add, Nat.zero_add]
  have hright_ge : k * countOnesRange 0 m y ≤ countOnesRange m (k * m) y := by
    have hblocks : ∀ n, n ≤ m → k * countOnesRange 0 n y ≤ countOnesRange m (k * n) y := by
      intro n hn
      induction n with
      | zero => simp [countOnesRange, sumFin]
      | succ n ih =>
        rw [show countOnesRange 0 (n + 1) y = countOnesRange 0 n y + (if y n then 1 else 0) by
              simp [countOnesRange, sumFin],
            Nat.mul_add, Nat.mul_succ, countOnesRange_add]
        apply Nat.add_le_add (ih (by omega))
        cases hyn : y n
        · simp
        · simp only [↓reduceIte, Nat.mul_one]
          have hall : ∀ j, j < k → y (m + k * n + j) = true := fun j hj => by
            have hmem : (n, m + (k * n + j)) ∈ net := by
              simp only [net, starPeelNet, List.mem_flatMap, List.mem_map, List.mem_range]
              exact ⟨n, by omega, j, hj, by rw [Nat.add_assoc]⟩
            simpa [Nat.add_assoc] using asymBip_left_true_forces_right hbip hmem v hyn
          have heq : countOnesRange (m + k * n) k y = k := by
            unfold countOnesRange
            exact (sumFin_congr (g := fun _ => 1) fun j hj => by simp [hall j hj]).trans (by rw [sumFin_const, Nat.mul_one])
          rw [heq]; exact Nat.le_refl k
    exact hblocks m (Nat.le_refl m)
  rw [Nat.add_mul, Nat.one_mul]
  have htot' : countOnesRange 0 m y + countOnesRange m (k * m) y = countOnesRange 0 ((k + 1) * m) v := by
    rw [← hsplit]; exact htot
  change k * countOnesRange 0 m y + countOnesRange 0 m y ≤ countOnesRange 0 ((k + 1) * m) v
  omega

/-! ### Section 5B: Pure-`Nat` Geometric Series & Balanced (`33/100`) / Asymmetric (`199/400`) Halver Existence -/

/-- Exact pure-`Nat` finite geometric sum identity `(q - p) * ∑_{i=0}^{n-1} p^{i+1} q^{n-1-i} + p^{n+1} = p * q^n`. -/
theorem geom_sum_nat (p q n : Nat) (hpq : p < q) :
    (q - p) * sumFin n (fun i => p ^ (i + 1) * q ^ (n - (i + 1))) + p ^ (n + 1) = p * q ^ n := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have hsplit : sumFin (n + 1) (fun i => p ^ (i + 1) * q ^ (n + 1 - (i + 1))) =
        q * sumFin n (fun i => p ^ (i + 1) * q ^ (n - (i + 1))) + p ^ (n + 1) := by
      simp only [sumFin, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      rw [← sumFin_mul_left]
      congr 1
      apply sumFin_congr
      intro i hi
      rw [show n + 1 - (i + 1) = (n - (i + 1)) + 1 by omega, Nat.pow_succ q]
      simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [hsplit, Nat.mul_add, Nat.mul_left_comm (q - p) q, Nat.pow_succ p (n + 1), Nat.pow_succ q n]
    have hqp : (q - p) * p ^ (n + 1) + p ^ (n + 1) * p = q * p ^ (n + 1) := by
      rw [Nat.mul_comm (p ^ (n + 1)) p, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
    calc q * ((q - p) * sumFin n (fun i => p ^ (i + 1) * q ^ (n - (i + 1)))) +
          (q - p) * p ^ (n + 1) + p ^ (n + 1) * p
        = q * ((q - p) * sumFin n (fun i => p ^ (i + 1) * q ^ (n - (i + 1)))) + q * p ^ (n + 1) := by omega
      _ = q * ((q - p) * sumFin n (fun i => p ^ (i + 1) * q ^ (n - (i + 1))) + p ^ (n + 1)) := (Nat.mul_add ..).symm
      _ = q * (p * q ^ n) := by rw [ih]
      _ = p * (q ^ n * q) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem pinskerTerm_le_pow {m d s t : Nat} (hd : 1 ≤ d) (hst : s ≤ t ∧ s + t ≤ m) :
    pinskerTerm m d s t * m ^ (d * s) ≤ choose m s * choose m t * t ^ (d * s) * (fact m) ^ (d - 1) := by
  have hpos : 0 < (choose m s) ^ (d - 1) := Nat.pow_pos (choose_pos (by omega))
  apply Nat.le_of_mul_le_mul_right _ hpos
  have hmul_ch : pinskerTerm m d s t * (choose m s) ^ (d - 1) =
      choose m t * (choose t s) ^ d * (fact m) ^ (d - 1) := by
    simp only [pinskerTerm, hst, and_self, ↓reduceIte]
    rw [Nat.mul_assoc, ← Nat.mul_pow, fallFact_eq_choose_mul_fact t s]
    have hf := choose_mul_fact_mul_fact (show s ≤ m by omega)
    have hfact : choose t s * fact s * fact (m - s) * choose m s = choose t s * fact m := by
      calc choose t s * fact s * fact (m - s) * choose m s
          = choose t s * (choose m s * fact s * fact (m - s)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = choose t s * fact m := by rw [hf]
    rw [hfact, Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_assoc (choose m t),
        show choose t s * (choose t s) ^ (d - 1) = (choose t s) ^ d by
          rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hd]]
  have hrat : (choose t s) ^ d * m ^ (d * s) ≤ (choose m s) ^ d * t ^ (d * s) := by
    have h1 := Nat.pow_le_pow_left (choose_ratio_le_pow m t s (by omega)) d
    simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm s d] using h1
  calc pinskerTerm m d s t * m ^ (d * s) * (choose m s) ^ (d - 1)
      = (pinskerTerm m d s t * (choose m s) ^ (d - 1)) * m ^ (d * s) := by simp [Nat.mul_right_comm]
    _ = choose m t * ((choose t s) ^ d * m ^ (d * s)) * (fact m) ^ (d - 1) := by
          rw [hmul_ch]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ choose m t * ((choose m s) ^ d * t ^ (d * s)) * (fact m) ^ (d - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrat)
    _ = choose m s * choose m t * t ^ (d * s) * (fact m) ^ (d - 1) * (choose m s) ^ (d - 1) := by
          rw [show (choose m s) ^ d = choose m s * (choose m s) ^ (d - 1) by
            rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hd]]
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- **Balanced 2-Sided `33/100` Chernoff-Pinsker Halver Existence (`2 * ∑ (33/100)^s < 66/67 < 1`):**
    Directly invokes `AlgebraicHalvers.exists_pinsker_halver_exact_nat` for any `m ≥ 1, d ≥ 1`. -/
theorem exists_balanced_ch_halver (m d : Nat) (hm : 0 < m) (hd : 1 ≤ d)
    (sBound : Nat → Nat → Nat)
    (hcond : ∀ s t, 1 ≤ s → s ≤ t → s + t ≤ m → sBound m (s + t) < s →
      100 ^ s * choose m s * choose m t * t ^ (d * s) ≤ 33 ^ s * m ^ (d * s)) :
    ∃ net : List (Nat × Nat), IsCertifiedHalver m d sBound net := by
  apply exists_pinsker_halver_exact_nat m d hm hd sBound
  unfold PinskerExactCond
  let F := (fact m) ^ (d - 1)
  have hFpos : 0 < F := Nat.pow_pos (fact_pos m)
  have hterm : ∀ s, 1 ≤ s → s ≤ m →
      100 ^ s * pinskerTerm m d s (maxBadT m (sBound m) s) ≤ 33 ^ s * F := by
    intro s hs hsm
    let t := maxBadT m (sBound m) s
    by_cases hst : s ≤ t ∧ s + t ≤ m
    · have hlt_k : ∃ k, 1 ≤ k ∧ k ≤ m ∧ sBound m k < s ∧ t = k - s := by
        have hrec : ∀ n, 1 ≤ maxBadTAux (sBound m) s n →
            ∃ k, 1 ≤ k ∧ k ≤ n ∧ sBound m k < s ∧ maxBadTAux (sBound m) s n = k - s := by
          intro n hn
          induction n with
          | zero => simp [maxBadTAux] at hn
          | succ n ihn =>
            simp only [maxBadTAux] at hn ⊢
            split at hn
            · rename_i hlt; exact ⟨n + 1, by omega, Nat.le_refl _, hlt, by simp [hlt]⟩
            · rename_i hlt; simp only [hlt, ↓reduceIte]; rcases ihn hn with ⟨k, h1, h2, h3, h4⟩
              exact ⟨k, h1, by omega, h3, h4⟩
        exact hrec m (by dsimp only [t, maxBadT] at hst; omega)
      rcases hlt_k with ⟨k, _, hkm, hsb, ht_eq⟩
      have hkst : s + t = k := by omega
      have hc := hcond s t hs hst.1 hst.2 (by rwa [hkst])
      have hp := pinskerTerm_le_pow hd hst
      apply Nat.le_of_mul_le_mul_right (c := m ^ (d * s)) _ (Nat.pow_pos hm)
      calc 100 ^ s * pinskerTerm m d s t * m ^ (d * s)
          = 100 ^ s * (pinskerTerm m d s t * m ^ (d * s)) := Nat.mul_assoc ..
        _ ≤ 100 ^ s * (choose m s * choose m t * t ^ (d * s) * F) := Nat.mul_le_mul_left _ hp
        _ = (100 ^ s * choose m s * choose m t * t ^ (d * s)) * F := by simp [Nat.mul_assoc]
        _ ≤ (33 ^ s * m ^ (d * s)) * F := Nat.mul_le_mul_right _ hc
        _ = 33 ^ s * F * m ^ (d * s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · change 100 ^ s * pinskerTerm m d s t ≤ 33 ^ s * F
      simp [pinskerTerm, hst]
  apply Nat.lt_of_mul_lt_mul_left (a := 100 ^ m)
  have hsum_le : 100 ^ m * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))) ≤
      sumFin m (fun i => 33 ^ (i + 1) * 100 ^ (m - (i + 1))) * F := by
    rw [← sumFin_mul_left, ← sumFin_mul_right]
    apply sumFin_le
    intro i hi
    have hpow : 100 ^ m = 100 ^ (m - (i + 1)) * 100 ^ (i + 1) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hi]
    rw [hpow, Nat.mul_assoc]
    calc 100 ^ (m - (i + 1)) * (100 ^ (i + 1) * pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1)))
        ≤ 100 ^ (m - (i + 1)) * (33 ^ (i + 1) * F) := Nat.mul_le_mul_left _ (hterm (i + 1) (by omega) hi)
      _ = 33 ^ (i + 1) * 100 ^ (m - (i + 1)) * F := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hgeom := geom_sum_nat 33 100 m (by omega)
  have hGlt : 2 * sumFin m (fun i => 33 ^ (i + 1) * 100 ^ (m - (i + 1))) < 100 ^ m := by
    have hppos : 0 < 33 ^ (m + 1) := Nat.pow_pos (by omega)
    omega
  calc 100 ^ m * (2 * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1))))
      = 2 * (100 ^ m * sumFin m (fun i => pinskerTerm m d (i + 1) (maxBadT m (sBound m) (i + 1)))) := by
          rw [Nat.mul_left_comm]
    _ ≤ 2 * (sumFin m (fun i => 33 ^ (i + 1) * 100 ^ (m - (i + 1))) * F) := Nat.mul_le_mul_left 2 hsum_le
    _ = (2 * sumFin m (fun i => 33 ^ (i + 1) * 100 ^ (m - (i + 1)))) * F := (Nat.mul_assoc ..).symm
    _ < 100 ^ m * F := Nat.mul_lt_mul_of_pos_right hGlt hFpos

/-! #### Finite Enumeration Helpers for Asymmetric 1-Sided `199/400` Halvers -/

private def allSubsets' : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (allSubsets' xs k).map (x :: ·) ++ allSubsets' xs (k + 1)

private def allTuples' {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | r + 1 => xs.flatMap fun x => (allTuples' xs r).map (x :: ·)

private def allFuncs' : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, m => (List.range m).flatMap fun y => (allFuncs' n m).map (y :: ·)

private def allBijs' : List Nat → List Nat → List (List (Nat × Nat))
  | [], _ => [[]]
  | x :: xs, cod => cod.flatMap fun y => (allBijs' xs (cod.erase y)).map ((x, y) :: ·)

private def bijLookup' : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, i => if a = i then b else bijLookup' rest i

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (List.mem_cons_self ..),
        ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem allSubsets'_length (xs : List Nat) (k : Nat) :
    (allSubsets' xs k).length = choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k with | zero => rfl | succ k => simp [allSubsets', ih k, ih (k + 1), choose]

private theorem allSubsets'_mem_sub {xs ys : List Nat} {k : Nat} (h : ys ∈ allSubsets' xs k) :
    ∀ x ∈ ys, x ∈ xs := by
  induction xs generalizing ys k with
  | nil => cases k with | zero => simp [allSubsets'] at h; subst h; intro _ hx; cases hx | succ _ => simp [allSubsets'] at h
  | cons a xs ih =>
    cases k with
    | zero => simp [allSubsets'] at h; subst h; intro _ hx; cases hx
    | succ k =>
      simp only [allSubsets', List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hys
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih hzs x hm)
      · intro x hx; exact List.mem_cons_of_mem _ (ih hys x hx)

private theorem allSubsets'_mem_len {xs ys : List Nat} {k : Nat} (h : ys ∈ allSubsets' xs k) :
    ys.length = k := by
  induction xs generalizing ys k with
  | nil => cases k with | zero => simp [allSubsets'] at h; subst h; rfl | succ _ => simp [allSubsets'] at h
  | cons a xs ih =>
    cases k with
    | zero => simp [allSubsets'] at h; subst h; rfl
    | succ k =>
      simp only [allSubsets', List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hys
      · simp [ih hzs]
      · exact ih hys

private theorem allSubsets'_nodup {xs ys : List Nat} {k : Nat} (hnd : xs.Nodup) (h : ys ∈ allSubsets' xs k) :
    ys.Nodup := by
  induction xs generalizing ys k with
  | nil => cases k with | zero => simp [allSubsets'] at h; subst h; exact List.nodup_nil | succ _ => simp [allSubsets'] at h
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    cases k with
    | zero => simp [allSubsets'] at h; subst h; exact List.nodup_nil
    | succ k =>
      simp only [allSubsets', List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | hys
      · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (allSubsets'_mem_sub hzs a hm), ih hnd.2 hzs⟩
      · exact ih hnd.2 hys

private theorem allSubsets'_complete (xs : List Nat) (hnd : xs.Nodup) (P : Nat → Bool) :
    ∃ ys ∈ allSubsets' xs (xs.filter P).length, ∀ x ∈ xs, (x ∈ ys ↔ P x = true) := by
  induction xs with
  | nil => exact ⟨[], List.mem_cons_self .., fun _ h => by cases h⟩
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨ys, hys, hiff⟩
    rw [List.filter_cons]
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ys, ?_, fun x hx => ?_⟩
      · cases hlen : (xs.filter P).length
        · rw [hlen] at hys; simp only [allSubsets'] at hys ⊢; exact hys
        · rw [hlen] at hys; exact List.mem_append_right _ hys
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨fun hm => absurd (allSubsets'_mem_sub hys x hm) hnd.1, fun h => by rw [hPa] at h; cases h⟩
        · exact hiff x hm
    · simp only [↓reduceIte, List.length_cons, allSubsets']
      refine ⟨a :: ys, List.mem_append_left _ (List.mem_map.mpr ⟨ys, hys, rfl⟩), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · simp [hPa]
      · simp only [List.mem_cons, hiff x hm]
        exact ⟨fun h => h.elim (fun e => absurd (e ▸ hm) hnd.1) id, Or.inr⟩

private theorem allTuples'_length {α : Type} (xs : List α) (r : Nat) :
    (allTuples' xs r).length = xs.length ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [allTuples']
    rw [length_flatMap_const xs _ (xs.length ^ r) fun _ _ => by rw [List.length_map, ih],
        Nat.pow_succ, Nat.mul_comm]

private theorem allTuples'_mem {α : Type} {xs : List α} {r : Nat} {t : List α}
    (h : t ∈ allTuples' xs r) : t.length = r ∧ ∀ x ∈ t, x ∈ xs := by
  induction r generalizing t with
  | zero => simp [allTuples'] at h; subst h; simp
  | succ r ih =>
    simp only [allTuples', List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨x, hx, rest, hrest, rfl⟩
    have ⟨hl, hm⟩ := ih hrest
    exact ⟨by simp [hl], fun y hy => (List.mem_cons.mp hy).elim (· ▸ hx) (hm y)⟩

private theorem allTuples'_filter_all {α : Type} (xs : List α) (r : Nat) (p : α → Bool) :
    ((allTuples' xs r).filter fun t => t.all p).length = (xs.filter p).length ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [allTuples', List.filter_flatMap]
    have haux : ∀ (ys : List α),
        (ys.flatMap fun x => List.filter (fun t => List.all t p)
          (List.map (fun rest => x :: rest) (allTuples' xs r))).length =
        (ys.filter p).length * (xs.filter p).length ^ r := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.length_append, List.filter_cons, ihy]
        rw [List.filter_map, List.length_map]
        cases hpy : p y
        · simp only [Function.comp_def, List.all_cons, hpy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [show (List.filter (fun _ => false) (allTuples' xs r)).length = 0 by simp, Nat.zero_add]
        · simp only [Function.comp_def, List.all_cons, hpy, Bool.true_and, ↓reduceIte, List.length_cons, ih, Nat.succ_mul]
          exact Nat.add_comm _ _
    rw [haux xs, Nat.pow_succ, Nat.mul_comm]

private theorem filter_any_le_sum' {α β : Type} (xs : List α) (ys : List β) (bad : α → β → Bool) :
    (xs.filter fun x => ys.any fun y => bad x y).length ≤
      (ys.map fun y => (xs.filter fun x => bad x y).length).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    have hor : ∀ (l : List α) (p q : α → Bool),
        (l.filter fun x => p x || q x).length ≤ (l.filter p).length + (l.filter q).length := by
      intro l p q
      induction l with
      | nil => exact Nat.le_refl 0
      | cons a l ihl => simp only [List.filter_cons]; cases p a <;> cases q a <;> simp <;> omega
    exact Nat.le_trans (hor xs (fun x => bad x y) (fun x => ys.any fun y' => bad x y'))
      (Nat.add_le_add_left ih _)

private theorem sum_map_le_const' {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem exists_of_filter_lt' {α : Type} {xs : List α} {bad : α → Bool}
    (h : (xs.filter bad).length < xs.length) : ∃ x ∈ xs, bad x = false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons] at h
    cases hx : bad x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · simp only [hx, ↓reduceIte, List.length_cons] at h
      rcases ih (by omega) with ⟨y, hy, hby⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hby⟩

private theorem filter_range_length' (m : Nat) (P : Nat → Bool) :
    (List.filter P (List.range m)).length = sumFin m (fun i => if P i then 1 else 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append, ih, sumFin]
    cases P m <;> simp

private theorem nodup_erase' {a : Nat} {xs : List Nat} (h : xs.Nodup) : (xs.erase a).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    rw [List.erase_cons]
    cases hbeq : (x == a)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩
    · simp only [↓reduceIte]; exact h.2

private theorem nodup_not_mem_erase' {a : Nat} {l : List Nat} (hnd : l.Nodup) : a ∈ l → a ∉ l.erase a := by
  induction l with
  | nil => intro h; cases h
  | cons z zs ih =>
    simp only [List.nodup_cons] at hnd
    intro hm
    rw [List.erase_cons]
    by_cases hza : z = a
    · subst hza; simpa using hnd.1
    · simp only [beq_eq_false_iff_ne.mpr hza, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hza, ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hza))⟩

private theorem length_erase_of_mem' {a : Nat} {xs : List Nat} (hm : a ∈ xs) :
    (xs.erase a).length + 1 = xs.length := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; rw [beq_self_eq_true]; simp only [↓reduceIte, List.length_cons]
    · simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact absurd rfl hxa
      · have := ih hmem; omega

private theorem filter_erase_len' {a : Nat} {xs : List Nat} (hnd : xs.Nodup) (hm : a ∈ xs) (P : Nat → Bool) :
    ((xs.erase a).filter P).length + (if P a then 1 else 0) = (xs.filter P).length := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rw [List.erase_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa; rw [beq_self_eq_true]; simp only [↓reduceIte]; cases P x <;> simp
    · simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact absurd rfl hxa
      · have := ih hnd.2 hmem
        cases P x <;> simp <;> omega

private theorem filter_range_mem_len' {m : Nat} {ys : List Nat}
    (hnd : ys.Nodup) (hsub : ∀ x ∈ ys, x < m) :
    (List.filter (fun x => ys.contains x) (List.range m)).length = ys.length := by
  have haux : ∀ (xs : List Nat), xs.Nodup → (∀ y ∈ ys, y ∈ xs) →
      (xs.filter fun x => ys.contains x).length = ys.length := by
    induction ys with
    | nil => intro xs _ _; simp
    | cons y ys ih =>
      intro xs hxs hinc
      simp only [List.nodup_cons] at hnd
      have hyx : y ∈ xs := hinc y (List.mem_cons_self ..)
      have hfe := filter_erase_len' hxs hyx (fun x => (y :: ys).contains x)
      have hsame : (xs.erase y).filter (fun x => (y :: ys).contains x) =
          (xs.erase y).filter (fun x => ys.contains x) := by
        apply List.filter_congr
        intro x hx
        have hxy : x ≠ y := fun h => nodup_not_mem_erase' hxs hyx (h ▸ hx)
        rw [List.contains_cons, beq_eq_false_iff_ne.mpr hxy, Bool.false_or]
      have hinc' : ∀ z ∈ ys, z ∈ xs.erase y := fun z hz =>
        (List.mem_erase_of_ne (fun e => by rw [e] at hz; exact hnd.1 hz)).mpr (hinc z (List.mem_cons_of_mem _ hz))
      rw [hsame, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) (xs.erase y) (nodup_erase' hxs) hinc'] at hfe
      simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte, List.length_cons] at hfe ⊢
      exact hfe.symm
  exact haux (List.range m) List.nodup_range fun y hy => List.mem_range.mpr (hsub y hy)

private theorem filter_sub_len_eq' {ls xs : List Nat} (hls : ls.Nodup) (hxs : xs.Nodup) (P : Nat → Bool)
    (hinc : ∀ x ∈ ls, x ∈ xs) (hback : ∀ x ∈ xs, P x = true → x ∈ ls) :
    (ls.filter P).length = (xs.filter P).length := by
  induction ls generalizing xs with
  | nil =>
    symm; apply List.eq_nil_iff_length_eq_zero.mp
    exact List.filter_eq_nil_iff.mpr fun x hx hPx => absurd (hback x hx hPx) (by simp)
  | cons a rest ihr =>
    simp only [List.nodup_cons] at hls
    have hax : a ∈ xs := hinc a (List.mem_cons_self ..)
    have hfe := filter_erase_len' hxs hax P
    rw [List.filter_cons]
    have hrec := ihr hls.2 (nodup_erase' hxs)
      (fun z hz => (List.mem_erase_of_ne (fun e => by rw [e] at hz; exact hls.1 hz)).mpr (hinc z (List.mem_cons_of_mem _ hz)))
      (fun z hz hPz => by
        have hza : z ≠ a := fun e => by rw [e] at hz; exact nodup_not_mem_erase' hxs hax hz
        exact (List.mem_cons.mp (hback z (List.mem_of_mem_erase hz) hPz)).resolve_left hza)
    by_cases hPa : P a = true <;> simp [hPa] at hfe ⊢ <;> omega

private theorem allFuncs'_length (n m : Nat) : (allFuncs' n m).length = m ^ n := by
  induction n with
  | zero => simp [allFuncs']
  | succ n ih =>
    simp only [allFuncs']
    rw [length_flatMap_const (List.range m) _ (m ^ n) fun _ _ => by rw [List.length_map, ih],
        List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem allFuncs'_mem {n m : Nat} {f : List Nat} (h : f ∈ allFuncs' n m) :
    f.length = n ∧ ∀ y ∈ f, y < m := by
  induction n generalizing f with
  | zero => simp [allFuncs'] at h; subst h; simp
  | succ n ih =>
    simp only [allFuncs', List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨y, hy, rest, hr, rfl⟩
    have ⟨hl, hm⟩ := ih hr
    exact ⟨by simp [hl], fun z hz => (List.mem_cons.mp hz).elim (· ▸ hy) (hm z)⟩

private def funcMapsInto (S T : Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | off, y :: rest => (!S off || T y) && funcMapsInto S T (off + 1) rest

private theorem funcMapsInto_true_iff (S T : Nat → Bool) (off : Nat) (f : List Nat) :
    funcMapsInto S T off f = true ↔ ∀ i, (hi : i < f.length) → S (off + i) = true → T (f[i]'hi) = true := by
  induction f generalizing off with
  | nil => simp [funcMapsInto]
  | cons y rest ih =>
    simp only [funcMapsInto, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi hSi
      cases i with
      | zero =>
        simp only [Nat.add_zero] at hSi
        rcases h0 with hf | ht
        · rw [hf] at hSi; cases hSi
        · exact ht
      | succ j =>
        exact hrest j (by simp at hi; omega) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hSi)
    · intro hall
      refine ⟨?_, fun j hj hSj => ?_⟩
      · cases hS0 : S off
        · exact Or.inl rfl
        · exact Or.inr (hall 0 (by simp) (by simpa using hS0))
      · exact hall (j + 1) (by simp; omega) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hSj)

private theorem allFuncs'_count_mapsInto (n m off : Nat) (S T : Nat → Bool) :
    ((allFuncs' n m).filter (funcMapsInto S T off)).length =
      (sumFin m (fun y => if T y then 1 else 0)) ^ (sumFin n (fun i => if S (off + i) then 1 else 0)) *
        m ^ (n - sumFin n (fun i => if S (off + i) then 1 else 0)) := by
  induction n generalizing off with
  | zero => simp [allFuncs', funcMapsInto, sumFin]; rfl
  | succ n ih =>
    let t := sumFin m (fun y => if T y then 1 else 0)
    let sRest := sumFin n (fun i => if S (off + 1 + i) then 1 else 0)
    have hsum_split : sumFin (n + 1) (fun i => if S (off + i) then 1 else 0) =
        (if S off then 1 else 0) + sRest := by
      have hsp := sumFin_split 1 n (fun i => if S (off + i) then 1 else 0)
      rw [Nat.add_comm 1 n] at hsp
      simpa [sRest, sumFin, Nat.add_assoc] using hsp
    have hsRest_le : sRest ≤ n := sumFin_indicator_le n _
    simp only [allFuncs', List.filter_flatMap]
    have hflat : ∀ (ys : List Nat),
        (ys.flatMap fun y => (List.map (y :: ·) (allFuncs' n m)).filter (funcMapsInto S T off)).length =
        (ys.map fun y =>
          if (!S off || T y) then ((allFuncs' n m).filter (funcMapsInto S T (off + 1))).length else 0).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ihy]
        congr 1
        rw [List.filter_map, List.length_map]
        have hcomp : funcMapsInto S T off ∘ (y :: ·) = fun rest => (!S off || T y) && funcMapsInto S T (off + 1) rest := rfl
        rw [hcomp]
        cases hcond : (!S off || T y)
        · simp
        · simp [Bool.true_and]
    rw [hflat (List.range m), ih (off + 1)]
    have hmap_sum : ∀ (ys : List Nat) (p : Nat → Bool) (c : Nat),
        (ys.map fun y => if p y then c else 0).sum = (ys.filter p).length * c := by
      intro ys p c
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p y <;> simp [ihy, Nat.succ_mul, Nat.add_comm]
    rw [hmap_sum (List.range m) (fun y => !S off || T y), filter_range_length', hsum_split]
    cases hS : S off
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true, Nat.zero_add,
        sumFin_const, Nat.mul_one, show n + 1 - sRest = (n - sRest) + 1 by omega, Nat.pow_succ]
      simp [t, sRest, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · simp only [Bool.not_true, Bool.false_or, ↓reduceIte, show n + 1 - (1 + sRest) = n - sRest by omega,
        Nat.pow_add, Nat.pow_one]
      simp [t, sRest, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem allBijs'_length (dom cod : List Nat) (hd : dom.Nodup) (hc : cod.Nodup)
    (hlen : dom.length = cod.length) : (allBijs' dom cod).length = fact dom.length := by
  induction dom generalizing cod with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.nodup_cons] at hd
    simp only [allBijs']
    rw [length_flatMap_const cod _ (fact xs.length) fun y hy => by
      rw [List.length_map, ih (cod.erase y) hd.2 (nodup_erase' hc) (by have := length_erase_of_mem' hy; simp at hlen; omega)]]
    rw [← hlen, List.length_cons, fact]

private theorem allBijs'_count_mapsInto (dom cod : List Nat) (hd : dom.Nodup) (hc : cod.Nodup)
    (hlen : dom.length = cod.length) (S T : Nat → Bool) :
    ((allBijs' dom cod).filter fun b => b.all fun p => !S p.1 || T p.2).length =
      fallFact (cod.filter T).length (dom.filter S).length *
        fact (dom.length - (dom.filter S).length) := by
  induction dom generalizing cod with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.nodup_cons] at hd
    simp only [allBijs', List.filter_flatMap]
    have hsum : ∀ (ys : List Nat), (ys.flatMap fun y =>
        ((allBijs' xs (cod.erase y)).filter (fun b => (!S x || T y) && b.all fun p => !S p.1 || T p.2)).map ((x, y) :: ·)).length =
        (ys.map fun y =>
          if (!S x || T y) then
            ((allBijs' xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length
          else 0).sum := by
      intro ys; induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons, ihy]
        congr 1; cases (!S x || T y) <;> simp
    have hfmap : (cod.flatMap fun y =>
        List.filter (fun b => List.all b fun p => !S p.1 || T p.2)
          (List.map (fun t => (x, y) :: t) (allBijs' xs (cod.erase y)))).length =
        (cod.map fun y =>
          if (!S x || T y) then
            ((allBijs' xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length
          else 0).sum := by
      simpa [List.filter_map, Function.comp_def, List.all_cons] using hsum cod
    rw [hfmap]
    let s := (xs.filter S).length
    let t := (cod.filter T).length
    have hsplit_sum : ∀ (ys : List Nat) (vT vF : Nat),
        (∀ y ∈ ys, T y = true → (if (!S x || T y) then
          ((allBijs' xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length else 0) = vT) →
        (∀ y ∈ ys, T y = false → (if (!S x || T y) then
          ((allBijs' xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length else 0) = vF) →
        (ys.map fun y =>
          if (!S x || T y) then
            ((allBijs' xs (cod.erase y)).filter fun b => b.all fun p => !S p.1 || T p.2).length
          else 0).sum =
        (ys.filter T).length * vT + (ys.length - (ys.filter T).length) * vF := by
      intro ys vT vF hT hF
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        have hlen_f : (ys.filter T).length ≤ ys.length := List.length_filter_le T ys
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        have hrec := ihy (fun z hz => hT z (List.mem_cons_of_mem _ hz)) (fun z hz => hF z (List.mem_cons_of_mem _ hz))
        cases hTy : T y with
        | false =>
          have hfy := hF y (List.mem_cons_self ..) hTy
          rw [hTy] at hfy; rw [hfy, hrec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show ys.length + 1 - (ys.filter T).length = (ys.length - (ys.filter T).length) + 1 by omega, Nat.succ_mul]
          omega
        | true =>
          have hty := hT y (List.mem_cons_self ..) hTy
          rw [hTy] at hty; rw [hty, hrec]
          simp only [↓reduceIte, List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.succ_mul]
          omega
    cases hSx : S x
    · have hsp := hsplit_sum cod (fallFact (t - 1) s * fact (xs.length - s)) (fallFact t s * fact (xs.length - s))
      rw [hSx] at hsp; rw [hsp]
      · simp only [List.filter_cons, hSx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [← hlen, List.length_cons, show xs.length + 1 - s = (xs.length - s) + 1 by
              have := List.length_filter_le S xs; omega,
            fact, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
        have hfp : t * fallFact (t - 1) s + (xs.length + 1 - t) * fallFact t s = (xs.length + 1 - s) * fallFact t s := by
          have hts : s ≤ xs.length := List.length_filter_le S xs
          have htc : t ≤ xs.length + 1 := by have := List.length_filter_le T cod; simp only [List.length_cons] at hlen; omega
          by_cases ht0 : t = 0
          · rw [ht0]; cases s with | zero => simp [fallFact] | succ _ => simp [fallFact]
          · by_cases hst : s ≤ t
            · have hff2 : t * fallFact (t - 1) s = (t - s) * fallFact t s := by
                have h1' := fallFact_step_right t s
                have h2' : fallFact t (s + 1) = t * fallFact (t - 1) s := by
                  rcases Nat.exists_eq_succ_of_ne_zero ht0 with ⟨t', ht'⟩
                  rw [ht']; rfl
                rw [← h2', h1', Nat.mul_comm]
              rw [hff2, ← Nat.add_mul]
              congr 1; omega
            · have hff_zero : ∀ a b, a < b → fallFact a b = 0 := by
                intro a b
                induction b generalizing a with
                | zero => intro h; omega
                | succ b ihb =>
                  intro h
                  cases a with
                  | zero => simp [fallFact]
                  | succ a' => simp [fallFact, ihb a' (by omega)]
              have hz1 : fallFact t s = 0 := hff_zero t s (by omega)
              have hz2 : fallFact (t - 1) s = 0 := hff_zero (t - 1) s (by omega)
              simp [hz1, hz2]
        rw [hfp, show xs.length + 1 - s = (xs.length - s) + 1 by have := List.length_filter_le S xs; omega]
        simp [Nat.mul_left_comm, Nat.mul_comm]; rfl
      · intro y hy hTy
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        rw [ih (cod.erase y) hd.2 (nodup_erase' hc) (by have := length_erase_of_mem' hy; simp at hlen; omega)]
        have hfe := filter_erase_len' hc hy T; simp only [hTy, ↓reduceIte] at hfe
        have : (List.filter T (cod.erase y)).length = t - 1 := by dsimp only [t]; omega
        rw [this]
      · intro y hy hTy
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        rw [ih (cod.erase y) hd.2 (nodup_erase' hc) (by have := length_erase_of_mem' hy; simp at hlen; omega)]
        have hfe := filter_erase_len' hc hy T; simp only [hTy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfe
        rw [hfe]
    · have hsp := hsplit_sum cod (fallFact (t - 1) s * fact (xs.length - s)) 0
      rw [hSx] at hsp; rw [hsp]
      · simp only [List.filter_cons, hSx, ↓reduceIte, List.length_cons, Nat.succ_sub_succ_eq_sub,
          Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]; rfl
      · intro y hy hTy
        simp only [hTy, Bool.or_true, ↓reduceIte]
        rw [ih (cod.erase y) hd.2 (nodup_erase' hc) (by have := length_erase_of_mem' hy; simp at hlen; omega)]
        have hfe := filter_erase_len' hc hy T; simp only [hTy, ↓reduceIte] at hfe
        have : (List.filter T (cod.erase y)).length = t - 1 := by dsimp only [t]; omega
        rw [this]
      · intro y _ hTy; simp [hTy]

private theorem allBijs'_perm (dom cod : List Nat) (hd : dom.Nodup) (hc : cod.Nodup)
    (hlen : dom.length = cod.length) {b : List (Nat × Nat)} (hb : b ∈ allBijs' dom cod) :
    (∀ i ∈ dom, (i, bijLookup' b i) ∈ b ∧ bijLookup' b i ∈ cod) ∧
    (∀ p ∈ b, p.1 ∈ dom ∧ p.2 ∈ cod ∧ bijLookup' b p.1 = p.2) ∧
    (∀ i j, i ∈ dom → j ∈ dom → bijLookup' b i = bijLookup' b j → i = j) := by
  induction dom generalizing cod b with
  | nil =>
    simp [allBijs'] at hb; subst hb
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h _ _ => nomatch h)⟩
  | cons x xs ih =>
    simp only [List.nodup_cons] at hd
    simp only [allBijs', List.mem_flatMap, List.mem_map] at hb
    rcases hb with ⟨y, hy, rest, hrest, rfl⟩
    have ⟨h1, h2, h3⟩ := ih (cod.erase y) hd.2 (nodup_erase' hc)
      (by have := length_erase_of_mem' hy; simp at hlen; omega) hrest
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact ⟨by simp [bijLookup'], by simpa [bijLookup'] using hy⟩
      · have hne : x ≠ i := fun e => hd.1 (e ▸ hmem)
        have ⟨hm1, hm2⟩ := h1 i hmem
        exact ⟨List.mem_cons_of_mem _ (by simpa [bijLookup', hne] using hm1),
          by simpa [bijLookup', hne] using List.mem_of_mem_erase hm2⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨List.mem_cons_self .., hy, by simp [bijLookup']⟩
      · have ⟨hm1, hm2, hm3⟩ := h2 p hmem
        have hne : x ≠ p.1 := fun e => hd.1 (e ▸ hm1)
        exact ⟨List.mem_cons_of_mem _ hm1, List.mem_of_mem_erase hm2, by simpa [bijLookup', hne] using hm3⟩
    · intro i j hi hj heq
      rcases List.mem_cons.mp hi with rfl | him <;> rcases List.mem_cons.mp hj with rfl | hjm
      · rfl
      · have hne : i ≠ j := fun e => hd.1 (e ▸ hjm)
        simp only [bijLookup', ↓reduceIte, hne] at heq
        exact absurd (heq ▸ (h1 j hjm).2) (nodup_not_mem_erase' hc hy)
      · have hne : j ≠ i := fun e => hd.1 (e ▸ him)
        simp only [bijLookup', ↓reduceIte, hne] at heq
        exact absurd (heq.symm ▸ (h1 i him).2) (nodup_not_mem_erase' hc hy)
      · have hni : x ≠ i := fun e => hd.1 (e ▸ him)
        have hnj : x ≠ j := fun e => hd.1 (e ▸ hjm)
        simp only [bijLookup', hni, hnj, ↓reduceIte] at heq
        exact h3 i j him hjm heq

private def maxBadT1SAux (sb : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if sb (k + 1) < s then (k + 1) - s else maxBadT1SAux sb s k

private theorem maxBadT1SAux_spec (sb : Nat → Nat) (s : Nat) :
    ∀ n, maxBadT1SAux sb s n ≤ n - s ∧
      ∀ k, 1 ≤ k → k ≤ n → sb k < s → k - s ≤ maxBadT1SAux sb s n := by
  intro n
  induction n with
  | zero => exact ⟨by simp [maxBadT1SAux], fun _ h1 h2 => by omega⟩
  | succ n ih =>
    simp only [maxBadT1SAux]
    split
    · exact ⟨Nat.le_refl _, fun k _ hk _ => by omega⟩
    · refine ⟨by omega, fun k h1 hk hlt => ?_⟩
      by_cases hkn : k = n + 1
      · subst hkn; contradiction
      · exact ih.2 k h1 (by omega) hlt

private theorem maxBadT1SAux_witness (sb : Nat → Nat) (s : Nat) :
    ∀ n, 1 ≤ maxBadT1SAux sb s n →
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ sb k < s ∧ maxBadT1SAux sb s n = k - s := by
  intro n hn
  induction n with
  | zero => simp [maxBadT1SAux] at hn
  | succ n ih =>
    simp only [maxBadT1SAux] at hn ⊢
    split at hn
    · rename_i hlt; exact ⟨n + 1, by omega, Nat.le_refl _, hlt, by simp [hlt]⟩
    · rename_i hlt; simp only [hlt, ↓reduceIte]
      rcases ih hn with ⟨k, h1, h2, h3, h4⟩
      exact ⟨k, h1, by omega, h3, h4⟩

private theorem exists_superset_weight' {m t : Nat} (ht : t ≤ m) (T0 : Nat → Bool)
    (hle : sumFin m (fun j => if T0 j then 1 else 0) ≤ t) :
    ∃ T : Nat → Bool, sumFin m (fun j => if T j then 1 else 0) = t ∧
      ∀ j, j < m → T0 j = true → T j = true := by
  have haux : ∀ k, ∀ T0 : Nat → Bool,
      sumFin m (fun j => if T0 j then 1 else 0) + k = t →
      ∃ T : Nat → Bool, sumFin m (fun j => if T j then 1 else 0) = t ∧
        ∀ j, j < m → T0 j = true → T j = true := by
    intro k
    induction k with
    | zero => intro T0 heq; exact ⟨T0, by omega, fun _ _ h => h⟩
    | succ k ih =>
      intro T0 heq
      have hlt : sumFin m (fun j => if T0 j then 1 else 0) < m := by omega
      rcases exists_of_sumFin_indicator_lt hlt with ⟨j0, hj0, hT0j⟩
      let T1 : Nat → Bool := fun j => if j = j0 then true else T0 j
      have hupd := sumFin_update hj0 1 (fun j => if T0 j then 1 else 0)
      have hsame : sumFin m (fun j => if T1 j then 1 else 0) =
          sumFin m (fun j => if j = j0 then 1 else if T0 j then 1 else 0) :=
        sumFin_congr fun j _ => by by_cases h : j = j0 <;> simp [T1, h]
      rw [hT0j] at hupd
      have hT1cnt : sumFin m (fun j => if T1 j then 1 else 0) + k = t := by
        rw [hsame]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd; omega
      rcases ih T1 hT1cnt with ⟨T, hTcnt, hTsub⟩
      exact ⟨T, hTcnt, fun j hj h0 => hTsub j hj (by by_cases h : j = j0 <;> simp [T1, h, h0])⟩
  exact haux (t - sumFin m (fun j => if T0 j then 1 else 0)) T0 (by omega)

/-- **Asymmetric 1-Sided `199/400` Halver Existence, Case 1 (`nL = q * nR`, `q ≥ 1`, any `d ≥ 1`):**
    Layer `0` is the deterministic `q`-to-`1` map `i ↦ i / q` (guaranteeing Hall bound `s ≤ q * |Γ(S)|`
    and preimage size `q * t`), followed by `d - 1` uniform random functions `[0, nL) → [0, nR)`. -/
theorem exists_asym_1s_halver_ge (q nR d : Nat) (hq : 1 ≤ q) (hnR : 0 < nR) (hd : 1 ≤ d)
    (sBound : Nat → Nat)
    (hmono : ∀ k1 k2, k1 ≤ k2 → sBound k1 ≤ sBound k2)
    (hcond : ∀ s t, 1 ≤ s → s ≤ q * nR → t ≤ nR → s ≤ q * t → sBound (s + t) < s →
      400 ^ s * choose (q * nR) s * choose nR t * t ^ (d * s) ≤ 199 ^ s * nR ^ (d * s)) :
    ∃ net : List (Nat × Nat), IsAsym1SHalver (q * nR) nR d sBound net := by
  let nL := q * nR
  have hnL_pos : 0 < nL := Nat.mul_pos hq hnR
  let r := d - 1
  let funcs := allFuncs' nL nR
  let tups := allTuples' funcs r
  let rngR := List.range nR
  have htups_len : tups.length = (nR ^ nL) ^ r := by
    rw [allTuples'_length, allFuncs'_length]
  let capT (s : Nat) : Nat := maxBadT1SAux sBound s (s + nR)
  let preList (ts : List Nat) : List Nat := ts.flatMap fun j => (List.range q).map fun u => q * j + u
  let pairLists (s : Nat) : List (List Nat × List Nat) :=
    let t := capT s
    if s ≤ q * t ∧ 1 ≤ t then
      (allSubsets' rngR t).flatMap fun ts => (allSubsets' (preList ts) s).map fun ss => (ss, ts)
    else []
  let allPairs : List (List Nat × List Nat) :=
    (List.range nL).flatMap fun i => pairLists (i + 1)
  let badTup (tup : List (List Nat)) (pr : List Nat × List Nat) : Bool :=
    tup.all fun f => funcMapsInto (fun i => pr.1.contains i) (fun j => pr.2.contains j) 0 f
  let isBad (tup : List (List Nat)) : Bool := allPairs.any (badTup tup)
  have hpre_len : ∀ ts : List Nat, (preList ts).length = q * ts.length := by
    intro ts
    rw [length_flatMap_const ts _ q fun _ _ => by simp, Nat.mul_comm]
  have hpre_sub : ∀ ts : List Nat, (∀ j ∈ ts, j < nR) → ∀ x ∈ preList ts, x < nL := by
    intro ts hts x hx
    simp only [preList, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨j, hj, u, hu, rfl⟩
    have hjlt := hts j hj
    have hle : q * (j + 1) ≤ q * nR := Nat.mul_le_mul_left q hjlt
    rw [Nat.mul_succ] at hle; omega
  have hpre_nd : ∀ ts : List Nat, ts.Nodup → (preList ts).Nodup := by
    intro ts hnd
    induction ts with
    | nil => exact List.nodup_nil
    | cons j rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [preList, List.flatMap_cons]
      apply List.nodup_append.mpr
      have hnd_map : ((List.range q).map fun u => q * j + u).Nodup := by
        have haux : ∀ (l : List Nat), l.Nodup → (l.map fun u => q * j + u).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a rs ihr =>
            intro h; simp only [List.nodup_cons, List.map_cons, List.mem_map] at h ⊢
            exact ⟨fun ⟨b, hb, heq⟩ => h.1 ((show a = b by omega) ▸ hb), ihr h.2⟩
        exact haux (List.range q) List.nodup_range
      refine ⟨hnd_map, ih hnd.2, ?_⟩
      intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map, List.mem_range, List.mem_flatMap] at hx hy
      rcases hx with ⟨u1, hu1, rfl⟩
      rcases hy with ⟨j2, hj2, u2, hu2, heq⟩
      have hjeq : j = j2 := by
        have d1 : (q * j + u1) / q = j := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu1, Nat.zero_add]
        have d2 : (q * j2 + u2) / q = j2 := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu2, Nat.zero_add]
        rw [← d1, ← d2, heq]
      exact hnd.1 (hjeq ▸ hj2)
  have hpre_mem : ∀ (ts : List Nat) (x : Nat), x ∈ preList ts ↔ x / q ∈ ts := by
    intro ts x
    simp only [preList, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, u, hu, rfl⟩
      have : (q * j + u) / q = j := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu, Nat.zero_add]
      rwa [this]
    · intro hdiv
      refine ⟨x / q, hdiv, x % q, Nat.mod_lt x hq, Nat.div_add_mod x q⟩
  have hlevel_bound : ∀ s, 1 ≤ s → s ≤ nL →
      400 ^ s * ((pairLists s).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum ≤
        199 ^ s * tups.length := by
    intro s hs hsnL
    let t := capT s
    simp only [pairLists]
    by_cases hst : s ≤ q * t ∧ 1 ≤ t
    · simp only [t, hst, and_self, ↓reduceIte]
      have hplen : ((allSubsets' rngR t).flatMap fun ts => (allSubsets' (preList ts) s).map fun ss => (ss, ts)).length =
          choose nR t * choose (q * t) s := by
        rw [length_flatMap_const _ _ (choose (q * t) s) fun ts hts => by
              rw [List.length_map, allSubsets'_length, hpre_len, allSubsets'_mem_len hts],
            allSubsets'_length, List.length_range]
      have hsum_le := sum_map_le_const' ((allSubsets' rngR t).flatMap fun ts => (allSubsets' (preList ts) s).map fun ss => (ss, ts))
        (fun pr => (tups.filter fun tup => badTup tup pr).length)
        ((t ^ s * nR ^ (nL - s)) ^ r) fun pr hpr => by
        simp only [List.mem_flatMap, List.mem_map] at hpr
        rcases hpr with ⟨ts, hts, ss, hss, rfl⟩
        have hts_nd : ts.Nodup := allSubsets'_nodup List.nodup_range hts
        have hts_sub : ∀ j ∈ ts, j < nR := fun j hj => List.mem_range.mp (allSubsets'_mem_sub hts j hj)
        have hss_nd : ss.Nodup := allSubsets'_nodup (hpre_nd ts hts_nd) hss
        have hss_sub : ∀ x ∈ ss, x < nL := fun x hx => hpre_sub ts hts_sub x (allSubsets'_mem_sub hss x hx)
        have hts_cnt : sumFin nR (fun j => if ts.contains j then 1 else 0) = t := by
          rw [← filter_range_length', filter_range_mem_len' hts_nd hts_sub, allSubsets'_mem_len hts]
        have hss_cnt : sumFin nL (fun i => if ss.contains (0 + i) then 1 else 0) = s := by
          have hc : sumFin nL (fun i => if ss.contains (0 + i) then 1 else 0) =
              sumFin nL (fun i => if ss.contains i then 1 else 0) := sumFin_congr fun i _ => by simp
          rw [hc, ← filter_range_length', filter_range_mem_len' hss_nd hss_sub, allSubsets'_mem_len hss]
        simp only [badTup, tups, allTuples'_filter_all, funcs]
        rw [allFuncs'_count_mapsInto nL nR 0, hts_cnt, hss_cnt]
        exact Nat.le_refl _
      rw [hplen] at hsum_le
      have ht_le_nR : t ≤ nR := by
        have hsp := (maxBadT1SAux_spec sBound s (s + nR)).1; dsimp only [t, capT]; omega
      rcases maxBadT1SAux_witness sBound s (s + nR) hst.2 with ⟨k, _, _, hsb, hmax_eq⟩
      have hkst : s + t = k := by dsimp only [t, capT] at hst ⊢; rw [hmax_eq] at hst ⊢; omega
      have hcond_s := hcond s t hs hsnL ht_le_nR hst.1 (by rwa [hkst])
      have hrat : choose (q * t) s * nR ^ s ≤ choose nL s * t ^ s := by
        have h1 := choose_ratio_le_pow nL (q * t) s (Nat.mul_le_mul_left q ht_le_nR)
        apply Nat.le_of_mul_le_mul_right (c := q ^ s) _ (Nat.pow_pos hq)
        calc choose (q * t) s * nR ^ s * q ^ s
            = choose (q * t) s * (q * nR) ^ s := by rw [Nat.mul_assoc, Nat.mul_comm (nR ^ s), ← Nat.mul_pow]
          _ ≤ choose nL s * (q * t) ^ s := h1
          _ = choose nL s * t ^ s * q ^ s := by rw [Nat.mul_pow]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [htups_len]
      apply Nat.le_of_mul_le_mul_right (c := nR ^ (d * s)) _ (Nat.pow_pos hnR)
      have hpow_d : nR ^ (d * s) = nR ^ s * nR ^ (r * s) := by
        rw [← Nat.pow_add, show s + r * s = d * s by rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]]
      have hpow_t : t ^ (d * s) = t ^ s * t ^ (r * s) := by
        rw [← Nat.pow_add, show s + r * s = d * s by rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]]
      have hpow_tups : (nR ^ (nL - s)) ^ r * nR ^ (r * s) = (nR ^ nL) ^ r := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm r s, ← Nat.add_mul, Nat.sub_add_cancel hsnL]
      calc 400 ^ s * (((allSubsets' rngR t).flatMap fun ts => (allSubsets' (preList ts) s).map fun ss => (ss, ts)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum * nR ^ (d * s)
          ≤ 400 ^ s * (choose nR t * choose (q * t) s * (t ^ s * nR ^ (nL - s)) ^ r) * nR ^ (d * s) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_le)
        _ = 400 ^ s * choose nR t * (choose (q * t) s * nR ^ s) * t ^ (r * s) * ((nR ^ (nL - s)) ^ r * nR ^ (r * s)) := by
              rw [hpow_d, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm s r]
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 400 ^ s * choose nR t * (choose nL s * t ^ s) * t ^ (r * s) * (nR ^ nL) ^ r := by
              rw [hpow_tups]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrat))
        _ = (400 ^ s * choose nL s * choose nR t * t ^ (d * s)) * (nR ^ nL) ^ r := by
              rw [hpow_t]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (199 ^ s * nR ^ (d * s)) * (nR ^ nL) ^ r := Nat.mul_le_mul_right _ hcond_s
        _ = 199 ^ s * (nR ^ nL) ^ r * nR ^ (d * s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · simp [t, hst]
  -- Sum over s = 1..nL using geometric sum 199/400 < 1
  have hbad_lt : (tups.filter isBad).length < tups.length := by
    have h1 := filter_any_le_sum' tups allPairs badTup
    have hsplit : (allPairs.map fun pr => (tups.filter fun tup => badTup tup pr).length).sum =
        sumFin nL (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) := by
      have haux : ∀ k, (((List.range k).flatMap fun i => pairLists (i + 1)).map fun pr =>
          (tups.filter fun tup => badTup tup pr).length).sum =
          sumFin k (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) := by
        intro k
        induction k with
        | zero => simp [sumFin]
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.map_append, List.sum_append, ih, sumFin]
      exact haux nL
    apply Nat.lt_of_mul_lt_mul_left (a := 400 ^ nL)
    have hsum_le : 400 ^ nL * sumFin nL (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) ≤
        sumFin nL (fun i => 199 ^ (i + 1) * 400 ^ (nL - (i + 1))) * tups.length := by
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_le
      intro i hi
      rw [show 400 ^ nL = 400 ^ (nL - (i + 1)) * 400 ^ (i + 1) by rw [← Nat.pow_add, Nat.sub_add_cancel hi], Nat.mul_assoc]
      calc 400 ^ (nL - (i + 1)) * (400 ^ (i + 1) * ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum)
          ≤ 400 ^ (nL - (i + 1)) * (199 ^ (i + 1) * tups.length) :=
            Nat.mul_le_mul_left _ (hlevel_bound (i + 1) (by omega) hi)
        _ = 199 ^ (i + 1) * 400 ^ (nL - (i + 1)) * tups.length := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hgeom := geom_sum_nat 199 400 nL (by omega)
    have hGlt : sumFin nL (fun i => 199 ^ (i + 1) * 400 ^ (nL - (i + 1))) < 400 ^ nL := by
      have hppos : 0 < 199 ^ (nL + 1) := Nat.pow_pos (by omega)
      omega
    have hTpos : 0 < tups.length := by rw [htups_len]; exact Nat.pow_pos (Nat.pow_pos hnR)
    calc 400 ^ nL * (tups.filter isBad).length
        ≤ 400 ^ nL * sumFin nL (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) :=
          Nat.mul_le_mul_left _ (hsplit ▸ h1)
      _ ≤ sumFin nL (fun i => 199 ^ (i + 1) * 400 ^ (nL - (i + 1))) * tups.length := hsum_le
      _ < 400 ^ nL * tups.length := Nat.mul_lt_mul_of_pos_right hGlt hTpos
  rcases exists_of_filter_lt' hbad_lt with ⟨tup, htup_mem, htup_ok⟩
  have ⟨htup_len, htup_funcs⟩ := allTuples'_mem htup_mem
  let layer0 : List (Nat × Nat) := (List.range nL).map fun i => (i, nL + i / q)
  let funcLayer (f : List Nat) : List (Nat × Nat) := (List.range nL).map fun i => (i, nL + f.getD i 0)
  let net : List (Nat × Nat) := layer0 ++ tup.flatMap funcLayer
  have hbip : IsAsymBipNet nL nR net := by
    intro g hg
    simp only [net, layer0, funcLayer, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨i, hi, rfl⟩ | ⟨f, hf, i, hi, rfl⟩
    · have hdiv : i / q < nR := Nat.div_lt_of_lt_mul hi
      exact ⟨hi, Nat.le_add_right nL _, by omega⟩
    · have ⟨hfl, hfm⟩ := allFuncs'_mem (htup_funcs f hf)
      have hget : f.getD i 0 < nR := by
        have hi' : i < f.length := by omega
        have hge : ∀ (l : List Nat) (k : Nat) (hk : k < l.length), l.getD k 0 = l[k]'hk := by
          intro l; induction l with
          | nil => intro _ hk; simp at hk
          | cons a rs ihr =>
            intro k hk; cases k with
            | zero => rfl
            | succ k' => exact ihr k' (by simp at hk; omega)
        rw [hge f i hi']; exact hfm _ (List.getElem_mem hi')
      exact ⟨hi, Nat.le_add_right nL _, by omega⟩
  have hlen : net.length ≤ d * nL := by
    have htail : (tup.flatMap funcLayer).length = r * nL := by
      rw [length_flatMap_const tup funcLayer nL fun _ _ => by simp [funcLayer], htup_len]
    simp only [net, layer0, List.length_append, List.length_map, List.length_range, htail]
    rw [show d = r + 1 by omega, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_refl _
  refine ⟨net, hbip, hlen, fun v => Classical.byContradiction fun hgt => ?_⟩
  let y := applyCEs net v
  let s := countOnesRange 0 nL y
  let k := countOnesRange 0 (nL + nR) v
  have hsb_lt : sBound k < s := Nat.lt_of_not_ge hgt
  have hs_pos : 1 ≤ s := by omega
  have hsnL : s ≤ nL := countOnesRange_le 0 nL y
  have htot := asymBip_ones_plus_nbr_le hbip v
  let nb := sumFin nR (fun j => if asymNbr nL net y j then 1 else 0)
  have hnb_le_nR : nb ≤ nR := sumFin_indicator_le nR _
  have hsb_nb : sBound (s + nb) < s := Nat.lt_of_le_of_lt (hmono (s + nb) k htot) hsb_lt
  have hlay0_sub : ∀ i, i < nL → y i = true → asymNbr nL net y (i / q) = true := fun i hi hyi =>
    asymNbr_iff.mpr ⟨i, hi, hyi, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩
  -- Hall bound: s ≤ q * nb
  have hs_le_qnb : s ≤ q * nb := by
    have hsum_blocks : s ≤ sumFin nR (fun j => if asymNbr nL net y j then q else 0) := by
      have haux : ∀ m, m ≤ nR → countOnesRange 0 (q * m) y ≤ sumFin m (fun j => if asymNbr nL net y j then q else 0) := by
        intro m hm
        induction m with
        | zero => simp [countOnesRange, sumFin]
        | succ m ihm =>
          rw [Nat.mul_succ, countOnesRange_add, Nat.zero_add, sumFin]
          apply Nat.add_le_add (ihm (by omega))
          cases hnbm : asymNbr nL net y m
          · have hz : countOnesRange (q * m) q y = 0 := by
              unfold countOnesRange
              rw [sumFin_indicator_eq_zero_iff]
              intro u hu
              cases hyu : y (q * m + u)
              · rfl
              · have hlt : q * m + u < nL := by
                  have h1 : q * (m + 1) ≤ q * nR := Nat.mul_le_mul_left q hm
                  rw [Nat.mul_succ] at h1; omega
                have hd : (q * m + u) / q = m := by
                  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu, Nat.zero_add]
                have htr := hlay0_sub (q * m + u) hlt hyu
                rw [hd, hnbm] at htr; cases htr
            omega
          · exact countOnesRange_le (q * m) q y
      exact haux nR (Nat.le_refl nR)
    have hmul_nb : sumFin nR (fun j => if asymNbr nL net y j then q else 0) = q * nb := by
      rw [← sumFin_mul_left]
      exact sumFin_congr fun j _ => by cases asymNbr nL net y j <;> simp
    omega
  let t := capT s
  have hspec := maxBadT1SAux_spec sBound s (s + nR)
  have hnb_le_t : nb ≤ t := by
    have h1 := hspec.2 (s + nb) (by omega) (by omega) hsb_nb
    dsimp only [t, capT]; omega
  have ht_le_nR : t ≤ nR := by dsimp only [t, capT]; omega
  have hst : s ≤ q * t ∧ 1 ≤ t := by
    have hqt : s ≤ q * t := Nat.le_trans hs_le_qnb (Nat.mul_le_mul_left q hnb_le_t)
    have ht1 : 1 ≤ t := by
      by_cases ht0 : t = 0
      · rw [ht0, Nat.mul_zero] at hqt; omega
      · omega
    exact ⟨hqt, ht1⟩
  rcases exists_superset_weight' ht_le_nR (asymNbr nL net y) hnb_le_t with ⟨T, hTcnt, hTsub⟩
  have hTlen : (List.filter T rngR).length = t := (filter_range_length' nR T).trans hTcnt
  rcases allSubsets'_complete rngR List.nodup_range T with ⟨ts, hts, hts_iff⟩
  rw [hTlen] at hts
  have hts_nd : ts.Nodup := allSubsets'_nodup List.nodup_range hts
  have hts_sub : ∀ j ∈ ts, j < nR := fun j hj => List.mem_range.mp (allSubsets'_mem_sub hts j hj)
  have hy_in_pre : ∀ x ∈ List.range nL, y x = true → x ∈ preList ts := fun x hx hyx => by
    have hxlt := List.mem_range.mp hx
    have hdiv : x / q < nR := Nat.div_lt_of_lt_mul hxlt
    exact (hpre_mem ts x).mpr ((hts_iff (x / q) (List.mem_range.mpr hdiv)).mpr (hTsub (x / q) hdiv (hlay0_sub x hxlt hyx)))
  have hSlen_pre : ((preList ts).filter y).length = s := by
    have h1 : ((List.range nL).filter y).length = s :=
      (filter_range_length' nL y).trans (sumFin_congr fun i _ => by rw [Nat.zero_add])
    rw [← h1]
    exact filter_sub_len_eq' (hpre_nd ts hts_nd) List.nodup_range y
      (fun x hx => List.mem_range.mpr (hpre_sub ts hts_sub x hx)) hy_in_pre
  rcases allSubsets'_complete (preList ts) (hpre_nd ts hts_nd) y with ⟨ss, hss, hss_iff⟩
  rw [hSlen_pre] at hss
  have hmem_pair : (ss, ts) ∈ allPairs := by
    simp only [allPairs, List.mem_flatMap, List.mem_range]
    refine ⟨s - 1, by omega, ?_⟩
    rw [show s - 1 + 1 = s by omega]
    dsimp only [pairLists]
    have hcond_p : s ≤ q * capT s ∧ 1 ≤ capT s := hst
    simp only [hcond_p, and_self, ↓reduceIte, List.mem_flatMap, List.mem_map]
    exact ⟨ts, hts, ss, hss, rfl⟩
  have hbad_pr : badTup tup (ss, ts) = true := by
    simp only [badTup, List.all_eq_true]
    intro f hf
    have ⟨hfl, hfm⟩ := allFuncs'_mem (htup_funcs f hf)
    rw [funcMapsInto_true_iff]
    intro i hi hSSi
    simp only [Nat.zero_add] at hSSi
    have hi_ss : i ∈ ss := List.contains_iff_mem.mp hSSi
    have hi_pre : i ∈ preList ts := allSubsets'_mem_sub hss i hi_ss
    have hyi : y i = true := (hss_iff i hi_pre).mp hi_ss
    have hilt : i < nL := by omega
    have hget : f.getD i 0 = f[i]'hi := by
      have hge : ∀ (l : List Nat) (k : Nat) (hk : k < l.length), l.getD k 0 = l[k]'hk := by
        intro l; induction l with
        | nil => intro _ hk; simp at hk
        | cons a rs ihr =>
          intro k hk; cases k with
          | zero => rfl
          | succ k' => exact ihr k' (by simp at hk; omega)
      exact hge f i hi
    have hmem_g : (i, nL + f[i]'hi) ∈ net := by
      apply List.mem_append_right
      simp only [List.mem_flatMap, funcLayer, List.mem_map, List.mem_range]
      exact ⟨f, hf, i, hilt, by rw [hget]⟩
    have hnbr_fi : asymNbr nL net y (f[i]'hi) = true := asymNbr_iff.mpr ⟨i, hilt, hyi, hmem_g⟩
    have hfi_lt : f[i]'hi < nR := hfm _ (List.getElem_mem hi)
    exact List.contains_iff_mem.mpr ((hts_iff _ (List.mem_range.mpr hfi_lt)).mpr (hTsub _ hfi_lt hnbr_fi))
  have hbad_true : isBad tup = true := List.any_eq_true.mpr ⟨(ss, ts), hmem_pair, hbad_pr⟩
  rw [hbad_true] at htup_ok; cases htup_ok

/-- **Asymmetric 1-Sided `199/400` Halver Existence, Case 2 (`nR = q * nL`, `q ≥ 1`, `d = r * q`, `r ≥ 1`):**
    Samples `r` independent uniform bijections `π_0, …, π_{r-1} ∈ Sym(nR)`, each connecting left vertex `i`
    to the `q` disjoint right vertices `{π_c(q*i + u) | u < q}`. Gives BOTH exact deterministic Hall bound
    `q * s ≤ |Γ(S)|` AND exact full `(t / nR) ^ (d * s)` probability bound! -/
theorem exists_asym_1s_halver_le (q nL r : Nat) (hq : 1 ≤ q) (hnL : 0 < nL) (hr : 1 ≤ r)
    (sBound : Nat → Nat)
    (hmono : ∀ k1 k2, k1 ≤ k2 → sBound k1 ≤ sBound k2)
    (hcond : ∀ s t, 1 ≤ s → s ≤ nL → t ≤ q * nL → q * s ≤ t → sBound (s + t) < s →
      400 ^ s * choose nL s * choose (q * nL) t * t ^ (r * q * s) ≤ 199 ^ s * (q * nL) ^ (r * q * s)) :
    ∃ net : List (Nat × Nat), IsAsym1SHalver nL (q * nL) (r * q) sBound net := by
  let nR := q * nL
  let d := r * q
  have hnR_pos : 0 < nR := Nat.mul_pos hq hnL
  let rngL := List.range nL
  let rngR := List.range nR
  let bijs := allBijs' rngR rngR
  let tups := allTuples' bijs r
  have hbijs_len : bijs.length = fact nR := by
    simpa [bijs, rngR] using allBijs'_length rngR rngR List.nodup_range List.nodup_range rfl
  have htups_len : tups.length = (fact nR) ^ r := by rw [allTuples'_length, hbijs_len]
  let capT (s : Nat) : Nat := maxBadT1SAux sBound s (s + nR)
  let pairLists (s : Nat) : List (List Nat × List Nat) :=
    let t := capT s
    if q * s ≤ t then
      (allSubsets' rngL s).flatMap fun ss => (allSubsets' rngR t).map fun ts => (ss, ts)
    else []
  let allPairs : List (List Nat × List Nat) :=
    (List.range nL).flatMap fun i => pairLists (i + 1)
  let badTup (tup : List (List (Nat × Nat))) (pr : List Nat × List Nat) : Bool :=
    tup.all fun b => b.all fun p => !pr.1.contains (p.1 / q) || pr.2.contains p.2
  let isBad (tup : List (List (Nat × Nat))) : Bool := allPairs.any (badTup tup)
  have hflat_cnt : ∀ (ss : List Nat), ss.Nodup → (∀ x ∈ ss, x < nL) →
      (rngR.filter fun x => ss.contains (x / q)).length = q * ss.length := by
    intro ss hnd hsub
    rw [filter_range_length']
    have haux : ∀ m, m ≤ nL → sumFin (q * m) (fun x => if ss.contains (x / q) then 1 else 0) =
        q * sumFin m (fun i => if ss.contains i then 1 else 0) := by
      intro m hm
      induction m with
      | zero => simp [sumFin]
      | succ m ihm =>
        rw [Nat.mul_succ, sumFin_split, ihm (by omega), sumFin, Nat.mul_add]
        congr 1
        have heq : sumFin q (fun u => if ss.contains ((q * m + u) / q) then 1 else 0) =
            sumFin q (fun _ => if ss.contains m then 1 else 0) :=
          sumFin_congr fun u hu => by
            have hd : (q * m + u) / q = m := by
              rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu, Nat.zero_add]
            rw [hd]
        rw [heq, sumFin_const]
    rw [haux nL (Nat.le_refl nL), ← filter_range_length', filter_range_mem_len' hnd hsub]
  have hlevel_bound : ∀ s, 1 ≤ s → s ≤ nL →
      400 ^ s * ((pairLists s).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum ≤
        199 ^ s * tups.length := by
    intro s hs hsnL
    let t := capT s
    simp only [pairLists]
    by_cases hst : q * s ≤ t
    · simp only [t, hst, ↓reduceIte]
      have hplen : ((allSubsets' rngL s).flatMap fun ss => (allSubsets' rngR t).map fun ts => (ss, ts)).length =
          choose nL s * choose nR t := by
        rw [length_flatMap_const _ _ (choose nR t) fun _ _ => by rw [List.length_map, allSubsets'_length, List.length_range],
            allSubsets'_length, List.length_range]
      have hsum_le := sum_map_le_const' ((allSubsets' rngL s).flatMap fun ss => (allSubsets' rngR t).map fun ts => (ss, ts))
        (fun pr => (tups.filter fun tup => badTup tup pr).length)
        ((fallFact t (q * s) * fact (nR - q * s)) ^ r) fun pr hpr => by
        simp only [List.mem_flatMap, List.mem_map] at hpr
        rcases hpr with ⟨ss, hss, ts, hts, rfl⟩
        have hss_nd : ss.Nodup := allSubsets'_nodup List.nodup_range hss
        have hss_sub : ∀ x ∈ ss, x < nL := fun x hx => List.mem_range.mp (allSubsets'_mem_sub hss x hx)
        have hts_nd : ts.Nodup := allSubsets'_nodup List.nodup_range hts
        have hts_sub : ∀ j ∈ ts, j < nR := fun j hj => List.mem_range.mp (allSubsets'_mem_sub hts j hj)
        have hts_len : (rngR.filter fun x => ts.contains x).length = t :=
          (filter_range_mem_len' hts_nd hts_sub).trans (allSubsets'_mem_len hts)
        have hss_len : (rngR.filter fun x => ss.contains (x / q)).length = q * s := by
          rw [hflat_cnt ss hss_nd hss_sub, allSubsets'_mem_len hss]
        simp only [badTup, tups, allTuples'_filter_all, bijs]
        rw [allBijs'_count_mapsInto (S := fun x => ss.contains (x / q)) (T := fun y => ts.contains y)
              rngR rngR List.nodup_range List.nodup_range rfl, hts_len, hss_len, List.length_range]
        exact Nat.le_refl _
      rw [hplen] at hsum_le
      have ht_le_nR : t ≤ nR := by have hsp := (maxBadT1SAux_spec sBound s (s + nR)).1; dsimp only [t, capT]; omega
      have ht_pos : 1 ≤ t := by have : 1 ≤ q * s := Nat.mul_pos hq hs; omega
      rcases maxBadT1SAux_witness sBound s (s + nR) ht_pos with ⟨k, _, _, hsb, hmax_eq⟩
      have hkst : s + t = k := by dsimp only [t, capT] at hst ht_pos ⊢; rw [hmax_eq] at ht_pos ⊢; omega
      have hcond_s := hcond s t hs hsnL ht_le_nR hst (by rwa [hkst])
      -- Single bijection bound: fallFact t (q*s) * fact (nR - q*s) * nR^(q*s) ≤ t^(q*s) * fact nR
      have hbij_step : fallFact t (q * s) * fact (nR - q * s) * nR ^ (q * s) ≤ t ^ (q * s) * fact nR := by
        have hqs_le : q * s ≤ nR := Nat.mul_le_mul_left q hsnL
        have hpos_ch : 0 < choose nR (q * s) := choose_pos hqs_le
        apply Nat.le_of_mul_le_mul_right _ hpos_ch
        have heq1 : fallFact t (q * s) * fact (nR - q * s) * choose nR (q * s) = choose t (q * s) * fact nR := by
          rw [fallFact_eq_choose_mul_fact t (q * s)]
          have hf := choose_mul_fact_mul_fact hqs_le
          calc choose t (q * s) * fact (q * s) * fact (nR - q * s) * choose nR (q * s)
              = choose t (q * s) * (choose nR (q * s) * fact (q * s) * fact (nR - q * s)) := by
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = choose t (q * s) * fact nR := by rw [hf]
        calc fallFact t (q * s) * fact (nR - q * s) * nR ^ (q * s) * choose nR (q * s)
            = (fallFact t (q * s) * fact (nR - q * s) * choose nR (q * s)) * nR ^ (q * s) := by
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (choose t (q * s) * nR ^ (q * s)) * fact nR := by rw [heq1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (choose nR (q * s) * t ^ (q * s)) * fact nR := Nat.mul_le_mul_right _ (choose_ratio_le_pow nR t (q * s) ht_le_nR)
          _ = t ^ (q * s) * fact nR * choose nR (q * s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hbij_pow : (fallFact t (q * s) * fact (nR - q * s)) ^ r * nR ^ (d * s) ≤ t ^ (d * s) * (fact nR) ^ r := by
        have h1 := Nat.pow_le_pow_left hbij_step r
        rw [Nat.mul_pow (fallFact t (q * s) * fact (nR - q * s)), Nat.mul_pow (t ^ (q * s)),
            ← Nat.pow_mul nR, ← Nat.pow_mul t] at h1
        have heq : q * s * r = d * s := by dsimp only [d]; simp [Nat.mul_left_comm, Nat.mul_comm]
        rwa [heq] at h1
      rw [htups_len]
      apply Nat.le_of_mul_le_mul_right (c := nR ^ (d * s)) _ (Nat.pow_pos hnR_pos)
      calc 400 ^ s * (((allSubsets' rngL s).flatMap fun ss => (allSubsets' rngR t).map fun ts => (ss, ts)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum * nR ^ (d * s)
          ≤ 400 ^ s * (choose nL s * choose nR t * (fallFact t (q * s) * fact (nR - q * s)) ^ r) * nR ^ (d * s) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_le)
        _ = 400 ^ s * choose nL s * choose nR t * ((fallFact t (q * s) * fact (nR - q * s)) ^ r * nR ^ (d * s)) := by
              simp [Nat.mul_assoc]
        _ ≤ 400 ^ s * choose nL s * choose nR t * (t ^ (d * s) * (fact nR) ^ r) := Nat.mul_le_mul_left _ hbij_pow
        _ = (400 ^ s * choose nL s * choose nR t * t ^ (d * s)) * (fact nR) ^ r := by simp [Nat.mul_assoc]
        _ ≤ (199 ^ s * nR ^ (d * s)) * (fact nR) ^ r := Nat.mul_le_mul_right _ hcond_s
        _ = 199 ^ s * (fact nR) ^ r * nR ^ (d * s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · simp [t, hst]
  have hbad_lt : (tups.filter isBad).length < tups.length := by
    have h1 := filter_any_le_sum' tups allPairs badTup
    have hsplit : (allPairs.map fun pr => (tups.filter fun tup => badTup tup pr).length).sum =
        sumFin nL (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) := by
      have haux : ∀ k, (((List.range k).flatMap fun i => pairLists (i + 1)).map fun pr =>
          (tups.filter fun tup => badTup tup pr).length).sum =
          sumFin k (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) := by
        intro k; induction k with
        | zero => simp [sumFin]
        | succ k ih => rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, ih, sumFin]
      exact haux nL
    apply Nat.lt_of_mul_lt_mul_left (a := 400 ^ nL)
    have hsum_le : 400 ^ nL * sumFin nL (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) ≤
        sumFin nL (fun i => 199 ^ (i + 1) * 400 ^ (nL - (i + 1))) * tups.length := by
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_le
      intro i hi
      rw [show 400 ^ nL = 400 ^ (nL - (i + 1)) * 400 ^ (i + 1) by rw [← Nat.pow_add, Nat.sub_add_cancel hi], Nat.mul_assoc]
      calc 400 ^ (nL - (i + 1)) * (400 ^ (i + 1) * ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum)
          ≤ 400 ^ (nL - (i + 1)) * (199 ^ (i + 1) * tups.length) := Nat.mul_le_mul_left _ (hlevel_bound (i + 1) (by omega) hi)
        _ = 199 ^ (i + 1) * 400 ^ (nL - (i + 1)) * tups.length := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hgeom := geom_sum_nat 199 400 nL (by omega)
    have hGlt : sumFin nL (fun i => 199 ^ (i + 1) * 400 ^ (nL - (i + 1))) < 400 ^ nL := by
      have hppos : 0 < 199 ^ (nL + 1) := Nat.pow_pos (by omega); omega
    have hTpos : 0 < tups.length := by rw [htups_len]; exact Nat.pow_pos (fact_pos nR)
    calc 400 ^ nL * (tups.filter isBad).length
        ≤ 400 ^ nL * sumFin nL (fun i => ((pairLists (i + 1)).map fun pr => (tups.filter fun tup => badTup tup pr).length).sum) :=
          Nat.mul_le_mul_left _ (hsplit ▸ h1)
      _ ≤ sumFin nL (fun i => 199 ^ (i + 1) * 400 ^ (nL - (i + 1))) * tups.length := hsum_le
      _ < 400 ^ nL * tups.length := Nat.mul_lt_mul_of_pos_right hGlt hTpos
  rcases exists_of_filter_lt' hbad_lt with ⟨tup, htup_mem, htup_ok⟩
  have ⟨htup_len, htup_bijs⟩ := allTuples'_mem htup_mem
  let bijLayer (b : List (Nat × Nat)) : List (Nat × Nat) :=
    (List.range nR).map fun x => (x / q, nL + bijLookup' b x)
  let net : List (Nat × Nat) := tup.flatMap bijLayer
  have hbip : IsAsymBipNet nL nR net := by
    intro g hg
    simp only [net, bijLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨b, hb, x, hx, rfl⟩
    have hxlt : x / q < nL := Nat.div_lt_of_lt_mul hx
    have hblt := List.mem_range.mp ((allBijs'_perm rngR rngR List.nodup_range List.nodup_range rfl (htup_bijs b hb)).1 x (List.mem_range.mpr hx)).2
    exact ⟨hxlt, Nat.le_add_right nL _, by omega⟩
  have hlen : net.length ≤ d * nL := by
    rw [length_flatMap_const tup bijLayer nR fun _ _ => by simp [bijLayer], htup_len]
    simp [d, nR, Nat.mul_assoc]
  refine ⟨net, hbip, hlen, fun v => Classical.byContradiction fun hgt => ?_⟩
  let y := applyCEs net v
  let s := countOnesRange 0 nL y
  let k := countOnesRange 0 (nL + nR) v
  have hsb_lt : sBound k < s := Nat.lt_of_not_ge hgt
  have hs_pos : 1 ≤ s := by omega
  have hsnL : s ≤ nL := countOnesRange_le 0 nL y
  have htot := asymBip_ones_plus_nbr_le hbip v
  let nb := sumFin nR (fun j => if asymNbr nL net y j then 1 else 0)
  have hnb_le_nR : nb ≤ nR := sumFin_indicator_le nR _
  have hsb_nb : sBound (s + nb) < s := Nat.lt_of_le_of_lt (hmono (s + nb) k htot) hsb_lt
  -- Extract first bijection b0 ∈ tup (since r ≥ 1) to prove exact Hall bound q * s ≤ nb!
  have hqs_le_nb : q * s ≤ nb := by
    cases htup : tup with
    | nil => simp [htup] at htup_len; omega
    | cons b0 rest =>
      have hb0 : b0 ∈ bijs := htup_bijs b0 (by rw [htup]; exact List.mem_cons_self ..)
      have hperm := allBijs'_perm rngR rngR List.nodup_range List.nodup_range rfl hb0
      have hsurj : ∀ (dom cod : List Nat), dom.Nodup → cod.Nodup → dom.length = cod.length →
          ∀ b ∈ allBijs' dom cod, ∀ y ∈ cod, ∃ x ∈ dom, bijLookup' b x = y := by
        intro dom
        induction dom with
        | nil => intro cod _ _ hlen _ _ y hy; cases cod with | nil => cases hy | cons _ _ => simp at hlen
        | cons a xs ih =>
          intro cod hd hc hlen b hb y hy
          simp only [List.nodup_cons] at hd
          simp only [allBijs', List.mem_flatMap, List.mem_map] at hb
          rcases hb with ⟨z, hz, restb, hrestb, rfl⟩
          by_cases hyz : y = z
          · subst hyz; exact ⟨a, List.mem_cons_self .., by simp [bijLookup']⟩
          · have hy_er : y ∈ cod.erase z := (List.mem_erase_of_ne hyz).mpr hy
            rcases ih (cod.erase z) hd.2 (nodup_erase' hc)
              (by have := length_erase_of_mem' hz; simp at hlen; omega) restb hrestb y hy_er with ⟨x, hx, hlu⟩
            have hne : a ≠ x := fun e => hd.1 (e ▸ hx)
            exact ⟨x, List.mem_cons_of_mem _ hx, by simpa [bijLookup', hne] using hlu⟩
      have hisperm : IsPerm nR (bijLookup' b0) :=
        ⟨fun x hx => List.mem_range.mp (hperm.1 x (List.mem_range.mpr hx)).2,
         fun x1 x2 h1 h2 heq => hperm.2.2 x1 x2 (List.mem_range.mpr h1) (List.mem_range.mpr h2) heq,
         fun j hj => by
           rcases hsurj rngR rngR List.nodup_range List.nodup_range rfl b0 hb0 j (List.mem_range.mpr hj) with ⟨x, hx, hlu⟩
           exact ⟨x, List.mem_range.mp hx, hlu⟩⟩
      have hflat_y : sumFin nR (fun x => if y (x / q) then 1 else 0) = q * s := by
        have haux : ∀ m, m ≤ nL → sumFin (q * m) (fun x => if y (x / q) then 1 else 0) = q * countOnesRange 0 m y := by
          intro m hm
          induction m with
          | zero => simp [sumFin, countOnesRange]
          | succ m ihm =>
            rw [Nat.mul_succ, sumFin_split, ihm (by omega),
                show countOnesRange 0 (m + 1) y = countOnesRange 0 m y + (if y m then 1 else 0) by simp [countOnesRange, sumFin],
                Nat.mul_add]
            congr 1
            have heq : sumFin q (fun u => if y ((q * m + u) / q) then 1 else 0) = sumFin q (fun _ => if y m then 1 else 0) :=
              sumFin_congr fun u hu => by
                have hd : (q * m + u) / q = m := by
                  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu, Nat.zero_add]
                rw [hd]
            rw [heq, sumFin_const]
        exact haux nL (Nat.le_refl nL)
      have hnb_perm : nb = sumFin nR (fun x => if asymNbr nL net y (bijLookup' b0 x) then 1 else 0) :=
        (sumFin_perm hisperm (fun j => if asymNbr nL net y j then 1 else 0)).symm
      rw [← hflat_y, hnb_perm]
      apply sumFin_le
      intro x hx
      cases hyx : y (x / q)
      · simp
      · have hmem : (x / q, nL + bijLookup' b0 x) ∈ net := by
          simp only [net, htup, List.flatMap_cons, List.mem_append, bijLayer, List.mem_map, List.mem_range]
          exact Or.inl ⟨x, hx, rfl⟩
        have hnbr := asymNbr_iff.mpr ⟨x / q, Nat.div_lt_of_lt_mul hx, hyx, hmem⟩
        simp [hnbr]
  let t := capT s
  have hspec := maxBadT1SAux_spec sBound s (s + nR)
  have hnb_le_t : nb ≤ t := by
    have h1 := hspec.2 (s + nb) (by omega) (by omega) hsb_nb
    dsimp only [t, capT]; omega
  have ht_le_nR : t ≤ nR := by dsimp only [t, capT]; omega
  have hst : q * s ≤ t := Nat.le_trans hqs_le_nb hnb_le_t
  rcases exists_superset_weight' ht_le_nR (asymNbr nL net y) hnb_le_t with ⟨T, hTcnt, hTsub⟩
  have hTlen : (List.filter T rngR).length = t := (filter_range_length' nR T).trans hTcnt
  rcases allSubsets'_complete rngR List.nodup_range T with ⟨ts, hts, hts_iff⟩
  rw [hTlen] at hts
  have hSlen : (List.filter y rngL).length = s :=
    (filter_range_length' nL y).trans (sumFin_congr fun i _ => by rw [Nat.zero_add])
  rcases allSubsets'_complete rngL List.nodup_range y with ⟨ss, hss, hss_iff⟩
  rw [hSlen] at hss
  have hmem_pair : (ss, ts) ∈ allPairs := by
    simp only [allPairs, List.mem_flatMap, List.mem_range]
    refine ⟨s - 1, by omega, ?_⟩
    simp only [show s - 1 + 1 = s by omega, pairLists]
    split
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨ss, hss, ts, hts, rfl⟩
    · exact absurd hst ‹_›
  have hbad_pr : badTup tup (ss, ts) = true := by
    simp only [badTup, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    intro b hb p hp
    have ⟨hp1, hp2, hlu⟩ := (allBijs'_perm rngR rngR List.nodup_range List.nodup_range rfl (htup_bijs b hb)).2.1 p hp
    by_cases hpss : ss.contains (p.1 / q) = true
    · right
      have hp1_lt : p.1 < nR := List.mem_range.mp hp1
      have hp2_lt : p.2 < nR := List.mem_range.mp hp2
      have hdiv_lt : p.1 / q < nL := Nat.div_lt_of_lt_mul hp1_lt
      have hyp1 : y (p.1 / q) = true := (hss_iff (p.1 / q) (List.mem_range.mpr hdiv_lt)).mp (List.contains_iff_mem.mp hpss)
      have hmem : (p.1 / q, nL + p.2) ∈ net := by
        simp only [net, List.mem_flatMap, bijLayer, List.mem_map, List.mem_range]
        exact ⟨b, hb, p.1, hp1_lt, by rw [hlu]⟩
      have hnbr : asymNbr nL net y p.2 = true := asymNbr_iff.mpr ⟨p.1 / q, hdiv_lt, hyp1, hmem⟩
      exact List.contains_iff_mem.mpr ((hts_iff p.2 hp2).mpr (hTsub p.2 hp2_lt hnbr))
    · left; exact Bool.eq_false_iff.mpr hpss
  have hbad_true : isBad tup = true := List.any_eq_true.mpr ⟨(ss, ts), hmem_pair, hbad_pr⟩
  rw [hbad_true] at htup_ok; cases htup_ok

/-- Unified asymmetric 1-sided `199/400` halver existence covering all `CHmix5` ratio shapes:
    either `kden = 1` (`nL = knum * nR`, any `d ≥ 1`) or `knum ∣ kden ∧ (kden / knum) ∣ d` (`nR = q * nL`). -/
theorem exists_asym_1s_halver (nL nR d knum kden : Nat)
    (hnL : 0 < nL) (hnR : 0 < nR) (hd : 1 ≤ d) (hkn : 1 ≤ knum) (hkd : 1 ≤ kden)
    (hrat : nL * kden = nR * knum)
    (hshape : kden = 1 ∨ (knum ∣ kden ∧ (kden / knum) ∣ d))
    (sBound : Nat → Nat)
    (hmono : ∀ k1 k2, k1 ≤ k2 → sBound k1 ≤ sBound k2)
    (hcond : ∀ s t, 1 ≤ s → s ≤ nL → t ≤ nR → s * kden ≤ t * knum → sBound (s + t) < s →
      400 ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ 199 ^ s * nR ^ (d * s)) :
    ∃ net : List (Nat × Nat), IsAsym1SHalver nL nR d sBound net := by
  rcases hshape with rfl | ⟨⟨q, hq_eq⟩, ⟨r, hr_eq⟩⟩
  · have hnL_eq : nL = knum * nR := by rw [Nat.mul_one] at hrat; rw [hrat, Nat.mul_comm]
    subst hnL_eq
    exact exists_asym_1s_halver_ge knum nR d hkn hnR hd sBound hmono fun s t hs hsnL htnR hhall hsb =>
      hcond s t hs hsnL htnR (by rw [Nat.mul_one, Nat.mul_comm t knum]; exact hhall) hsb
  · have hq_pos : 1 ≤ q := by
      cases q with | zero => simp at hq_eq; omega | succ _ => omega
    have hq_div : kden / knum = q := by rw [hq_eq, Nat.mul_div_cancel_left q hkn]
    rw [hq_div] at hr_eq
    have hr_pos : 1 ≤ r := by
      cases r with | zero => simp at hr_eq; omega | succ _ => omega
    have hnR_eq : nR = q * nL := by
      have h1 : nR * knum = (q * nL) * knum := by
        rw [← hrat, hq_eq]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hkn h1
    have hd_eq : d = r * q := by rw [hr_eq, Nat.mul_comm]
    subst hnR_eq; subst hd_eq
    exact exists_asym_1s_halver_le q nL r hq_pos hnL hr_pos sBound hmono fun s t hs hsnL htnR hhall hsb =>
      hcond s t hs hsnL htnR (by
        rw [hq_eq, Nat.mul_comm knum q, ← Nat.mul_assoc, Nat.mul_comm s q]
        exact Nat.mul_le_mul_right knum hhall) hsb

/-! ### Section 5C: Pure-`Nat` Soundness of `checkChLo`, `checkChHi`, `chEntryOk`, `chTinyAOk`, `verifySlopeBoxes`, `verifyCurveChunk`, and `verifyCorePeelB` -/

/-- Exact binomial term upper bound from `AlgebraicHalvers.binom_theorem`:
    `choose n k * u ^ k * (T - u) ^ (n - k) ≤ T ^ n`. -/
theorem binom_choose_le {n k u T : Nat} (hk : k ≤ n) (hu : u ≤ T) :
    choose n k * u ^ k * (T - u) ^ (n - k) ≤ T ^ n := by
  have hbt := binom_theorem u (T - u) n
  rw [Nat.add_sub_of_le hu] at hbt
  rw [hbt]
  exact sumFin_le_of_eq_zero_outside (by omega : k < n + 1) (fun j => choose n j * u ^ j * (T - u) ^ (n - j))

/-- Core pure-`Nat` log-exponent transfer: given valid `log2` bounds and the scaled exponent
    inequality `nR * cBL + kden * s * cSL + kden * t * cTL ≤ nR * cBR + kden * s * cSR + kden * t * cTR`,
    concludes `pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s)`. -/
private theorem ch_of_log_ineq
    {K d knum kden pN pD Q B u w nL nR s t : Nat}
    {l2uQ l2dQ l2upN l2dpD l2uTu l2dTu l2du : Nat}
    (hK : K = 2 ^ 16)
    (hkd : 1 ≤ kden) (hQ : 1 ≤ Q) (hB : 1 ≤ B) (hB_lt : B < 2 ^ 128)
    (hu : 1 ≤ u) (hu_lt : u < TILT_Q) (hw : 1 ≤ w) (hw_lt : w < TILT_Q)
    (hrat : nL * kden = nR * knum) (hs_le : s ≤ nL) (ht_le : t ≤ nR) (htB : t * Q ≤ B * nR)
    (hl2uQ : TILT_Q ^ K ≤ 2 ^ l2uQ)
    (hl2dQ : 2 ^ l2dQ ≤ Q ^ K)
    (hl2upN : pN ^ K ≤ 2 ^ l2upN)
    (hl2dpD : 2 ^ l2dpD ≤ pD ^ K)
    (hl2uTu : (TILT_Q - u) ^ K ≤ 2 ^ l2uTu)
    (hl2dTu : 2 ^ l2dTu ≤ (TILT_Q - u) ^ K)
    (hl2du : 2 ^ l2du ≤ u ^ K)
    (hexp :
      nR * ((knum + kden) * l2uQ) +
      kden * s * (l2upN + l2uTu + d * log2Up B) +
      kden * t * log2Up (TILT_Q - w) ≤
      nR * (knum * l2dTu + kden * log2Dn (TILT_Q - w)) +
      kden * s * (l2dpD + l2du + d * l2dQ) +
      kden * t * log2Dn w) :
    pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
  have hK_pos : 0 < K := by omega
  have hT_lt : TILT_Q < 2 ^ 128 := by decide
  have hl2uB : B ^ K ≤ 2 ^ log2Up B := log2Up_spec hK hB hB_lt
  have hl2uTw : (TILT_Q - w) ^ K ≤ 2 ^ log2Up (TILT_Q - w) := log2Up_spec hK (by omega) (by omega)
  have hl2dTw : 2 ^ log2Dn (TILT_Q - w) ≤ (TILT_Q - w) ^ K := log2Dn_spec hK (by omega) (by omega)
  have hl2dw : 2 ^ log2Dn w ≤ w ^ K := log2Dn_spec hK hw (by omega)
  have hpos_m : 0 < u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos (by omega : 0 < TILT_Q - u)))
      (Nat.pow_pos hw)) (Nat.pow_pos (by omega : 0 < TILT_Q - w))) (Nat.pow_pos hQ)
  apply Nat.le_of_mul_le_mul_right _ hpos_m
  -- Step 1: Bound LHS * denom using binom_choose_le and t * Q ≤ B * nR
  have hbnL := binom_choose_le hs_le (Nat.le_of_lt hu_lt)
  have hbnR := binom_choose_le ht_le (Nat.le_of_lt hw_lt)
  have htQ : t ^ (d * s) * Q ^ (d * s) ≤ B ^ (d * s) * nR ^ (d * s) := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left htB (d * s)
  have hstep1 : pN ^ s * choose nL s * choose nR t * t ^ (d * s) *
      (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s)) ≤
      (pN ^ s * TILT_Q ^ (nL + nR) * B ^ (d * s)) * nR ^ (d * s) := by
    calc pN ^ s * choose nL s * choose nR t * t ^ (d * s) *
          (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s))
        = pN ^ s * (choose nL s * u ^ s * (TILT_Q - u) ^ (nL - s)) *
            (choose nR t * w ^ t * (TILT_Q - w) ^ (nR - t)) * (t ^ (d * s) * Q ^ (d * s)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ pN ^ s * TILT_Q ^ nL * TILT_Q ^ nR * (B ^ (d * s) * nR ^ (d * s)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbnL) hbnR) htQ
      _ = (pN ^ s * TILT_Q ^ (nL + nR) * B ^ (d * s)) * nR ^ (d * s) := by
            rw [Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  -- Step 2: Suffices to prove pN^s * T^(nL+nR) * B^(d*s) ≤ pD^s * u^s * (T-u)^(nL-s) * w^t * (T-w)^(nR-t) * Q^(d*s)
  -- Equivalently (multiplying by (T-u)^s * (T-w)^t):
  have hpos_tw : 0 < (TILT_Q - u) ^ s * (TILT_Q - w) ^ t :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hcore : pN ^ s * TILT_Q ^ (nL + nR) * B ^ (d * s) ≤
      pD ^ s * (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s)) := by
    apply Nat.le_of_mul_le_mul_right _ hpos_tw
    have htu_add : (TILT_Q - u) ^ (nL - s) * (TILT_Q - u) ^ s = (TILT_Q - u) ^ nL := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
    have htw_add : (TILT_Q - w) ^ (nR - t) * (TILT_Q - w) ^ t = (TILT_Q - w) ^ nR := by
      rw [← Nat.pow_add, Nat.sub_add_cancel ht_le]
    have hrhs_eq : pD ^ s * (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s)) *
        ((TILT_Q - u) ^ s * (TILT_Q - w) ^ t) =
        (TILT_Q - u) ^ nL * (TILT_Q - w) ^ nR * (pD * u * Q ^ d) ^ s * w ^ t := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← htu_add, ← htw_add]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hlhs_eq : pN ^ s * TILT_Q ^ (nL + nR) * B ^ (d * s) * ((TILT_Q - u) ^ s * (TILT_Q - w) ^ t) =
        TILT_Q ^ (nL + nR) * (pN * (TILT_Q - u) * B ^ d) ^ s * (TILT_Q - w) ^ t := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs_eq, hrhs_eq]
    -- Raise both sides to (K * kden) and apply hexp!
    apply pow_le_of_pow_le (k := K * kden) (Nat.mul_pos hK_pos hkd)
    have hsum_k : kden * (nL + nR) = nR * (knum + kden) := by
      rw [Nat.mul_add, Nat.mul_comm kden nL, hrat, Nat.mul_add, Nat.mul_comm kden nR]
    have hlhs_pow : (TILT_Q ^ (nL + nR) * (pN * (TILT_Q - u) * B ^ d) ^ s * (TILT_Q - w) ^ t) ^ (K * kden) ≤
        2 ^ (nR * ((knum + kden) * l2uQ) + kden * s * (l2upN + l2uTu + d * log2Up B) + kden * t * log2Up (TILT_Q - w)) := by
      rw [Nat.mul_pow (TILT_Q ^ (nL + nR) * (pN * (TILT_Q - u) * B ^ d) ^ s),
          Nat.mul_pow (TILT_Q ^ (nL + nR)), Nat.pow_add 2, Nat.pow_add 2]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
      · rw [← Nat.pow_mul, show (nL + nR) * (K * kden) = K * (nR * (knum + kden)) by
              rw [Nat.mul_left_comm, Nat.mul_comm (nL + nR) kden, hsum_k],
            Nat.pow_mul TILT_Q, show nR * ((knum + kden) * l2uQ) = l2uQ * (nR * (knum + kden)) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul 2]
        exact Nat.pow_le_pow_left hl2uQ _
      · rw [← Nat.pow_mul, show s * (K * kden) = K * (kden * s) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul (pN * (TILT_Q - u) * B ^ d),
            show kden * s * (l2upN + l2uTu + d * log2Up B) = (l2upN + l2uTu + d * log2Up B) * (kden * s) by
              rw [Nat.mul_comm],
            Nat.pow_mul 2]
        apply Nat.pow_le_pow_left
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm d (log2Up B), Nat.pow_mul 2,
            Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul B, Nat.mul_comm d K, Nat.pow_mul B K d]
        exact Nat.mul_le_mul (Nat.mul_le_mul hl2upN hl2uTu) (Nat.pow_le_pow_left hl2uB d)
      · rw [← Nat.pow_mul, show t * (K * kden) = K * (kden * t) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul (TILT_Q - w), Nat.mul_comm (kden * t) (log2Up (TILT_Q - w)), Nat.pow_mul 2]
        exact Nat.pow_le_pow_left hl2uTw _
    have hrhs_pow : 2 ^ (nR * (knum * l2dTu + kden * log2Dn (TILT_Q - w)) +
        kden * s * (l2dpD + l2du + d * l2dQ) + kden * t * log2Dn w) ≤
        ((TILT_Q - u) ^ nL * (TILT_Q - w) ^ nR * (pD * u * Q ^ d) ^ s * w ^ t) ^ (K * kden) := by
      rw [Nat.mul_pow ((TILT_Q - u) ^ nL * (TILT_Q - w) ^ nR * (pD * u * Q ^ d) ^ s),
          Nat.mul_pow ((TILT_Q - u) ^ nL * (TILT_Q - w) ^ nR),
          Nat.mul_pow ((TILT_Q - u) ^ nL),
          Nat.pow_add, Nat.pow_add, Nat.mul_add nR, Nat.pow_add]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
      · rw [← Nat.pow_mul, show nL * (K * kden) = K * (nR * knum) by
              rw [Nat.mul_comm K kden, ← Nat.mul_assoc, hrat, Nat.mul_comm],
            Nat.pow_mul (TILT_Q - u), show nR * (knum * l2dTu) = l2dTu * (nR * knum) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul 2]
        exact Nat.pow_le_pow_left hl2dTu _
      · rw [← Nat.pow_mul, show nR * (K * kden) = K * (nR * kden) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul (TILT_Q - w), show nR * (kden * log2Dn (TILT_Q - w)) = log2Dn (TILT_Q - w) * (nR * kden) by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul 2]
        exact Nat.pow_le_pow_left hl2dTw _
      · rw [← Nat.pow_mul, show s * (K * kden) = K * (kden * s) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul (pD * u * Q ^ d),
            show kden * s * (l2dpD + l2du + d * l2dQ) = (l2dpD + l2du + d * l2dQ) * (kden * s) by
              rw [Nat.mul_comm],
            Nat.pow_mul 2]
        apply Nat.pow_le_pow_left
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm d l2dQ, Nat.pow_mul 2, Nat.mul_pow, Nat.mul_pow,
            ← Nat.pow_mul Q, Nat.mul_comm d K, Nat.pow_mul Q K d]
        exact Nat.mul_le_mul (Nat.mul_le_mul hl2dpD hl2du) (Nat.pow_le_pow_left hl2dQ d)
      · rw [← Nat.pow_mul, show t * (K * kden) = K * (kden * t) by
              simp [Nat.mul_left_comm, Nat.mul_comm],
            Nat.pow_mul w, Nat.mul_comm (kden * t) (log2Dn w), Nat.pow_mul 2]
        exact Nat.pow_le_pow_left hl2dw _
    exact Nat.le_trans hlhs_pow (Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) hrhs_pow)
  calc pN ^ s * choose nL s * choose nR t * t ^ (d * s) *
        (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s))
      ≤ (pN ^ s * TILT_Q ^ (nL + nR) * B ^ (d * s)) * nR ^ (d * s) := hstep1
    _ ≤ (pD ^ s * (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s))) * nR ^ (d * s) :=
        Nat.mul_le_mul_right _ hcore
    _ = pD ^ s * nR ^ (d * s) * (u ^ s * (TILT_Q - u) ^ (nL - s) * w ^ t * (TILT_Q - w) ^ (nR - t) * Q ^ (d * s)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem checkChLo_sound
    {K d knum kden pN pD Q X S l2uQ l2dQ l2upN l2dpD u l2uTu l2dTu l2du w nL nR s t : Nat}
    (hK : K = 2 ^ 16)
    (hchk : checkChLo d knum kden Q X S l2uQ l2dQ l2upN l2dpD u l2uTu l2dTu l2du w = true)
    (hkd : 1 ≤ kden) (hQ : 1 ≤ Q) (hQ_lt : Q < 2 ^ 64)
    (hrat : nL * kden = nR * knum) (hs_le : s ≤ nL) (ht_le : t ≤ nR) (hhall : s * kden ≤ t * knum)
    (hX : (s + t) * Q ≤ X * nR) (hS : S * nR < s * Q)
    (hl2uQ : TILT_Q ^ K ≤ 2 ^ l2uQ)
    (hl2dQ : 2 ^ l2dQ ≤ Q ^ K)
    (hl2upN : pN ^ K ≤ 2 ^ l2upN)
    (hl2dpD : 2 ^ l2dpD ≤ pD ^ K)
    (hl2uTu : (TILT_Q - u) ^ K ≤ 2 ^ l2uTu)
    (hl2dTu : 2 ^ l2dTu ≤ (TILT_Q - u) ^ K)
    (hl2du : 2 ^ l2du ≤ u ^ K) :
    pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
  unfold checkChLo at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  cases h1 : (Nat.beq S 0 || Nat.ble X S)
  · rw [h1] at hchk
    simp only [Bool.or_eq_false_iff, beq_eq_false, ble_eq_false] at h1
    let B := X - S
    have hB_pos : 1 ≤ B := by omega
    have htB : t * Q < B * nR := by
      have : s * Q + t * Q ≤ X * nR := by rw [← Nat.add_mul]; exact hX
      have : B * nR + S * nR = X * nR := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    cases h2 : Nat.ble (B * knum) (S * kden)
    · rw [h2] at hchk
      cases h3 : (Nat.ble Q B || Nat.beq u 0 || Nat.ble TILT_Q u || Nat.beq w 0 || Nat.blt TILT_Q (2 * w))
      · rw [h3] at hchk
        simp only [Bool.or_eq_false_iff, ble_eq_false, beq_eq_false, blt_eq_false] at h3
        have hB_ltQ : B < Q := by omega
        have hu_pos : 1 ≤ u := by omega
        have hu_lt : u < TILT_Q := by omega
        have hw_pos : 1 ≤ w := by omega
        have hw_lt : w < TILT_Q := by have : TILT_Q = 65536 := rfl; omega
        let cBL := (knum + kden) * l2uQ
        let cBR := knum * l2dTu + kden * log2Dn (TILT_Q - w)
        let cSL := l2upN + l2uTu + d * log2Up B
        let cSR := l2dpD + l2du + d * l2dQ
        let cTL := log2Up (TILT_Q - w)
        let cTR := log2Dn w
        cases h4 : (Nat.blt cTL cTR || Nat.blt (cSR + cTL) (cSL + cTR))
        · rw [h4] at hchk
          simp only [Bool.or_eq_false_iff, blt_eq_false] at h4
          have hdt_ge : cTR ≤ cTL := h4.1
          have hdst_ge : cSL + cTR ≤ cSR + cTL := h4.2
          let dt := cTL - cTR
          let dst := (cSR + cTL) - (cSL + cTR)
          -- Show `cBR ≤ cBL` unconditionally so the `cBL < cBR` branch is dead!
          have hcBR_le : cBR ≤ cBL := by
            have h1' : l2dTu ≤ l2uQ := by
              have hpow : 2 ^ l2dTu ≤ 2 ^ l2uQ :=
                Nat.le_trans hl2dTu (Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le TILT_Q u) _) hl2uQ)
              apply Classical.byContradiction; intro hlt; have : 2 ^ l2uQ < 2 ^ l2dTu := Nat.pow_lt_pow_right (by omega) (by omega); omega
            have h2' : log2Dn (TILT_Q - w) ≤ l2uQ := by
              have hpow : 2 ^ log2Dn (TILT_Q - w) ≤ 2 ^ l2uQ :=
                Nat.le_trans (log2Dn_spec hK (by omega) (by have : TILT_Q = 65536 := rfl; omega))
                  (Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le TILT_Q w) _) hl2uQ)
              apply Classical.byContradiction; intro hlt; have : 2 ^ l2uQ < 2 ^ log2Dn (TILT_Q - w) := Nat.pow_lt_pow_right (by omega) (by omega); omega
            dsimp only [cBL, cBR]
            rw [Nat.add_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_left knum h1') (Nat.mul_le_mul_left kden h2')
          have h5 : Nat.blt cBL cBR = false := by
            cases hb : Nat.blt cBL cBR
            · rfl
            · have := Nat.blt_eq.mp hb; omega
          rw [h5] at hchk
          have hineq : Q * (cBL - cBR) + X * kden * dt ≤ S * kden * dst := Nat.ble_eq.mp hchk
          -- Transfer hineq to hexp and invoke ch_of_log_ineq!
          have hexp : nR * cBL + kden * s * cSL + kden * t * cTL ≤ nR * cBR + kden * s * cSR + kden * t * cTR := by
            apply Nat.le_of_mul_le_mul_left _ hQ
            have hmul_in : nR * (Q * (cBL - cBR)) + nR * (X * kden * dt) ≤ nR * (S * kden * dst) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left nR hineq
            have hst_dt : Q * (kden * (s + t) * dt) ≤ nR * (X * kden * dt) := by
              calc Q * (kden * (s + t) * dt) = ((s + t) * Q) * (kden * dt) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ (X * nR) * (kden * dt) := Nat.mul_le_mul_right _ hX
                _ = nR * (X * kden * dt) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            have hs_dst : nR * (S * kden * dst) ≤ Q * (kden * s * dst) := by
              calc nR * (S * kden * dst) = (S * nR) * (kden * dst) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ (s * Q) * (kden * dst) := Nat.mul_le_mul_right _ (Nat.le_of_lt hS)
                _ = Q * (kden * s * dst) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            have hq_comb : Q * (nR * (cBL - cBR)) + Q * (kden * (s + t) * dt) ≤ Q * (kden * s * dst) := by
              have : Q * (nR * (cBL - cBR)) = nR * (Q * (cBL - cBR)) := by simp [Nat.mul_left_comm]
              omega
            have hq_c : nR * (cBL - cBR) + kden * (s + t) * dt ≤ kden * s * dst :=
              Nat.le_of_mul_le_mul_left (by rwa [← Nat.mul_add] at hq_comb) hQ
            have hsub1 : nR * (cBL - cBR) + nR * cBR = nR * cBL := by rw [← Nat.mul_add, Nat.sub_add_cancel hcBR_le]
            have hsub2 : kden * (s + t) * dt = kden * s * dt + kden * t * dt := by rw [Nat.mul_add, Nat.add_mul]
            have hsub3 : dt + cTR = cTL := Nat.sub_add_cancel hdt_ge
            have hsub4 : dst + cSL + cTR = cSR + cTL := by dsimp only [dst]; omega
            have hstep_a : kden * s * dst + kden * s * cSL + kden * s * cTR = kden * s * cSR + kden * s * cTL := by
              rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hsub4]
            have hstep_b : kden * t * dt + kden * t * cTR = kden * t * cTL := by rw [← Nat.mul_add, hsub3]
            have hstep_c : kden * s * dt + kden * s * cTR = kden * s * cTL := by rw [← Nat.mul_add, hsub3]
            have hfinal : nR * cBL + kden * s * cSL + kden * t * cTL ≤ nR * cBR + kden * s * cSR + kden * t * cTR := by
              omega
            exact Nat.mul_le_mul_left Q hfinal
          exact ch_of_log_ineq hK hkd hQ hB_pos (Nat.lt_trans hB_ltQ (Nat.lt_trans hQ_lt (Nat.pow_lt_pow_right (by omega) (by omega))))
            hu_pos hu_lt hw_pos hw_lt hrat hs_le ht_le (Nat.le_of_lt htB)
            hl2uQ hl2dQ hl2upN hl2dpD hl2uTu hl2dTu hl2du hexp
        · rw [h4] at hchk; cases hchk
      · rw [h3] at hchk; cases hchk
    · -- B * knum ≤ S * kden contradicts hhall!
      have hBk : B * knum ≤ S * kden := Nat.ble_eq.mp h2
      have hknum_pos : 0 < knum := by
        cases knum with
        | zero =>
          simp only [Nat.mul_zero] at hhall
          have hs_pos : 0 < s := by
            cases s with | zero => simp at hS | succ _ => omega
          have := Nat.mul_pos hs_pos hkd; omega
        | succ _ => omega
      have h1' : t * knum * Q < B * knum * nR := by
        have := Nat.mul_lt_mul_of_pos_right htB hknum_pos
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h2' : B * knum * nR ≤ S * kden * nR := Nat.mul_le_mul_right nR hBk
      have h3' : S * kden * nR < s * kden * Q := by
        have := Nat.mul_lt_mul_of_pos_right hS hkd
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h4' : s * kden * Q ≤ t * knum * Q := Nat.mul_le_mul_right Q hhall
      omega
  · rw [h1] at hchk; cases hchk

theorem checkChHi_sound
    {K d knum kden pN pD Q X Slo blo bhi l2uQ l2dQ l2upN l2dpD u l2uTu l2dTu l2du w nL nR s t : Nat}
    (hK : K = 2 ^ 16)
    (hchk : checkChHi d knum kden Q X Slo blo bhi l2uQ l2dQ l2upN l2dpD l2uTu l2dTu l2du w = true)
    (hkd : 1 ≤ kden) (hQ : 1 ≤ Q) (hQ_lt : Q < 2 ^ 64) (hnR : 0 < nR)
    (hu : 1 ≤ u) (hu_lt : u < TILT_Q)
    (hrat : nL * kden = nR * knum) (hs_le : s ≤ nL) (ht_le : t ≤ nR)
    (hX : (s + t) * Q ≤ X * nR) (hSlo : Slo * nR ≤ s * Q)
    (hblo : blo * nR ≤ t * Q) (hbhi : t * Q ≤ bhi * nR)
    (hl2uQ : TILT_Q ^ K ≤ 2 ^ l2uQ)
    (hl2dQ : 2 ^ l2dQ ≤ Q ^ K)
    (hl2upN : pN ^ K ≤ 2 ^ l2upN)
    (hl2dpD : 2 ^ l2dpD ≤ pD ^ K)
    (hl2uTu : (TILT_Q - u) ^ K ≤ 2 ^ l2uTu)
    (hl2dTu : 2 ^ l2dTu ≤ (TILT_Q - u) ^ K)
    (hl2du : 2 ^ l2du ≤ u ^ K) :
    pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
  unfold checkChHi at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  cases h1 : (Nat.beq bhi 0 || Nat.ble Q bhi || Nat.blt (2 * w) TILT_Q || Nat.ble TILT_Q w)
  · rw [h1] at hchk
    simp only [Bool.or_eq_false_iff, beq_eq_false, ble_eq_false, blt_eq_false] at h1
    have hbhi_pos : 1 ≤ bhi := by omega
    have hbhi_ltQ : bhi < Q := by omega
    have hw_pos : 1 ≤ w := by have : TILT_Q = 65536 := rfl; omega
    have hw_lt : w < TILT_Q := by omega
    let cBL := (knum + kden) * l2uQ
    let cBR := knum * l2dTu + kden * log2Dn (TILT_Q - w)
    let cSL := l2upN + l2uTu + d * log2Up bhi
    let cSR := l2dpD + l2du + d * l2dQ
    let cTL := log2Up (TILT_Q - w)
    let cTR := log2Dn w
    cases h2 : Nat.blt cTR cTL
    · rw [h2] at hchk
      have hdt_ge : cTL ≤ cTR := (blt_eq_false).mp h2
      let dt := cTR - cTL
      let lhs0 := match Nat.blt cBR cBL with | true => Q * (cBL - cBR) | false => 0
      let rhs0 := match Nat.blt cBL cBR with | true => Q * (cBR - cBL) | false => 0
      have hbal0 : nR * lhs0 + Q * (nR * cBR) = nR * rhs0 + Q * (nR * cBL) := by
        dsimp only [lhs0, rhs0]
        by_cases hlt1 : cBR < cBL
        · have hb1 : Nat.blt cBR cBL = true := Nat.blt_eq.mpr hlt1
          have hb2 : Nat.blt cBL cBR = false := (blt_eq_false).mpr (by omega)
          rw [hb1, hb2]; simp only [Nat.mul_zero, Nat.zero_add]
          rw [← Nat.mul_left_comm Q nR (cBL - cBR), ← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlt1)]
        · by_cases hlt2 : cBL < cBR
          · have hb1 : Nat.blt cBR cBL = false := (blt_eq_false).mpr (by omega)
            have hb2 : Nat.blt cBL cBR = true := Nat.blt_eq.mpr hlt2
            rw [hb1, hb2]; simp only [Nat.mul_zero, Nat.zero_add]
            rw [← Nat.mul_left_comm Q nR (cBR - cBL), ← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlt2)]
          · have heq : cBL = cBR := by omega
            have hb1 : Nat.blt cBR cBL = false := (blt_eq_false).mpr (by omega)
            have hb2 : Nat.blt cBL cBR = false := (blt_eq_false).mpr (by omega)
            simp [hb1, hb2, heq]
      have hblo_dt : nR * (blo * kden * dt) ≤ Q * (kden * t * dt) := by
        calc nR * (blo * kden * dt) = (blo * nR) * (kden * dt) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (t * Q) * (kden * dt) := Nat.mul_le_mul_right _ hblo
          _ = Q * (kden * t * dt) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hexp : nR * cBL + kden * s * cSL + kden * t * cTL ≤ nR * cBR + kden * s * cSR + kden * t * cTR := by
        apply Nat.le_of_mul_le_mul_left _ hQ
        have ht_dt : kden * t * dt + kden * t * cTL = kden * t * cTR := by rw [← Nat.mul_add, Nat.sub_add_cancel hdt_ge]
        cases h3 : Nat.ble cSL cSR
        · rw [h3] at hchk
          have hcSL_gt : cSR < cSL := by have := (ble_eq_false).mp h3; omega
          have hineq : lhs0 + natMin ((X - blo) * kden) (knum * Q) * (cSL - cSR) ≤ rhs0 + blo * kden * dt :=
            Nat.ble_eq.mp hchk
          have hsHi : Q * (kden * s) ≤ natMin ((X - blo) * kden) (knum * Q) * nR := by
            rw [natMin_eq_min]
            by_cases hm : (X - blo) * kden ≤ knum * Q
            · rw [Nat.min_eq_left hm]
              have hsQ : s * Q ≤ (X - blo) * nR := by
                have hst : s * Q + t * Q ≤ X * nR := by rw [← Nat.add_mul]; exact hX
                have hxb : blo ≤ X := by
                  apply Classical.byContradiction; intro hlt
                  have : X * nR < blo * nR := Nat.mul_lt_mul_of_pos_right (by omega) hnR
                  omega
                have : (X - blo) * nR + blo * nR = X * nR := by rw [← Nat.add_mul, Nat.sub_add_cancel hxb]
                omega
              calc Q * (kden * s) = (s * Q) * kden := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ ((X - blo) * nR) * kden := Nat.mul_le_mul_right kden hsQ
                _ = (X - blo) * kden * nR := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            · rw [Nat.min_eq_right (by omega)]
              calc Q * (kden * s) = Q * (s * kden) := by rw [Nat.mul_comm kden s]
                _ ≤ Q * (nL * kden) := Nat.mul_le_mul_left Q (Nat.mul_le_mul_right kden hs_le)
                _ = knum * Q * nR := by rw [hrat]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have hmul_in := Nat.mul_le_mul_left nR hineq
          rw [Nat.mul_add, Nat.mul_add] at hmul_in
          have hs_term : Q * (kden * s * (cSL - cSR)) ≤ nR * (natMin ((X - blo) * kden) (knum * Q) * (cSL - cSR)) := by
            calc Q * (kden * s * (cSL - cSR)) = (Q * (kden * s)) * (cSL - cSR) := (Nat.mul_assoc ..).symm
              _ ≤ (natMin ((X - blo) * kden) (knum * Q) * nR) * (cSL - cSR) := Nat.mul_le_mul_right _ hsHi
              _ = nR * (natMin ((X - blo) * kden) (knum * Q) * (cSL - cSR)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have hsr_sub : Q * (kden * s * (cSL - cSR)) + Q * (kden * s * cSR) = Q * (kden * s * cSL) := by
            rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hcSL_gt)]
          have hq_dt : Q * (kden * t * dt) + Q * (kden * t * cTL) = Q * (kden * t * cTR) := by
            rw [← Nat.mul_add, ht_dt]
          rw [Nat.mul_add Q (nR * cBL + kden * s * cSL) (kden * t * cTL),
              Nat.mul_add Q (nR * cBL) (kden * s * cSL),
              Nat.mul_add Q (nR * cBR + kden * s * cSR) (kden * t * cTR),
              Nat.mul_add Q (nR * cBR) (kden * s * cSR)]
          apply Nat.le_of_add_le_add_left (a := nR * rhs0)
          calc nR * rhs0 + (Q * (nR * cBL) + Q * (kden * s * cSL) + Q * (kden * t * cTL))
              = (nR * rhs0 + Q * (nR * cBL)) + Q * (kden * s * (cSL - cSR)) + Q * (kden * s * cSR) + Q * (kden * t * cTL) := by
                  rw [← hsr_sub]; simp [Nat.add_assoc]
            _ = nR * lhs0 + Q * (nR * cBR) + Q * (kden * s * (cSL - cSR)) + Q * (kden * s * cSR) + Q * (kden * t * cTL) := by
                  rw [← hbal0]
            _ = (nR * lhs0 + Q * (kden * s * (cSL - cSR))) + (Q * (nR * cBR) + Q * (kden * s * cSR) + Q * (kden * t * cTL)) := by
                  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ ≤ (nR * lhs0 + nR * (natMin ((X - blo) * kden) (knum * Q) * (cSL - cSR))) +
                  (Q * (nR * cBR) + Q * (kden * s * cSR) + Q * (kden * t * cTL)) :=
                  Nat.add_le_add_right (Nat.add_le_add_left hs_term _) _
            _ ≤ (nR * rhs0 + nR * (blo * kden * dt)) +
                  (Q * (nR * cBR) + Q * (kden * s * cSR) + Q * (kden * t * cTL)) :=
                  Nat.add_le_add_right hmul_in _
            _ ≤ (nR * rhs0 + Q * (kden * t * dt)) +
                  (Q * (nR * cBR) + Q * (kden * s * cSR) + Q * (kden * t * cTL)) :=
                  Nat.add_le_add_right (Nat.add_le_add_left hblo_dt _) _
            _ = nR * rhs0 + (Q * (nR * cBR) + Q * (kden * s * cSR) + (Q * (kden * t * dt) + Q * (kden * t * cTL))) := by
                  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = nR * rhs0 + (Q * (nR * cBR) + Q * (kden * s * cSR) + Q * (kden * t * cTR)) := by rw [hq_dt]
        · rw [h3] at hchk
          have hcSL_le : cSL ≤ cSR := Nat.ble_eq.mp h3
          have hineq : lhs0 ≤ rhs0 + blo * kden * dt + Slo * kden * (cSR - cSL) := Nat.ble_eq.mp hchk
          have hmul_in := Nat.mul_le_mul_left nR hineq
          rw [Nat.mul_add, Nat.mul_add] at hmul_in
          have hs_term : nR * (Slo * kden * (cSR - cSL)) ≤ Q * (kden * s * (cSR - cSL)) := by
            calc nR * (Slo * kden * (cSR - cSL)) = (Slo * nR) * (kden * (cSR - cSL)) := by
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ ≤ (s * Q) * (kden * (cSR - cSL)) := Nat.mul_le_mul_right _ hSlo
              _ = Q * (kden * s * (cSR - cSL)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have hsr_sub : Q * (kden * s * (cSR - cSL)) + Q * (kden * s * cSL) = Q * (kden * s * cSR) := by
            rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hcSL_le]
          have hq_dt : Q * (kden * t * dt) + Q * (kden * t * cTL) = Q * (kden * t * cTR) := by
            rw [← Nat.mul_add, ht_dt]
          rw [Nat.mul_add Q (nR * cBL + kden * s * cSL) (kden * t * cTL),
              Nat.mul_add Q (nR * cBL) (kden * s * cSL),
              Nat.mul_add Q (nR * cBR + kden * s * cSR) (kden * t * cTR),
              Nat.mul_add Q (nR * cBR) (kden * s * cSR)]
          apply Nat.le_of_add_le_add_left (a := nR * rhs0)
          calc nR * rhs0 + (Q * (nR * cBL) + Q * (kden * s * cSL) + Q * (kden * t * cTL))
              = (nR * rhs0 + Q * (nR * cBL)) + (Q * (kden * s * cSL) + Q * (kden * t * cTL)) := by simp [Nat.add_assoc]
            _ = (nR * lhs0 + Q * (nR * cBR)) + (Q * (kden * s * cSL) + Q * (kden * t * cTL)) := by rw [← hbal0]
            _ = nR * lhs0 + (Q * (nR * cBR) + Q * (kden * s * cSL) + Q * (kden * t * cTL)) := by simp [Nat.add_assoc]
            _ ≤ (nR * rhs0 + nR * (blo * kden * dt) + nR * (Slo * kden * (cSR - cSL))) +
                  (Q * (nR * cBR) + Q * (kden * s * cSL) + Q * (kden * t * cTL)) :=
                  Nat.add_le_add_right hmul_in _
            _ ≤ (nR * rhs0 + Q * (kden * t * dt) + Q * (kden * s * (cSR - cSL))) +
                  (Q * (nR * cBR) + Q * (kden * s * cSL) + Q * (kden * t * cTL)) :=
                  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hblo_dt _) hs_term) _
            _ = nR * rhs0 + (Q * (nR * cBR) + (Q * (kden * s * (cSR - cSL)) + Q * (kden * s * cSL)) +
                  (Q * (kden * t * dt) + Q * (kden * t * cTL))) := by
                  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = nR * rhs0 + (Q * (nR * cBR) + Q * (kden * s * cSR) + Q * (kden * t * cTR)) := by rw [hsr_sub, hq_dt]
      exact ch_of_log_ineq hK hkd hQ hbhi_pos (Nat.lt_trans hbhi_ltQ (Nat.lt_trans hQ_lt (Nat.pow_lt_pow_right (by omega) (by omega))))
        hu hu_lt hw_pos hw_lt hrat hs_le ht_le hbhi
        hl2uQ hl2dQ hl2upN hl2dpD hl2uTu hl2dTu hl2du hexp
    · rw [h2] at hchk; cases hchk
  · rw [h1] at hchk; cases hchk

theorem chEntryOk_sound
    {d knum kden pN pD Q X S nL nR s t : Nat}
    (hchk : chEntryOk d knum kden pN pD Q X S = true)
    (hkn : 1 ≤ knum) (hkd : 1 ≤ kden) (hpN : 1 ≤ pN) (hpD : 1 ≤ pD) (hQ : 1 ≤ Q)
    (hQ_lt : Q < 2 ^ 64) (hpN_lt : pN < 2 ^ 64) (hpD_lt : pD < 2 ^ 64)
    (hnR : 0 < nR) (hrat : nL * kden = nR * knum)
    (_hs_pos : 1 ≤ s) (hs_le : s ≤ nL) (ht_le : t ≤ nR) (hhall : s * kden ≤ t * knum)
    (hX : (s + t) * Q ≤ X * nR) (hS : S * nR < s * Q) :
    pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
  have hXS : S < X := by
    have : S * nR < X * nR := Nat.lt_of_lt_of_le hS (Nat.le_trans (Nat.mul_le_mul_right Q (Nat.le_add_right s t)) hX)
    exact Nat.lt_of_mul_lt_mul_right this
  have hSk : S * kden < knum * Q := by
    have h1 : S * kden * nR < s * kden * Q := by
      have := Nat.mul_lt_mul_of_pos_right hS hkd
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    have h2 : s * kden * Q ≤ knum * Q * nR := by
      calc s * kden * Q ≤ nL * kden * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right kden hs_le)
        _ = knum * Q * nR := by rw [hrat]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 h2)
  unfold chEntryOk at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
  have hb1 : Nat.ble X S = false := (ble_eq_false).mpr (by omega)
  have hb2 : Nat.ble (knum * Q) (S * kden) = false := (ble_eq_false).mpr (by omega)
  rw [hb1, hb2] at hchk
  cases hb3 : (Nat.beq S 0 || Nat.ble (S + Q) X)
  · rw [hb3] at hchk
    simp only [Bool.or_eq_false_iff, beq_eq_false, ble_eq_false] at hb3
    let B := X - S
    have htB : t * Q < B * nR := by
      have : s * Q + t * Q ≤ X * nR := by rw [← Nat.add_mul]; exact hX
      have : B * nR + S * nR = X * nR := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hXS)]
      omega
    have hBk : ¬ (B * knum ≤ S * kden) := by
      intro hle
      have h1' : t * knum * Q < B * knum * nR := by
        have := Nat.mul_lt_mul_of_pos_right htB hkn
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h2' : B * knum * nR ≤ S * kden * nR := Nat.mul_le_mul_right nR hle
      have h3' : S * kden * nR < s * kden * Q := by
        have := Nat.mul_lt_mul_of_pos_right hS hkd
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h4' : s * kden * Q ≤ t * knum * Q := Nat.mul_le_mul_right Q hhall
      omega
    have hb4 : Nat.ble (B * knum) (S * kden) = false := ble_eq_false.mpr (by omega)
    rw [hb4] at hchk
    let denom := knum * Q
    let uRaw := (S * kden * TILT_Q + denom / 2) / denom
    let u := natMax 1 (natMin (TILT_Q - 1) uRaw)
    have hu_pos : 1 ≤ u := by dsimp only [u]; rw [natMax_eq_max]; exact Nat.le_max_left ..
    have hu_lt : u < TILT_Q := by
      dsimp only [u]; rw [natMax_eq_max, natMin_eq_min]
      have : TILT_Q = 65536 := rfl
      omega
    have hT_lt : TILT_Q < 2 ^ 128 := by decide
    have h64_128 : (2 : Nat) ^ 64 < 2 ^ 128 := by decide
    have hbody : ∀ K : Nat, K = 2 ^ 16 →
        pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
      intro K hK
      have hl2uQ : TILT_Q ^ K ≤ 2 ^ (log2Up TILT_Q) := log2Up_spec hK (by decide) hT_lt
      have hl2dQ : 2 ^ eagerReduce (log2Dn Q) ≤ Q ^ K := log2Dn_spec hK hQ (by omega)
      have hl2upN : pN ^ K ≤ 2 ^ eagerReduce (log2Up pN) := log2Up_spec hK hpN (by omega)
      have hl2dpD : 2 ^ eagerReduce (log2Dn pD) ≤ pD ^ K := log2Dn_spec hK hpD (by omega)
      have hl2uTu : (TILT_Q - u) ^ K ≤ 2 ^ eagerReduce (log2Up (TILT_Q - u)) := log2Up_spec hK (by omega) (by omega)
      have hl2dTu : 2 ^ eagerReduce (log2Dn (TILT_Q - u)) ≤ (TILT_Q - u) ^ K := log2Dn_spec hK (by omega) (by omega)
      have hl2du : 2 ^ eagerReduce (log2Dn u) ≤ u ^ K := log2Dn_spec hK hu_pos (by omega)
      rw [eagerReduce_eq (log2Up TILT_Q)] at hchk
      cases h2B : Nat.ble (2 * B) Q
      · rw [h2B] at hchk
        let halfQ := Q / 2
        let halfT := TILT_Q / 2
        cases hfirst : checkChHi d knum kden Q X S 0 halfQ (log2Up TILT_Q) (eagerReduce (log2Dn Q))
            (eagerReduce (log2Up pN)) (eagerReduce (log2Dn pD)) (eagerReduce (log2Up (TILT_Q - u)))
            (eagerReduce (log2Dn (TILT_Q - u))) (eagerReduce (log2Dn u)) halfT
        · rw [hfirst] at hchk; cases hchk
        · rw [hfirst] at hchk
          by_cases ht_half : t * Q ≤ halfQ * nR
          · exact checkChHi_sound hK hfirst hkd hQ hQ_lt hnR hu_pos hu_lt hrat hs_le ht_le hX (Nat.le_of_lt hS)
              (by simp) ht_half hl2uQ hl2dQ hl2upN hl2dpD hl2uTu hl2dTu hl2du
          · -- `halfQ * nR < t * Q < B * nR`: walk the 16-step `go` loop!
            have hgo_sound : ∀ rem k cur,
                halfQ + (B - halfQ) * k / 16 ≤ cur → cur * nR ≤ t * Q →
                k + rem = 16 →
                chEntryOk.go d knum kden Q X S B (log2Up TILT_Q) (eagerReduce (log2Dn Q))
                  (eagerReduce (log2Up pN)) (eagerReduce (log2Dn pD)) (eagerReduce (log2Up (TILT_Q - u)))
                  (eagerReduce (log2Dn (TILT_Q - u))) (eagerReduce (log2Dn u)) halfQ halfT (B - halfQ) rem k cur = true →
                pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
              intro rem
              induction rem with
              | zero =>
                intro k cur hcur_ge hcur_le hsum _
                have hk16 : k = 16 := by omega
                subst hk16
                have hB_ge_half : halfQ ≤ B := by
                  have := (ble_eq_false).mp h2B; dsimp only [halfQ]; omega
                have hcur_B : B ≤ cur := by
                  rw [Nat.mul_div_cancel _ (by omega : 0 < 16), Nat.add_sub_of_le hB_ge_half] at hcur_ge
                  exact hcur_ge
                have : B * nR ≤ t * Q := Nat.le_trans (Nat.mul_le_mul_right nR hcur_B) hcur_le
                omega
              | succ rem ih =>
                intro k cur hcur_ge hcur_le hsum hgo
                unfold chEntryOk.go at hgo
                simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hgo
                cases hBc : Nat.ble B cur
                · rw [hBc] at hgo
                  let nxtRaw := halfQ + ceilDiv ((B - halfQ) * (k + 1)) 16
                  let nxt := natMin B nxtRaw
                  cases hnc : Nat.ble nxt cur
                  · rw [hnc] at hgo
                    let wRaw := (cur * TILT_Q + halfQ) / Q
                    let w := natMax halfT (natMin (TILT_Q - 1) wRaw)
                    cases hstep : eagerReduce (checkChHi d knum kden Q X S cur nxt (log2Up TILT_Q)
                        (eagerReduce (log2Dn Q)) (eagerReduce (log2Up pN)) (eagerReduce (log2Dn pD))
                        (eagerReduce (log2Up (TILT_Q - u))) (eagerReduce (log2Dn (TILT_Q - u)))
                        (eagerReduce (log2Dn u)) w)
                    · rw [hstep] at hgo; cases hgo
                    · rw [hstep] at hgo
                      by_cases htnxt : t * Q ≤ nxt * nR
                      · rw [eagerReduce_eq] at hstep
                        exact checkChHi_sound hK hstep hkd hQ hQ_lt hnR hu_pos hu_lt hrat hs_le ht_le hX (Nat.le_of_lt hS)
                          hcur_le htnxt hl2uQ hl2dQ hl2upN hl2dpD hl2uTu hl2dTu hl2du
                      · have hnxt_ge : halfQ + (B - halfQ) * (k + 1) / 16 ≤ nxt := by
                          dsimp only [nxt, nxtRaw]; rw [natMin_eq_min]
                          have hB_ge_half : halfQ ≤ B := by have := (ble_eq_false).mp h2B; dsimp only [halfQ]; omega
                          have h1' : (B - halfQ) * (k + 1) / 16 ≤ ceilDiv ((B - halfQ) * (k + 1)) 16 := by
                            have hsp := ceilDiv_spec (a := (B - halfQ) * (k + 1)) (b := 16) (by omega)
                            have hdm := Nat.mul_div_le ((B - halfQ) * (k + 1)) 16
                            omega
                          have h2' : (B - halfQ) * (k + 1) / 16 ≤ B - halfQ := by
                            have hle16 : (B - halfQ) * (k + 1) ≤ (B - halfQ) * 16 := Nat.mul_le_mul_left _ (by omega)
                            have := Nat.div_le_div_right (c := 16) hle16
                            rwa [Nat.mul_div_cancel _ (by omega : 0 < 16)] at this
                          omega
                        exact ih (k + 1) nxt hnxt_ge (by omega) (by omega) hgo
                  · rw [hnc] at hgo
                    have hnxt_le_cur : nxt ≤ cur := Nat.ble_eq.mp hnc
                    have hnxt_ge : halfQ + (B - halfQ) * (k + 1) / 16 ≤ nxt := by
                      dsimp only [nxt, nxtRaw]; rw [natMin_eq_min]
                      have hB_ge_half : halfQ ≤ B := by have := (ble_eq_false).mp h2B; dsimp only [halfQ]; omega
                      have h1' : (B - halfQ) * (k + 1) / 16 ≤ ceilDiv ((B - halfQ) * (k + 1)) 16 := by
                        have hsp := ceilDiv_spec (a := (B - halfQ) * (k + 1)) (b := 16) (by omega)
                        have hdm := Nat.mul_div_le ((B - halfQ) * (k + 1)) 16; omega
                      have h2' : (B - halfQ) * (k + 1) / 16 ≤ B - halfQ := by
                        have hle16 : (B - halfQ) * (k + 1) ≤ (B - halfQ) * 16 := Nat.mul_le_mul_left _ (by omega)
                        have := Nat.div_le_div_right (c := 16) hle16
                        rwa [Nat.mul_div_cancel _ (by omega : 0 < 16)] at this
                      omega
                    exact ih (k + 1) cur (Nat.le_trans hnxt_ge hnxt_le_cur) hcur_le (by omega) hgo
                · have hB_le_cur : B ≤ cur := Nat.ble_eq.mp hBc
                  have : B * nR ≤ t * Q := Nat.le_trans (Nat.mul_le_mul_right nR hB_le_cur) hcur_le
                  omega
            exact hgo_sound 16 0 halfQ (by simp) (by omega) rfl hchk
      · rw [h2B] at hchk
        exact checkChLo_sound hK hchk hkd hQ hQ_lt hrat hs_le ht_le hhall hX hS
          hl2uQ hl2dQ hl2upN hl2dpD hl2uTu hl2dTu hl2du
    exact hbody (2 ^ 16) rfl
  · rw [hb3] at hchk; cases hchk

theorem chTinyAOk_sound
    {d knum kden pN pD P D A nL nR s t : Nat}
    (hchk : chTinyAOk d knum kden pN pD P D A = true)
    (hd : 1 ≤ d) (hkn : 1 ≤ knum) (hkd : 1 ≤ kden) (hpN : 1 ≤ pN) (hpD : 1 ≤ pD)
    (hpN_lt : pN < 2 ^ 64) (hpD_lt : pD < 2 ^ 64)
    (hkn_lt : 3 * knum < 2 ^ 64) (hkd_lt : kden < 2 ^ 64) (hD_lt : D < 2 ^ 64) (hA_lt : A < 2 ^ 64)
    (_hnR : 0 < nR) (hrat : nL * kden = nR * knum)
    (hs_pos : 1 ≤ s) (_hs_le : s ≤ nL) (ht_le : t ≤ nR)
    (hA : (s + t) * A ≤ nR) (hslope : P * (s + t) < D * s) :
    pN ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ pD ^ s * nR ^ (d * s) := by
  unfold chTinyAOk at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  cases h1 : (Nat.beq P 0 || Nat.ble D P || Nat.beq A 0)
  · rw [h1] at hchk
    simp only [Bool.or_eq_false_iff, beq_eq_false, ble_eq_false] at h1
    have hP_pos : 1 ≤ P := by omega
    have hP_ltD : P < D := by omega
    have hA_pos : 1 ≤ A := by omega
    let R := D - P
    have hR_pos : 1 ≤ R := by omega
    cases h2 : (Nat.ble (P * (d - 1)) R || Nat.blt (P * A) R)
    · rw [h2] at hchk
      simp only [Bool.or_eq_false_iff, ble_eq_false, blt_eq_false] at h2
      have hR_lt : R < P * (d - 1) := by omega
      have hR_le_PA : R ≤ P * A := h2.2
      let expA := P * (d - 1) - R
      let expRP := d * P - R
      have hexpRP_eq : expRP = P + expA := by
        dsimp only [expRP, expA]
        have hdP : d * P = P + P * (d - 1) := by
          have h1 : 1 + (d - 1) = d := by omega
          calc d * P = (1 + (d - 1)) * P := by rw [h1]
            _ = 1 * P + (d - 1) * P := Nat.add_mul ..
            _ = P + P * (d - 1) := by rw [Nat.one_mul, Nat.mul_comm]
        omega
      have hlog_ineq :
          P * log2Up pN + P * log2Up (3 * knum) + (R * log2Up 3 + expRP * log2Up R) ≤
          P * log2Dn pD + P * log2Dn kden + (expRP * log2Dn P + expA * log2Dn A) :=
        Nat.ble_eq.mp hchk
      have h64_128 : (2 : Nat) ^ 64 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
      -- From hlog_ineq, extract pure-Nat power inequality:
      -- pN^P * (3*knum)^P * 3^R * R^expRP ≤ pD^P * kden^P * P^expRP * A^expA!
      have hbase_pow : pN ^ P * (3 * knum) ^ P * 3 ^ R * R ^ expRP ≤ pD ^ P * kden ^ P * P ^ expRP * A ^ expA := by
        have hbody : ∀ K : Nat, K = 2 ^ 16 →
            pN ^ P * (3 * knum) ^ P * 3 ^ R * R ^ expRP ≤ pD ^ P * kden ^ P * P ^ expRP * A ^ expA := by
          intro K hK
          apply pow_le_of_pow_le (k := K) (by omega)
          have hL : (pN ^ P * (3 * knum) ^ P * 3 ^ R * R ^ expRP) ^ K ≤
              2 ^ (P * log2Up pN + P * log2Up (3 * knum) + (R * log2Up 3 + expRP * log2Up R)) := by
            rw [Nat.mul_pow (pN ^ P * (3 * knum) ^ P * 3 ^ R), Nat.mul_pow (pN ^ P * (3 * knum) ^ P),
                Nat.mul_pow (pN ^ P), Nat.pow_add, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
            · rw [← Nat.pow_mul pN, Nat.mul_comm P K, Nat.pow_mul pN, Nat.mul_comm P (log2Up pN), Nat.pow_mul 2]
              exact Nat.pow_le_pow_left (log2Up_spec hK hpN (by omega)) P
            · rw [← Nat.pow_mul (3 * knum), Nat.mul_comm P K, Nat.pow_mul (3 * knum), Nat.mul_comm P (log2Up (3 * knum)), Nat.pow_mul 2]
              exact Nat.pow_le_pow_left (log2Up_spec hK (by omega) (by omega)) P
            · rw [← Nat.pow_mul 3, Nat.mul_comm R K, Nat.pow_mul 3, Nat.mul_comm R (log2Up 3), Nat.pow_mul 2]
              exact Nat.pow_le_pow_left (log2Up_spec hK (by omega) (by omega)) R
            · rw [← Nat.pow_mul R, Nat.mul_comm expRP K, Nat.pow_mul R, Nat.mul_comm expRP (log2Up R), Nat.pow_mul 2]
              exact Nat.pow_le_pow_left (log2Up_spec hK hR_pos (by omega)) expRP
          have hR' : 2 ^ (P * log2Dn pD + P * log2Dn kden + (expRP * log2Dn P + expA * log2Dn A)) ≤
              (pD ^ P * kden ^ P * P ^ expRP * A ^ expA) ^ K := by
            rw [Nat.mul_pow (pD ^ P * kden ^ P * P ^ expRP), Nat.mul_pow (pD ^ P * kden ^ P),
                Nat.mul_pow (pD ^ P), Nat.pow_add, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
            · rw [Nat.mul_comm P, Nat.pow_mul 2, ← Nat.pow_mul pD, Nat.mul_comm P, Nat.pow_mul pD]; exact Nat.pow_le_pow_left (log2Dn_spec hK hpD (by omega)) P
            · rw [Nat.mul_comm P, Nat.pow_mul 2, ← Nat.pow_mul kden, Nat.mul_comm P, Nat.pow_mul kden]; exact Nat.pow_le_pow_left (log2Dn_spec hK hkd (by omega)) P
            · rw [Nat.mul_comm expRP, Nat.pow_mul 2, ← Nat.pow_mul P, Nat.mul_comm expRP, Nat.pow_mul P]; exact Nat.pow_le_pow_left (log2Dn_spec hK hP_pos (by omega)) expRP
            · rw [Nat.mul_comm expA, Nat.pow_mul 2, ← Nat.pow_mul A, Nat.mul_comm expA, Nat.pow_mul A]; exact Nat.pow_le_pow_left (log2Dn_spec hK hA_pos (by omega)) expA
          exact Nat.le_trans hL (Nat.le_trans (Nat.pow_le_pow_right (by omega) hlog_ineq) hR')
        exact hbody (2 ^ 16) rfl
      by_cases ht0 : t = 0
      · subst ht0
        have : d * s ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hd hs_pos)
        rw [Nat.zero_pow (by omega)]; simp
      · have ht_pos : 1 ≤ t := by omega
        -- Key relations: P * t ≤ R * s, s * A ≤ nR, P * A * t ≤ R * nR!
        have hPt_le_Rs : P * t ≤ R * s := by
          have : D * s = P * s + R * s := by rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hP_ltD)]
          rw [Nat.mul_add] at hslope; omega
        have hsA_le : s * A ≤ nR := Nat.le_trans (Nat.mul_le_mul_right A (Nat.le_add_right s t)) hA
        have hPAt_le : P * A * t ≤ R * nR := by
          calc P * A * t = (P * t) * A := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (R * s) * A := Nat.mul_le_mul_right A hPt_le_Rs
            _ = R * (s * A) := Nat.mul_assoc ..
            _ ≤ R * nR := Nat.mul_le_mul_left R hsA_le
        -- Raise goal to power P and use choose_mul_pow_le on both choose terms!
        apply pow_le_of_pow_le (k := P) hP_pos
        have hchL := choose_mul_pow_le nL s
        have hchR := choose_mul_pow_le nR t
        have hpos_st : 0 < (s ^ s * t ^ t) ^ P * kden ^ (P * s) * (P ^ expRP * A ^ expA) ^ s :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hs_pos) (Nat.pow_pos ht_pos)))
            (Nat.pow_pos hkd)) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hP_pos) (Nat.pow_pos hA_pos)))
        apply Nat.le_of_mul_le_mul_right _ hpos_st
        have hL1 : (pN ^ s * choose nL s * choose nR t * t ^ (d * s)) ^ P * (s ^ s * t ^ t) ^ P * kden ^ (P * s) ≤
            (pN ^ P * (3 * knum) ^ P) ^ s * 3 ^ (P * t) * nR ^ (P * s + P * t) * t ^ (d * P * s) := by
          have hchL' : (choose nL s * s ^ s) * kden ^ s ≤ (3 * knum) ^ s * nR ^ s := by
            calc choose nL s * s ^ s * kden ^ s ≤ (3 * nL) ^ s * kden ^ s := Nat.mul_le_mul_right _ hchL
              _ = (3 * (nL * kden)) ^ s := by rw [← Nat.mul_pow, Nat.mul_assoc]
              _ = (3 * knum) ^ s * nR ^ s := by rw [hrat, Nat.mul_comm nR knum, ← Nat.mul_assoc, Nat.mul_pow]
          have hchLp := Nat.pow_le_pow_left hchL' P
          have hchRp := Nat.pow_le_pow_left hchR P
          have h1' := Nat.mul_le_mul hchLp hchRp
          have h2' := Nat.mul_le_mul_left ((pN ^ s) ^ P) (Nat.mul_le_mul_right ((t ^ (d * s)) ^ P) h1')
          calc (pN ^ s * choose nL s * choose nR t * t ^ (d * s)) ^ P * (s ^ s * t ^ t) ^ P * kden ^ (P * s)
              = (pN ^ s) ^ P * (((choose nL s * s ^ s * kden ^ s) ^ P * (choose nR t * t ^ t) ^ P) * (t ^ (d * s)) ^ P) := by
                  rw [Nat.mul_pow (pN ^ s * choose nL s * choose nR t), Nat.mul_pow (pN ^ s * choose nL s),
                      Nat.mul_pow (pN ^ s), Nat.mul_pow (s ^ s),
                      Nat.mul_pow (choose nL s * s ^ s), Nat.mul_pow (choose nL s), Nat.mul_pow (choose nR t),
                      ← Nat.pow_mul kden, Nat.mul_comm s P]
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (pN ^ s) ^ P * ((((3 * knum) ^ s * nR ^ s) ^ P * ((3 * nR) ^ t) ^ P) * (t ^ (d * s)) ^ P) := h2'
            _ = (pN ^ P * (3 * knum) ^ P) ^ s * 3 ^ (P * t) * nR ^ (P * s + P * t) * t ^ (d * P * s) := by
                  rw [Nat.mul_pow ((3 * knum) ^ s), Nat.mul_pow 3 nR, Nat.mul_pow (3 ^ t), Nat.mul_pow (pN ^ P),
                      ← Nat.pow_mul pN, ← Nat.pow_mul (3 * knum), ← Nat.pow_mul nR, ← Nat.pow_mul 3,
                      ← Nat.pow_mul nR, ← Nat.pow_mul t, ← Nat.pow_mul pN, ← Nat.pow_mul (3 * knum),
                      Nat.pow_add nR, Nat.mul_comm s P, Nat.mul_comm t P, show d * s * P = d * P * s by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        -- Now bound 3^(P*t) ≤ 3^(R*s) and handle t^(d*P*s) vs s^(P*s) * t^(P*t) * nR^(P*(d-1)*s - P*t):
        have h3t : 3 ^ (P * t) ≤ 3 ^ (R * s) := Nat.pow_le_pow_right (by omega) hPt_le_Rs
        have hrem_exp : expA * s ≤ P * (d - 1) * s - P * t := by
          dsimp only [expA]
          rw [Nat.sub_mul]
          have : R * s ≤ P * (d - 1) * s := Nat.mul_le_mul_right s (Nat.le_of_lt hR_lt)
          omega
        let gap := (P * (d - 1) * s - P * t) - expA * s
        have hts_split : d * P * s = P * t + P * s + expA * s + gap := by
          have hdP : d * P * s = P * s + P * (d - 1) * s := by
            have h1 : 1 + (d - 1) = d := by omega
            calc d * P * s = (1 + (d - 1)) * P * s := by rw [h1]
              _ = (1 * P + (d - 1) * P) * s := by rw [Nat.add_mul]
              _ = P * s + P * (d - 1) * s := by rw [Nat.one_mul, Nat.mul_comm (d - 1) P, Nat.add_mul]
          have hPt_le : P * t ≤ P * (d - 1) * s := Nat.le_trans hPt_le_Rs (Nat.mul_le_mul_right s (Nat.le_of_lt hR_lt))
          omega
        have hnR_split : P * s + P * t + (expA * s + gap) = d * P * s := by omega
        -- Bound t^(P*s) * P^(P*s) ≤ R^(P*s) * s^(P*s), t^(expA*s) * (P*A)^(expA*s) ≤ R^(expA*s) * nR^(expA*s), t^gap ≤ nR^gap!
        have hb_t1 : t ^ (P * s) * P ^ (P * s) ≤ R ^ (P * s) * s ^ (P * s) := by
          rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm t P]; exact Nat.pow_le_pow_left hPt_le_Rs _
        have hb_t2 : t ^ (expA * s) * (P * A) ^ (expA * s) ≤ R ^ (expA * s) * nR ^ (expA * s) := by
          rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm t (P * A)]; exact Nat.pow_le_pow_left hPAt_le _
        have hb_t3 : t ^ gap ≤ nR ^ gap := Nat.pow_le_pow_left ht_le gap
        have ht_comb : t ^ (d * P * s) * (P ^ expRP * A ^ expA) ^ s ≤
            R ^ (expRP * s) * (s ^ s * t ^ t) ^ P * nR ^ (expA * s + gap) := by
          have hLHS_eq : t ^ (d * P * s) * (P ^ expRP * A ^ expA) ^ s =
              t ^ (P * t) * (t ^ (P * s) * P ^ (P * s)) * (t ^ (expA * s) * (P * A) ^ (expA * s)) * t ^ gap := by
            rw [hts_split, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
                hexpRP_eq, Nat.add_mul, Nat.pow_add P, Nat.mul_pow P A]
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [hLHS_eq]
          calc t ^ (P * t) * (t ^ (P * s) * P ^ (P * s)) * (t ^ (expA * s) * (P * A) ^ (expA * s)) * t ^ gap
              ≤ t ^ (P * t) * (R ^ (P * s) * s ^ (P * s)) * (R ^ (expA * s) * nR ^ (expA * s)) * nR ^ gap :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb_t1) hb_t2) hb_t3
            _ = R ^ (expRP * s) * (s ^ s * t ^ t) ^ P * nR ^ (expA * s + gap) := by
                rw [hexpRP_eq, Nat.add_mul, Nat.pow_add R, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
                    Nat.pow_add nR, Nat.mul_comm s P, Nat.mul_comm t P]
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        -- Put hL1, h3t, ht_comb, and (hbase_pow)^s together!
        have hbase_s := Nat.pow_le_pow_left hbase_pow s
        calc (pN ^ s * choose nL s * choose nR t * t ^ (d * s)) ^ P *
              ((s ^ s * t ^ t) ^ P * kden ^ (P * s) * (P ^ expRP * A ^ expA) ^ s)
            = ((pN ^ s * choose nL s * choose nR t * t ^ (d * s)) ^ P * (s ^ s * t ^ t) ^ P * kden ^ (P * s)) *
                (P ^ expRP * A ^ expA) ^ s := by simp [Nat.mul_assoc]
          _ ≤ ((pN ^ P * (3 * knum) ^ P) ^ s * 3 ^ (P * t) * nR ^ (P * s + P * t) * t ^ (d * P * s)) *
                (P ^ expRP * A ^ expA) ^ s := Nat.mul_le_mul_right _ hL1
          _ = (pN ^ P * (3 * knum) ^ P) ^ s * 3 ^ (P * t) * nR ^ (P * s + P * t) *
                (t ^ (d * P * s) * (P ^ expRP * A ^ expA) ^ s) := by simp [Nat.mul_assoc]
          _ ≤ (pN ^ P * (3 * knum) ^ P) ^ s * 3 ^ (R * s) * nR ^ (P * s + P * t) *
                (R ^ (expRP * s) * (s ^ s * t ^ t) ^ P * nR ^ (expA * s + gap)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3t)) ht_comb
          _ = (pN ^ P * (3 * knum) ^ P * 3 ^ R * R ^ expRP) ^ s * (s ^ s * t ^ t) ^ P * nR ^ (d * P * s) := by
                rw [Nat.mul_pow (pN ^ P * (3 * knum) ^ P * 3 ^ R), Nat.mul_pow (pN ^ P * (3 * knum) ^ P),
                    ← Nat.pow_mul 3, ← Nat.pow_mul R, ← hnR_split, Nat.pow_add nR (P * s + P * t) (expA * s + gap)]
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (pD ^ P * kden ^ P * P ^ expRP * A ^ expA) ^ s * (s ^ s * t ^ t) ^ P * nR ^ (d * P * s) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbase_s)
          _ = (pD ^ s * nR ^ (d * s)) ^ P * ((s ^ s * t ^ t) ^ P * kden ^ (P * s) * (P ^ expRP * A ^ expA) ^ s) := by
                rw [Nat.mul_pow (pD ^ P * kden ^ P * P ^ expRP), Nat.mul_pow (pD ^ P * kden ^ P),
                    Nat.mul_pow (pD ^ P), Nat.mul_pow (pD ^ s), Nat.mul_pow (P ^ expRP),
                    ← Nat.pow_mul pD, ← Nat.pow_mul kden, ← Nat.pow_mul pD, ← Nat.pow_mul nR,
                    Nat.mul_comm P s, show d * s * P = d * P * s by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · rw [h2] at hchk; cases hchk
  · rw [h1] at hchk; cases hchk

theorem verifySlopeBoxes_sound
    {d knum kden xmNum xmDen P D tinyA : Nat} {boxes : List (Nat × Nat × Nat)}
    (hchk : verifySlopeBoxes d knum kden xmNum xmDen P D tinyA boxes = true)
    (hd : 1 ≤ d) (hkn : 1 ≤ knum) (hkd : 1 ≤ kden) (hxmD : 0 < xmDen)
    (hkn_lt : 3 * knum < 2 ^ 64) (hkd_lt : kden < 2 ^ 64) (hD_lt : D < 2 ^ 64) (hA_lt : tinyA < 2 ^ 64)
    (hQ_lt : ∀ b ∈ boxes, 1 ≤ b.1 ∧ b.1 < 2 ^ 64)
    {nL nR s t : Nat} (hnR : 0 < nR) (hrat : nL * kden = nR * knum)
    (hs_pos : 1 ≤ s) (hs_le : s ≤ nL) (ht_le : t ≤ nR) (hhall : s * kden ≤ t * knum)
    (hxm : (s + t) * xmDen ≤ xmNum * nR) (hslope : P * (s + t) < D * s) :
    400 ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ 199 ^ s * nR ^ (d * s) := by
  unfold verifySlopeBoxes at hchk
  cases htiny : chTinyAOk d knum kden 400 199 P D tinyA
  · rw [htiny] at hchk; cases hchk
  · rw [htiny] at hchk
    by_cases hsmall : (s + t) * tinyA ≤ nR
    · exact chTinyAOk_sound htiny hd hkn hkd (by omega) (by omega) (by decide) (by decide)
        hkn_lt hkd_lt hD_lt hA_lt hnR hrat hs_pos hs_le ht_le hsmall hslope
    · have hgo : ∀ (curN curD : Nat) (bs : List (Nat × Nat × Nat)),
          curN * nR < (s + t) * curD →
          (∀ b ∈ bs, 1 ≤ b.1 ∧ b.1 < 2 ^ 64) →
          verifySlopeBoxes.go d knum kden xmNum xmDen P D curN curD bs = true →
          400 ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ 199 ^ s * nR ^ (d * s) := by
        intro curN curD bs
        induction bs generalizing curN curD with
        | nil =>
          intro hgt _ hfin
          unfold verifySlopeBoxes.go at hfin
          have hle := Nat.ble_eq.mp hfin
          have h1 : xmNum * curD * nR ≤ curN * xmDen * nR := Nat.mul_le_mul_right nR hle
          have h2 : curN * nR * xmDen < (s + t) * curD * xmDen := Nat.mul_lt_mul_of_pos_right hgt hxmD
          have h3 : (s + t) * xmDen * curD ≤ xmNum * nR * curD := Nat.mul_le_mul_right curD hxm
          have e1 : curN * xmDen * nR = curN * nR * xmDen := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have e2 : (s + t) * curD * xmDen = (s + t) * xmDen * curD := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have e3 : xmNum * nR * curD = xmNum * curD * nR := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          omega
        | cons b rest ih =>
          rcases b with ⟨Qs, xlo, xhi⟩
          intro hgt hbQ hstep
          unfold verifySlopeBoxes.go at hstep
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hstep
          have ⟨hQs_pos, hQs_lt⟩ := hbQ (Qs, xlo, xhi) (List.mem_cons_self ..)
          cases hok : (Nat.ble (xlo * curD) (curN * Qs) && Nat.blt xlo xhi &&
              eagerReduce (chEntryOk d knum kden 400 199 Qs xhi ((P * xlo) / D)))
          · rw [hok] at hstep; cases hstep
          · rw [hok] at hstep
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, eagerReduce_eq] at hok
            rcases hok with ⟨⟨hlink, _⟩, hbox⟩
            by_cases hin : (s + t) * Qs ≤ xhi * nR
            · -- Check `(P * xlo / D) * nR < s * Qs`!
              have hxlo_lt : xlo * nR < (s + t) * Qs := by
                have hcurD_pos : 0 < curD := by
                  cases curD with | zero => simp at hgt | succ _ => omega
                apply Nat.lt_of_mul_lt_mul_right (a := curD)
                calc xlo * nR * curD = (xlo * curD) * nR := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ ≤ (curN * Qs) * nR := Nat.mul_le_mul_right nR hlink
                  _ = (curN * nR) * Qs := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ < ((s + t) * curD) * Qs := Nat.mul_lt_mul_of_pos_right hgt hQs_pos
                  _ = (s + t) * Qs * curD := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              have hS_lt : ((P * xlo) / D) * nR < s * Qs := by
                have hD_pos : 0 < D := by
                  cases D with | zero => simp at hslope | succ _ => omega
                apply Nat.lt_of_mul_lt_mul_left (a := D)
                have hdiv : D * ((P * xlo) / D) ≤ P * xlo := Nat.mul_div_le (P * xlo) D
                calc D * (((P * xlo) / D) * nR) = (D * ((P * xlo) / D)) * nR := (Nat.mul_assoc ..).symm
                  _ ≤ (P * xlo) * nR := Nat.mul_le_mul_right nR hdiv
                  _ = P * (xlo * nR) := Nat.mul_assoc ..
                  _ ≤ P * ((s + t) * Qs) := Nat.mul_le_mul_left P (Nat.le_of_lt hxlo_lt)
                  _ = (P * (s + t)) * Qs := (Nat.mul_assoc ..).symm
                  _ < (D * s) * Qs := Nat.mul_lt_mul_of_pos_right hslope hQs_pos
                  _ = D * (s * Qs) := Nat.mul_assoc ..
              exact chEntryOk_sound hbox hkn hkd (by omega) (by omega) hQs_pos hQs_lt
                (by decide) (by decide) hnR hrat hs_pos hs_le ht_le hhall hin hS_lt
            · exact ih xhi Qs (by omega) (fun b' hb' => hbQ b' (List.mem_cons_of_mem _ hb')) hstep
      exact hgo 1 tinyA boxes (by rw [Nat.one_mul]; omega) hQ_lt hchk

/-- Soundness of `verifyCurveChunk` for `lookupHalfSym` (`twoSided = true`, balanced `(m, m)` halver):
    if all chunks covering `[0, G + 1)` pass, then every bad `(s, t)` with `s + t ≤ m` violating the
    curve `lookupHalfSym G packed (ceilDiv (k * SC) m)` satisfies the `33/100` Chernoff inequality! -/
theorem lookupHalfSym_ch_sound
    {d G packed : Nat} (hG : 0 < G)
    (hcurve : ∀ i, i ≤ G →
      let v := getCol BITS_V MASK_V packed i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * SC) G
          let cap := natMin SC (ceilDiv xSC 2)
          Nat.ble cap v || chEntryOk d 1 1 100 33 SC xSC v) = true)
    {m s t : Nat} (hm : 0 < m) (hs : 1 ≤ s) (hst : s ≤ t) (hsm : s + t ≤ m)
    (hviol : lookupHalfSym G packed (ceilDiv ((s + t) * SC) m) * m < s * SC) :
    100 ^ s * choose m s * choose m t * t ^ (d * s) ≤ 33 ^ s * m ^ (d * s) := by
  have hSC_pos : 0 < SC := by decide
  let k := s + t
  let xq := ceilDiv (k * SC) m
  have hxq_pos : 0 < xq := by
    have hsp : k * SC ≤ m * xq := ceilDiv_spec hm
    apply Classical.byContradiction; intro h0; have hxq0 : xq = 0 := by omega
    rw [hxq0, Nat.mul_zero] at hsp
    have : 0 < k * SC := Nat.mul_pos (by omega) hSC_pos; omega
  have hxq_le_SC : xq ≤ SC := (ceilDiv_le_iff hm).mpr (Nat.mul_le_mul_right SC hsm)
  have hlk_eq : lookupHalfSym G packed xq = lookupHalfPart G packed xq := by
    unfold lookupHalfSym
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
    have hb0 : Nat.beq xq 0 = false := beq_eq_false.mpr (by omega)
    have hb2 : Nat.ble (2 * SC) xq = false := (ble_eq_false).mpr (by omega)
    have hb1 : Nat.blt SC xq = false := (blt_eq_false).mpr hxq_le_SC
    rw [hb0, hb2, hb1]
  rw [hlk_eq] at hviol
  unfold lookupHalfPart at hviol
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hviol
  rw [natMin_eq_min, natMin_eq_min, eagerReduce_eq] at hviol
  let idx := min G (ceilDiv (xq * G) SC)
  have hidx_le : idx ≤ G := Nat.min_le_left ..
  have hidx_pos : 1 ≤ idx := by
    have hsp := ceilDiv_spec (a := xq * G) (b := SC) hSC_pos
    have : 0 < xq * G := Nat.mul_pos hxq_pos hG
    have : 1 ≤ ceilDiv (xq * G) SC := by
      apply Classical.byContradiction; intro h0
      have hz : ceilDiv (xq * G) SC = 0 := by omega
      rw [hz, Nat.mul_zero] at hsp; omega
    dsimp only [idx]; omega
  have hv_lt : getCol BITS_V MASK_V packed idx * m < s * SC := by
    have h1 : s * SC ≤ ceilDiv xq 2 * m := by
      have h2k : 2 * s ≤ k := by omega
      have hsp1 := ceilDiv_spec (a := k * SC) (b := m) hm
      have hsp2 := ceilDiv_spec (a := xq) (b := 2) (by omega)
      have : 2 * (s * SC) ≤ 2 * (ceilDiv xq 2 * m) := by
        calc 2 * (s * SC) = (2 * s) * SC := (Nat.mul_assoc ..).symm
          _ ≤ k * SC := Nat.mul_le_mul_right SC h2k
          _ ≤ m * xq := hsp1
          _ ≤ m * (2 * ceilDiv xq 2) := Nat.mul_le_mul_left m hsp2
          _ = 2 * (ceilDiv xq 2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    have hmin_eq : min (ceilDiv xq 2) (getCol BITS_V MASK_V packed idx) * m < s * SC := hviol
    by_cases hm2 : ceilDiv xq 2 ≤ getCol BITS_V MASK_V packed idx
    · rw [Nat.min_eq_left hm2] at hmin_eq; omega
    · rw [Nat.min_eq_right (by omega)] at hmin_eq; exact hmin_eq
  have hent := (hcurve idx hidx_le).2
  cases hidx0 : idx with
  | zero => omega
  | succ i' =>
    rw [hidx0] at hent
    simp only [Bool.or_eq_true] at hent
    let xSC := ceilDiv (idx * SC) G
    have hk_le_xSC : k * SC ≤ xSC * m := by
      have hxq_le_xSC : xq ≤ xSC := by
        have hidx_eq : idx = ceilDiv (xq * G) SC := by
          dsimp only [idx]
          apply Nat.min_eq_right
          rw [ceilDiv_le_iff hSC_pos]
          exact Nat.mul_le_mul_right G hxq_le_SC
        have h1 := ceilDiv_spec (a := xq * G) (b := SC) hSC_pos
        have h2 := ceilDiv_spec (a := idx * SC) (b := G) hG
        rw [← hidx_eq] at h1
        have h2' : SC * idx ≤ G * xSC := by rw [Nat.mul_comm SC idx]; exact h2
        have : xq * G ≤ xSC * G := by rw [Nat.mul_comm xSC G]; exact Nat.le_trans h1 h2'
        exact Nat.le_of_mul_le_mul_right this hG
      exact Nat.le_trans (ceilDiv_spec hm) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right m hxq_le_xSC)
    rw [← hidx0] at hent
    rcases hent with hcap | hch
    · have hcap_le : natMin SC (ceilDiv xSC 2) ≤ getCol BITS_V MASK_V packed idx := Nat.ble_eq.mp hcap
      rw [natMin_eq_min] at hcap_le
      have h1 : s * SC ≤ SC * m := by rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (by omega)
      have h2 : s * SC ≤ ceilDiv xSC 2 * m := by
        have hsp2 := ceilDiv_spec (a := xSC) (b := 2) (by omega)
        have : 2 * (s * SC) ≤ 2 * (ceilDiv xSC 2 * m) := by
          calc 2 * (s * SC) = (2 * s) * SC := (Nat.mul_assoc ..).symm
            _ ≤ k * SC := Nat.mul_le_mul_right SC (by omega)
            _ ≤ xSC * m := hk_le_xSC
            _ ≤ (2 * ceilDiv xSC 2) * m := Nat.mul_le_mul_right m hsp2
            _ = 2 * (ceilDiv xSC 2 * m) := Nat.mul_assoc ..
        omega
      by_cases hmc : SC ≤ ceilDiv xSC 2
      · rw [Nat.min_eq_left hmc] at hcap_le
        have := Nat.mul_le_mul_right m hcap_le; omega
      · rw [Nat.min_eq_right (by omega)] at hcap_le
        have := Nat.mul_le_mul_right m hcap_le; omega
    · exact chEntryOk_sound hch (by omega) (by omega) (by omega) (by omega) hSC_pos (by decide)
        (by decide) (by decide) hm (by simp) hs (by omega) (by omega) (by simpa using hst) hk_le_xSC hv_lt

/-- Soundness of `verifyCurveChunk` for `lookupCurve1S` (`twoSided = false`, asymmetric 1-sided halver):
    every bad `(s, t)` violating `lookupCurve1S knum kden xnum xden G packed (ceilDiv ((s + t) * SC) nR)`
    satisfies the `199/400` Chernoff inequality! -/
theorem lookupCurve1S_ch_sound
    {d knum kden xnum xden G packed : Nat} (hkn : 1 ≤ knum) (hkd : 1 ≤ kden) (hxn : 1 ≤ xnum) (hxd : 1 ≤ xden) (hG : 0 < G)
    (hcurve : ∀ i, i ≤ G →
      let v := getCol BITS_V MASK_V packed i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * xnum * SC) (G * xden)
          let cap := natMin (ceilDiv (knum * SC) kden) xSC
          Nat.ble cap v || chEntryOk d knum kden 400 199 SC xSC v) = true)
    {nL nR s t : Nat} (hnR : 0 < nR) (hrat : nL * kden = nR * knum)
    (hs : 1 ≤ s) (hs_le : s ≤ nL) (ht_le : t ≤ nR) (hhall : s * kden ≤ t * knum)
    (hviol : lookupCurve1S knum kden xnum xden G packed (ceilDiv ((s + t) * SC) nR) * nR < s * SC) :
    400 ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ 199 ^ s * nR ^ (d * s) := by
  have hSC_pos : 0 < SC := by decide
  let k := s + t
  let val := ceilDiv (k * SC) nR
  have hval_pos : 0 < val := by
    have hsp := ceilDiv_spec (a := k * SC) (b := nR) hnR
    apply Classical.byContradiction; intro h0; have hv0 : ceilDiv (k * SC) nR = 0 := by omega
    rw [hv0, Nat.mul_zero] at hsp
    have : 0 < k * SC := Nat.mul_pos (by omega) hSC_pos; omega
  unfold lookupCurve1S at hviol
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hviol
  have hb0 : Nat.beq val 0 = false := beq_eq_false.mpr (by omega)
  rw [hb0, eagerReduce_eq, eagerReduce_eq, natMin_eq_min] at hviol
  dsimp only at hviol
  let cap := min (ceilDiv (knum * SC) kden) val
  let idx := ceilDiv (val * G * xden) (SC * xnum)
  -- First show `s * SC ≤ cap * nR` so the `G < idx` branch and `cap ≤ v` branch are impossible!
  have hs_le_cap : s * SC ≤ cap * nR := by
    have h1 : s * SC ≤ ceilDiv (knum * SC) kden * nR := by
      apply Nat.le_of_mul_le_mul_right _ hkd
      calc s * SC * kden = (s * kden) * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (nL * kden) * SC := Nat.mul_le_mul_right SC (Nat.mul_le_mul_right kden hs_le)
        _ = (knum * SC) * nR := by rw [hrat]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (kden * ceilDiv (knum * SC) kden) * nR := Nat.mul_le_mul_right nR (ceilDiv_spec hkd)
        _ = ceilDiv (knum * SC) kden * nR * kden := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h2 : s * SC ≤ val * nR := by
      have hsp := ceilDiv_spec (a := k * SC) (b := nR) hnR
      have : s * SC ≤ k * SC := Nat.mul_le_mul_right SC (Nat.le_add_right s t)
      rw [Nat.mul_comm nR val] at hsp; omega
    dsimp only [cap]
    by_cases hm : ceilDiv (knum * SC) kden ≤ val
    · rw [Nat.min_eq_left hm]; exact h1
    · rw [Nat.min_eq_right (by omega)]; exact h2
  cases hGlt : Nat.blt G idx
  · rw [hGlt, natMin_eq_min] at hviol
    dsimp only at hviol
    have hidx_le : idx ≤ G := (blt_eq_false).mp hGlt
    have hidx_pos : 1 ≤ idx := by
      have hsp := ceilDiv_spec (a := val * G * xden) (b := SC * xnum) (Nat.mul_pos hSC_pos hxn)
      have : 0 < val * G * xden := Nat.mul_pos (Nat.mul_pos hval_pos hG) hxd
      apply Classical.byContradiction; intro h0; have hi0 : ceilDiv (val * G * xden) (SC * xnum) = 0 := by omega
      rw [hi0, Nat.mul_zero] at hsp; omega
    have hv_lt : getCol BITS_V MASK_V packed idx * nR < s * SC := by
      by_cases hm : cap ≤ getCol BITS_V MASK_V packed idx
      · rw [Nat.min_eq_left hm] at hviol; omega
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hm))] at hviol; exact hviol
    have hent := (hcurve idx hidx_le).2
    cases hidx0 : idx with
    | zero => omega
    | succ i' =>
      rw [hidx0] at hent
      simp only [Bool.or_eq_true] at hent
      rw [← hidx0] at hent
      let xSC := ceilDiv (idx * xnum * SC) (G * xden)
      have hval_le_xSC : val ≤ xSC := by
        have h1 := ceilDiv_spec (a := val * G * xden) (b := SC * xnum) (Nat.mul_pos hSC_pos hxn)
        have h2 := ceilDiv_spec (a := idx * xnum * SC) (b := G * xden) (Nat.mul_pos hG hxd)
        have h3 : val * (G * xden) ≤ xSC * (G * xden) := by
          calc val * (G * xden) = val * G * xden := (Nat.mul_assoc ..).symm
            _ ≤ (SC * xnum) * idx := h1
            _ = idx * xnum * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (G * xden) * xSC := h2
            _ = xSC * (G * xden) := Nat.mul_comm _ _
        exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos hG hxd)
      have hk_le_xSC : k * SC ≤ xSC * nR :=
        Nat.le_trans (ceilDiv_spec hnR) (by rw [Nat.mul_comm nR val]; exact Nat.mul_le_mul_right nR hval_le_xSC)
      rcases hent with hcap | hch
      · have hcap_le : natMin (ceilDiv (knum * SC) kden) xSC ≤ getCol BITS_V MASK_V packed idx := Nat.ble_eq.mp hcap
        rw [natMin_eq_min] at hcap_le
        have hcap_le2 : cap ≤ getCol BITS_V MASK_V packed idx :=
          Nat.le_trans (by dsimp only [cap]; omega) hcap_le
        have := Nat.mul_le_mul_right nR hcap_le2; omega
      · exact chEntryOk_sound hch hkn hkd (by omega) (by omega) hSC_pos (by decide)
          (by decide) (by decide) hnR hrat hs hs_le ht_le hhall hk_le_xSC hv_lt
  · rw [hGlt] at hviol; dsimp only at hviol; exact absurd hviol (Nat.not_lt_of_ge hs_le_cap)

private def corePeelBoundAux (Mb rtpUp x2m rtcDn ns m : Nat) : Nat → Nat → Nat
  | 0, k => k
  | q + 1, k =>
    let prev := corePeelBoundAux Mb rtpUp x2m rtcDn ns m q k
    let yh := rtpUp - (x2m * q) / ns
    let xh := ceilDiv (x2m * (q + 1)) ns
    let y1Max := rtcDn / Mb - xh
    if k * SC ≤ yh * (Mb * m) then min prev ((y1Max * (Mb * m)) / SC) else prev

/-- Soundness of `verifyCorePeelB`: guarantees existence of an asymmetric 1-sided `(m, (Mb - 1) * m)`
    halver `H` (`H.length ≤ dB * m`) such that for every `x` (`A2` ones) with `x * SC ≤ x2m * (Mb * m)`
    and `(x + ones(B)) * SC ≤ rtpUp * (Mb * m)`, we get `Mb * (x + ones(B1)) * SC ≤ rtcDn * (Mb * m)`! -/
theorem verifyCorePeelB_exists
    {Mb dB rtpUp x2m rtcDn ns : Nat}
    (hchk : verifyCorePeelB Mb dB rtpUp x2m rtcDn ns = true)
    (hMb : 2 ≤ Mb) (hdB : 1 ≤ dB) (hdvd : (Mb - 1) ∣ dB) (hns : 1 ≤ ns)
    (m : Nat) (hm : 0 < m) :
    ∃ net : List (Nat × Nat),
      IsAsymBipNet m ((Mb - 1) * m) net ∧
      net.length ≤ dB * m ∧
      ∀ v : Nat → Bool, ∀ x : Nat,
        x * SC ≤ x2m * (Mb * m) →
        (x + countOnesRange 0 (Mb * m) v) * SC ≤ rtpUp * (Mb * m) →
        (x + countOnesRange 0 m (applyCEs net v)) * SC ≤ rtcDn * m := by
  have hSC_pos : 0 < SC := by decide
  let kden := Mb - 1
  have hkd : 1 ≤ kden := by omega
  let nL := m
  let nR := kden * m
  have hnR : 0 < nR := Nat.mul_pos hkd hm
  have htot_m : nL + nR = Mb * m := by
    dsimp only [nL, nR, kden]
    rw [Nat.sub_mul, Nat.one_mul]; have : m ≤ Mb * m := Nat.le_mul_of_pos_left m (by omega); omega
  -- Define monotone threshold `sBound k`: min over all `q < ns` with `k * SC ≤ yh_q * (Mb * m)` of `y1Max_q * (Mb * m) / SC`!
  let yhQ (q : Nat) : Nat := rtpUp - (x2m * q) / ns
  let xhQ (q : Nat) : Nat := ceilDiv (x2m * (q + 1)) ns
  let y1MaxQ (q : Nat) : Nat := rtcDn / Mb - xhQ q
  let sBound (k : Nat) : Nat := corePeelBoundAux Mb rtpUp x2m rtcDn ns m ns k
  have hmono : ∀ n k1 k2, k1 ≤ k2 →
      corePeelBoundAux Mb rtpUp x2m rtcDn ns m n k1 ≤ corePeelBoundAux Mb rtpUp x2m rtcDn ns m n k2 := by
    intro n
    induction n with
    | zero => intro k1 k2 h; exact h
    | succ q ih =>
      intro k1 k2 h
      have hih := ih k1 k2 h
      simp only [corePeelBoundAux]
      by_cases c2 : k2 * SC ≤ (rtpUp - (x2m * q) / ns) * (Mb * m)
      · have c1 : k1 * SC ≤ (rtpUp - (x2m * q) / ns) * (Mb * m) := Nat.le_trans (Nat.mul_le_mul_right SC h) c2
        simp only [c1, c2, ↓reduceIte]; omega
      · by_cases c1 : k1 * SC ≤ (rtpUp - (x2m * q) / ns) * (Mb * m)
        · simp only [c1, c2, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left ..) hih
        · simp only [c1, c2, ↓reduceIte]; exact hih
  have hsBound_le_q : ∀ n q k, q < n → k * SC ≤ yhQ q * (Mb * m) →
      corePeelBoundAux Mb rtpUp x2m rtcDn ns m n k ≤ (y1MaxQ q * (Mb * m)) / SC := by
    intro n
    induction n with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro q k hq hk
      simp only [corePeelBoundAux]
      by_cases hqr : q = r
      · subst hqr
        have hk' : k * SC ≤ (rtpUp - (x2m * q) / ns) * (Mb * m) := hk
        simp only [hk', ↓reduceIte]
        exact Nat.min_le_right ..
      · have hih := ih q k (by omega) hk
        split
        · exact Nat.le_trans (Nat.min_le_left ..) hih
        · exact hih
  have hsBound_lt_witness : ∀ n k s, corePeelBoundAux Mb rtpUp x2m rtcDn ns m n k < s → s ≤ k →
      ∃ q, q < n ∧ k * SC ≤ yhQ q * (Mb * m) ∧ (y1MaxQ q * (Mb * m)) / SC < s := by
    intro n
    induction n with
    | zero => intro k s h1 h2; simp [corePeelBoundAux] at h1; omega
    | succ r ih =>
      intro k s hlt hsle
      simp only [corePeelBoundAux] at hlt
      split at hlt
      · rename_i hkr
        by_cases hm' : corePeelBoundAux Mb rtpUp x2m rtcDn ns m r k ≤ ((rtcDn / Mb - ceilDiv (x2m * (r + 1)) ns) * (Mb * m)) / SC
        · rw [Nat.min_eq_left hm'] at hlt
          rcases ih k s hlt hsle with ⟨q, hq, h1, h2⟩
          exact ⟨q, by omega, h1, h2⟩
        · rw [Nat.min_eq_right (by omega)] at hlt
          exact ⟨r, by omega, hkr, hlt⟩
      · rcases ih k s hlt hsle with ⟨q, hq, h1, h2⟩
        exact ⟨q, by omega, h1, h2⟩
  have hcond : ∀ s t, 1 ≤ s → s ≤ nL → t ≤ nR → s * kden ≤ t * 1 → sBound (s + t) < s →
      400 ^ s * choose nL s * choose nR t * t ^ (dB * s) ≤ 199 ^ s * nR ^ (dB * s) := by
    intro s t hs hsle htle hhall hsb
    rcases hsBound_lt_witness ns (s + t) s hsb (Nat.le_add_right s t) with ⟨q, hq, hk_le, hy1_lt⟩
    have hq_ok := allRange_true hchk q (Nat.zero_le q) hq
    simp only [eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hq_ok
    cases hxh : Nat.ble (Mb * xhQ q) rtcDn
    · rw [hxh] at hq_ok; cases hq_ok
    · rw [hxh] at hq_ok
      simp only [Bool.or_eq_true] at hq_ok
      have hdiv_lt : y1MaxQ q * (Mb * m) < s * SC := by
        have hdm := Nat.div_add_mod (y1MaxQ q * (Mb * m)) SC
        have hmd := Nat.mod_lt (y1MaxQ q * (Mb * m)) hSC_pos
        have hle : SC * ((y1MaxQ q * (Mb * m)) / SC + 1) ≤ SC * s := Nat.mul_le_mul_left SC hy1_lt
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm SC s] at hle; omega
      rcases hq_ok with htriv | hch
      · have htriv_le : Mb * (xhQ q + yhQ q) ≤ rtcDn := Nat.ble_eq.mp htriv
        have hyh_le : yhQ q ≤ y1MaxQ q := by
          dsimp only [y1MaxQ]
          have h1 : xhQ q + yhQ q ≤ rtcDn / Mb := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < Mb), Nat.mul_comm]; exact htriv_le
          omega
        have : (s + t) * SC ≤ y1MaxQ q * (Mb * m) := Nat.le_trans hk_le (Nat.mul_le_mul_right _ hyh_le)
        have : s * SC ≤ (s + t) * SC := Nat.mul_le_mul_right SC (Nat.le_add_right s t)
        omega
      · let Xsc := ceilDiv (yhQ q * Mb) kden
        let Ssc := (y1MaxQ q * Mb) / kden
        have hX : (s + t) * SC ≤ Xsc * nR := by
          have hsp := ceilDiv_spec (a := yhQ q * Mb) (b := kden) hkd
          calc (s + t) * SC ≤ yhQ q * (Mb * m) := hk_le
            _ = (yhQ q * Mb) * m := (Nat.mul_assoc ..).symm
            _ ≤ (kden * Xsc) * m := Nat.mul_le_mul_right m hsp
            _ = Xsc * nR := by dsimp only [nR]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hS : Ssc * nR < s * SC := by
          have hdiv := Nat.mul_div_le (y1MaxQ q * Mb) kden
          calc Ssc * nR = (kden * Ssc) * m := by dsimp only [nR]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (y1MaxQ q * Mb) * m := Nat.mul_le_mul_right m hdiv
            _ = y1MaxQ q * (Mb * m) := Nat.mul_assoc ..
            _ < s * SC := hdiv_lt
        exact chEntryOk_sound hch (by omega) hkd (by omega) (by omega) hSC_pos (by decide)
          (by decide) (by decide) hnR (by dsimp only [nL, nR, kden]; rw [Nat.mul_one, Nat.mul_comm]) hs hsle htle hhall hX hS
  have hshape : kden = 1 ∨ (1 ∣ kden ∧ (kden / 1) ∣ dB) := Or.inr ⟨Nat.one_dvd kden, by simpa using hdvd⟩
  rcases exists_asym_1s_halver nL nR dB 1 kden hm hnR hdB (by omega) hkd
      (by dsimp only [nL, nR, kden]; rw [Nat.mul_one, Nat.mul_comm]) hshape sBound (hmono ns) hcond with ⟨net, hbip, hlen, hnet⟩
  refine ⟨net, hbip, hlen, fun v x hx htot => ?_⟩
  -- Pick bucket q < ns such that xl_q * (Mb * m) ≤ x * SC ≤ xh_q * (Mb * m)!
  by_cases hx2m : x2m = 0
  · subst hx2m
    have hx0 : x = 0 := by
      simp at hx; cases x with | zero => rfl | succ x' => have : 0 < (x' + 1) * SC := Nat.mul_pos (Nat.succ_pos x') hSC_pos; omega
    subst hx0
    have hq0_ok := allRange_true hchk 0 (Nat.zero_le 0) hns
    simp only [eagerReduce_eq, Nat.mul_zero, Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.mul_one] at hq0_ok
    have hxh0 : xhQ 0 = 0 := by simp [xhQ, ceilDiv]
    have hkb : countOnesRange 0 (Mb * m) v * SC ≤ yhQ 0 * (Mb * m) := by simpa [yhQ] using htot
    have hsb := hsBound_le_q ns 0 (countOnesRange 0 (Mb * m) v) hns hkb
    have h1 := Nat.le_trans (by rw [← htot_m]; exact hnet v) hsb
    have h2 : countOnesRange 0 m (applyCEs net v) * SC ≤ y1MaxQ 0 * (Mb * m) :=
      Nat.le_trans (Nat.mul_le_mul_right SC h1) (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ SC)
    have h3 : y1MaxQ 0 * Mb ≤ rtcDn := by
      dsimp only [y1MaxQ]; rw [hxh0, Nat.sub_zero, Nat.mul_comm]; exact Nat.mul_div_le rtcDn Mb
    calc (0 + countOnesRange 0 m (applyCEs net v)) * SC
        ≤ y1MaxQ 0 * (Mb * m) := by simpa using h2
      _ = (y1MaxQ 0 * Mb) * m := (Nat.mul_assoc ..).symm
      _ ≤ rtcDn * m := Nat.mul_le_mul_right m h3
  · have hx2m_pos : 0 < x2m := by omega
    have hden_pos : 0 < x2m * (Mb * m) := Nat.mul_pos hx2m_pos (Nat.mul_pos (by omega) hm)
    let q := min (ns - 1) ((x * SC * ns) / (x2m * (Mb * m)))
    have hq_lt : q < ns := by dsimp only [q]; omega
    have hxl_le : ((x2m * q) / ns) * (Mb * m) ≤ x * SC := by
      have hq_le : q ≤ (x * SC * ns) / (x2m * (Mb * m)) := Nat.min_le_right ..
      have h1 : q * (x2m * (Mb * m)) ≤ x * SC * ns := by
        calc q * (x2m * (Mb * m)) ≤ ((x * SC * ns) / (x2m * (Mb * m))) * (x2m * (Mb * m)) :=
              Nat.mul_le_mul_right _ hq_le
          _ ≤ x * SC * ns := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
      apply Nat.le_of_mul_le_mul_right _ hns
      calc ((x2m * q) / ns) * (Mb * m) * ns = (ns * ((x2m * q) / ns)) * (Mb * m) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (x2m * q) * (Mb * m) := Nat.mul_le_mul_right _ (Nat.mul_div_le (x2m * q) ns)
        _ = q * (x2m * (Mb * m)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ x * SC * ns := h1
    have hx_le_xh : x * SC ≤ xhQ q * (Mb * m) := by
      have h1 : x * SC * ns ≤ x2m * (q + 1) * (Mb * m) := by
        by_cases hcapq : ns - 1 ≤ (x * SC * ns) / (x2m * (Mb * m))
        · have hqeq : q + 1 = ns := by dsimp only [q]; rw [Nat.min_eq_left hcapq]; omega
          rw [hqeq]
          calc x * SC * ns ≤ x2m * (Mb * m) * ns := Nat.mul_le_mul_right ns hx
            _ = x2m * ns * (Mb * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · have hqeq : q = (x * SC * ns) / (x2m * (Mb * m)) := by dsimp only [q]; exact Nat.min_eq_right (by omega)
          rw [hqeq]
          have hdm := Nat.div_add_mod (x * SC * ns) (x2m * (Mb * m))
          have hmd := Nat.mod_lt (x * SC * ns) hden_pos
          have : x * SC * ns ≤ (x2m * (Mb * m)) * ((x * SC * ns) / (x2m * (Mb * m)) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      apply Nat.le_of_mul_le_mul_right _ hns
      calc x * SC * ns ≤ x2m * (q + 1) * (Mb * m) := h1
        _ ≤ (ns * xhQ q) * (Mb * m) := Nat.mul_le_mul_right _ (ceilDiv_spec hns)
        _ = xhQ q * (Mb * m) * ns := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hkb : countOnesRange 0 (Mb * m) v * SC ≤ yhQ q * (Mb * m) := by
      have hq_ok := allRange_true hchk q (Nat.zero_le q) hq_lt
      have hxl_le_rtp : (x2m * q) / ns ≤ rtpUp := by
        have htot_x : x * SC ≤ rtpUp * (Mb * m) :=
          Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_add_right x _)) htot
        have : ((x2m * q) / ns) * (Mb * m) ≤ rtpUp * (Mb * m) := Nat.le_trans hxl_le htot_x
        exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos (by omega) hm)
      have hsub : yhQ q * (Mb * m) + ((x2m * q) / ns) * (Mb * m) = rtpUp * (Mb * m) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hxl_le_rtp]
      rw [Nat.add_mul] at htot; omega
    have hsb := hsBound_le_q ns q (countOnesRange 0 (Mb * m) v) hq_lt hkb
    have h1 := Nat.le_trans (by rw [← htot_m]; exact hnet v) hsb
    have h2 : countOnesRange 0 m (applyCEs net v) * SC ≤ y1MaxQ q * (Mb * m) :=
      Nat.le_trans (Nat.mul_le_mul_right SC h1) (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ SC)
    have hq_ok := allRange_true hchk q (Nat.zero_le q) hq_lt
    simp only [eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq] at hq_ok
    have hxh_le : Mb * xhQ q ≤ rtcDn := by
      cases hb : Nat.ble (Mb * xhQ q) rtcDn
      · rw [hb] at hq_ok; cases hq_ok
      · exact Nat.ble_eq.mp hb
    have hxh_div : xhQ q ≤ rtcDn / Mb := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < Mb), Nat.mul_comm]; exact hxh_le
    have hsum_le : (xhQ q + y1MaxQ q) * Mb ≤ rtcDn := by
      dsimp only [y1MaxQ]; rw [Nat.add_sub_of_le hxh_div, Nat.mul_comm]; exact Nat.mul_div_le rtcDn Mb
    calc (x + countOnesRange 0 m (applyCEs net v)) * SC
        = x * SC + countOnesRange 0 m (applyCEs net v) * SC := Nat.add_mul ..
      _ ≤ xhQ q * (Mb * m) + y1MaxQ q * (Mb * m) := Nat.add_le_add hx_le_xh h2
      _ = ((xhQ q + y1MaxQ q) * Mb) * m := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ ≤ rtcDn * m := Nat.mul_le_mul_right m hsum_le

/-! ### Section 6: Exact Division-Free Spectral Tanner & Balanced-Peel Soundness -/

/-- Exact two-sided division-free Tanner stray bound for a halver on `2 * m` wires
    with spectral parameter `numL / denL` (for Ramanujan degree `d`, `numL = 4 * (d - 1)`, `denL = d * d`). -/
def IsTannerHalver (m numL denL : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ v : Nat → Bool,
    (let k := countOnesRange 0 (2 * m) v
     let s := countOnesRange 0 m (applyCEs net v)
     m * denL * s ≤ (k - s) * (m * numL + (denL - numL) * s)) ∧
    (let z := countZerosRange 0 (2 * m) v
     let t := countZerosRange m m (applyCEs net v)
     m * denL * t ≤ (z - t) * (m * numL + (denL - numL) * t))

/-- Balanced even-degree Ramanujan halver family (`d ≥ 2`, `2 ∣ d`, all `m > 0`). -/
def HasBalancedRamanujanHalvers : Prop :=
  ∀ m d, 0 < m → 2 ≤ d → 2 ∣ d →
    ∃ H, IsMatchingFirstBipartite m H ∧ H.length ≤ d * m ∧
      IsTannerHalver m (4 * (d - 1)) (d * d) H

/-- Standard prime-power predicate `q = p ^ e` (`p` prime, `e ≥ 1`). -/
def IsPrimePower (q : Nat) : Prop :=
  ∃ p e, 2 ≤ p ∧ (∀ k, 2 ≤ k → k < p → ¬ k ∣ p) ∧ 1 ≤ e ∧ q = p ^ e

/-- Morgenstern (`q + 1` prime-power degree) Ramanujan halver family (all `m > 0`). -/
def HasMorgensternRamanujanHalvers : Prop :=
  ∀ m q, 0 < m → IsPrimePower q →
    ∃ H, IsMatchingFirstBipartite m H ∧ H.length ≤ (q + 1) * m ∧
      IsTannerHalver m (4 * q) ((q + 1) * (q + 1)) H

/-- Helper: concrete primality / prime-power witness checker for Morgenstern degrees. -/
theorem isPrimePower_of_witness (p e : Nat) (hp : 2 ≤ p) (he : 1 ≤ e)
    (hprime : allRange 2 p (fun k => !Nat.beq (p % k) 0) = true) :
    IsPrimePower (p ^ e) := by
  refine ⟨p, e, hp, ?_, he, rfl⟩
  intro k hk1 hk2 hdvd
  have h := allRange_true hprime k hk1 hk2
  rcases hdvd with ⟨c, hc⟩
  have hmod : p % k = 0 := by rw [hc, Nat.mul_mod_right]
  simp [hmod] at h

/-- Core Tanner-stray contradiction lemma (ones & zeros share identical pure-`Nat` algebra). -/
private theorem specEntryOk_contra {d X S m k s : Nat}
    (hchk : specEntryOk d X S = true) (hm : 0 < m)
    (hs_le_m : s ≤ m) (h2s_le_k : 2 * s ≤ k)
    (hSm_lt : S * m < s * SC)
    (hks_SC : (k - s) * SC < (X - S) * m)
    (htan : m * (d * d) * s ≤ (k - s) * (m * (4 * (d - 1)) + (d * d - 4 * (d - 1)) * s)) :
    False := by
  have hs_pos : 0 < s := by
    cases s with | zero => simp at hSm_lt | succ _ => omega
  have hSC_pos : 0 < SC := by decide
  have hS_lt_SC : S < SC := by
    have : S * m < SC * m := Nat.lt_of_lt_of_le hSm_lt (by rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC hs_le_m)
    exact Nat.lt_of_mul_lt_mul_right this
  have hS_lt_sub : S < X - S := by
    have h1 : S * m < (k - s) * SC := Nat.lt_of_lt_of_le hSm_lt (Nat.mul_le_mul_right SC (by omega))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans h1 hks_SC)
  have h2S_lt_X : 2 * S < X := by omega
  have hX_pos : 0 < X := by omega
  unfold specEntryOk at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  have hbX0 : Nat.beq X 0 = false := beq_eq_false.mpr (by omega)
  have hbS : (Nat.ble SC S || Nat.ble X (2 * S)) = false := by
    rw [Bool.or_eq_false_iff, ble_eq_false, ble_eq_false]; omega
  rw [hbX0, hbS] at hchk
  cases hbad : (Nat.blt SC X || Nat.ble d 2 || Nat.beq S 0)
  · rw [hbad] at hchk
    simp only [Bool.or_eq_false_iff, blt_eq_false, ble_eq_false, beq_eq_false] at hbad
    have hlt : (X - S) * (4 * (d - 1) * SC + (d * d - 4 * (d - 1)) * S) < d * d * S * SC :=
      Nat.blt_eq.mp hchk
    let sig2 := 4 * (d - 1)
    let diff := d * d - sig2
    have hmul : m * (d * d) * s * S * SC ≤
        ((k - s) * SC) * (S * m) * sig2 + ((k - s) * SC) * diff * S * s := by
      have h1 := Nat.mul_le_mul_right (S * SC) htan
      rw [Nat.mul_add, Nat.add_mul] at h1
      simpa [sig2, diff, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
    have ht1 : ((k - s) * SC) * (S * m) * sig2 ≤ ((X - S) * m) * (s * SC) * sig2 :=
      Nat.mul_le_mul_right sig2 (Nat.mul_le_mul (Nat.le_of_lt hks_SC) (Nat.le_of_lt hSm_lt))
    have ht2 : ((k - s) * SC) * diff * S * s ≤ ((X - S) * m) * diff * S * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_right S (Nat.mul_le_mul_right diff (Nat.le_of_lt hks_SC)))
    have hcomb : (d * d * S * SC) * (m * s) ≤ ((X - S) * (sig2 * SC + diff * S)) * (m * s) := by
      have hsum := Nat.le_trans hmul (Nat.add_le_add ht1 ht2)
      have eL : m * (d * d) * s * S * SC = (d * d * S * SC) * (m * s) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have eR : ((X - S) * m) * (s * SC) * sig2 + ((X - S) * m) * diff * S * s =
          ((X - S) * (sig2 * SC + diff * S)) * (m * s) := by
        rw [Nat.mul_add, Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [← eL, ← eR]; exact hsum
    have hfinal := Nat.le_of_mul_le_mul_right hcomb (Nat.mul_pos hm hs_pos)
    dsimp only [sig2, diff] at hfinal
    omega
  · rw [hbad] at hchk; cases hchk

private theorem specEntryOk_core {d X S m k s : Nat}
    (hchk : specEntryOk d X S = true) (hm : 0 < m)
    (hs_le_m : s ≤ m) (h2s_le_k : 2 * s ≤ k)
    (hkX : k * SC ≤ X * m)
    (htan : m * (d * d) * s ≤ (k - s) * (m * (4 * (d - 1)) + (d * d - 4 * (d - 1)) * s)) :
    s * SC ≤ S * m := by
  apply Classical.byContradiction; intro hgt
  have hSm_lt : S * m < s * SC := Nat.lt_of_not_ge hgt
  have hS_le_X : S ≤ X := by
    have h1 : S * m < k * SC := Nat.lt_of_lt_of_le hSm_lt (Nat.mul_le_mul_right SC (by omega))
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 hkX))
  have hks_SC : (k - s) * SC < (X - S) * m := by
    have e1 : (k - s) * SC + s * SC = k * SC := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have e2 : (X - S) * m + S * m = X * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hS_le_X]
    omega
  exact specEntryOk_contra hchk hm hs_le_m h2s_le_k hSm_lt hks_SC htan

theorem specEntryOk_sound {d X S m : Nat} {H : List (Nat × Nat)}
    (hchk : specEntryOk d X S = true) (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool) (hkX : countOnesRange 0 (2 * m) v * SC ≤ X * m) :
    countOnesRange 0 m (applyCEs H v) * SC ≤ S * m := by
  have hmin := firstMatching_min_ones hmf v
  have htot := countOnesRange_add 0 m m v
  rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
  have h2s : 2 * countOnesRange 0 m (applyCEs H v) ≤ countOnesRange 0 (2 * m) v := by omega
  exact specEntryOk_core hchk hm (countOnesRange_le 0 m _) h2s hkX (htan v).1

theorem specEntryOk_sound_zeros {d X S m : Nat} {H : List (Nat × Nat)}
    (hchk : specEntryOk d X S = true) (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool) (hzX : countZerosRange 0 (2 * m) v * SC ≤ X * m) :
    countZerosRange m m (applyCEs H v) * SC ≤ S * m := by
  have hmin := firstMatching_min_zeros hmf v
  have htot := countZerosRange_add 0 m m v
  rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
  have h2t : 2 * countZerosRange m m (applyCEs H v) ≤ countZerosRange 0 (2 * m) v := by omega
  exact specEntryOk_core hchk hm (countZerosRange_le m m _) h2t hzX (htan v).2

private theorem lookupSpecHalf_sound_of_chunks {d packed m X : Nat} {H : List (Nat × Nat)}
    (hc0 : verifySpecCurveChunk d packed 0 512 = true)
    (hc1 : verifySpecCurveChunk d packed 512 1024 = true)
    (hc2 : verifySpecCurveChunk d packed 1024 1536 = true)
    (hc3 : verifySpecCurveChunk d packed 1536 2048 = true)
    (hc4 : verifySpecCurveChunk d packed 2048 2049 = true)
    (hm : 0 < m) (hX_le : X ≤ SC)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool) :
    (countOnesRange 0 (2 * m) v * SC ≤ X * m →
      countOnesRange 0 m (applyCEs H v) * SC ≤ lookupSpecHalf packed X * m) ∧
    (countZerosRange 0 (2 * m) v * SC ≤ X * m →
      countZerosRange m m (applyCEs H v) * SC ≤ lookupSpecHalf packed X * m) := by
  have hSC_pos : 0 < SC := by decide
  have hstep_pos : 0 < SPEC_STEP := by decide
  have hG_step : G_SPEC * SPEC_STEP = SC := by decide
  have hpt : ∀ i, i ≤ G_SPEC → specEntryOk d (i * SPEC_STEP) (getCol BITS_R MASK_R packed i) = true := by
    intro i hi
    have hi' : i < 2049 := by change i ≤ 2048 at hi; omega
    have hok :=
      if c0 : i < 512 then allRange_true hc0 i (Nat.zero_le _) c0
      else if c1 : i < 1024 then allRange_true hc1 i (by omega) c1
      else if c2 : i < 1536 then allRange_true hc2 i (by omega) c2
      else if c3 : i < 2048 then allRange_true hc3 i (by omega) c3
      else allRange_true hc4 i (by omega) hi'
    simp only [Bool.and_eq_true, eagerReduce_eq, nat_mul_eq] at hok
    exact hok.2
  unfold lookupSpecHalf
  rw [eagerReduce_eq, natMin_eq_min, natMin_eq_min]
  let idx := min G_SPEC (ceilDiv X SPEC_STEP)
  have hidx_le : idx ≤ G_SPEC := Nat.min_le_left ..
  have hX_le_idx : X ≤ idx * SPEC_STEP := by
    dsimp only [idx]
    by_cases hle : G_SPEC ≤ ceilDiv X SPEC_STEP
    · rw [Nat.min_eq_left hle, hG_step]; exact hX_le
    · rw [Nat.min_eq_right (by omega), Nat.mul_comm]; exact ceilDiv_spec hstep_pos
  have hspec_idx := hpt idx hidx_le
  constructor
  · intro hkX
    have hmin := firstMatching_min_ones hmf v
    have htot := countOnesRange_add 0 m m v
    rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
    have hhalf : countOnesRange 0 m (applyCEs H v) * SC ≤ ceilDiv X 2 * m := by
      have hsp := ceilDiv_spec (a := X) (b := 2) (by omega)
      have : 2 * (countOnesRange 0 m (applyCEs H v) * SC) ≤ 2 * (ceilDiv X 2 * m) := by
        calc 2 * (countOnesRange 0 m (applyCEs H v) * SC)
            = (2 * countOnesRange 0 m (applyCEs H v)) * SC := (Nat.mul_assoc ..).symm
          _ ≤ countOnesRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC (by omega)
          _ ≤ X * m := hkX
          _ ≤ (2 * ceilDiv X 2) * m := Nat.mul_le_mul_right m hsp
          _ = 2 * (ceilDiv X 2 * m) := Nat.mul_assoc ..
      omega
    have htab : countOnesRange 0 m (applyCEs H v) * SC ≤ getCol BITS_R MASK_R packed idx * m :=
      specEntryOk_sound hspec_idx hm hmf htan v (Nat.le_trans hkX (Nat.mul_le_mul_right m hX_le_idx))
    by_cases hcmp : ceilDiv X 2 ≤ getCol BITS_R MASK_R packed idx
    · rw [Nat.min_eq_left hcmp]; exact hhalf
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hcmp))]; exact htab
  · intro hzX
    have hmin := firstMatching_min_zeros hmf v
    have htot := countZerosRange_add 0 m m v
    rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
    have hhalf : countZerosRange m m (applyCEs H v) * SC ≤ ceilDiv X 2 * m := by
      have hsp := ceilDiv_spec (a := X) (b := 2) (by omega)
      have : 2 * (countZerosRange m m (applyCEs H v) * SC) ≤ 2 * (ceilDiv X 2 * m) := by
        calc 2 * (countZerosRange m m (applyCEs H v) * SC)
            = (2 * countZerosRange m m (applyCEs H v)) * SC := (Nat.mul_assoc ..).symm
          _ ≤ countZerosRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC (by omega)
          _ ≤ X * m := hzX
          _ ≤ (2 * ceilDiv X 2) * m := Nat.mul_le_mul_right m hsp
          _ = 2 * (ceilDiv X 2 * m) := Nat.mul_assoc ..
      omega
    have htab : countZerosRange m m (applyCEs H v) * SC ≤ getCol BITS_R MASK_R packed idx * m :=
      specEntryOk_sound_zeros hspec_idx hm hmf htan v (Nat.le_trans hzX (Nat.mul_le_mul_right m hX_le_idx))
    by_cases hcmp : ceilDiv X 2 ≤ getCol BITS_R MASK_R packed idx
    · rw [Nat.min_eq_left hcmp]; exact hhalf
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hcmp))]; exact htab

private theorem verifySpecCurveChunk_pt {d packed : Nat}
    (hc0 : verifySpecCurveChunk d packed 0 512 = true)
    (hc1 : verifySpecCurveChunk d packed 512 1024 = true)
    (hc2 : verifySpecCurveChunk d packed 1024 1536 = true)
    (hc3 : verifySpecCurveChunk d packed 1536 2048 = true)
    (hc4 : verifySpecCurveChunk d packed 2048 2049 = true)
    (i : Nat) (hi : i ≤ G_SPEC) :
    specEntryOk d (i * SPEC_STEP) (getCol BITS_R MASK_R packed i) = true := by
  have hi' : i < 2049 := by change i ≤ 2048 at hi; omega
  have hok :=
    if c0 : i < 512 then allRange_true hc0 i (Nat.zero_le _) c0
    else if c1 : i < 1024 then allRange_true hc1 i (by omega) c1
    else if c2 : i < 1536 then allRange_true hc2 i (by omega) c2
    else if c3 : i < 2048 then allRange_true hc3 i (by omega) c3
    else allRange_true hc4 i (by omega) hi'
  simp only [Bool.and_eq_true, eagerReduce_eq, nat_mul_eq] at hok
  exact hok.2

private theorem lookupSpecHalf_surv_of_chunks {d packed m X : Nat} {H : List (Nat × Nat)}
    (hc0 : verifySpecCurveChunk d packed 0 512 = true)
    (hc1 : verifySpecCurveChunk d packed 512 1024 = true)
    (hc2 : verifySpecCurveChunk d packed 1024 1536 = true)
    (hc3 : verifySpecCurveChunk d packed 1536 2048 = true)
    (hc4 : verifySpecCurveChunk d packed 2048 2049 = true)
    (hm : 0 < m) (hX_le : X ≤ SC)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool)
    (hXk : X * m ≤ countOnesRange 0 (2 * m) v * SC) :
    (X - lookupSpecHalf packed X) * m ≤ countOnesRange m m (applyCEs H v) * SC := by
  have hstep_pos : 0 < SPEC_STEP := by decide
  have hG_step : G_SPEC * SPEC_STEP = SC := by decide
  unfold lookupSpecHalf
  rw [eagerReduce_eq, natMin_eq_min, natMin_eq_min]
  let idx := min G_SPEC (ceilDiv X SPEC_STEP)
  have hidx_le : idx ≤ G_SPEC := Nat.min_le_left ..
  have hX_le_idx : X ≤ idx * SPEC_STEP := by
    dsimp only [idx]
    by_cases hle : G_SPEC ≤ ceilDiv X SPEC_STEP
    · rw [Nat.min_eq_left hle, hG_step]; exact hX_le
    · rw [Nat.min_eq_right (by omega), Nat.mul_comm]; exact ceilDiv_spec hstep_pos
  have htot_o := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) v
  have hsp_o := countOnesRange_add 0 m m (applyCEs H v)
  rw [show m + m = 2 * m by omega, Nat.zero_add] at hsp_o
  have hmin := firstMatching_min_ones hmf v
  have htot_v := countOnesRange_add 0 m m v
  rw [show m + m = 2 * m by omega, Nat.zero_add] at htot_v
  have h2s : 2 * countOnesRange 0 m (applyCEs H v) ≤ countOnesRange 0 (2 * m) v := by omega
  by_cases hcmp : ceilDiv X 2 ≤ getCol BITS_R MASK_R packed idx
  · rw [Nat.min_eq_left hcmp]
    have hsp := ceilDiv_spec (a := X) (b := 2) (by omega)
    have h2sub : 2 * (X - ceilDiv X 2) ≤ X := by omega
    have h2surv : countOnesRange 0 (2 * m) v ≤ 2 * countOnesRange m m (applyCEs H v) := by omega
    have h2 : 2 * ((X - ceilDiv X 2) * m) ≤ 2 * (countOnesRange m m (applyCEs H v) * SC) := by
      calc 2 * ((X - ceilDiv X 2) * m)
          = (2 * (X - ceilDiv X 2)) * m := (Nat.mul_assoc ..).symm
        _ ≤ X * m := Nat.mul_le_mul_right m h2sub
        _ ≤ countOnesRange 0 (2 * m) v * SC := hXk
        _ ≤ (2 * countOnesRange m m (applyCEs H v)) * SC := Nat.mul_le_mul_right SC h2surv
        _ = 2 * (countOnesRange m m (applyCEs H v) * SC) := Nat.mul_assoc ..
    omega
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hcmp))]
    let S := getCol BITS_R MASK_R packed idx
    have hS_lt_half : S < ceilDiv X 2 := Nat.lt_of_not_ge hcmp
    have hS_le_X : S ≤ X := by
      have : ceilDiv X 2 ≤ X := by cases X with | zero => simp [ceilDiv] | succ n => rw [ceilDiv_eq_div (Nat.succ_pos n)]; omega
      omega
    apply Classical.byContradiction; intro hgt
    have hlt : countOnesRange m m (applyCEs H v) * SC < (X - S) * m := Nat.lt_of_not_ge hgt
    have hsurv_eq : countOnesRange 0 (2 * m) v - countOnesRange 0 m (applyCEs H v) =
        countOnesRange m m (applyCEs H v) := by omega
    have hks_SC : (countOnesRange 0 (2 * m) v - countOnesRange 0 m (applyCEs H v)) * SC <
        (idx * SPEC_STEP - S) * m := by
      rw [hsurv_eq]
      exact Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right m (by omega))
    have hSm_lt : S * m < countOnesRange 0 m (applyCEs H v) * SC := by
      have e1 : (X - S) * m + S * m = X * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hS_le_X]
      have e2 : countOnesRange m m (applyCEs H v) * SC + countOnesRange 0 m (applyCEs H v) * SC =
          countOnesRange 0 (2 * m) v * SC := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    exact specEntryOk_contra (verifySpecCurveChunk_pt hc0 hc1 hc2 hc3 hc4 idx hidx_le)
      hm (countOnesRange_le 0 m _) h2s hSm_lt hks_SC (htan v).1

private theorem lookupSpecPacked_sound_of_chunks {d packed m X : Nat} {H : List (Nat × Nat)}
    (hc0 : verifySpecCurveChunk d packed 0 512 = true)
    (hc1 : verifySpecCurveChunk d packed 512 1024 = true)
    (hc2 : verifySpecCurveChunk d packed 1024 1536 = true)
    (hc3 : verifySpecCurveChunk d packed 1536 2048 = true)
    (hc4 : verifySpecCurveChunk d packed 2048 2049 = true)
    (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool) :
    (countOnesRange 0 (2 * m) v * SC ≤ X * m →
      countOnesRange 0 m (applyCEs H v) * SC ≤ lookupSpecPacked packed X * m) ∧
    (countZerosRange 0 (2 * m) v * SC ≤ X * m →
      countZerosRange m m (applyCEs H v) * SC ≤ lookupSpecPacked packed X * m) := by
  have hSC_pos : 0 < SC := by decide
  have hstep_pos : 0 < SPEC_STEP := by decide
  have hG_step : G_SPEC * SPEC_STEP = SC := by decide
  unfold lookupSpecPacked
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  cases hX0 : Nat.beq X 0
  · dsimp only
    cases h2X : Nat.ble (2 * SC) X
    · dsimp only
      have hlt2 : X < 2 * SC := ble_eq_false.mp h2X
      cases h1X : Nat.blt SC X
      · dsimp only
        have hle1 : X ≤ SC := blt_eq_false.mp h1X
        exact lookupSpecHalf_sound_of_chunks hc0 hc1 hc2 hc3 hc4 hm hle1 hmf htan v
      · dsimp only
        rw [natMin_eq_min]
        have hgt1 : SC < X := Nat.blt_eq.mp h1X
        have htot_o := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) v
        have htot_z := countZerosRange_applyCEs (isBipartiteNet_inRange hmf.1) v
        have hsp_o := countOnesRange_add 0 m m (applyCEs H v)
        have hsp_z := countZerosRange_add 0 m m (applyCEs H v)
        have hoz_all := countOnes_add_countZeros 0 (2 * m) v
        have hoz_L := countOnes_add_countZeros 0 m (applyCEs H v)
        have hoz_R := countOnes_add_countZeros m m (applyCEs H v)
        have hsp_vo := countOnesRange_add 0 m m v
        have hsp_vz := countZerosRange_add 0 m m v
        rw [show m + m = 2 * m by omega, Nat.zero_add] at hsp_o hsp_z hsp_vo hsp_vz
        let Xc := 2 * SC - X
        have hXc_le : Xc ≤ SC := by omega
        let idx := min G_SPEC (ceilDiv Xc SPEC_STEP)
        have hidx_le : idx ≤ G_SPEC := Nat.min_le_left ..
        have hXc_le_idx : Xc ≤ idx * SPEC_STEP := by
          dsimp only [idx]
          by_cases hle : G_SPEC ≤ ceilDiv Xc SPEC_STEP
          · rw [Nat.min_eq_left hle, hG_step]; exact hXc_le
          · rw [Nat.min_eq_right (by omega), Nat.mul_comm]; exact ceilDiv_spec hstep_pos
        have hScomp_def : lookupSpecHalf packed Xc = min (ceilDiv Xc 2) (getCol BITS_R MASK_R packed idx) := by
          unfold lookupSpecHalf; rw [eagerReduce_eq, natMin_eq_min, natMin_eq_min]
        constructor
        · intro hkX
          have htriv : countOnesRange 0 m (applyCEs H v) * SC ≤ SC * m := by
            rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m _)
          by_cases hmc : SC ≤ (X - SC) + lookupSpecHalf packed Xc
          · rw [Nat.min_eq_left hmc]; exact htriv
          · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]
            by_cases hcmp : ceilDiv Xc 2 ≤ getCol BITS_R MASK_R packed idx
            · rw [hScomp_def, Nat.min_eq_left hcmp]
              have hmin := firstMatching_min_ones hmf v
              have hsp := ceilDiv_spec (a := Xc) (b := 2) (by omega)
              have h2rhs : X ≤ 2 * (X - SC + ceilDiv Xc 2) := by omega
              have h2 : 2 * (countOnesRange 0 m (applyCEs H v) * SC) ≤
                  2 * ((X - SC + ceilDiv Xc 2) * m) := by
                calc 2 * (countOnesRange 0 m (applyCEs H v) * SC)
                    = (2 * countOnesRange 0 m (applyCEs H v)) * SC := (Nat.mul_assoc ..).symm
                  _ ≤ countOnesRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC (by omega)
                  _ ≤ X * m := hkX
                  _ ≤ (2 * (X - SC + ceilDiv Xc 2)) * m := Nat.mul_le_mul_right m h2rhs
                  _ = 2 * ((X - SC + ceilDiv Xc 2) * m) := Nat.mul_assoc ..
              omega
            · rw [hScomp_def, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hcmp))]
              let S := getCol BITS_R MASK_R packed idx
              have hS_lt_Xc : S < Xc := by
                have h1 : S < ceilDiv Xc 2 := Nat.lt_of_not_ge hcmp
                have h2 : ceilDiv Xc 2 ≤ Xc := by cases Xc with | zero => simp [ceilDiv] | succ n => rw [ceilDiv_eq_div (Nat.succ_pos n)]; omega
                omega
              apply Classical.byContradiction; intro hgt
              have hlt : (X - SC + S) * m < countOnesRange 0 m (applyCEs H v) * SC := Nat.lt_of_not_ge hgt
              have hrel : countOnesRange 0 m (applyCEs H v) + countZerosRange 0 (2 * m) v =
                  m + countZerosRange m m (applyCEs H v) := by omega
              have hzXc : Xc * m ≤ countZerosRange 0 (2 * m) v * SC := by
                have e1 : Xc * m + X * m = 2 * m * SC := by
                  rw [← Nat.add_mul, show Xc + X = 2 * SC by omega]
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                have e2 : countOnesRange 0 (2 * m) v * SC + countZerosRange 0 (2 * m) v * SC = 2 * m * SC := by
                  rw [← Nat.add_mul, hoz_all]
                omega
              have hSm_lt : S * m < countZerosRange m m (applyCEs H v) * SC := by
                have e1 : (X - SC + S) * m + Xc * m = SC * m + S * m := by
                  rw [Nat.add_mul, Nat.add_right_comm, ← Nat.add_mul, show (X - SC) + Xc = SC by omega]
                have e2 : countOnesRange 0 m (applyCEs H v) * SC + countZerosRange 0 (2 * m) v * SC =
                    SC * m + countZerosRange m m (applyCEs H v) * SC := by
                  rw [← Nat.add_mul, hrel, Nat.add_mul, Nat.mul_comm m SC]
                omega
              have hmin_z := firstMatching_min_zeros hmf v
              have h2z : 2 * countZerosRange m m (applyCEs H v) ≤ countZerosRange 0 (2 * m) v := by omega
              have hsub_eq : countZerosRange 0 (2 * m) v - countZerosRange m m (applyCEs H v) =
                  m - countOnesRange 0 m (applyCEs H v) := by omega
              have hks_SC : (countZerosRange 0 (2 * m) v - countZerosRange m m (applyCEs H v)) * SC <
                  (idx * SPEC_STEP - S) * m := by
                rw [hsub_eq]
                have hle_m := countOnesRange_le 0 m (applyCEs H v)
                have e1 : (m - countOnesRange 0 m (applyCEs H v)) * SC +
                    countOnesRange 0 m (applyCEs H v) * SC = SC * m := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hle_m, Nat.mul_comm]
                have e2 : (Xc - S) * m + (X - SC + S) * m = SC * m := by
                  rw [← Nat.add_mul, show (Xc - S) + (X - SC + S) = SC by omega]
                have hlt1 : (m - countOnesRange 0 m (applyCEs H v)) * SC < (Xc - S) * m := by omega
                exact Nat.lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right m (by omega))
              exact specEntryOk_contra (verifySpecCurveChunk_pt hc0 hc1 hc2 hc3 hc4 idx hidx_le)
                hm (countZerosRange_le m m _) h2z hSm_lt hks_SC (htan v).2
        · intro hzX
          have htriv : countZerosRange m m (applyCEs H v) * SC ≤ SC * m := by
            rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (countZerosRange_le m m _)
          by_cases hmc : SC ≤ (X - SC) + lookupSpecHalf packed Xc
          · rw [Nat.min_eq_left hmc]; exact htriv
          · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]
            by_cases hcmp : ceilDiv Xc 2 ≤ getCol BITS_R MASK_R packed idx
            · rw [hScomp_def, Nat.min_eq_left hcmp]
              have hmin := firstMatching_min_zeros hmf v
              have hsp := ceilDiv_spec (a := Xc) (b := 2) (by omega)
              have h2rhs : X ≤ 2 * (X - SC + ceilDiv Xc 2) := by omega
              have h2 : 2 * (countZerosRange m m (applyCEs H v) * SC) ≤
                  2 * ((X - SC + ceilDiv Xc 2) * m) := by
                calc 2 * (countZerosRange m m (applyCEs H v) * SC)
                    = (2 * countZerosRange m m (applyCEs H v)) * SC := (Nat.mul_assoc ..).symm
                  _ ≤ countZerosRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC (by omega)
                  _ ≤ X * m := hzX
                  _ ≤ (2 * (X - SC + ceilDiv Xc 2)) * m := Nat.mul_le_mul_right m h2rhs
                  _ = 2 * ((X - SC + ceilDiv Xc 2) * m) := Nat.mul_assoc ..
              omega
            · rw [hScomp_def, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hcmp))]
              let S := getCol BITS_R MASK_R packed idx
              have hS_lt_Xc : S < Xc := by
                have h1 : S < ceilDiv Xc 2 := Nat.lt_of_not_ge hcmp
                have h2 : ceilDiv Xc 2 ≤ Xc := by cases Xc with | zero => simp [ceilDiv] | succ n => rw [ceilDiv_eq_div (Nat.succ_pos n)]; omega
                omega
              apply Classical.byContradiction; intro hgt
              have hlt : (X - SC + S) * m < countZerosRange m m (applyCEs H v) * SC := Nat.lt_of_not_ge hgt
              have hrel : countZerosRange m m (applyCEs H v) + countOnesRange 0 (2 * m) v =
                  m + countOnesRange 0 m (applyCEs H v) := by omega
              have hkXc : Xc * m ≤ countOnesRange 0 (2 * m) v * SC := by
                have e1 : Xc * m + X * m = 2 * m * SC := by
                  rw [← Nat.add_mul, show Xc + X = 2 * SC by omega]
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                have e2 : countOnesRange 0 (2 * m) v * SC + countZerosRange 0 (2 * m) v * SC = 2 * m * SC := by
                  rw [← Nat.add_mul, hoz_all]
                omega
              have hSm_lt : S * m < countOnesRange 0 m (applyCEs H v) * SC := by
                have e1 : (X - SC + S) * m + Xc * m = SC * m + S * m := by
                  have : (X - SC) * m + Xc * m = SC * m := by
                    rw [← Nat.add_mul, show (X - SC) + Xc = SC by omega]
                  rw [Nat.add_mul]; omega
                have e2 : countZerosRange m m (applyCEs H v) * SC + countOnesRange 0 (2 * m) v * SC =
                    SC * m + countOnesRange 0 m (applyCEs H v) * SC := by
                  rw [← Nat.add_mul, hrel, Nat.add_mul, Nat.mul_comm m SC]
                omega
              have hmin_o := firstMatching_min_ones hmf v
              have h2o : 2 * countOnesRange 0 m (applyCEs H v) ≤ countOnesRange 0 (2 * m) v := by omega
              have hsub_eq : countOnesRange 0 (2 * m) v - countOnesRange 0 m (applyCEs H v) =
                  m - countZerosRange m m (applyCEs H v) := by omega
              have hks_SC : (countOnesRange 0 (2 * m) v - countOnesRange 0 m (applyCEs H v)) * SC <
                  (idx * SPEC_STEP - S) * m := by
                rw [hsub_eq]
                have hle_m := countZerosRange_le m m (applyCEs H v)
                have e1 : (m - countZerosRange m m (applyCEs H v)) * SC +
                    countZerosRange m m (applyCEs H v) * SC = SC * m := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hle_m, Nat.mul_comm]
                have e2 : (Xc - S) * m + (X - SC + S) * m = SC * m := by
                  rw [← Nat.add_mul, show (Xc - S) + (X - SC + S) = SC by omega]
                have hlt1 : (m - countZerosRange m m (applyCEs H v)) * SC < (Xc - S) * m := by omega
                exact Nat.lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right m (by omega))
              exact specEntryOk_contra (verifySpecCurveChunk_pt hc0 hc1 hc2 hc3 hc4 idx hidx_le)
                hm (countOnesRange_le 0 m _) h2o hSm_lt hks_SC (htan v).1
    · dsimp only
      constructor
      · intro _
        rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m _)
      · intro _
        rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (countZerosRange_le m m _)
  · dsimp only
    have hx0 : X = 0 := Nat.eq_of_beq_eq_true hX0
    subst hx0
    constructor
    · intro hk
      have hk0 : countOnesRange 0 (2 * m) v = 0 := by
        rw [Nat.zero_mul] at hk
        exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hk)).resolve_right (by omega)
      have hmin := firstMatching_min_ones hmf v
      have htot := countOnesRange_add 0 m m v
      rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
      have : countOnesRange 0 m (applyCEs H v) = 0 := by omega
      simp [this]
    · intro hz
      have hz0 : countZerosRange 0 (2 * m) v = 0 := by
        rw [Nat.zero_mul] at hz
        exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hz)).resolve_right (by omega)
      have hmin := firstMatching_min_zeros hmf v
      have htot := countZerosRange_add 0 m m v
      rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
      have : countZerosRange m m (applyCEs H v) = 0 := by omega
      simp [this]

private theorem lookupSpecPacked_surv_of_chunks {d packed m X : Nat} {H : List (Nat × Nat)}
    (hc0 : verifySpecCurveChunk d packed 0 512 = true)
    (hc1 : verifySpecCurveChunk d packed 512 1024 = true)
    (hc2 : verifySpecCurveChunk d packed 1024 1536 = true)
    (hc3 : verifySpecCurveChunk d packed 1536 2048 = true)
    (hc4 : verifySpecCurveChunk d packed 2048 2049 = true)
    (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool)
    (hXk : X * m ≤ countOnesRange 0 (2 * m) v * SC) :
    (X - lookupSpecPacked packed X) * m ≤ countOnesRange m m (applyCEs H v) * SC := by
  have htot_o := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) v
  have hsp_o := countOnesRange_add 0 m m (applyCEs H v)
  rw [show m + m = 2 * m by omega, Nat.zero_add] at hsp_o
  have hX_le_2SC : X ≤ 2 * SC := by
    have hle := countOnesRange_le 0 (2 * m) v
    have h1 : X * m ≤ (2 * SC) * m := by
      calc X * m ≤ countOnesRange 0 (2 * m) v * SC := hXk
        _ ≤ (2 * m) * SC := Nat.mul_le_mul_right SC hle
        _ = (2 * SC) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_right h1 hm
  unfold lookupSpecPacked
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  cases hX0 : Nat.beq X 0
  · dsimp only
    cases h2X : Nat.ble (2 * SC) X
    · dsimp only
      have hlt2 : X < 2 * SC := ble_eq_false.mp h2X
      cases h1X : Nat.blt SC X
      · dsimp only
        have hle1 : X ≤ SC := blt_eq_false.mp h1X
        exact lookupSpecHalf_surv_of_chunks hc0 hc1 hc2 hc3 hc4 hm hle1 hmf htan v hXk
      · dsimp only
        rw [natMin_eq_min]
        have hgt1 : SC < X := Nat.blt_eq.mp h1X
        let Xc := 2 * SC - X
        have hXc_le : Xc ≤ SC := by omega
        by_cases hmc : SC ≤ (X - SC) + lookupSpecHalf packed Xc
        · rw [Nat.min_eq_left hmc]
          have hle_L := countOnesRange_le 0 m (applyCEs H v)
          have h1 : (X - SC) * m + SC * m = X * m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt1)]
          have h2 : countOnesRange m m (applyCEs H v) * SC + countOnesRange 0 m (applyCEs H v) * SC =
              countOnesRange 0 (2 * m) v * SC := by
            rw [← Nat.add_mul]; congr 1; omega
          have h3 : countOnesRange 0 m (applyCEs H v) * SC ≤ SC * m := by
            rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC hle_L
          omega
        · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]
          have hoz_all := countOnes_add_countZeros 0 (2 * m) v
          have hoz_R := countOnes_add_countZeros m m (applyCEs H v)
          have hz_le : countZerosRange 0 (2 * m) v * SC ≤ Xc * m := by
            have e1 : Xc * m + X * m = 2 * m * SC := by
              rw [← Nat.add_mul, show Xc + X = 2 * SC by omega]
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            have e2 : countOnesRange 0 (2 * m) v * SC + countZerosRange 0 (2 * m) v * SC = 2 * m * SC := by
              rw [← Nat.add_mul, hoz_all]
            omega
          have hzR := (lookupSpecHalf_sound_of_chunks hc0 hc1 hc2 hc3 hc4 hm hXc_le hmf htan v).2 hz_le
          have hS_le_SC : lookupSpecHalf packed Xc ≤ SC := by omega
          have hsub : X - ((X - SC) + lookupSpecHalf packed Xc) = SC - lookupSpecHalf packed Xc := by omega
          rw [hsub]
          have e1 : (SC - lookupSpecHalf packed Xc) * m + lookupSpecHalf packed Xc * m = SC * m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hS_le_SC]
          have e2 : countOnesRange m m (applyCEs H v) * SC + countZerosRange m m (applyCEs H v) * SC = SC * m := by
            rw [← Nat.add_mul, hoz_R, Nat.mul_comm]
          omega
    · dsimp only
      have hge2 : 2 * SC ≤ X := Nat.ble_eq.mp h2X
      have hXeq : X = 2 * SC := by omega
      subst hXeq
      have hk_ge : 2 * m ≤ countOnesRange 0 (2 * m) v := by
        have hSC_pos : 0 < SC := by decide
        apply Nat.le_of_mul_le_mul_right _ hSC_pos
        calc (2 * m) * SC = (2 * SC) * m := by simp [Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ countOnesRange 0 (2 * m) v * SC := hXk
      have hle_L := countOnesRange_le 0 m (applyCEs H v)
      have hsurv : countOnesRange m m (applyCEs H v) = m := by
        have := countOnesRange_le m m (applyCEs H v); omega
      rw [hsurv, show 2 * SC - SC = SC by omega, Nat.mul_comm]
      exact Nat.le_refl _
  · dsimp only
    have hx0 : X = 0 := Nat.eq_of_beq_eq_true hX0
    subst hx0; simp

theorem specEvalTab_sound {d m X : Nat} {H : List (Nat × Nat)}
    (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool) :
    (countOnesRange 0 (2 * m) v * SC ≤ X * m →
      countOnesRange 0 m (applyCEs H v) * SC ≤ specEvalTab d X * m) ∧
    (countZerosRange 0 (2 * m) v * SC ≤ X * m →
      countZerosRange m m (applyCEs H v) * SC ≤ specEvalTab d X * m) := by
  unfold specEvalTab
  split
  · exact lookupSpecPacked_sound_of_chunks specTab_4_ok_0  specTab_4_ok_512  specTab_4_ok_1024  specTab_4_ok_1536  specTab_4_ok_2048  hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_9_ok_0  specTab_9_ok_512  specTab_9_ok_1024  specTab_9_ok_1536  specTab_9_ok_2048  hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_10_ok_0 specTab_10_ok_512 specTab_10_ok_1024 specTab_10_ok_1536 specTab_10_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_12_ok_0 specTab_12_ok_512 specTab_12_ok_1024 specTab_12_ok_1536 specTab_12_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_14_ok_0 specTab_14_ok_512 specTab_14_ok_1024 specTab_14_ok_1536 specTab_14_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_16_ok_0 specTab_16_ok_512 specTab_16_ok_1024 specTab_16_ok_1536 specTab_16_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_20_ok_0 specTab_20_ok_512 specTab_20_ok_1024 specTab_20_ok_1536 specTab_20_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_22_ok_0 specTab_22_ok_512 specTab_22_ok_1024 specTab_22_ok_1536 specTab_22_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_26_ok_0 specTab_26_ok_512 specTab_26_ok_1024 specTab_26_ok_1536 specTab_26_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_28_ok_0 specTab_28_ok_512 specTab_28_ok_1024 specTab_28_ok_1536 specTab_28_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_30_ok_0 specTab_30_ok_512 specTab_30_ok_1024 specTab_30_ok_1536 specTab_30_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_32_ok_0 specTab_32_ok_512 specTab_32_ok_1024 specTab_32_ok_1536 specTab_32_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_34_ok_0 specTab_34_ok_512 specTab_34_ok_1024 specTab_34_ok_1536 specTab_34_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_38_ok_0 specTab_38_ok_512 specTab_38_ok_1024 specTab_38_ok_1536 specTab_38_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_42_ok_0 specTab_42_ok_512 specTab_42_ok_1024 specTab_42_ok_1536 specTab_42_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_56_ok_0 specTab_56_ok_512 specTab_56_ok_1024 specTab_56_ok_1536 specTab_56_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_68_ok_0 specTab_68_ok_512 specTab_68_ok_1024 specTab_68_ok_1536 specTab_68_ok_2048 hm hmf htan v
  · exact lookupSpecPacked_sound_of_chunks specTab_74_ok_0 specTab_74_ok_512 specTab_74_ok_1024 specTab_74_ok_1536 specTab_74_ok_2048 hm hmf htan v
  · rw [natMin_eq_min]
    constructor
    · intro hkX
      by_cases hmc : SC ≤ ceilDiv X 2
      · rw [Nat.min_eq_left hmc, Nat.mul_comm SC m]
        exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m _)
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]
        have hmin := firstMatching_min_ones hmf v
        have htot := countOnesRange_add 0 m m v
        rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
        have hsp := ceilDiv_spec (a := X) (b := 2) (by omega)
        have h2 : 2 * (countOnesRange 0 m (applyCEs H v) * SC) ≤ 2 * (ceilDiv X 2 * m) := by
          calc 2 * (countOnesRange 0 m (applyCEs H v) * SC)
              = (2 * countOnesRange 0 m (applyCEs H v)) * SC := (Nat.mul_assoc ..).symm
            _ ≤ countOnesRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC (by omega)
            _ ≤ X * m := hkX
            _ ≤ (2 * ceilDiv X 2) * m := Nat.mul_le_mul_right m hsp
            _ = 2 * (ceilDiv X 2 * m) := Nat.mul_assoc ..
        omega
    · intro hzX
      by_cases hmc : SC ≤ ceilDiv X 2
      · rw [Nat.min_eq_left hmc, Nat.mul_comm SC m]
        exact Nat.mul_le_mul_right SC (countZerosRange_le m m _)
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]
        have hmin := firstMatching_min_zeros hmf v
        have htot := countZerosRange_add 0 m m v
        rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
        have hsp := ceilDiv_spec (a := X) (b := 2) (by omega)
        have h2 : 2 * (countZerosRange m m (applyCEs H v) * SC) ≤ 2 * (ceilDiv X 2 * m) := by
          calc 2 * (countZerosRange m m (applyCEs H v) * SC)
              = (2 * countZerosRange m m (applyCEs H v)) * SC := (Nat.mul_assoc ..).symm
            _ ≤ countZerosRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC (by omega)
            _ ≤ X * m := hzX
            _ ≤ (2 * ceilDiv X 2) * m := Nat.mul_le_mul_right m hsp
            _ = 2 * (ceilDiv X 2 * m) := Nat.mul_assoc ..
        omega

theorem specEvalTab_surv {d m X : Nat} {H : List (Nat × Nat)}
    (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool)
    (hXk : X * m ≤ countOnesRange 0 (2 * m) v * SC) :
    (X - specEvalTab d X) * m ≤ countOnesRange m m (applyCEs H v) * SC := by
  unfold specEvalTab
  split
  · exact lookupSpecPacked_surv_of_chunks specTab_4_ok_0  specTab_4_ok_512  specTab_4_ok_1024  specTab_4_ok_1536  specTab_4_ok_2048  hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_9_ok_0  specTab_9_ok_512  specTab_9_ok_1024  specTab_9_ok_1536  specTab_9_ok_2048  hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_10_ok_0 specTab_10_ok_512 specTab_10_ok_1024 specTab_10_ok_1536 specTab_10_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_12_ok_0 specTab_12_ok_512 specTab_12_ok_1024 specTab_12_ok_1536 specTab_12_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_14_ok_0 specTab_14_ok_512 specTab_14_ok_1024 specTab_14_ok_1536 specTab_14_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_16_ok_0 specTab_16_ok_512 specTab_16_ok_1024 specTab_16_ok_1536 specTab_16_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_20_ok_0 specTab_20_ok_512 specTab_20_ok_1024 specTab_20_ok_1536 specTab_20_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_22_ok_0 specTab_22_ok_512 specTab_22_ok_1024 specTab_22_ok_1536 specTab_22_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_26_ok_0 specTab_26_ok_512 specTab_26_ok_1024 specTab_26_ok_1536 specTab_26_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_28_ok_0 specTab_28_ok_512 specTab_28_ok_1024 specTab_28_ok_1536 specTab_28_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_30_ok_0 specTab_30_ok_512 specTab_30_ok_1024 specTab_30_ok_1536 specTab_30_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_32_ok_0 specTab_32_ok_512 specTab_32_ok_1024 specTab_32_ok_1536 specTab_32_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_34_ok_0 specTab_34_ok_512 specTab_34_ok_1024 specTab_34_ok_1536 specTab_34_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_38_ok_0 specTab_38_ok_512 specTab_38_ok_1024 specTab_38_ok_1536 specTab_38_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_42_ok_0 specTab_42_ok_512 specTab_42_ok_1024 specTab_42_ok_1536 specTab_42_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_56_ok_0 specTab_56_ok_512 specTab_56_ok_1024 specTab_56_ok_1536 specTab_56_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_68_ok_0 specTab_68_ok_512 specTab_68_ok_1024 specTab_68_ok_1536 specTab_68_ok_2048 hm hmf htan v hXk
  · exact lookupSpecPacked_surv_of_chunks specTab_74_ok_0 specTab_74_ok_512 specTab_74_ok_1024 specTab_74_ok_1536 specTab_74_ok_2048 hm hmf htan v hXk
  · rw [natMin_eq_min]
    have htot_o := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) v
    have hsp_o := countOnesRange_add 0 m m (applyCEs H v)
    rw [show m + m = 2 * m by omega, Nat.zero_add] at hsp_o
    by_cases hmc : SC ≤ ceilDiv X 2
    · rw [Nat.min_eq_left hmc]
      have hle_L := countOnesRange_le 0 m (applyCEs H v)
      by_cases hXS : X ≤ SC
      · rw [Nat.sub_eq_zero_of_le hXS]; simp
      · have h1 : (X - SC) * m + SC * m = X * m := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : countOnesRange m m (applyCEs H v) * SC + countOnesRange 0 m (applyCEs H v) * SC =
            countOnesRange 0 (2 * m) v * SC := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3 : countOnesRange 0 m (applyCEs H v) * SC ≤ SC * m := by
          rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC hle_L
        omega
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]
      have hmin := firstMatching_min_ones hmf v
      have htot_v := countOnesRange_add 0 m m v
      rw [show m + m = 2 * m by omega, Nat.zero_add] at htot_v
      have hsp := ceilDiv_spec (a := X) (b := 2) (by omega)
      have h2sub : 2 * (X - ceilDiv X 2) ≤ X := by omega
      have h2surv : countOnesRange 0 (2 * m) v ≤ 2 * countOnesRange m m (applyCEs H v) := by omega
      have h2 : 2 * ((X - ceilDiv X 2) * m) ≤ 2 * (countOnesRange m m (applyCEs H v) * SC) := by
        calc 2 * ((X - ceilDiv X 2) * m)
            = (2 * (X - ceilDiv X 2)) * m := (Nat.mul_assoc ..).symm
          _ ≤ X * m := Nat.mul_le_mul_right m h2sub
          _ ≤ countOnesRange 0 (2 * m) v * SC := hXk
          _ ≤ (2 * countOnesRange m m (applyCEs H v)) * SC := Nat.mul_le_mul_right SC h2surv
          _ = 2 * (countOnesRange m m (applyCEs H v) * SC) := Nat.mul_assoc ..
      omega

private theorem specSlopeOk_core {d R M P Q m k s : Nat}
    (hchk : specSlopeOk d R M P Q = true) (hm : 0 < m)
    (h2s_le_k : 2 * s ≤ k) (hkR : k * M ≤ R * m)
    (htan : m * (d * d) * s ≤ (k - s) * (m * (4 * (d - 1)) + (d * d - 4 * (d - 1)) * s)) :
    s * Q ≤ P * k := by
  unfold specSlopeOk at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  cases hQP : Nat.ble Q P
  · rw [hQP] at hchk
    have hP_lt_Q : P < Q := by have := (ble_eq_false).mp hQP; omega
    cases hbad : (Nat.beq P 0 || Nat.ble d 2)
    · rw [hbad] at hchk
      simp only [Bool.or_eq_false_iff, beq_eq_false, ble_eq_false] at hbad
      have hlt : (Q - P) * (M * Q * (4 * (d - 1)) + (d * d - 4 * (d - 1)) * P * R) <
          M * Q * P * (d * d) := Nat.blt_eq.mp hchk
      apply Classical.byContradiction; intro hgt
      have hPk_lt : P * k < s * Q := Nat.lt_of_not_ge hgt
      have hs_pos : 0 < s := by
        cases s with | zero => simp at hPk_lt | succ _ => omega
      have hs_le_k : s ≤ k := by omega
      have hPks : P * (k - s) < (Q - P) * s := by
        have e1 : P * (k - s) + P * s = P * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hs_le_k]
        have e2 : (Q - P) * s + P * s = s * Q := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hP_lt_Q), Nat.mul_comm]
        omega
      have hQks : Q * (k - s) < (Q - P) * k := by
        have e1 : Q * (k - s) + s * Q = Q * k := by rw [Nat.mul_comm s Q, ← Nat.mul_add, Nat.sub_add_cancel hs_le_k]
        have e2 : (Q - P) * k + P * k = Q * k := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hP_lt_Q)]
        omega
      let sig2 := 4 * (d - 1)
      let diff := d * d - sig2
      have hmul : (M * Q * P * (d * d)) * (m * s) ≤
          (P * (k - s)) * (M * Q * sig2 * m) + (Q * (k - s)) * (M * P * diff * s) := by
        have h1 := Nat.mul_le_mul_right (M * Q * P) htan
        rw [Nat.mul_add, Nat.add_mul] at h1
        simpa [sig2, diff, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
      have ht1 : (P * (k - s)) * (M * Q * sig2 * m) ≤ ((Q - P) * (M * Q * sig2)) * (m * s) := by
        have h1 := Nat.mul_le_mul_right (M * Q * sig2 * m) (Nat.le_of_lt hPks)
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
      have ht2 : (Q * (k - s)) * (M * P * diff * s) ≤ ((Q - P) * (diff * P * R)) * (m * s) := by
        calc (Q * (k - s)) * (M * P * diff * s)
            ≤ ((Q - P) * k) * (M * P * diff * s) := Nat.mul_le_mul_right _ (Nat.le_of_lt hQks)
          _ = (k * M) * ((Q - P) * diff * P * s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (R * m) * ((Q - P) * diff * P * s) := Nat.mul_le_mul_right _ hkR
          _ = ((Q - P) * (diff * P * R)) * (m * s) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hcomb : (M * Q * P * (d * d)) * (m * s) ≤
          ((Q - P) * (M * Q * sig2 + diff * P * R)) * (m * s) := by
        have hsum := Nat.le_trans hmul (Nat.add_le_add ht1 ht2)
        have eR : ((Q - P) * (M * Q * sig2)) * (m * s) + ((Q - P) * (diff * P * R)) * (m * s) =
            ((Q - P) * (M * Q * sig2 + diff * P * R)) * (m * s) := by
          rw [← Nat.add_mul, ← Nat.mul_add]
        rwa [eR] at hsum
      have hfinal := Nat.le_of_mul_le_mul_right hcomb (Nat.mul_pos hm hs_pos)
      dsimp only [sig2, diff] at hfinal
      omega
    · rw [hbad] at hchk; cases hchk
  · have hQ_le_P : Q ≤ P := Nat.ble_eq.mp hQP
    calc s * Q ≤ k * Q := Nat.mul_le_mul_right Q (by omega)
      _ ≤ k * P := Nat.mul_le_mul_left k hQ_le_P
      _ = P * k := Nat.mul_comm k P

theorem specSlopeOk_sound {d R M P Q m : Nat} {H : List (Nat × Nat)}
    (hchk : specSlopeOk d R M P Q = true) (hm : 0 < m)
    (hmf : IsMatchingFirstBipartite m H) (htan : IsTannerHalver m (4 * (d - 1)) (d * d) H)
    (v : Nat → Bool) :
    (countOnesRange 0 (2 * m) v * M ≤ R * m →
      countOnesRange 0 m (applyCEs H v) * Q ≤ P * countOnesRange 0 (2 * m) v) ∧
    (countZerosRange 0 (2 * m) v * M ≤ R * m →
      countZerosRange m m (applyCEs H v) * Q ≤ P * countZerosRange 0 (2 * m) v) := by
  constructor
  · intro hkR
    have hmin := firstMatching_min_ones hmf v
    have htot := countOnesRange_add 0 m m v
    rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
    exact specSlopeOk_core hchk hm (by omega) hkR (htan v).1
  · intro hzR
    have hmin := firstMatching_min_zeros hmf v
    have htot := countZerosRange_add 0 m m v
    rw [show m + m = 2 * m by omega, Nat.zero_add] at htot
    exact specSlopeOk_core hchk hm (by omega) hzR (htan v).2

/-! ### Section 6B: Balanced Recursive Power-of-2 Peel `BP(ds)` & Soundness -/

abbrev TannerOracle (P : Nat → Prop) : Type :=
  ∀ (m d : Nat), 0 < m → P d →
    { H : List (Nat × Nat) //
        IsMatchingFirstBipartite m H ∧ H.length ≤ d * m ∧ IsTannerHalver m (4 * (d - 1)) (d * d) H }

noncomputable def ramanujanOracle (hRam : HasBalancedRamanujanHalvers) :
    TannerOracle (fun d => 2 ≤ d ∧ 2 ∣ d) :=
  fun m d hm hd =>
    ⟨Classical.choose (hRam m d hm hd.1 hd.2), Classical.choose_spec (hRam m d hm hd.1 hd.2)⟩

noncomputable def morgensternOracle (hMorg : HasMorgensternRamanujanHalvers) :
    TannerOracle (fun d => 1 ≤ d ∧ IsPrimePower (d - 1)) :=
  fun m d hm hd => by
    have h := hMorg m (d - 1) hm hd.2
    have hdeq : (d - 1) + 1 = d := by omega
    rw [hdeq] at h
    exact ⟨Classical.choose h, Classical.choose_spec h⟩

def bpCost : List Nat → Nat → Nat
  | [], _ => 0
  | d :: rest, m => d * (m / 2) + bpCost rest (m / 2)

theorem dvd_two_of_pow_succ_dvd {k m : Nat} (h : 2 ^ (k + 1) ∣ m) : 2 ∣ m :=
  Nat.dvd_trans (by change 2 ^ 1 ∣ 2 ^ (k + 1); exact Nat.pow_dvd_pow 2 (by omega)) h

theorem half_pos_of_pow_succ_dvd {k m : Nat} (hm : 0 < m) (h : 2 ^ (k + 1) ∣ m) : 0 < m / 2 := by
  rcases dvd_two_of_pow_succ_dvd h with ⟨q, hq⟩; omega

theorem half_pow_dvd_of_pow_succ_dvd {k m : Nat} (h : 2 ^ (k + 1) ∣ m) : 2 ^ k ∣ m / 2 := by
  rcases h with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [this, Nat.mul_assoc] at hq
  omega

/-- Balanced power-of-2 peel peeling `A` from left to right, leaving `A_2` at `[off + m - m/2^k, off + m)`. -/
noncomputable def bpPeelRight {P : Nat → Prop} (oracle : TannerOracle P) :
    (ds : List Nat) → (∀ d ∈ ds, P d) → (off m : Nat) → 0 < m → 2 ^ ds.length ∣ m → List (Nat × Nat)
  | [], _, _, _, _, _ => []
  | d :: rest, hP, off, m, hm, hdiv =>
    have hsub_pos := half_pos_of_pow_succ_dvd hm hdiv
    have hsub_div := half_pow_dvd_of_pow_succ_dvd hdiv
    let H := (oracle (m / 2) d hsub_pos (hP d (List.mem_cons_self ..))).1
    shiftNet off H ++
      bpPeelRight oracle rest (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd'))
        (off + m / 2) (m / 2) hsub_pos hsub_div

/-- Balanced power-of-2 peel spilling `B` from right to left, leaving `B_1` at `[off, off + m/2^k)`. -/
noncomputable def bpPeelLeft {P : Nat → Prop} (oracle : TannerOracle P) :
    (ds : List Nat) → (∀ d ∈ ds, P d) → (off m : Nat) → 0 < m → 2 ^ ds.length ∣ m → List (Nat × Nat)
  | [], _, _, _, _, _ => []
  | d :: rest, hP, off, m, hm, hdiv =>
    have hsub_pos := half_pos_of_pow_succ_dvd hm hdiv
    have hsub_div := half_pow_dvd_of_pow_succ_dvd hdiv
    let H := (oracle (m / 2) d hsub_pos (hP d (List.mem_cons_self ..))).1
    shiftNet off H ++
      bpPeelLeft oracle rest (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd'))
        off (m / 2) hsub_pos hsub_div

theorem bpPeelRight_length {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m : Nat) (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) :
    (bpPeelRight oracle ds hP off m hm hdiv).length ≤ bpCost ds m := by
  induction ds generalizing off m with
  | nil => simp [bpPeelRight, bpCost]
  | cons d rest ih =>
    simp only [bpPeelRight, bpCost, List.length_append, shiftNet_length]
    have h1 := (oracle (m / 2) d (half_pos_of_pow_succ_dvd hm hdiv) (hP d (List.mem_cons_self ..))).2.2.1
    have h2 := ih (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')) (off + m / 2) (m / 2)
      (half_pos_of_pow_succ_dvd hm hdiv) (half_pow_dvd_of_pow_succ_dvd hdiv)
    omega

theorem bpPeelLeft_length {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m : Nat) (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) :
    (bpPeelLeft oracle ds hP off m hm hdiv).length ≤ bpCost ds m := by
  induction ds generalizing off m with
  | nil => simp [bpPeelLeft, bpCost]
  | cons d rest ih =>
    simp only [bpPeelLeft, bpCost, List.length_append, shiftNet_length]
    have h1 := (oracle (m / 2) d (half_pos_of_pow_succ_dvd hm hdiv) (hP d (List.mem_cons_self ..))).2.2.1
    have h2 := ih (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')) off (m / 2)
      (half_pos_of_pow_succ_dvd hm hdiv) (half_pow_dvd_of_pow_succ_dvd hdiv)
    omega

theorem bpPeelRight_range {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m : Nat) (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) :
    ∀ g ∈ bpPeelRight oracle ds hP off m hm hdiv,
      off ≤ g.1 ∧ g.1 < off + m ∧ off ≤ g.2 ∧ g.2 < off + m := by
  induction ds generalizing off m with
  | nil => intro g hg; cases hg
  | cons d rest ih =>
    have hm2 : 2 * (m / 2) = m := by rcases dvd_two_of_pow_succ_dvd hdiv with ⟨q, hq⟩; omega
    intro g hg
    simp only [bpPeelRight, List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [shiftNet, List.mem_map] at h1
      rcases h1 with ⟨g', hg', rfl⟩
      have hmf := (oracle (m / 2) d (half_pos_of_pow_succ_dvd hm hdiv) (hP d (List.mem_cons_self ..))).2.1
      have hrg := isBipartiteNet_inRange hmf.1 g' hg'
      omega
    · have := ih (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')) (off + m / 2) (m / 2)
        (half_pos_of_pow_succ_dvd hm hdiv) (half_pow_dvd_of_pow_succ_dvd hdiv) g h2
      omega

theorem bpPeelLeft_range {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m : Nat) (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) :
    ∀ g ∈ bpPeelLeft oracle ds hP off m hm hdiv,
      off ≤ g.1 ∧ g.1 < off + m ∧ off ≤ g.2 ∧ g.2 < off + m := by
  induction ds generalizing off m with
  | nil => intro g hg; cases hg
  | cons d rest ih =>
    have hm2 : 2 * (m / 2) = m := by rcases dvd_two_of_pow_succ_dvd hdiv with ⟨q, hq⟩; omega
    intro g hg
    simp only [bpPeelLeft, List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [shiftNet, List.mem_map] at h1
      rcases h1 with ⟨g', hg', rfl⟩
      have hmf := (oracle (m / 2) d (half_pos_of_pow_succ_dvd hm hdiv) (hP d (List.mem_cons_self ..))).2.1
      have hrg := isBipartiteNet_inRange hmf.1 g' hg'
      omega
    · have := ih (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')) off (m / 2)
        (half_pos_of_pow_succ_dvd hm hdiv) (half_pow_dvd_of_pow_succ_dvd hdiv) g h2
      omega

private theorem countOnesRange_shift_eval (off a len : Nat) (H : List (Nat × Nat)) (v : Nat → Bool) :
    countOnesRange (off + a) len (applyCEs (shiftNet off H) v) =
      countOnesRange a len (applyCEs H (fun i => v (i + off))) := by
  unfold countOnesRange
  apply sumFin_congr
  intro i _
  have h1 : off + a + i = (a + i) + off := by omega
  rw [h1, applyCEs_shift]

private theorem bpLeak_go_acc (ds : List Nat) (sh r acc : Nat) :
    bpLeak.go ds sh r acc = acc + bpLeak.go ds sh r 0 := by
  induction ds generalizing sh r acc with
  | nil => simp [bpLeak.go]
  | cons dj rest ih =>
    simp only [bpLeak.go, eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.zero_add]
    rw [ih (sh * 2) (r - natMin r (ceilDiv (specEvalTab dj (sh * r)) sh)) (acc + natMin r (ceilDiv (specEvalTab dj (sh * r)) sh))]
    rw [ih (sh * 2) (r - natMin r (ceilDiv (specEvalTab dj (sh * r)) sh)) (natMin r (ceilDiv (specEvalTab dj (sh * r)) sh))]
    omega

private theorem bpLeak_go_le (ds : List Nat) (sh r : Nat) :
    bpLeak.go ds sh r 0 ≤ r := by
  induction ds generalizing sh r with
  | nil => simp [bpLeak.go]
  | cons dj rest ih =>
    simp only [bpLeak.go, eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.zero_add]
    rw [bpLeak_go_acc]
    let l := natMin r (ceilDiv (specEvalTab dj (sh * r)) sh)
    have hl : l ≤ r := by dsimp only [l]; rw [natMin_eq_min]; exact Nat.min_le_left ..
    have hrest := ih (sh * 2) (r - l)
    change l + bpLeak.go rest (sh * 2) (r - l) 0 ≤ r
    omega

private theorem bpLeak_go_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off mCur mTot sh r : Nat)
    (hmCur : 0 < mCur) (hdiv : 2 ^ ds.length ∣ mCur) (hsh : 0 < sh)
    (hrel : sh * mCur = 2 * mTot) (v : Nat → Bool) :
    let net := bpPeelRight oracle ds hP off mCur hmCur hdiv
    let mSurv := mCur / 2 ^ ds.length
    let leak := countOnesRange off (mCur - mSurv) (applyCEs net v)
    let surv := countOnesRange (off + (mCur - mSurv)) mSurv (applyCEs net v)
    (countOnesRange off mCur v * SC ≤ r * mTot → leak * SC ≤ bpLeak.go ds sh r 0 * mTot) ∧
    (r * mTot ≤ countOnesRange off mCur v * SC → (r - bpLeak.go ds sh r 0) * mTot ≤ surv * SC) := by
  induction ds generalizing off mCur sh r v with
  | nil =>
    simp only [bpPeelRight, bpLeak.go, List.length_nil, Nat.pow_zero, Nat.div_one, Nat.sub_self,
      Nat.add_zero, applyCEs, Nat.sub_zero, Nat.zero_mul]
    constructor
    · intro _; simp [countOnesRange, sumFin]
    · intro h; exact h
  | cons dj rest ih =>
    have hm2 : 2 * (mCur / 2) = mCur := by rcases dvd_two_of_pow_succ_dvd hdiv with ⟨q, hq⟩; omega
    have hsub_pos := half_pos_of_pow_succ_dvd hmCur hdiv
    have hsub_div := half_pow_dvd_of_pow_succ_dvd hdiv
    have hP_rest : ∀ d' ∈ rest, P d' := fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')
    have hpow_eq : mCur / 2 ^ (rest.length + 1) = (mCur / 2) / 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have hmSurv_le : (mCur / 2) / 2 ^ rest.length ≤ mCur / 2 := Nat.div_le_self ..
    have hsh_half : sh * (mCur / 2) = mTot := by
      have : 2 * (sh * (mCur / 2)) = sh * (2 * (mCur / 2)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hm2, hrel] at this; omega
    have hrel_next : (sh * 2) * (mCur / 2) = 2 * mTot := by
      calc (sh * 2) * (mCur / 2) = 2 * (sh * (mCur / 2)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 * mTot := by rw [hsh_half]
    let Hspec := oracle (mCur / 2) dj hsub_pos (hP dj (List.mem_cons_self ..))
    let H := Hspec.1
    have hmf := Hspec.2.1
    have htan := Hspec.2.2.2
    let v1 := applyCEs (shiftNet off H) v
    let restNet := bpPeelRight oracle rest hP_rest (off + mCur / 2) (mCur / 2) hsub_pos hsub_div
    have hnet_eq : bpPeelRight oracle (dj :: rest) hP off mCur hmCur hdiv = shiftNet off H ++ restNet := rfl
    have hv_fin : applyCEs (shiftNet off H ++ restNet) v = applyCEs restNet v1 := applyCEs_append ..
    have hout_L : countOnesRange off (mCur / 2) (applyCEs restNet v1) = countOnesRange off (mCur / 2) v1 := by
      apply countOnesRange_applyCEs_outside
      intro g hg
      have hrg := bpPeelRight_range oracle rest hP_rest (off + mCur / 2) (mCur / 2) hsub_pos hsub_div g hg
      omega
    have hshift_in : countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) = countOnesRange off mCur v := by
      rw [hm2]; unfold countOnesRange; apply sumFin_congr; intro i _; simp [Nat.add_comm]
    have hshift_L : countOnesRange off (mCur / 2) v1 =
        countOnesRange 0 (mCur / 2) (applyCEs H (fun i => v (i + off))) := by
      have := countOnesRange_shift_eval off 0 (mCur / 2) H v
      simpa [v1] using this
    have hshift_R : countOnesRange (off + mCur / 2) (mCur / 2) v1 =
        countOnesRange (mCur / 2) (mCur / 2) (applyCEs H (fun i => v (i + off))) :=
      countOnesRange_shift_eval off (mCur / 2) (mCur / 2) H v
    have htot_H : countOnesRange off (mCur / 2) v1 + countOnesRange (off + mCur / 2) (mCur / 2) v1 =
        countOnesRange off mCur v := by
      have h1 := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) (fun i => v (i + off))
      have h2 := countOnesRange_add 0 (mCur / 2) (mCur / 2) (applyCEs H (fun i => v (i + off)))
      rw [show mCur / 2 + mCur / 2 = 2 * (mCur / 2) by omega, Nat.zero_add] at h2
      rw [hshift_L, hshift_R, ← h2, h1, hshift_in]
    have htot_rest : countOnesRange (off + mCur / 2) (mCur / 2 - (mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1) +
        countOnesRange (off + mCur / 2 + (mCur / 2 - (mCur / 2) / 2 ^ rest.length)) ((mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1) =
        countOnesRange (off + mCur / 2) (mCur / 2) v1 := by
      have h1 := countOnesRange_applyCEs_inside (bpPeelRight_range oracle rest hP_rest (off + mCur / 2) (mCur / 2) hsub_pos hsub_div) v1
      have h2 := countOnesRange_add (off + mCur / 2) (mCur / 2 - (mCur / 2) / 2 ^ rest.length) ((mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1)
      rw [Nat.sub_add_cancel hmSurv_le] at h2
      rw [← h2, h1]
    have hleak_split : countOnesRange off (mCur - mCur / 2 ^ (dj :: rest).length) (applyCEs (shiftNet off H ++ restNet) v) =
        countOnesRange off (mCur / 2) v1 +
        countOnesRange (off + mCur / 2) (mCur / 2 - (mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1) := by
      rw [hv_fin, List.length_cons, hpow_eq]
      have hsp := countOnesRange_add off (mCur / 2) (mCur / 2 - (mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1)
      rw [show mCur / 2 + (mCur / 2 - (mCur / 2) / 2 ^ rest.length) = mCur - (mCur / 2) / 2 ^ rest.length by omega] at hsp
      rw [hsp, hout_L]
    have hsurv_eq : countOnesRange (off + (mCur - mCur / 2 ^ (dj :: rest).length)) (mCur / 2 ^ (dj :: rest).length) (applyCEs (shiftNet off H ++ restNet) v) =
        countOnesRange (off + mCur / 2 + (mCur / 2 - (mCur / 2) / 2 ^ rest.length)) ((mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1) := by
      rw [hv_fin, List.length_cons, hpow_eq]
      congr 1; omega
    let l := natMin r (ceilDiv (specEvalTab dj (sh * r)) sh)
    have hl_le_r : l ≤ r := by dsimp only [l]; rw [natMin_eq_min]; exact Nat.min_le_left ..
    have hgo_eq : bpLeak.go (dj :: rest) sh r 0 = l + bpLeak.go rest (sh * 2) (r - l) 0 := by
      simp only [bpLeak.go, eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.zero_add]
      exact bpLeak_go_acc rest (sh * 2) (r - l) l
    have hIH := ih hP_rest (off + mCur / 2) (mCur / 2) (sh * 2) (r - l) hsub_pos hsub_div (by omega) hrel_next v1
    dsimp only at hIH
    dsimp only
    rw [hnet_eq, hleak_split, hsurv_eq, hgo_eq]
    constructor
    · intro ha_le
      have hl0_le : countOnesRange off (mCur / 2) v1 * SC ≤ l * mTot := by
        have h1 : countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) * SC ≤ (sh * r) * (mCur / 2) := by
          rw [hshift_in]; calc countOnesRange off mCur v * SC ≤ r * mTot := ha_le
            _ = r * (sh * (mCur / 2)) := by rw [hsh_half]
            _ = (sh * r) * (mCur / 2) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hspec := (specEvalTab_sound hsub_pos hmf htan (fun i => v (i + off))).1 h1
        have hceil : countOnesRange off (mCur / 2) v1 * SC ≤ ceilDiv (specEvalTab dj (sh * r)) sh * mTot := by
          rw [hshift_L]
          apply Nat.le_of_mul_le_mul_left _ hsh
          calc sh * (countOnesRange 0 (mCur / 2) (applyCEs H (fun i => v (i + off))) * SC)
              ≤ sh * (specEvalTab dj (sh * r) * (mCur / 2)) := Nat.mul_le_mul_left sh hspec
            _ = specEvalTab dj (sh * r) * (sh * (mCur / 2)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = specEvalTab dj (sh * r) * mTot := by rw [hsh_half]
            _ ≤ (sh * ceilDiv (specEvalTab dj (sh * r)) sh) * mTot := Nat.mul_le_mul_right mTot (ceilDiv_spec hsh)
            _ = sh * (ceilDiv (specEvalTab dj (sh * r)) sh * mTot) := Nat.mul_assoc ..
        have htriv : countOnesRange off (mCur / 2) v1 * SC ≤ r * mTot :=
          Nat.le_trans (Nat.mul_le_mul_right SC (by omega)) ha_le
        dsimp only [l]; rw [natMin_eq_min]
        by_cases hmc : r ≤ ceilDiv (specEvalTab dj (sh * r)) sh
        · rw [Nat.min_eq_left hmc]; exact htriv
        · rw [Nat.min_eq_right (by omega)]; exact hceil
      by_cases hr1 : countOnesRange (off + mCur / 2) (mCur / 2) v1 * SC ≤ (r - l) * mTot
      · have h2 := hIH.1 hr1
        rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hl0_le h2
      · have h2 : ((r - l) - bpLeak.go rest (sh * 2) (r - l) 0) * mTot ≤
            countOnesRange (off + mCur / 2 + (mCur / 2 - (mCur / 2) / 2 ^ rest.length)) ((mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1) * SC :=
          hIH.2 (Nat.le_of_lt (Nat.lt_of_not_ge hr1))
        have hG_le := bpLeak_go_le rest (sh * 2) (r - l)
        have eR : (l + bpLeak.go rest (sh * 2) (r - l) 0) * mTot +
            ((r - l) - bpLeak.go rest (sh * 2) (r - l) 0) * mTot = r * mTot := by
          rw [← Nat.add_mul]; congr 1; omega
        have eL : (countOnesRange off (mCur / 2) v1 +
            countOnesRange (off + mCur / 2) (mCur / 2 - (mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1)) * SC +
            countOnesRange (off + mCur / 2 + (mCur / 2 - (mCur / 2) / 2 ^ rest.length)) ((mCur / 2) / 2 ^ rest.length) (applyCEs restNet v1) * SC =
            countOnesRange off mCur v * SC := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
    · intro ha_ge
      have hr1_ge : (r - l) * mTot ≤ countOnesRange (off + mCur / 2) (mCur / 2) v1 * SC := by
        dsimp only [l]; rw [natMin_eq_min]
        by_cases hmc : r ≤ ceilDiv (specEvalTab dj (sh * r)) sh
        · rw [Nat.min_eq_left hmc, Nat.sub_self]; simp
        · rw [Nat.min_eq_right (by omega)]
          have h1 : (sh * r) * (mCur / 2) ≤ countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) * SC := by
            rw [hshift_in]
            calc (sh * r) * (mCur / 2) = r * (sh * (mCur / 2)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = r * mTot := by rw [hsh_half]
              _ ≤ countOnesRange off mCur v * SC := ha_ge
          have hsurv := specEvalTab_surv hsub_pos hmf htan (fun i => v (i + off)) h1
          rw [← hshift_R] at hsurv
          have hsh_sub : sh * (r - ceilDiv (specEvalTab dj (sh * r)) sh) ≤ sh * r - specEvalTab dj (sh * r) := by
            have hc := ceilDiv_spec (a := specEvalTab dj (sh * r)) hsh
            have hle : ceilDiv (specEvalTab dj (sh * r)) sh ≤ r := by omega
            have e1 : sh * (r - ceilDiv (specEvalTab dj (sh * r)) sh) + sh * ceilDiv (specEvalTab dj (sh * r)) sh = sh * r := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            omega
          calc (r - ceilDiv (specEvalTab dj (sh * r)) sh) * mTot
              = (r - ceilDiv (specEvalTab dj (sh * r)) sh) * (sh * (mCur / 2)) := by rw [hsh_half]
            _ = (sh * (r - ceilDiv (specEvalTab dj (sh * r)) sh)) * (mCur / 2) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (sh * r - specEvalTab dj (sh * r)) * (mCur / 2) := Nat.mul_le_mul_right _ hsh_sub
            _ ≤ countOnesRange (off + mCur / 2) (mCur / 2) v1 * SC := hsurv
      have h2 := hIH.2 hr1_ge
      rwa [Nat.sub_sub] at h2

theorem bpLeak_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m a : Nat)
    (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) (v : Nat → Bool)
    (ha : countOnesRange off m v * SC ≤ a * m) :
    countOnesRange off (m - m / 2 ^ ds.length) (applyCEs (bpPeelRight oracle ds hP off m hm hdiv) v) * SC ≤
      bpLeak ds a * m := by
  unfold bpLeak; rw [natMin_eq_min]
  have hgo := (bpLeak_go_sound oracle ds hP off m m 2 a hm hdiv (by omega) (by rw [Nat.mul_comm]) v).1 ha
  have htriv : countOnesRange off (m - m / 2 ^ ds.length) (applyCEs (bpPeelRight oracle ds hP off m hm hdiv) v) * SC ≤ a * m := by
    have htot := countOnesRange_applyCEs_inside (bpPeelRight_range oracle ds hP off m hm hdiv) v
    have hsp := countOnesRange_add off (m - m / 2 ^ ds.length) (m / 2 ^ ds.length)
      (applyCEs (bpPeelRight oracle ds hP off m hm hdiv) v)
    rw [Nat.sub_add_cancel (Nat.div_le_self ..)] at hsp
    exact Nat.le_trans (Nat.mul_le_mul_right SC (by omega)) ha
  by_cases hmc : a ≤ bpLeak.go ds 2 a 0
  · rw [Nat.min_eq_left hmc]; exact htriv
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmc))]; exact hgo

private theorem bpSpill_go_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off mCur mTot sh cur : Nat)
    (hmCur : 0 < mCur) (hdiv : 2 ^ ds.length ∣ mCur) (hsh : 0 < sh)
    (hrel : sh * mCur = 2 * mTot) (v : Nat → Bool)
    (hcur : countOnesRange off mCur v * SC ≤ cur * mTot) :
    countOnesRange off (mCur / 2 ^ ds.length) (applyCEs (bpPeelLeft oracle ds hP off mCur hmCur hdiv) v) * SC ≤
      bpSpill.go ds sh cur * mTot := by
  induction ds generalizing off mCur sh cur v with
  | nil =>
    simpa [bpPeelLeft, bpSpill.go, applyCEs] using hcur
  | cons dj rest ih =>
    have hm2 : 2 * (mCur / 2) = mCur := by rcases dvd_two_of_pow_succ_dvd hdiv with ⟨q, hq⟩; omega
    have hsub_pos := half_pos_of_pow_succ_dvd hmCur hdiv
    have hsub_div := half_pow_dvd_of_pow_succ_dvd hdiv
    have hP_rest : ∀ d' ∈ rest, P d' := fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')
    have hpow_eq : mCur / 2 ^ (rest.length + 1) = (mCur / 2) / 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have hsh_half : sh * (mCur / 2) = mTot := by
      have : 2 * (sh * (mCur / 2)) = sh * (2 * (mCur / 2)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hm2, hrel] at this; omega
    have hrel_next : (sh * 2) * (mCur / 2) = 2 * mTot := by
      calc (sh * 2) * (mCur / 2) = 2 * (sh * (mCur / 2)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 * mTot := by rw [hsh_half]
    let Hspec := oracle (mCur / 2) dj hsub_pos (hP dj (List.mem_cons_self ..))
    let H := Hspec.1
    have hmf := Hspec.2.1
    have htan := Hspec.2.2.2
    let v1 := applyCEs (shiftNet off H) v
    have hshift_in : countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) = countOnesRange off mCur v := by
      rw [hm2]; unfold countOnesRange; apply sumFin_congr; intro i _; simp [Nat.add_comm]
    have hshift_L : countOnesRange off (mCur / 2) v1 =
        countOnesRange 0 (mCur / 2) (applyCEs H (fun i => v (i + off))) := by
      have := countOnesRange_shift_eval off 0 (mCur / 2) H v
      simpa [v1] using this
    have h1 : countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) * SC ≤ (sh * cur) * (mCur / 2) := by
      rw [hshift_in]
      calc countOnesRange off mCur v * SC ≤ cur * mTot := hcur
        _ = cur * (sh * (mCur / 2)) := by rw [hsh_half]
        _ = (sh * cur) * (mCur / 2) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hspec := (specEvalTab_sound hsub_pos hmf htan (fun i => v (i + off))).1 h1
    have hceil : countOnesRange off (mCur / 2) v1 * SC ≤ ceilDiv (specEvalTab dj (sh * cur)) sh * mTot := by
      rw [hshift_L]
      apply Nat.le_of_mul_le_mul_left _ hsh
      calc sh * (countOnesRange 0 (mCur / 2) (applyCEs H (fun i => v (i + off))) * SC)
          ≤ sh * (specEvalTab dj (sh * cur) * (mCur / 2)) := Nat.mul_le_mul_left sh hspec
        _ = specEvalTab dj (sh * cur) * (sh * (mCur / 2)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = specEvalTab dj (sh * cur) * mTot := by rw [hsh_half]
        _ ≤ (sh * ceilDiv (specEvalTab dj (sh * cur)) sh) * mTot := Nat.mul_le_mul_right mTot (ceilDiv_spec hsh)
        _ = sh * (ceilDiv (specEvalTab dj (sh * cur)) sh * mTot) := Nat.mul_assoc ..
    have htriv : countOnesRange off (mCur / 2) v1 * SC ≤ cur * mTot := by
      have htot := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) (fun i => v (i + off))
      have hsp := countOnesRange_add 0 (mCur / 2) (mCur / 2) (applyCEs H (fun i => v (i + off)))
      rw [show mCur / 2 + mCur / 2 = 2 * (mCur / 2) by omega, Nat.zero_add, htot] at hsp
      have hle_cnt : countOnesRange 0 (mCur / 2) (applyCEs H (fun i => v (i + off))) ≤
          countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) := by omega
      rw [hshift_L]
      exact Nat.le_trans (Nat.mul_le_mul_right SC hle_cnt) (by rw [hshift_in]; exact hcur)
    have hny : countOnesRange off (mCur / 2) v1 * SC ≤
        natMin cur (ceilDiv (specEvalTab dj (sh * cur)) sh) * mTot := by
      rw [natMin_eq_min]
      by_cases hmc : cur ≤ ceilDiv (specEvalTab dj (sh * cur)) sh
      · rw [Nat.min_eq_left hmc]; exact htriv
      · rw [Nat.min_eq_right (by omega)]; exact hceil
    simp only [bpPeelLeft, bpSpill.go, eagerReduce_eq, List.length_cons, applyCEs_append]
    rw [hpow_eq]
    exact ih hP_rest off (mCur / 2) (sh * 2) _ hsub_pos hsub_div (by omega) hrel_next v1 hny

theorem bpSpill_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m y : Nat)
    (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) (v : Nat → Bool)
    (hy : countOnesRange off m v * SC ≤ y * m) :
    countOnesRange off (m / 2 ^ ds.length) (applyCEs (bpPeelLeft oracle ds hP off m hm hdiv) v) * SC ≤
      bpSpill ds y * m :=
  bpSpill_go_sound oracle ds hP off m m 2 y hm hdiv (by omega) (by rw [Nat.mul_comm]) v hy

private theorem bpSlopeWithWits_go_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (wits : List (Nat × Nat)) (hP : ∀ d ∈ wits.map Prod.fst, P d)
    (rNum rDen targetSlope off mCur mTot sh svDn aTot : Nat)
    (hmCur : 0 < mCur) (hdiv : 2 ^ (wits.map Prod.fst).length ∣ mCur)
    (hsh : 0 < sh) (hrel : sh * mCur = 2 * mTot)
    (hchk : bpSlopeWithWits.go rNum rDen targetSlope wits sh svDn = true)
    (hsv_le : svDn ≤ SC) (ha_le : aTot * rDen ≤ rNum * mTot) (v : Nat → Bool)
    (hcur_le : countOnesRange off mCur v ≤ aTot)
    (hinv : svDn * aTot ≤ SC * countOnesRange off mCur v) :
    ∃ svEnd, svEnd ≤ SC ∧ SC - svEnd ≤ targetSlope ∧
      svEnd * aTot ≤ SC * countOnesRange (off + (mCur - mCur / 2 ^ (wits.map Prod.fst).length))
        (mCur / 2 ^ (wits.map Prod.fst).length)
        (applyCEs (bpPeelRight oracle (wits.map Prod.fst) hP off mCur hmCur hdiv) v) := by
  induction wits generalizing off mCur sh svDn v with
  | nil =>
    simp only [bpSlopeWithWits.go, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
    have hble : SC - svDn ≤ targetSlope := Nat.ble_eq.mp hchk
    refine ⟨svDn, hsv_le, hble, ?_⟩
    simpa [bpPeelRight, applyCEs] using hinv
  | cons w rest ih =>
    rcases w with ⟨dj, sl⟩
    simp only [List.map_cons, List.length_cons] at hdiv hP ⊢
    have hm2 : 2 * (mCur / 2) = mCur := by rcases dvd_two_of_pow_succ_dvd hdiv with ⟨q, hq⟩; omega
    have hsub_pos := half_pos_of_pow_succ_dvd hmCur hdiv
    have hsub_div := half_pow_dvd_of_pow_succ_dvd hdiv
    have hP_rest : ∀ d' ∈ rest.map Prod.fst, P d' := fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')
    have hpow_eq : mCur / 2 ^ ((rest.map Prod.fst).length + 1) = (mCur / 2) / 2 ^ (rest.map Prod.fst).length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have hsh_half : sh * (mCur / 2) = mTot := by
      have : 2 * (sh * (mCur / 2)) = sh * (2 * (mCur / 2)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hm2, hrel] at this; omega
    have hrel_next : (sh * 2) * (mCur / 2) = 2 * mTot := by
      calc (sh * 2) * (mCur / 2) = 2 * (sh * (mCur / 2)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 * mTot := by rw [hsh_half]
    simp only [bpSlopeWithWits.go, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
    cases hsl : specSlopeOk dj (rNum * sh) rDen sl SC
    · rw [hsl] at hchk; cases hchk
    · rw [hsl] at hchk
      let Hspec := oracle (mCur / 2) dj hsub_pos (hP dj (List.mem_cons_self ..))
      let H := Hspec.1
      have hmf := Hspec.2.1
      have htan := Hspec.2.2.2
      let v1 := applyCEs (shiftNet off H) v
      have hshift_in : countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) = countOnesRange off mCur v := by
        rw [hm2]; unfold countOnesRange; apply sumFin_congr; intro i _; simp [Nat.add_comm]
      have hshift_L : countOnesRange off (mCur / 2) v1 =
          countOnesRange 0 (mCur / 2) (applyCEs H (fun i => v (i + off))) := by
        have := countOnesRange_shift_eval off 0 (mCur / 2) H v
        simpa [v1] using this
      have hshift_R : countOnesRange (off + mCur / 2) (mCur / 2) v1 =
          countOnesRange (mCur / 2) (mCur / 2) (applyCEs H (fun i => v (i + off))) :=
        countOnesRange_shift_eval off (mCur / 2) (mCur / 2) H v
      have htot_H : countOnesRange off (mCur / 2) v1 + countOnesRange (off + mCur / 2) (mCur / 2) v1 =
          countOnesRange off mCur v := by
        have h1 := countOnesRange_applyCEs (isBipartiteNet_inRange hmf.1) (fun i => v (i + off))
        have h2 := countOnesRange_add 0 (mCur / 2) (mCur / 2) (applyCEs H (fun i => v (i + off)))
        rw [show mCur / 2 + mCur / 2 = 2 * (mCur / 2) by omega, Nat.zero_add] at h2
        rw [hshift_L, hshift_R, ← h2, h1, hshift_in]
      have hcurR : countOnesRange 0 (2 * (mCur / 2)) (fun i => v (i + off)) * rDen ≤ (rNum * sh) * (mCur / 2) := by
        rw [hshift_in]
        calc countOnesRange off mCur v * rDen ≤ aTot * rDen := Nat.mul_le_mul_right rDen hcur_le
          _ ≤ rNum * mTot := ha_le
          _ = rNum * (sh * (mCur / 2)) := by rw [hsh_half]
          _ = (rNum * sh) * (mCur / 2) := by rw [Nat.mul_assoc]
      have hleak_j := (specSlopeOk_sound hsl hsub_pos hmf htan (fun i => v (i + off))).1 hcurR
      rw [← hshift_L, hshift_in] at hleak_j
      have hSC_pos : 0 < SC := by decide
      let stay := SC - sl
      let svDn' := (svDn * stay) / SC
      have hsv'_le : svDn' ≤ SC := by
        have h1 : svDn * stay ≤ SC * SC := Nat.mul_le_mul hsv_le (Nat.sub_le ..)
        exact Nat.div_le_of_le_mul h1
      have hstay_step : stay * countOnesRange off mCur v ≤ SC * countOnesRange (off + mCur / 2) (mCur / 2) v1 := by
        by_cases hle : SC ≤ sl
        · simp [stay, Nat.sub_eq_zero_of_le hle]
        · have e1 : stay * countOnesRange off mCur v + sl * countOnesRange off mCur v = SC * countOnesRange off mCur v := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have e2 : countOnesRange off (mCur / 2) v1 * SC + SC * countOnesRange (off + mCur / 2) (mCur / 2) v1 =
              SC * countOnesRange off mCur v := by
            rw [Nat.mul_comm _ SC, ← Nat.mul_add, htot_H]
          omega
      have hinv' : svDn' * aTot ≤ SC * countOnesRange (off + mCur / 2) (mCur / 2) v1 := by
        apply Nat.le_of_mul_le_mul_right _ hSC_pos
        calc (svDn' * aTot) * SC = (svDn' * SC) * aTot := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (svDn * stay) * aTot := Nat.mul_le_mul_right aTot (Nat.div_mul_le_self ..)
          _ = stay * (svDn * aTot) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ stay * (SC * countOnesRange off mCur v) := Nat.mul_le_mul_left stay hinv
          _ = SC * (stay * countOnesRange off mCur v) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ SC * (SC * countOnesRange (off + mCur / 2) (mCur / 2) v1) := Nat.mul_le_mul_left SC hstay_step
          _ = (SC * countOnesRange (off + mCur / 2) (mCur / 2) v1) * SC := Nat.mul_comm ..
      rcases ih hP_rest (off + mCur / 2) (mCur / 2) (sh * 2) svDn' hsub_pos hsub_div (by omega)
        hrel_next hchk hsv'_le v1 (by omega) hinv' with ⟨svEnd, h1, h2, h3⟩
      refine ⟨svEnd, h1, h2, ?_⟩
      simp only [bpPeelRight, applyCEs_append]
      rw [hpow_eq]
      have hmSurv_le : (mCur / 2) / 2 ^ (rest.map Prod.fst).length ≤ mCur / 2 := Nat.div_le_self ..
      have hidx : off + (mCur - (mCur / 2) / 2 ^ (rest.map Prod.fst).length) =
          off + mCur / 2 + (mCur / 2 - (mCur / 2) / 2 ^ (rest.map Prod.fst).length) := by omega
      rw [hidx]; exact h3

theorem bpSlopeWithWits_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (wits : List (Nat × Nat)) (hP : ∀ d ∈ wits.map Prod.fst, P d)
    (rNum rDen targetSlope off m : Nat)
    (hm : 0 < m) (hdiv : 2 ^ (wits.map Prod.fst).length ∣ m)
    (hchk : bpSlopeWithWits wits rNum rDen targetSlope = true) (v : Nat → Bool)
    (ha : countOnesRange off m v * rDen ≤ rNum * m) :
    let net := bpPeelRight oracle (wits.map Prod.fst) hP off m hm hdiv
    let mSurv := m / 2 ^ (wits.map Prod.fst).length
    countOnesRange off (m - mSurv) (applyCEs net v) * SC ≤ targetSlope * countOnesRange off m v ∧
    (SC - targetSlope) * countOnesRange off m v ≤ SC * countOnesRange (off + (m - mSurv)) mSurv (applyCEs net v) := by
  rcases bpSlopeWithWits_go_sound oracle wits hP rNum rDen targetSlope off m m 2 SC
    (countOnesRange off m v) hm hdiv (by omega) (by rw [Nat.mul_comm]) hchk
    (Nat.le_refl SC) ha v (Nat.le_refl _) (Nat.le_refl _) with ⟨svEnd, hsv_le, hsub_le, hsurv⟩
  have htot := countOnesRange_applyCEs_inside (bpPeelRight_range oracle (wits.map Prod.fst) hP off m hm hdiv) v
  have hsp := countOnesRange_add off (m - m / 2 ^ (wits.map Prod.fst).length) (m / 2 ^ (wits.map Prod.fst).length)
    (applyCEs (bpPeelRight oracle (wits.map Prod.fst) hP off m hm hdiv) v)
  rw [Nat.sub_add_cancel (Nat.div_le_self ..)] at hsp
  dsimp only
  constructor
  · have e1 : countOnesRange off (m - m / 2 ^ (wits.map Prod.fst).length) (applyCEs (bpPeelRight oracle (wits.map Prod.fst) hP off m hm hdiv) v) * SC +
        SC * countOnesRange (off + (m - m / 2 ^ (wits.map Prod.fst).length)) (m / 2 ^ (wits.map Prod.fst).length) (applyCEs (bpPeelRight oracle (wits.map Prod.fst) hP off m hm hdiv) v) =
        SC * countOnesRange off m v := by
      rw [Nat.mul_comm _ SC, ← Nat.mul_add]; congr 1; omega
    have e2 : (SC - svEnd) * countOnesRange off m v + svEnd * countOnesRange off m v =
        SC * countOnesRange off m v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hsv_le]
    have h3 : (SC - svEnd) * countOnesRange off m v ≤ targetSlope * countOnesRange off m v :=
      Nat.mul_le_mul_right _ hsub_le
    omega
  · have h3 : SC - targetSlope ≤ svEnd := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ h3) hsurv

theorem checkSpecPeelB_sound {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (xm rtUp rtDn ns off m a2 : Nat)
    (hm : 0 < m) (hns : 0 < ns) (hdiv : 2 ^ ds.length ∣ m)
    (hchk : checkSpecPeelB ds (2 ^ ds.length) xm rtUp rtDn ns = true) (v : Nat → Bool)
    (ha2 : a2 * SC ≤ xm * m)
    (htot : (a2 + countOnesRange off m v) * SC ≤ rtUp * m) :
    2 ^ ds.length * (a2 + countOnesRange off (m / 2 ^ ds.length)
      (applyCEs (bpPeelLeft oracle ds hP off m hm hdiv) v)) * SC ≤ rtDn * m := by
  have hSC_pos : 0 < SC := by decide
  by_cases hxm : xm = 0
  · subst hxm
    have ha2_0 : a2 = 0 := by
      simp at ha2; cases a2 with | zero => rfl | succ a' => have := Nat.mul_pos (by omega : 0 < a' + 1) hSC_pos; omega
    subst ha2_0
    have hq0 := allRange_true hchk 0 (Nat.zero_le _) hns
    have hble : 2 ^ ds.length * (0 + bpSpill ds rtUp) ≤ rtDn := by
      simpa [ceilDiv, nat_div_eq] using Nat.ble_eq.mp hq0
    have hb : countOnesRange off m v * SC ≤ rtUp * m := by simpa using htot
    have hsp := bpSpill_sound oracle ds hP off m rtUp hm hdiv v hb
    calc 2 ^ ds.length * (0 + countOnesRange off (m / 2 ^ ds.length) (applyCEs (bpPeelLeft oracle ds hP off m hm hdiv) v)) * SC
        = 2 ^ ds.length * (countOnesRange off (m / 2 ^ ds.length) (applyCEs (bpPeelLeft oracle ds hP off m hm hdiv) v) * SC) := by
          simp [Nat.mul_assoc]
      _ ≤ 2 ^ ds.length * (bpSpill ds rtUp * m) := Nat.mul_le_mul_left _ hsp
      _ = (2 ^ ds.length * (0 + bpSpill ds rtUp)) * m := by simp [Nat.mul_assoc]
      _ ≤ rtDn * m := Nat.mul_le_mul_right m hble
  · have hxmm_pos : 0 < xm * m := Nat.mul_pos (by omega) hm
    let q := min (ns - 1) ((a2 * SC * ns) / (xm * m))
    have hq_lt : q < ns := by
      have : q ≤ ns - 1 := Nat.min_le_left ..
      omega
    have hq_ok := allRange_true hchk q (Nat.zero_le _) hq_lt
    have hble : 2 ^ ds.length * (ceilDiv (xm * (q + 1)) ns + bpSpill ds (rtUp - (xm * q) / ns)) ≤ rtDn :=
      Nat.ble_eq.mp hq_ok
    have hxl : ((xm * q) / ns) * m ≤ a2 * SC := by
      have hq_le : q * (xm * m) ≤ a2 * SC * ns := by
        have h1 : q ≤ (a2 * SC * ns) / (xm * m) := Nat.min_le_right ..
        exact Nat.le_trans (Nat.mul_le_mul_right (xm * m) h1) (Nat.div_mul_le_self ..)
      apply Nat.le_of_mul_le_mul_right _ hns
      calc ((xm * q) / ns) * m * ns
          = ((xm * q) / ns * ns) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (xm * q) * m := Nat.mul_le_mul_right m (Nat.div_mul_le_self ..)
        _ = q * (xm * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ a2 * SC * ns := hq_le
    have hxh : a2 * SC ≤ ceilDiv (xm * (q + 1)) ns * m := by
      apply Nat.le_of_mul_le_mul_right _ hns
      have h1 : a2 * SC * ns ≤ xm * (q + 1) * m := by
        dsimp only [q]
        by_cases hcap : ns - 1 ≤ (a2 * SC * ns) / (xm * m)
        · rw [Nat.min_eq_left hcap, Nat.sub_add_cancel (by omega)]
          calc a2 * SC * ns ≤ (xm * m) * ns := Nat.mul_le_mul_right ns ha2
            _ = xm * ns * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · rw [Nat.min_eq_right (by omega)]
          have hdm := Nat.div_add_mod (a2 * SC * ns) (xm * m)
          have hmd := Nat.mod_lt (a2 * SC * ns) hxmm_pos
          have : a2 * SC * ns < ((a2 * SC * ns) / (xm * m) + 1) * (xm * m) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (xm * m)]; omega
          calc a2 * SC * ns ≤ ((a2 * SC * ns) / (xm * m) + 1) * (xm * m) := Nat.le_of_lt this
            _ = xm * ((a2 * SC * ns) / (xm * m) + 1) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      calc a2 * SC * ns ≤ xm * (q + 1) * m := h1
        _ ≤ (ns * ceilDiv (xm * (q + 1)) ns) * m := Nat.mul_le_mul_right m (ceilDiv_spec hns)
        _ = ceilDiv (xm * (q + 1)) ns * m * ns := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hb_le : countOnesRange off m v * SC ≤ (rtUp - (xm * q) / ns) * m := by
      by_cases hle : (xm * q) / ns ≤ rtUp
      · have e1 : (rtUp - (xm * q) / ns) * m + ((xm * q) / ns) * m = rtUp * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        rw [Nat.add_mul] at htot; omega
      · have hgt : rtUp * m < ((xm * q) / ns) * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
        rw [Nat.add_mul] at htot; omega
    have hsp := bpSpill_sound oracle ds hP off m (rtUp - (xm * q) / ns) hm hdiv v hb_le
    calc 2 ^ ds.length * (a2 + countOnesRange off (m / 2 ^ ds.length) (applyCEs (bpPeelLeft oracle ds hP off m hm hdiv) v)) * SC
        = 2 ^ ds.length * (a2 * SC + countOnesRange off (m / 2 ^ ds.length) (applyCEs (bpPeelLeft oracle ds hP off m hm hdiv) v) * SC) := by
          rw [Nat.mul_assoc, Nat.add_mul]
      _ ≤ 2 ^ ds.length * (ceilDiv (xm * (q + 1)) ns * m + bpSpill ds (rtUp - (xm * q) / ns) * m) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hxh hsp)
      _ = (2 ^ ds.length * (ceilDiv (xm * (q + 1)) ns + bpSpill ds (rtUp - (xm * q) / ns))) * m := by
          rw [← Nat.add_mul, Nat.mul_assoc]
      _ ≤ rtDn * m := Nat.mul_le_mul_right m hble

end SubQuadraticSortBase
