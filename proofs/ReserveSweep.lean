module

public import ReserveSweepDrain

/-!
# `ReserveSweep`: Lemma 6 (`exists_two_sided_reserve_sweep`) of `paper/exch_sort.tex`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves Lemma 6: for every `k : Nat` (`M = 2 ^ k`), `B ≥ 1`, and `t : Nat`, there exists a
standard increasing-index comparator network `net` on `B * M` wires of size
`≤ (2 + 264 * t) * B * M` achieving both the `16 ^ (-t)` prefix-ones contraction and the
reflected suffix-zeros contraction simultaneously.
-/

@[expose] public section

namespace ReserveSweep

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweepDrain

/-! ### Section 1: Reversal-Complement Duality on `SubQuadraticSort` -/

def revNet (N : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (N - 1 - g.2, N - 1 - g.1)

def revVec (N : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun i => !(v (N - 1 - i))

theorem revNet_length (N : Nat) (net : List (Nat × Nat)) : (revNet N net).length = net.length := by
  simp [revNet]

theorem revNet_valid {N : Nat} {net : List (Nat × Nat)}
    (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) : ∀ g ∈ revNet N net, g.1 < g.2 ∧ g.2 < N := by
  intro g hg; rw [revNet, List.mem_map] at hg; rcases hg with ⟨⟨a, b⟩, hab, rfl⟩
  have := h (a, b) hab; exact ⟨by omega, by omega⟩

private theorem applyCE_revNet {N a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (v : Nat → Bool) {i : Nat} (hi : i < N) :
    applyCE (N - 1 - b) (N - 1 - a) v i = !(applyCE a b (revVec N v) (N - 1 - i)) := by
  unfold applyCE revVec
  by_cases h1 : i = N - 1 - b
  · subst h1; simp [show N - 1 - (N - 1 - b) = b by omega, hab.symm]
    cases v (N - 1 - a) <;> cases v (N - 1 - b) <;> rfl
  · by_cases h2 : i = N - 1 - a
    · subst h2; simp [h1, show N - 1 - (N - 1 - a) = a by omega]
      cases v (N - 1 - a) <;> cases v (N - 1 - b) <;> rfl
    · simp [h1, h2, show N - 1 - i ≠ a by omega, show N - 1 - i ≠ b by omega,
            show N - 1 - (N - 1 - i) = i by omega, Bool.not_not]

private theorem applyCEs_congr_inRange {N : Nat} {net : List (Nat × Nat)}
    (h : ∀ g ∈ net, g.1 < N ∧ g.2 < N) {u1 u2 : Nat → Bool}
    (heq : ∀ w, w < N → u1 w = u2 w) : ∀ w, w < N → applyCEs net u1 w = applyCEs net u2 w := by
  induction net generalizing u1 u2 with
  | nil => exact heq
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := h (a, b) (List.Mem.head _)
    refine ih (fun g' hg' => h g' (List.Mem.tail _ hg')) fun w hw => ?_
    unfold applyCE; rw [heq a hg.1, heq b hg.2, heq w hw]

theorem applyCEs_revNet {N : Nat} {net : List (Nat × Nat)}
    (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    ∀ i, i < N → applyCEs (revNet N net) v i = !(applyCEs net (revVec N v) (N - 1 - i)) := by
  induction net generalizing v with
  | nil => intro i hi; simp [revNet, revVec, applyCEs, show N - 1 - (N - 1 - i) = i by omega, Bool.not_not]
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hg := h (a, b) (List.Mem.head _); have hrest := fun g' hg' => h g' (List.Mem.tail _ hg')
    intro i hi
    change applyCEs (revNet N rest) (applyCE (N - 1 - b) (N - 1 - a) v) i = _
    rw [ih hrest _ i hi]; congr 1
    apply applyCEs_congr_inRange (N := N) (fun g' hg' => by have := hrest g' hg'; omega) _ (N - 1 - i) (by omega)
    intro w hw; change (!(applyCE (N - 1 - b) (N - 1 - a) v (N - 1 - w))) = applyCE a b (revVec N v) w
    rw [applyCE_revNet (by omega) hg.2 (by omega) v (by omega), show N - 1 - (N - 1 - w) = w by omega, Bool.not_not]

private theorem sumFin_rev (len : Nat) (f : Nat → Nat) :
    sumFin len (fun i => f (len - 1 - i)) = sumFin len f := by
  induction len generalizing f with
  | zero => rfl
  | succ k ih =>
    have hsp := sumFin_split 1 k (fun i => f (k - i)); rw [show 1 + k = k + 1 by omega] at hsp
    have h1 : sumFin (k + 1) (fun i => f (k + 1 - 1 - i)) = f k + sumFin k (fun i => f (k - 1 - i)) := by
      have hcon : sumFin (k + 1) (fun i => f (k + 1 - 1 - i)) = sumFin (k + 1) (fun i => f (k - i)) := sumFin_congr fun _ _ => rfl
      rw [hcon, hsp]; simp only [sumFin, Nat.zero_add, Nat.sub_zero]; congr 1; exact sumFin_congr fun _ _ => by congr 1; omega
    rw [h1, ih f, sumFin]; omega

theorem countZerosRange_eq_revVec {N len : Nat} (hlen : len ≤ N) (v : Nat → Bool) :
    countZerosRange (N - len) len v = countOnesRange 0 len (revVec N v) := by
  unfold countZerosRange countOnesRange revVec
  rw [← sumFin_rev len (fun i => if !v (N - 1 - (0 + i)) then 1 else 0)]
  apply sumFin_congr; intro i hi
  rw [Nat.zero_add, show N - 1 - (len - 1 - i) = N - len + i by omega]; cases v (N - len + i) <;> rfl

theorem countZerosRange_applyCEs_suffix_le {N c : Nat} (hc : c ≤ N) {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    countZerosRange (N - c) c (applyCEs net v) ≤ countZerosRange (N - c) c v := by
  have hcons := countOnesRange_applyCEs_conserved (start := 0) (len := N) (fun g hg => by have := hstd g hg; omega) v
  have hsp1 := countOnesRange_split 0 (N - c) c (applyCEs net v)
  have hsp2 := countOnesRange_split 0 (N - c) c v
  rw [Nat.zero_add, Nat.sub_add_cancel hc] at hsp1 hsp2
  have hpre := countOnesRange_applyCEs_prefix_le (c := N - c) (fun g hg => (hstd g hg).1) v
  have hz1 := countOnesRange_add_zeros (N - c) c (applyCEs net v)
  have hz2 := countOnesRange_add_zeros (N - c) c v; omega

/-! ### Section 2: Identity Matching, Iterated Drainer, and Forward Sweep -/

def idMatch (M : Nat) : List (Nat × Nat) :=
  (List.range M).map fun r => (r, M + r)

theorem idMatch_length (M : Nat) : (idMatch M).length = M := by simp [idMatch]

theorem idMatch_valid (M : Nat) : ∀ g ∈ idMatch M, g.1 < M ∧ M ≤ g.2 ∧ g.2 < 2 * M := by
  intro g hg; rw [idMatch, List.mem_map] at hg
  rcases hg with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr; exact ⟨hr, by omega, by omega⟩

private theorem applyCEs_idMatch_le (M : Nat) (v : Nat → Bool) :
    countOnesRange 0 M (applyCEs (idMatch M) v) ≤ countOnesRange M M v := by
  have haux : ∀ k, k ≤ M →
      (∀ r, r < k → applyCEs ((List.range k).map fun j => (j, M + j)) v r = (v r && v (M + r))) ∧
      (∀ w, (k ≤ w ∧ w < M) ∨ M + k ≤ w → applyCEs ((List.range k).map fun j => (j, M + j)) v w = v w) := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ h => (by omega), fun _ _ => rfl⟩
    | succ j ih =>
      have ⟨hL, hF⟩ := ih (by omega)
      have hspl : (List.range (j + 1)).map (fun r => (r, M + r)) =
          (List.range j).map (fun r => (r, M + r)) ++ [(j, M + j)] := by
        rw [List.range_succ, List.map_append]; rfl
      refine ⟨fun r hr => ?_, fun w hw => ?_⟩
      · rw [hspl, applyCEs_append, applyCEs, applyCEs]; unfold applyCE
        by_cases hrj : r = j
        · rw [hrj, hF j (Or.inl ⟨Nat.le_refl _, by omega⟩), hF (M + j) (Or.inr (Nat.le_refl _))]; simp
        · simp [hrj, show r ≠ M + j by omega, hL r (by omega)]
      · rw [hspl, applyCEs_append, applyCEs, applyCEs]; unfold applyCE
        simp [show w ≠ j by omega, show w ≠ M + j by omega, hF w (by omega)]
  have hM := (haux M (Nat.le_refl M)).1
  unfold countOnesRange idMatch; apply sumFin_le_sumFin; intro i hi
  rw [Nat.zero_add, hM i hi]; cases v i <;> cases v (M + i) <;> decide

def repeatNet : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | t + 1, net => net ++ repeatNet t net

theorem repeatNet_length (t : Nat) (net : List (Nat × Nat)) : (repeatNet t net).length = t * net.length := by
  induction t with | zero => simp [repeatNet] | succ k ih => simp only [repeatNet, List.length_append, ih, Nat.succ_mul]; omega

theorem repeatNet_valid {N t : Nat} {net : List (Nat × Nat)}
    (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) : ∀ g ∈ repeatNet t net, g.1 < g.2 ∧ g.2 < N := by
  induction t with
  | zero => intro _ hg; cases hg
  | succ k ih => intro g hg; rw [repeatNet, List.mem_append] at hg; exact Or.elim hg (h g) (ih g)

theorem repeatNet_drain {M t : Nat} {dr : List (Nat × Nat)}
    (hvalid : ∀ g ∈ dr, g.1 < g.2 ∧ g.2 < 2 * M)
    (hdr : ∀ v : Nat → Bool, 5 * countOnesRange 0 (2 * M) v ≤ M →
      16 * countOnesRange 0 M (applyCEs dr v) ≤ countOnesRange 0 M v)
    (v : Nat → Bool) (hv : 5 * countOnesRange 0 (2 * M) v ≤ M) :
    16 ^ t * countOnesRange 0 M (applyCEs (repeatNet t dr) v) ≤ countOnesRange 0 M v := by
  induction t generalizing v with
  | zero => simp [repeatNet, applyCEs]
  | succ k ih =>
    rw [repeatNet, applyCEs_append, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
    have hcons : countOnesRange 0 (2 * M) (applyCEs dr v) = countOnesRange 0 (2 * M) v :=
      countOnesRange_applyCEs_conserved (fun g hg => by have := hvalid g hg; omega) v
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (ih (applyCEs dr v) (by rw [hcons]; exact hv))) (hdr v hv)

def fwdSweep (M : Nat) (dr : List (Nat × Nat)) (t : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | s + 1 => fwdSweep M dr t s ++ shiftNet (s * M) (idMatch M ++ repeatNet t dr)

theorem fwdSweep_length (M : Nat) (dr : List (Nat × Nat)) (t s : Nat) :
    (fwdSweep M dr t s).length = s * (M + t * dr.length) := by
  induction s with
  | zero => simp [fwdSweep]
  | succ k ih => simp only [fwdSweep, List.length_append, shiftNet_length, idMatch_length, repeatNet_length, ih, Nat.succ_mul]

theorem fwdSweep_valid {M t : Nat} {dr : List (Nat × Nat)}
    (hvalid : ∀ g ∈ dr, g.1 < g.2 ∧ g.2 < 2 * M) :
    ∀ s, ∀ g ∈ fwdSweep M dr t s, g.1 < g.2 ∧ g.2 < (s + 1) * M
  | 0, _, hg => by cases hg
  | s + 1, g, hg => by
    rw [fwdSweep, List.mem_append] at hg
    rcases hg with hg | hg
    · have := fwdSweep_valid hvalid s g hg
      have hle : (s + 1) * M ≤ (s + 2) * M := Nat.mul_le_mul_right M (by omega)
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hle⟩
    · rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
      rw [List.mem_append] at hg'
      have hstep : g'.1 < g'.2 ∧ g'.2 < 2 * M := by
        rcases hg' with h1 | h2
        · have := idMatch_valid M g' h1; omega
        · exact repeatNet_valid hvalid g' h2
      have hmul : (s + 1 + 1) * M = s * M + 2 * M := by rw [Nat.succ_mul, Nat.succ_mul]; omega
      exact ⟨by omega, by omega⟩

private theorem fwdSweep_bound {M t : Nat} {dr : List (Nat × Nat)}
    (hvalid : ∀ g ∈ dr, g.1 < g.2 ∧ g.2 < 2 * M)
    (hdr : ∀ v : Nat → Bool, 5 * countOnesRange 0 (2 * M) v ≤ M →
      16 * countOnesRange 0 M (applyCEs dr v) ≤ countOnesRange 0 M v) :
    ∀ s i, i ≤ s → ∀ v : Nat → Bool, 5 * countOnesRange 0 ((i + 1) * M) v ≤ M →
      16 ^ t * countOnesRange 0 (i * M) (applyCEs (fwdSweep M dr t s) v) ≤
        countOnesRange 0 ((i + 1) * M) v := by
  intro s; induction s with
  | zero =>
    intro i hi v _
    have hi0 : i = 0 := by omega
    subst hi0; simp [countOnesRange, sumFin]
  | succ r ih =>
    intro i hi v hv
    by_cases hir : i ≤ r
    · rw [fwdSweep, applyCEs_append]
      have hfr : countOnesRange 0 (i * M) (applyCEs (shiftNet (r * M) (idMatch M ++ repeatNet t dr))
          (applyCEs (fwdSweep M dr t r) v)) =
          countOnesRange 0 (i * M) (applyCEs (fwdSweep M dr t r) v) := by
        apply countOnesRange_congr; intro j hj
        apply applyCEs_frame; intro g hg
        rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩
        have hle : i * M ≤ r * M := Nat.mul_le_mul_right M hir
        exact ⟨by omega, by omega⟩
      rw [hfr]; exact ih i hir v hv
    · have hieq : i = r + 1 := by omega
      subst hieq
      let u := applyCEs (fwdSweep M dr t r) v
      let step := shiftNet (r * M) (idMatch M ++ repeatNet t dr)
      have hnet : applyCEs (fwdSweep M dr t (r + 1)) v = applyCEs step u := by
        simp only [fwdSweep, applyCEs_append, u, step]
      rw [hnet]
      have hv_split : countOnesRange 0 ((r + 1 + 1) * M) v =
          countOnesRange 0 ((r + 1) * M) v + countOnesRange ((r + 1) * M) M v := by
        simpa [Nat.succ_mul, Nat.zero_add] using countOnesRange_split 0 ((r + 1) * M) M v
      have hih := ih r (Nat.le_refl r) v (by omega)
      change 16 ^ t * countOnesRange 0 (r * M) u ≤ countOnesRange 0 ((r + 1) * M) v at hih
      have hu_cons : countOnesRange 0 ((r + 1) * M) u = countOnesRange 0 ((r + 1) * M) v :=
        countOnesRange_applyCEs_conserved (fun g hg => by
          have := fwdSweep_valid hvalid r g hg; omega) v
      have hu_split : countOnesRange 0 ((r + 1) * M) u =
          countOnesRange 0 (r * M) u + countOnesRange (r * M) M u := by
        simpa [Nat.succ_mul, Nat.zero_add] using countOnesRange_split 0 (r * M) M u
      have hu_fresh : countOnesRange ((r + 1) * M) M u = countOnesRange ((r + 1) * M) M v :=
        countOnesRange_congr fun j _ => applyCEs_frame (fwdSweep M dr t r) v _ fun g hg => by
          have := fwdSweep_valid hvalid r g hg; omega
      have hstep_fr : countOnesRange 0 (r * M) (applyCEs step u) = countOnesRange 0 (r * M) u :=
        countOnesRange_congr fun j hj => applyCEs_frame step u _ fun g hg => by
          dsimp only [step, shiftNet] at hg; rw [List.mem_map] at hg
          rcases hg with ⟨_, _, rfl⟩; exact ⟨by omega, by omega⟩
      have hjoint : 5 * countOnesRange 0 (2 * M) (fun j => u (r * M + j)) ≤ M := by
        have h1 : countOnesRange 0 (2 * M) (fun j => u (r * M + j)) =
            countOnesRange (r * M) M u + countOnesRange ((r + 1) * M) M u := by
          have hsp := countOnesRange_split 0 M M (fun j => u (r * M + j))
          rw [Nat.two_mul, hsp, Nat.zero_add]; congr 1
          · unfold countOnesRange; exact sumFin_congr fun j _ => by rw [Nat.zero_add]
          · unfold countOnesRange; exact sumFin_congr fun j _ => by rw [Nat.succ_mul, Nat.add_assoc]
        omega
      let u0 : Nat → Bool := fun j => u (r * M + j)
      have hstep_loc : countOnesRange (r * M) M (applyCEs step u) =
          countOnesRange 0 M (applyCEs (repeatNet t dr) (applyCEs (idMatch M) u0)) := by
        unfold countOnesRange; apply sumFin_congr; intro j _
        rw [Nat.zero_add]; dsimp only [step, u0]
        rw [applyCEs_shiftNet, applyCEs_append]
      have hmatch_cons : countOnesRange 0 (2 * M) (applyCEs (idMatch M) u0) = countOnesRange 0 (2 * M) u0 :=
        countOnesRange_applyCEs_conserved (fun g hg => by have := idMatch_valid M g hg; omega) u0
      have hmatch_le : countOnesRange 0 M (applyCEs (idMatch M) u0) ≤ countOnesRange ((r + 1) * M) M u := by
        have h1 := applyCEs_idMatch_le M u0
        have h2 : countOnesRange M M u0 = countOnesRange ((r + 1) * M) M u := by
          unfold countOnesRange; exact sumFin_congr fun j _ => by dsimp [u0]; rw [Nat.succ_mul, Nat.add_assoc]
        omega
      have hdrain := repeatNet_drain (t := t) hvalid hdr (applyCEs (idMatch M) u0) (by rw [hmatch_cons]; exact hjoint)
      have hfin_split : countOnesRange 0 ((r + 1) * M) (applyCEs step u) =
          countOnesRange 0 (r * M) (applyCEs step u) + countOnesRange (r * M) M (applyCEs step u) := by
        simpa [Nat.succ_mul, Nat.zero_add] using countOnesRange_split 0 (r * M) M (applyCEs step u)
      rw [hfin_split, hstep_fr, hstep_loc, Nat.mul_add]
      have hstep_bd : 16 ^ t * countOnesRange 0 M (applyCEs (repeatNet t dr) (applyCEs (idMatch M) u0)) ≤
          countOnesRange ((r + 1) * M) M v := by omega
      omega

/-! ### Section 3: Lemma 6 — Two-Sided Reserve Sweep -/

/-- **Lemma 6 (`exch_sort.tex`, Section 4):** For every dyadic block size `M = 2 ^ k`,
    number of blocks `B ≥ 1`, and rounds `t`, there exists a standard comparator network on
    `B * M` wires of size `≤ (2 + 264 * t) * B * M` contracting both prefix ones and suffix
    zeros by `16 ^ t` whenever the adjacent prefix/suffix load is at most `M / 5`. -/
theorem exists_two_sided_reserve_sweep (k B t : Nat) (hB : 1 ≤ B) :
    let M := 2 ^ k
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < B * M) ∧
      net.length ≤ (2 + 264 * t) * B * M ∧
      ∀ v : Nat → Bool, ∀ i : Nat, i + 1 ≤ B →
        (5 * countOnesRange 0 ((i + 1) * M) v ≤ M →
          16 ^ t * countOnesRange 0 (i * M) (applyCEs net v) ≤ countOnesRange 0 ((i + 1) * M) v) ∧
        (5 * countZerosRange ((B - (i + 1)) * M) ((i + 1) * M) v ≤ M →
          16 ^ t * countZerosRange ((B - i) * M) (i * M) (applyCEs net v) ≤
            countZerosRange ((B - (i + 1)) * M) ((i + 1) * M) v) := by
  let M := 2 ^ k
  obtain ⟨dr, hdr_val, hdr_len, hdr_ok⟩ := exists_block_drainer k
  let fwd := fwdSweep M dr t (B - 1)
  let bwd := revNet (B * M) fwd
  have hfwd_val : ∀ g ∈ fwd, g.1 < g.2 ∧ g.2 < B * M := by
    intro g hg; have := fwdSweep_valid hdr_val (B - 1) g hg
    rwa [show B - 1 + 1 = B by omega] at this
  have hbwd_val : ∀ g ∈ bwd, g.1 < g.2 ∧ g.2 < B * M := revNet_valid hfwd_val
  refine ⟨fwd ++ bwd, ?_, ?_, ?_⟩
  · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h
    · exact hfwd_val g h
    · exact hbwd_val g h
  · simp only [List.length_append, bwd, revNet_length, fwd, fwdSweep_length]
    have h1 : (B - 1) * (M + t * dr.length) ≤ B * (M + t * (132 * M)) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left t hdr_len) M)
    have h2 : 2 * (B * (M + t * (132 * M))) = (2 + 264 * t) * B * M := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [show 2 * (M * 132) = M * 264 by omega]
    have h3 : (2 + 264 * t) * B * M = (2 + 264 * t) * B * 2 ^ k := rfl
    omega
  · intro v i hi; constructor
    · intro hv1; rw [applyCEs_append]
      have h1 := countOnesRange_applyCEs_prefix_le (c := i * M) (fun g hg => (hbwd_val g hg).1) (applyCEs fwd v)
      have h2 := fwdSweep_bound (t := t) hdr_val hdr_ok (B - 1) i (by omega) v hv1
      exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
    · intro hv0; rw [applyCEs_append]
      let u := applyCEs fwd v
      have hv0' : 5 * countZerosRange ((B - (i + 1)) * M) ((i + 1) * M) v ≤ M := hv0
      have hu_le : countZerosRange ((B - (i + 1)) * M) ((i + 1) * M) u ≤
          countZerosRange ((B - (i + 1)) * M) ((i + 1) * M) v := by
        rw [← (Nat.mul_sub_right_distrib B (i + 1) M).symm]
        exact countZerosRange_applyCEs_suffix_le (Nat.mul_le_mul_right M hi) hfwd_val v
      have hrew1 : countZerosRange ((B - i) * M) (i * M) (applyCEs bwd u) =
          countOnesRange 0 (i * M) (applyCEs fwd (revVec (B * M) u)) := by
        rw [← (Nat.mul_sub_right_distrib B i M).symm, countZerosRange_eq_revVec (Nat.mul_le_mul_right M (by omega))]
        apply countOnesRange_congr; intro j hj; unfold revVec
        rw [applyCEs_revNet hfwd_val u (B * M - 1 - (0 + j)) (by have := Nat.mul_le_mul_right M (show i ≤ B by omega); omega)]
        rw [show B * M - 1 - (B * M - 1 - (0 + j)) = 0 + j by have := Nat.mul_le_mul_right M (show i ≤ B by omega); omega, Bool.not_not]
        rfl
      have hrew2 : countOnesRange 0 ((i + 1) * M) (revVec (B * M) u) =
          countZerosRange ((B - (i + 1)) * M) ((i + 1) * M) u := by
        rw [← (Nat.mul_sub_right_distrib B (i + 1) M).symm, countZerosRange_eq_revVec (Nat.mul_le_mul_right M hi)]
      rw [hrew1]
      have h3 := fwdSweep_bound (t := t) hdr_val hdr_ok (B - 1) i (by omega) (revVec (B * M) u) (by rw [hrew2]; omega)
      rw [hrew2] at h3; exact Nat.le_trans h3 hu_le

#print axioms exists_two_sided_reserve_sweep

end ReserveSweep

end
