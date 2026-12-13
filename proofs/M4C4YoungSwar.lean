module

public import M4C4SwarBase

/-!
# `C(r + 4, 4)` Young-Diagram SWAR Bridge & Knuth's 0-1 Principle for Young Matrices

Pure core Lean 4.35 proofs establishing soundness of the `yMask`/`yIdx` exact encoding
of all `C(r + 4, 4)` `r × 4` Boolean Young diagrams, plus Fin-indexed and general
total-preorder (including `Nat`) Young-matrix sorting via Knuth's 0-1 principle.
-/

@[expose] public section

namespace M4C4Mergers

open YoungCornerSort

private theorem yCnt_mono (k : Nat) : ∀ m1 m2, m1 ≤ m2 → yCnt k m1 ≤ yCnt k m2 := by
  intro m1 m2 h
  induction m2 with
  | zero =>
    have hm0 : m1 = 0 := by omega
    subst hm0; exact Nat.le_refl _
  | succ m ih =>
    by_cases hm : m1 ≤ m
    · cases k with
      | zero => exact Nat.le_refl 1
      | succ k' =>
        have hstep : yCnt (k' + 1) (m + 1) = yCnt (k' + 1) m + yCnt k' (m + 1) := rfl
        have := ih hm; omega
    · have hmeq : m1 = m + 1 := by omega
      subst hmeq; exact Nat.le_refl _

def yIdx : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, z =>
    match z 0 with
    | 0 => yIdx k (fun j => z (j + 1))
    | a + 1 => yCnt (k + 1) a + yIdx k (fun j => z (j + 1))

private theorem yIdx_lt : ∀ k m (z : Nat → Nat),
    (0 < k → z 0 ≤ m) → (∀ t, t + 1 < k → z (t + 1) ≤ z t) → yIdx k z < yCnt k m
  | 0, _, _, _, _ => Nat.zero_lt_one
  | k + 1, m, z, h0, hdec => by
    unfold yIdx
    have hz0 : z 0 ≤ m := h0 (Nat.zero_lt_succ k)
    have hsub : yIdx k (fun j => z (j + 1)) < yCnt k (z 0) :=
      yIdx_lt k (z 0) (fun j => z (j + 1))
        (fun hk => hdec 0 (by omega)) (fun t ht => hdec (t + 1) (by omega))
    cases h : z 0 with
    | zero =>
      dsimp only; rw [h] at hsub
      exact Nat.lt_of_lt_of_le hsub (yCnt_mono (k + 1) 0 m (Nat.zero_le m))
    | succ a =>
      dsimp only; rw [h] at hsub hz0
      have hle : yCnt (k + 1) (a + 1) ≤ yCnt (k + 1) m := yCnt_mono (k + 1) (a + 1) m hz0
      have hrec : yCnt (k + 1) (a + 1) = yCnt (k + 1) a + yCnt k (a + 1) := rfl
      omega

private theorem testBit_yMask_hi : ∀ k m j i idx, yCnt k m ≤ idx → Nat.testBit (yMask k m j i) idx = false
  | 0, _, _, _, _, _ => Nat.zero_testBit _
  | k + 1, 0, j, i, idx, hge => by
    cases j with
    | zero =>
      change Nat.testBit (ones (yCnt k 0)) idx = false
      rw [testBit_ones]; have : yCnt (k + 1) 0 = yCnt k 0 := rfl; simp; omega
    | succ j' =>
      change Nat.testBit (yMask k 0 j' i) idx = false
      exact testBit_yMask_hi k 0 j' i idx hge
  | k + 1, m + 1, j, i, idx, hge => by
    change ((yMask (k + 1) m j i ||| (_ <<< yCnt (k + 1) m)).testBit idx) = false
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hrec : yCnt (k + 1) (m + 1) = yCnt (k + 1) m + yCnt k (m + 1) := rfl
    have hlo : Nat.testBit (yMask (k + 1) m j i) idx = false :=
      testBit_yMask_hi (k + 1) m j i idx (by omega)
    rw [hlo, Bool.false_or]
    cases j with
    | zero =>
      dsimp only; split
      · rw [testBit_ones]; simp; omega
      · rw [Nat.zero_testBit, Bool.and_false]
    | succ j' =>
      dsimp only
      have hhi : Nat.testBit (yMask k (m + 1) j' i) (idx - yCnt (k + 1) m) = false :=
        testBit_yMask_hi k (m + 1) j' i (idx - yCnt (k + 1) m) (by omega)
      change (decide (idx ≥ yCnt (k + 1) m) && Nat.testBit (yMask k (m + 1) j' i) (idx - yCnt (k + 1) m)) = false
      rw [hhi, Bool.and_false]

private theorem testBit_yMask : ∀ k m j i (z : Nat → Nat),
    (0 < k → z 0 ≤ m) → (∀ t, t + 1 < k → z (t + 1) ≤ z t) → j < k →
    Nat.testBit (yMask k m j i) (yIdx k z) = decide (z j ≤ i)
  | 0, _, _, _, _, _, _, hj => by omega
  | k + 1, 0, j, i, z, h0, hdec, hj => by
    have hz0 : z 0 = 0 := by have := h0 (Nat.zero_lt_succ k); omega
    have hidx : yIdx (k + 1) z = yIdx k (fun t => z (t + 1)) := by
      conv => lhs; unfold yIdx
      rw [hz0]
    rw [hidx]
    cases j with
    | zero =>
      change Nat.testBit (ones (yCnt k 0)) (yIdx k (fun t => z (t + 1))) = decide (z 0 ≤ i)
      rw [testBit_ones, hz0]
      have hlt := yIdx_lt k 0 (fun t => z (t + 1)) (fun hk => by have := hdec 0 (by omega); omega)
        (fun t ht => hdec (t + 1) (by omega))
      simp [hlt]
    | succ j' =>
      change Nat.testBit (yMask k 0 j' i) (yIdx k (fun t => z (t + 1))) = decide (z (j' + 1) ≤ i)
      exact testBit_yMask k 0 j' i (fun t => z (t + 1))
        (fun hk => by have := hdec 0 (by omega); omega) (fun t ht => hdec (t + 1) (by omega)) (by omega)
  | k + 1, m + 1, j, i, z, h0, hdec, hj => by
    change ((yMask (k + 1) m j i ||| (_ <<< yCnt (k + 1) m)).testBit (yIdx (k + 1) z)) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hz0 : z 0 ≤ m + 1 := h0 (Nat.zero_lt_succ k)
    by_cases hlt : z 0 ≤ m
    · have hidx_lt : yIdx (k + 1) z < yCnt (k + 1) m := yIdx_lt (k + 1) m z (fun _ => hlt) hdec
      have hnot : decide (yIdx (k + 1) z ≥ yCnt (k + 1) m) = false := by simp; omega
      rw [hnot, Bool.false_and, Bool.or_false]
      exact testBit_yMask (k + 1) m j i z (fun _ => hlt) hdec hj
    · have heq : z 0 = m + 1 := by omega
      have hidx : yIdx (k + 1) z = yCnt (k + 1) m + yIdx k (fun t => z (t + 1)) := by
        conv => lhs; unfold yIdx
        rw [heq]
      have hlo : Nat.testBit (yMask (k + 1) m j i) (yIdx (k + 1) z) = false :=
        testBit_yMask_hi (k + 1) m j i _ (by omega)
      have hge : decide (yIdx (k + 1) z ≥ yCnt (k + 1) m) = true := by simp; omega
      have hsub : yIdx (k + 1) z - yCnt (k + 1) m = yIdx k (fun t => z (t + 1)) := by omega
      rw [hlo, Bool.false_or, hge, Bool.true_and, hsub]
      cases j with
      | zero =>
        dsimp only; rw [heq]
        have hlt_sub := yIdx_lt k (m + 1) (fun t => z (t + 1))
          (fun hk => by have := hdec 0 (by omega); omega) (fun t ht => hdec (t + 1) (by omega))
        by_cases hle : Nat.ble (m + 1) i = true
        · have hle' : m + 1 ≤ i := Nat.le_of_ble_eq_true hle
          simp only [hle, ↓reduceIte, testBit_ones, hlt_sub, hle', decide_true]
        · have hgt : ¬ (m + 1 ≤ i) := fun h => hle (Nat.ble_eq_true_of_le h)
          simp only [hle, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, hgt, decide_false]
      | succ j' =>
        change Nat.testBit (yMask k (m + 1) j' i) (yIdx k (fun t => z (t + 1))) = decide (z (j' + 1) ≤ i)
        exact testBit_yMask k (m + 1) j' i (fun t => z (t + 1))
          (fun hk => by have := hdec 0 (by omega); omega) (fun t ht => hdec (t + 1) (by omega)) (by omega)

/-- A standard comparator network on `4 * r` wires that sorts every `r × 4` Boolean Young diagram
    laid out in row-major order `w = 4 * row + col`. -/
def IsYoung4Merger (r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 * r) ∧
  ∀ M : Nat → Nat → Bool, PeriodicMerge.IsYoungDiagram r 4 M →
    IsSorted (4 * r) (applyCEs net (fun w => M (w / 4) (w % 4)))

theorem isYoung4Merger_of_cert (r : Nat) (hr : 0 < r) (hr16 : r ≤ 16) (net : List (Nat × Nat))
    (hstd : isStandardBool (4 * r) net = true) (hchk : checkYoungM4 r net = true) :
    IsYoung4Merger r net := by
  have hb := standard_of_isStandardBool (4 * r) net hstd
  refine ⟨hb, fun M hY => ?_⟩
  let z : Nat → Nat := fun j => PeriodicMerge.countZeros1D r (fun i => M i j)
  have hz0 : z 0 ≤ r := PeriodicMerge.countZeros1D_le r _
  have hzdec : ∀ t, t + 1 < 4 → z (t + 1) ≤ z t := fun t ht =>
    PeriodicMerge.countZeros1D_mono r (fun i => M i t) (fun i => M i (t + 1))
      fun i hi => hY i i t (t + 1) (Nat.le_refl i) hi (Nat.le_succ t) ht
  let v : Nat → Bool := fun w => if w < 4 * r then M (w / 4) (w % 4) else false
  let t0 := NTree.build (fun w => if Nat.blt w (4 * r) then yMask 4 r (w % 4) (w / 4) else 0) 6 0
  have hinit : ∀ w, w < 2 ^ 6 → Nat.testBit (t0.get 6 w) (yIdx 4 z) = v w := by
    intro w hw; rw [NTree.get_build _ 6 0 w hw, Nat.zero_add]; dsimp only [v]
    by_cases hwr : w < 4 * r
    · have hblt : Nat.blt w (4 * r) = true := Nat.blt_eq.mpr hwr
      simp only [hblt, hwr, ↓reduceIte]
      rw [testBit_yMask 4 r (w % 4) (w / 4) z (fun _ => hz0) hzdec (Nat.mod_lt w (by omega))]
      have hcol : IsSorted r (fun i => M i (w % 4)) := fun i1 i2 h12 h2 =>
        hY i1 i2 (w % 4) (w % 4) h12 h2 (Nat.le_refl _) (Nat.mod_lt w (by omega))
      exact (isSorted_iff_decide_countZeros r (fun i => M i (w % 4)) hcol (w / 4) (by omega)).symm
    · have hblt : Nat.blt w (4 * r) = false := by
        cases hc : Nat.blt w (4 * r); rfl; exact absurd (Nat.blt_eq.mp hc) hwr
      simp [hblt, hwr]
  have hev := testBit_applyGates 6 net (fun g hg => ⟨(hb g hg).1, by have := (hb g hg).2; omega⟩)
    t0 (NTree.build_full _ 6 0) v (yIdx 4 z) hinit
  have hsort := isSorted_of_checkSorted 6 (NTree.applyGates 6 net t0) (yIdx 4 z) (4 * r - 1) hchk
  have hcongr := applyCEs_congr (4 * r) net (fun u => M (u / 4) (u % 4)) v
    (fun g hg => ⟨Nat.lt_trans (hb g hg).1 (hb g hg).2, (hb g hg).2⟩) fun w hw => by simp [v, hw]
  intro i j hij hj hi
  rw [hcongr j hj, ← hev j (by omega)]; rw [hcongr i (by omega), ← hev i (by omega)] at hi
  exact hsort i j hij (by omega) hi

/-- Fin-indexed corollary for `Fin (4 * r) → Bool`. -/
theorem young4_sorts_fin (r : Nat) (net : List (Nat × Nat)) (hm : IsYoung4Merger r net)
    (v : Fin (4 * r) → Bool)
    (hY : ∀ r1 r2 c1 c2 (h1 : 4 * r1 + c1 < 4 * r) (h2 : 4 * r2 + c2 < 4 * r),
      r1 ≤ r2 → c1 ≤ c2 → c2 < 4 → v ⟨4 * r1 + c1, h1⟩ = true → v ⟨4 * r2 + c2, h2⟩ = true) :
    ∀ i j : Fin (4 * r), i.1 ≤ j.1 →
      applyCEs net (fun w => if h : w < 4 * r then v ⟨w, h⟩ else false) i.1 = true →
      applyCEs net (fun w => if h : w < 4 * r then v ⟨w, h⟩ else false) j.1 = true := by
  let M : Nat → Nat → Bool := fun row col => if h : 4 * row + col < 4 * r then v ⟨4 * row + col, h⟩ else false
  have hYM : PeriodicMerge.IsYoungDiagram r 4 M := fun r1 r2 c1 c2 h12 hr2 hc12 hc2 => by
    dsimp only [M]; split
    · split
      · exact hY r1 r2 c1 c2 _ _ h12 hc12 hc2
      · omega
    · simp
  have hs := hm.2 M hYM
  have hcongr := applyCEs_congr (4 * r) net (fun w => M (w / 4) (w % 4))
    (fun w => if h : w < 4 * r then v ⟨w, h⟩ else false)
    (fun g hg => ⟨Nat.lt_trans (hm.1 g hg).1 (hm.1 g hg).2, (hm.1 g hg).2⟩) fun w hw => by
      dsimp only [M]; have hdiv : 4 * (w / 4) + w % 4 = w := by omega
      simp [hw, hdiv]
  intro i j hij hi; rw [← hcongr j j.2]; rw [← hcongr i i.2] at hi; exact hs i.1 j.1 hij j.2 hi

private theorem applyCEsGen_thr {α : Type} (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (t : α) : ∀ (cs : List (Nat × Nat)) (u : Nat → α) w,
      (!le (applyCEsGen le cs u w) t) = applyCEs cs (fun k => !le (u k) t) w
  | [], _, _ => rfl
  | (a, b) :: rest, u, w => by
    simp only [applyCEsGen, applyCEs]; rw [applyCEsGen_thr le htotal htrans t rest]
    refine congrArg (fun f => applyCEs rest f w) (funext fun k => ?_)
    unfold applyCEGen applyCE; split
    · cases h : le (u a) (u b)
      · have hba := (htotal (u a) (u b)).resolve_left (by simp [h])
        cases hbt : le (u b) t <;> cases hat : le (u a) t <;> simp_all
        exact absurd (htrans _ _ _ hba hat) (by simp [hbt])
      · cases hat : le (u a) t <;> cases hbt : le (u b) t <;> simp_all
        exact absurd (htrans _ _ _ h hbt) (by simp [hat])
    · split
      · cases h : le (u a) (u b)
        · have hba := (htotal (u a) (u b)).resolve_left (by simp [h])
          cases hat : le (u a) t <;> cases hbt : le (u b) t <;> simp_all
          exact absurd (htrans _ _ _ hba hat) (by simp [hbt])
        · cases hbt : le (u b) t <;> cases hat : le (u a) t <;> simp_all
          exact absurd (htrans _ _ _ h hbt) (by simp [hat])
      · rfl

/-- Knuth's 0-1 Principle for `r × 4` Young mergers: sorts any `r × 4` row- and column-sorted
    matrix over any total preorder `le : α → α → Bool`. -/
theorem young4_zero_one_principle {α : Type} (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (r : Nat) (net : List (Nat × Nat)) (hm : IsYoung4Merger r net) (M : Nat → Nat → α)
    (hY : ∀ r1 r2 c1 c2, r1 ≤ r2 → r2 < r → c1 ≤ c2 → c2 < 4 → le (M r1 c1) (M r2 c2) = true) :
    ∀ i j, i ≤ j → j < 4 * r →
      le (applyCEsGen le net (fun w => M (w / 4) (w % 4)) i)
         (applyCEsGen le net (fun w => M (w / 4) (w % 4)) j) = true := by
  intro i j hij hj
  let t := applyCEsGen le net (fun w => M (w / 4) (w % 4)) j
  cases h : le (applyCEsGen le net (fun w => M (w / 4) (w % 4)) i) t
  · have hYb : PeriodicMerge.IsYoungDiagram r 4 (fun row col => !le (M row col) t) := by
      intro r1 r2 c1 c2 h12 hr2 hc12 hc2 h1
      have hle := hY r1 r2 c1 c2 h12 hr2 hc12 hc2
      cases h2 : le (M r2 c2) t
      · simp [h2]
      · have := htrans _ _ _ hle h2; simp [this] at h1
    have hi : applyCEs net (fun w => !le (M (w / 4) (w % 4)) t) i = true := by
      rw [← applyCEsGen_thr le htotal htrans t net (fun w => M (w / 4) (w % 4)) i, h]; rfl
    have hj' := hm.2 (fun row col => !le (M row col) t) hYb i j hij hj hi
    rw [← applyCEsGen_thr le htotal htrans t net (fun w => M (w / 4) (w % 4)) j] at hj'
    have hrefl : le t t = true := (htotal t t).elim id id
    simp [t, hrefl] at hj'
  · rfl

theorem young4_sorts_nat (r : Nat) (net : List (Nat × Nat)) (hm : IsYoung4Merger r net)
    (M : Nat → Nat → Nat)
    (hY : ∀ r1 r2 c1 c2, r1 ≤ r2 → r2 < r → c1 ≤ c2 → c2 < 4 → M r1 c1 ≤ M r2 c2) :
    ∀ i j, i ≤ j → j < 4 * r →
      applyCEsGen Nat.ble net (fun w => M (w / 4) (w % 4)) i ≤
      applyCEsGen Nat.ble net (fun w => M (w / 4) (w % 4)) j := by
  intro i j hij hj
  refine Nat.le_of_ble_eq_true (young4_zero_one_principle Nat.ble ?_ ?_ r net hm M ?_ i j hij hj)
  · intro x y; by_cases h : x ≤ y
    · exact Or.inl (Nat.ble_eq_true_of_le h)
    · exact Or.inr (Nat.ble_eq_true_of_le (by omega))
  · intro _ _ _ h1 h2; exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2))
  · intro r1 r2 c1 c2 h12 hr2 hc12 hc2; exact Nat.ble_eq_true_of_le (hY r1 r2 c1 c2 h12 hr2 hc12 hc2)

end M4C4Mergers
