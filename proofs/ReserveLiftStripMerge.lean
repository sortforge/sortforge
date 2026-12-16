module

public import ReserveLiftStripMergeBase

/-!
# `ReserveLiftStripMerge`: Asymmetric Parity-Recursive Strip Merger

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Builds on `ReserveLiftStripMergeBase` (`insertLeft`, `insertRight`, `IsSplitSorted`, `embEven3`,
`embOdd3`) to provide:
1. `stripMerge3 (d p1 q p2 : Nat)`: parity-recursive merger of depth `d` merging sorted ends
   `[0, p1) ++ [p1 + q, p1 + q + p2)` (total `p1 + p2 ≤ 2 ^ d`) with sorted middle `[p1, p1 + q)`
   in at most `d * ((p1 + q + p2) / 2) + q` standard comparators.
2. `stripMerge (b a L : Nat)` (contiguous `[0, 2 * a)` and `[2 * a, L)`) and
   `stripMergeEnds (b a L : Nat)` (split ends `[0, a) ∪ [L - a, L)` with middle `[a, L - a)`),
   both of size `≤ (b + 1) * (L / 2) + (L - 2 * a)`.
-/

@[expose] public section

namespace ReserveLiftStripMerge

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftOddEven

/-! ### Section 1: Depth-`d` Parity-Recursive Strip Merger `stripMerge3` -/

def stripMerge3 : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, p1, q, p2 =>
    if p1 + p2 = 0 ∨ q = 0 then []
    else if p1 = 1 ∧ p2 = 0 then insertLeft q
    else if p1 = 0 ∧ p2 = 1 then insertRight q
    else []
  | d' + 1, p1, q, p2 =>
    if p1 + p2 = 0 ∨ q = 0 then []
    else
      let p1E := (p1 + 1) / 2; let qE := (q + 1) / 2; let p2E := if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2
      let p1O := p1 / 2; let qO := q / 2; let p2O := if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2
      remapNet (embEven3 p1 q) (stripMerge3 d' p1E qE p2E) ++
      remapNet (embOdd3 p1 q) (stripMerge3 d' p1O qO p2O) ++
      oeRepair ((p1 + q + p2 - 1) / 2)

theorem stripMerge3_valid : ∀ d p1 q p2, ∀ g ∈ stripMerge3 d p1 q p2, g.1 < g.2 ∧ g.2 < p1 + q + p2 := by
  intro d; induction d with
  | zero =>
    intro p1 q p2 g hg; unfold stripMerge3 at hg; split at hg
    · cases hg
    · split at hg
      · next h => have := insertLeft_valid q g hg; exact ⟨this.1, by omega⟩
      · split at hg
        · next h => have := insertRight_valid q g hg; exact ⟨this.1, by omega⟩
        · cases hg
  | succ d' ih =>
    intro p1 q p2 g hg; unfold stripMerge3 at hg; split at hg
    · cases hg
    · dsimp only at hg; rw [List.mem_append, List.mem_append] at hg
      rcases hg with (h1 | h2) | h3
      · exact remapNet_valid (embEven3_spec p1 q p2).1 (embEven3_spec p1 q p2).2 (ih _ _ _) g h1
      · exact remapNet_valid (embOdd3_spec p1 q p2).1 (embOdd3_spec p1 q p2).2 (ih _ _ _) g h2
      · exact oeRepair_valid ((p1 + q + p2 - 1) / 2) (p1 + q + p2) (by omega) g h3

theorem stripMerge3_length_le : ∀ d p1 q p2,
    (stripMerge3 d p1 q p2).length ≤ d * ((p1 + q + p2) / 2) + q := by
  intro d; induction d with
  | zero =>
    intro p1 q p2; unfold stripMerge3; split
    · simp
    · split
      · rw [insertLeft_length]; omega
      · split
        · rw [insertRight_length]; omega
        · simp
  | succ d' ih =>
    intro p1 q p2; unfold stripMerge3; split
    · simp
    · dsimp only; simp only [List.length_append, remapNet_length, oeRepair_length]
      have h1 := ih ((p1 + 1) / 2) ((q + 1) / 2) (if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2)
      have h2 := ih (p1 / 2) (q / 2) (if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2)
      let nE := (p1 + 1) / 2 + (q + 1) / 2 + (if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2)
      let nO := p1 / 2 + q / 2 + (if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2)
      have hdiv : nE / 2 + nO / 2 ≤ (p1 + q + p2) / 2 := by dsimp only [nE, nO]; split <;> omega
      have hmul : d' * (nE / 2) + d' * (nO / 2) ≤ d' * ((p1 + q + p2) / 2) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d' hdiv
      rw [Nat.succ_mul]; dsimp only [nE, nO] at hmul; omega

private theorem stripMerge3_sub_split {p1 q p2 zM zP : Nat}
    {v : Nat → Bool}
    (hM : ∀ i, i < q → v (p1 + i) = decide (zM ≤ i))
    (hP : ∀ i, i < p1 + p2 → (if i < p1 then v i else v (q + i)) = decide (zP ≤ i)) :
    let p1E := (p1 + 1) / 2; let qE := (q + 1) / 2; let p2E := if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2
    let p1O := p1 / 2; let qO := q / 2; let p2O := if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2
    (∀ i, i < qE → v (embEven3 p1 q (p1E + i)) = decide ((zM + 1) / 2 ≤ i)) ∧
    (∀ i, i < p1E + p2E → (if i < p1E then v (embEven3 p1 q i) else v (embEven3 p1 q (qE + i))) = decide ((zP + 1) / 2 ≤ i)) ∧
    (∀ i, i < qO → v (embOdd3 p1 q (p1O + i)) = decide (zM / 2 ≤ i)) ∧
    (∀ i, i < p1O + p2O → (if i < p1O then v (embOdd3 p1 q i) else v (embOdd3 p1 q (qO + i))) = decide (zP / 2 ≤ i)) := by
  dsimp only
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold embEven3; dsimp only; simp only [show ¬((p1 + 1) / 2 + i < (p1 + 1) / 2) by omega,
      show (p1 + 1) / 2 + i < (p1 + 1) / 2 + (q + 1) / 2 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hM (2 * i) (by omega)]; by_cases h : zM ≤ 2 * i <;> simp_all <;> omega
  · have h2i := hP (2 * i) (by split at hi <;> omega)
    by_cases hlt : i < (p1 + 1) / 2
    · simp only [hlt, ↓reduceIte]; unfold embEven3; dsimp only; simp only [hlt, ↓reduceIte]
      simp only [show 2 * i < p1 by omega, ↓reduceIte] at h2i; rw [h2i]
      by_cases h : zP ≤ 2 * i <;> simp_all <;> omega
    · simp only [hlt, ↓reduceIte]; unfold embEven3; dsimp only
      simp only [show ¬((q + 1) / 2 + i < (p1 + 1) / 2) by omega,
                 show ¬((q + 1) / 2 + i < (p1 + 1) / 2 + (q + 1) / 2) by omega, ↓reduceIte]
      simp only [show ¬(2 * i < p1) by omega, ↓reduceIte] at h2i
      have heq : p1 + q + (if p1 % 2 = 0 then 0 else 1) + 2 * ((q + 1) / 2 + i - (p1 + 1) / 2 - (q + 1) / 2) = q + 2 * i := by
        split <;> omega
      rw [heq, h2i]; by_cases h : zP ≤ 2 * i <;> simp_all <;> omega
  · unfold embOdd3; dsimp only; simp only [show ¬(p1 / 2 + i < p1 / 2) by omega,
      show p1 / 2 + i < p1 / 2 + q / 2 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show p1 + 1 + 2 * i = p1 + (2 * i + 1) by omega, hM (2 * i + 1) (by omega)]
    by_cases h : zM ≤ 2 * i + 1 <;> simp_all <;> omega
  · have h2i := hP (2 * i + 1) (by split at hi <;> omega)
    by_cases hlt : i < p1 / 2
    · simp only [hlt, ↓reduceIte]; unfold embOdd3; dsimp only; simp only [hlt, ↓reduceIte]
      simp only [show 2 * i + 1 < p1 by omega, ↓reduceIte] at h2i; rw [h2i]
      by_cases h : zP ≤ 2 * i + 1 <;> simp_all <;> omega
    · simp only [hlt, ↓reduceIte]; unfold embOdd3; dsimp only
      simp only [show ¬(q / 2 + i < p1 / 2) by omega, show ¬(q / 2 + i < p1 / 2 + q / 2) by omega, ↓reduceIte]
      simp only [show ¬(2 * i + 1 < p1) by omega, ↓reduceIte] at h2i
      have heq : p1 + q + (if p1 % 2 = 0 then 1 else 0) + 2 * (q / 2 + i - p1 / 2 - q / 2) = q + (2 * i + 1) := by
        split <;> omega
      rw [heq, h2i]; by_cases h : zP ≤ 2 * i + 1 <;> simp_all <;> omega

private theorem countZeros_split_eq {p1 q p2 zM zP : Nat} (hzM : zM ≤ q) (hzP : zP ≤ p1 + p2)
    {w : Nat → Bool} (hM : ∀ i, i < q → w (p1 + i) = decide (zM ≤ i))
    (hP : ∀ i, i < p1 + p2 → (if i < p1 then w i else w (q + i)) = decide (zP ≤ i)) :
    countZerosRange 0 (p1 + q + p2) w = zM + zP := by
  have h1 := countZerosRange_split 0 (p1 + q) p2 w
  have h2 := countZerosRange_split 0 p1 q w
  rw [Nat.zero_add] at h1 h2
  have hm : countZerosRange p1 q w = zM := by
    unfold countZerosRange
    rw [sumFin_congr (g := fun i => if decide (zM ≤ i) then 0 else 1) fun i hi => by simp only [hM i hi]]
    simpa [countZerosRange] using countZerosRange_decide q zM hzM
  have hp : countZerosRange 0 p1 w + countZerosRange (p1 + q) p2 w = zP := by
    have hsp := countZerosRange_split 0 p1 p2 (fun i => if i < p1 then w i else w (q + i))
    rw [Nat.zero_add] at hsp
    have hA : countZerosRange 0 p1 (fun i => if i < p1 then w i else w (q + i)) = countZerosRange 0 p1 w :=
      countZerosRange_congr fun i hi => by simp [hi]
    have hB : countZerosRange p1 p2 (fun i => if i < p1 then w i else w (q + i)) = countZerosRange (p1 + q) p2 w :=
      sumFin_congr fun i _ => by simp only [show ¬(p1 + i < p1) by omega, ↓reduceIte, show q + (p1 + i) = p1 + q + i by omega]
    have hT : countZerosRange 0 (p1 + p2) (fun i => if i < p1 then w i else w (q + i)) = zP :=
      (countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact hP i hi).trans (countZerosRange_decide (p1 + p2) zP hzP)
    omega
  omega

private theorem inj_mono {n : Nat} {f : Nat → Nat} (hm : ∀ i j, i < j → j < n → f i < f j) :
    ∀ i j, i < n → j < n → f i = f j → i = j := fun i j hi hj heq =>
  Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hm i j h hj; omega
    · have := hm j i h hi; omega

theorem stripMerge3_sorts : ∀ d p1 q p2, p1 + p2 ≤ 2 ^ d → ∀ v : Nat → Bool,
    IsSplitSorted p1 q p2 v → IsSorted (p1 + q + p2) (applyCEs (stripMerge3 d p1 q p2) v) := by
  intro d; induction d with
  | zero =>
    intro p1 q p2 hp v hs; unfold stripMerge3; split
    · next h0 =>
      rcases h0 with hp0 | hq0
      · have : p1 = 0 ∧ p2 = 0 := by omega
        rcases this with ⟨rfl, rfl⟩; simpa [applyCEs] using hs.1
      · subst hq0; simpa [applyCEs] using hs.2
    · next hne =>
      simp only [Nat.pow_zero] at hp
      by_cases h10 : p1 = 1 ∧ p2 = 0
      · rcases h10 with ⟨rfl, rfl⟩; simp only [Nat.add_zero]; exact insertLeft_sorts q v hs.1
      · have h01 : p1 = 0 ∧ p2 = 1 := by omega
        rcases h01 with ⟨rfl, rfl⟩; simp only [h10, ↓reduceIte, Nat.zero_add]
        exact insertRight_sorts q v (by simpa using hs.1)
  | succ d' ih =>
    intro p1 q p2 hp v hs; unfold stripMerge3; split
    · next h0 =>
      rcases h0 with hp0 | hq0
      · have : p1 = 0 ∧ p2 = 0 := by omega
        rcases this with ⟨rfl, rfl⟩; simpa [applyCEs] using hs.1
      · subst hq0; simpa [applyCEs] using hs.2
    · next hne =>
      dsimp only; rw [applyCEs_append, applyCEs_append]
      let p1E := (p1 + 1) / 2; let qE := (q + 1) / 2; let p2E := if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2
      let p1O := p1 / 2; let qO := q / 2; let p2O := if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2
      let nE := p1E + qE + p2E; let nO := p1O + qO + p2O
      let zM := countZerosRange 0 q (fun i => v (p1 + i))
      let zP := countZerosRange 0 (p1 + p2) (fun i => if i < p1 then v i else v (q + i))
      have hzM : zM ≤ q := countZerosRange_le 0 q _; have hzP : zP ≤ p1 + p2 := countZerosRange_le 0 (p1 + p2) _
      have hsub := stripMerge3_sub_split (isSorted_eq_decide hs.1) (isSorted_eq_decide hs.2)
      have hEin : ∀ g ∈ stripMerge3 d' p1E qE p2E, g.1 < nE ∧ g.2 < nE := fun g hg => by have := stripMerge3_valid d' p1E qE p2E g hg; omega
      have hOin : ∀ g ∈ stripMerge3 d' p1O qO p2O, g.1 < nO ∧ g.2 < nO := fun g hg => by have := stripMerge3_valid d' p1O qO p2O g hg; omega
      let uE := applyCEs (remapNet (embEven3 p1 q) (stripMerge3 d' p1E qE p2E)) v
      let u := applyCEs (remapNet (embOdd3 p1 q) (stripMerge3 d' p1O qO p2O)) uE
      have hmapE := applyCEs_remapNet (inj_mono (embEven3_spec p1 q p2).1) hEin v
      have hmapO := applyCEs_remapNet (inj_mono (embOdd3_spec p1 q p2).1) hOin uE
      have hE_s := ih p1E qE p2E (by rw [Nat.pow_succ] at hp; dsimp only [p1E, p2E]; split <;> omega)
        (fun i => v (embEven3 p1 q i)) ⟨isSorted_of_decide hsub.1, isSorted_of_decide hsub.2.1⟩
      have hO_s := ih p1O qO p2O (by rw [Nat.pow_succ] at hp; dsimp only [p1O, p2O]; split <;> omega)
        (fun i => v (embOdd3 p1 q i)) ⟨isSorted_of_decide hsub.2.2.1, isSorted_of_decide hsub.2.2.2⟩
      have hzE : countZerosRange 0 nE (applyCEs (stripMerge3 d' p1E qE p2E) (fun i => v (embEven3 p1 q i))) = (zM + 1) / 2 + (zP + 1) / 2 := by
        rw [countZerosRange_applyCEs_conserved hEin]
        exact countZeros_split_eq (by dsimp only [qE]; omega) (by dsimp only [p1E, p2E]; split <;> omega) hsub.1 hsub.2.1
      have hzO : countZerosRange 0 nO (applyCEs (stripMerge3 d' p1O qO p2O) (fun i => v (embOdd3 p1 q i))) = zM / 2 + zP / 2 := by
        rw [countZerosRange_applyCEs_conserved hOin]
        exact countZeros_split_eq (by dsimp only [qO]; omega) (by dsimp only [p1O, p2O]; split <;> omega) hsub.2.2.1 hsub.2.2.2
      have huE : ∀ i, i < nE → u (embEven3 p1 q i) = decide ((zM + 1) / 2 + (zP + 1) / 2 ≤ i) := fun i hi => by
        dsimp only [u]; rw [hmapO.2 _ (fun j _ heq => embEven3_disjoint_embOdd3 p1 q i j heq.symm)]
        dsimp only [uE]; rw [hmapE.1 i hi, isSorted_eq_decide hE_s i hi, hzE]
      have huO : ∀ i, i < nO → u (embOdd3 p1 q i) = decide (zM / 2 + zP / 2 ≤ i) := fun i hi => by
        dsimp only [u]; rw [hmapO.1 i hi]
        rw [applyCEs_congr_lt hOin (u2 := fun j => v (embOdd3 p1 q j)) (fun j _ => hmapE.2 _ (fun k _ heq => embEven3_disjoint_embOdd3 p1 q k j heq)) i hi]
        rw [isSorted_eq_decide hO_s i hi, hzO]
      have hpr := emb3_pairs (by omega : 1 ≤ p1 + p2) (by omega : 1 ≤ q)
      have hnEO : nE + nO = p1 + q + p2 := by dsimp only [nE, nO, p1E, qE, p2E, p1O, qO, p2O]; split <;> omega
      have hsz : nO ≤ nE ∧ nE ≤ nO + 2 := by dsimp only [nE, nO, p1E, qE, p2E, p1O, qO, p2O]; split <;> omega
      have hodd_hi : nE = nO + 2 → (zM + 1) / 2 + (zP + 1) / 2 = nE → zM / 2 + zP / 2 = nO := by
        dsimp only [nE, nO, p1E, qE, p2E, p1O, qO, p2O]; split <;> omega
      exact oeRepair_sorts_interleaved (N := p1 + q + p2) (zE := (zM + 1) / 2 + (zP + 1) / 2)
        (zO := zM / 2 + zP / 2) (nE := nE) (nO := nO) hnEO (by omega) (by omega)
        (by dsimp only [nE, p1E, qE, p2E]; split <;> omega) (by dsimp only [nO, p1O, qO, p2O]; split <;> omega)
        hodd_hi hsz
        (by have h0 := huE 0 (by omega); rwa [hpr.1] at h0)
        (fun j hj => by rcases hpr.2.1 j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact Or.inl ⟨by rw [← h1]; exact huO j (by omega), by rw [← h2]; exact huE (j + 1) (by omega)⟩
                        · exact Or.inr ⟨by rw [← h1]; exact huE (j + 1) (by omega), by rw [← h2]; exact huO j (by omega)⟩)
        (fun hev => ⟨fun h1 => by rw [← (hpr.2.2 hev).1 h1]; exact huO (nO - 1) (by omega),
                     fun h2 => by rw [← (hpr.2.2 hev).2 h2]; exact huE (nE - 1) (by omega)⟩)

/-! ### Section 3: Public Specializations `stripMerge` and `stripMergeEnds` -/

def stripMerge (b a L : Nat) : List (Nat × Nat) := stripMerge3 (b + 1) (2 * a) (L - 2 * a) 0

theorem stripMerge_valid {b a L : Nat} (h2a : 2 * a ≤ L) :
    ∀ g ∈ stripMerge b a L, g.1 < g.2 ∧ g.2 < L := fun g hg => by
  have := stripMerge3_valid (b + 1) (2 * a) (L - 2 * a) 0 g hg; exact ⟨this.1, by omega⟩

theorem stripMerge_length_le {b a L : Nat} (h2a : 2 * a ≤ L) :
    (stripMerge b a L).length ≤ (b + 1) * (L / 2) + (L - 2 * a) := by
  have := stripMerge3_length_le (b + 1) (2 * a) (L - 2 * a) 0
  rwa [show 2 * a + (L - 2 * a) + 0 = L by omega] at this

theorem stripMerge_sorts {b a L : Nat} (h2a : 2 * a ≤ L) (hab : a ≤ 2 ^ b) (v : Nat → Bool)
    (hs1 : IsSorted (2 * a) (fun i => v i)) (hs2 : IsSorted (L - 2 * a) (fun i => v (2 * a + i))) :
    IsSorted L (applyCEs (stripMerge b a L) v) := by
  have hp : 2 * a + 0 ≤ 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
  have hsp : IsSplitSorted (2 * a) (L - 2 * a) 0 v := ⟨hs2, fun i j hij hj hi => by
    simp only [show i < 2 * a by omega, show j < 2 * a by omega, ↓reduceIte] at hi ⊢
    exact hs1 i j hij (by omega) hi⟩
  simpa [stripMerge, show 2 * a + (L - 2 * a) + 0 = L by omega] using stripMerge3_sorts (b + 1) (2 * a) (L - 2 * a) 0 hp v hsp

def stripMergeEnds (b a L : Nat) : List (Nat × Nat) := stripMerge3 (b + 1) a (L - 2 * a) a

theorem stripMergeEnds_valid {b a L : Nat} (h2a : 2 * a ≤ L) :
    ∀ g ∈ stripMergeEnds b a L, g.1 < g.2 ∧ g.2 < L := fun g hg => by
  have := stripMerge3_valid (b + 1) a (L - 2 * a) a g hg; exact ⟨this.1, by omega⟩

theorem stripMergeEnds_length_le {b a L : Nat} (h2a : 2 * a ≤ L) :
    (stripMergeEnds b a L).length ≤ (b + 1) * (L / 2) + (L - 2 * a) := by
  have := stripMerge3_length_le (b + 1) a (L - 2 * a) a
  rwa [show a + (L - 2 * a) + a = L by omega] at this

theorem stripMergeEnds_sorts {b a L : Nat} (h2a : 2 * a ≤ L) (hab : a ≤ 2 ^ b) (v : Nat → Bool)
    (hs : IsSplitSorted a (L - 2 * a) a v) : IsSorted L (applyCEs (stripMergeEnds b a L) v) := by
  have hp : a + a ≤ 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
  simpa [stripMergeEnds, show a + (L - 2 * a) + a = L by omega] using stripMerge3_sorts (b + 1) a (L - 2 * a) a hp v hs

end ReserveLiftStripMerge

end