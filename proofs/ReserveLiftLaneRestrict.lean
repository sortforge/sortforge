module

public import PolarSweepLaneRound
public import ReserveLiftExpPoly

/-!
# `ReserveLiftLaneRestrict`: Lane Double-Hit Restriction onto Disjoint Subsets

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- Helper identities on `sumRange`, `List.finRange`, and `allFinMaps`
- `dhMasks`, `dhPair`, `GMasks`, `G`
- `allFinMaps_restrict_pair`: marginalizing out wires outside disjoint `A, B ⊆ Fin P`
-/

@[expose] public section

namespace ReserveLiftLaneRestrict

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords ReserveSweepProb
open PolarSweepConc PolarSweepProdConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly

/-! ### Helper Identities on `sumRange`, `List.finRange`, and `allFinMaps` -/

theorem sumRange_succ_shift (n : Nat) (f : Nat → Rat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp only [sumRange, Rat.zero_add, Rat.add_zero]
  | succ k ih =>
    conv => lhs; rw [sumRange]
    rw [ih, sumRange]; grind

theorem sumRange_sumListRat_swap {α : Type} (n : Nat) (l : List α) (f : Nat → α → Rat) :
    sumListRat (fun x => sumRange n (fun k => f k x)) l =
    sumRange n (fun k => sumListRat (fun x => f k x) l) := by
  induction n with
  | zero => simp only [sumRange]; rw [sumListRat_const]; grind
  | succ k ih =>
    have h1 : sumListRat (fun x => sumRange (k + 1) (fun j => f j x)) l =
        sumListRat (fun x => sumRange k (fun j => f j x) + f k x) l :=
      sumListRat_congr fun x _ => rfl
    rw [h1, sumListRat_add, ih, sumRange]

theorem finRange_succ_last (n : Nat) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp; omega)]; simp [Fin.castSucc]
    · have hin : i = n := by simp at h1; omega
      subst hin; rw [List.getElem_append_right (by simp)]; simp [Fin.last]

theorem sumListRat_finRange_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    sumListRat f (List.finRange (n + 1)) =
    sumListRat (fun i : Fin n => f i.castSucc) (List.finRange n) + f (Fin.last n) := by
  rw [finRange_succ_last, sumListRat_append, sumListRat_map]
  simp only [sumListRat, Rat.add_zero]

theorem allFinMaps_succ_sum {k W : Nat} (h : (Fin (k + 1) → Fin W) → Rat) :
    sumListRat h (allFinMaps (k + 1) W) =
    sumListRat (fun u => sumListRat (fun g => h (snocFin g u)) (allFinMaps k W)) (List.finRange W) := by
  change sumListRat h ((allFinMaps k W).flatMap fun g => (List.finRange W).map (snocFin g)) = _
  rw [sumListRat_flatMap, sumListRat_congr (g := fun g => sumListRat (fun u => h (snocFin g u)) (List.finRange W))
      (fun g _ => sumListRat_map (snocFin g) h (List.finRange W)), sumListRat_swap]

/-! ### Restricting `doubleHits` to Disjoint Subsets `A, B` -/

def dhMasks {P W : Nat} (mA mB : Fin W → Bool) (A B : List (Fin P)) (c : Fin P → Fin W) : Nat :=
  (List.finRange W).countP fun l =>
    (mA l || A.any (fun i => c i == l)) && (mB l || B.any (fun j => c j == l))

def dhPair {a b W : Nat} (cA : Fin a → Fin W) (cB : Fin b → Fin W) : Nat :=
  (List.finRange W).countP fun l =>
    (List.finRange a).any (fun i => cA i == l) && (List.finRange b).any (fun j => cB j == l)

def GMasks (v : Rat) {W : Nat} (mA mB : Fin W → Bool) (a b : Nat) : Rat :=
  sumListRat (fun cA => sumListRat (fun cB =>
    v ^ (List.finRange W).countP fun l =>
      (mA l || (List.finRange a).any (fun i => cA i == l)) &&
      (mB l || (List.finRange b).any (fun j => cB j == l))) (allFinMaps b W)) (allFinMaps a W)

def G (v : Rat) (a b W : Nat) : Rat :=
  sumListRat (fun cA => sumListRat (fun cB => v ^ dhPair cA cB) (allFinMaps b W)) (allFinMaps a W)

private theorem nodup_filter_castSucc_len {k : Nat} (S : List (Fin (k + 1))) (hnd : S.Nodup) :
    let S' : List (Fin k) := (List.finRange k).filter (fun i => S.any (· == i.castSucc))
    S'.Nodup ∧ (∀ i : Fin k, i ∈ S' ↔ i.castSucc ∈ S) ∧
    S.length = S'.length + (if Fin.last k ∈ S then 1 else 0) := by
  let S' : List (Fin k) := (List.finRange k).filter (fun i => S.any (· == i.castSucc))
  have hS'_nd : S'.Nodup := (List.nodup_finRange k).filter _
  have hS'_mem : ∀ i : Fin k, i ∈ S' ↔ i.castSucc ∈ S := fun i => by
    simp only [S', List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, beq_iff_eq]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun h => ⟨i.castSucc, h, rfl⟩⟩
  have hmap_nd : (S'.map Fin.castSucc).Nodup := by
    suffices ∀ ls : List (Fin k), ls.Nodup → (ls.map Fin.castSucc).Nodup from this S' hS'_nd
    intro ls; induction ls with | nil => intros; exact List.nodup_nil | cons a as ihl =>
      intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; have : b = a := Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hba); subst this; exact h.1 hb, ihl h.2⟩
  have hsum_eq : (S.erase (Fin.last k)).length = S'.length := by
    have h1 := sumListRat_nodup_eq (hnd.erase (Fin.last k)) hmap_nd (fun x => by
      rw [List.mem_map]; constructor
      · intro hx; have hne : x ≠ Fin.last k := fun e => hnd.not_mem_erase (e ▸ hx)
        have hlt : x.val < k := by have := x.isLt; have : x.val ≠ k := fun e => hne (Fin.ext (by simpa [Fin.last] using e)); omega
        exact ⟨⟨x.val, hlt⟩, (hS'_mem _).mpr (by simpa [Fin.castSucc] using List.mem_of_mem_erase hx), Fin.ext rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hne : i.castSucc ≠ Fin.last k := fun e => by have := congrArg Fin.val e; simp [Fin.castSucc, Fin.last] at this; omega
        exact (List.mem_erase_of_ne hne).mpr ((hS'_mem i).mp hi)) (fun _ => (1 : Rat))
    rw [sumListRat_const, sumListRat_const, List.length_map, Rat.mul_one, Rat.mul_one] at h1
    exact Rat.natCast_inj.mp h1
  refine ⟨hS'_nd, hS'_mem, ?_⟩
  by_cases hlast : Fin.last k ∈ S
  · have hlen := List.length_erase_of_mem hlast
    have hpos := List.length_pos_of_mem hlast
    simp only [hlast, ↓reduceIte]
    change S.length = S'.length + 1
    omega
  · rw [List.erase_of_not_mem hlast] at hsum_eq
    simp only [hlast, ↓reduceIte, Nat.add_zero]
    exact hsum_eq

theorem nodup_disj_len_le {P : Nat} {A B : List (Fin P)}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ i ∈ A, i ∉ B) : A.length + B.length ≤ P := by
  have hAB : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA, hB, fun x hx y hy e => hdisj x hx (e ▸ hy)⟩
  have h1 := sumListRat_nodup_eq hAB ((List.nodup_finRange P).filter (fun i => (A ++ B).any (· == i)))
    (fun x => by simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, beq_iff_eq]
                 exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ hy⟩) (fun _ => (1 : Rat))
  rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one, List.length_append] at h1
  have h2 := Rat.natCast_inj.mp h1
  have h3 := List.length_filter_le (fun i => (A ++ B).any (· == i)) (List.finRange P)
  rw [List.length_finRange] at h3; omega

theorem any_snocFin_eq {k W : Nat} {S : List (Fin (k + 1))} {S' : List (Fin k)}
    (hmem : ∀ i : Fin k, i ∈ S' ↔ i.castSucc ∈ S) (g : Fin k → Fin W) (u l : Fin W) :
    S.any (fun i => snocFin g u i == l) = (S'.any (fun i => g i == l) || (decide (Fin.last k ∈ S) && (u == l))) := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hgi⟩
    by_cases hlt : i.val < k
    · left; exact ⟨⟨i.val, hlt⟩, (hmem _).mpr (by simpa [Fin.castSucc] using hi), by simpa [snocFin, hlt] using hgi⟩
    · right; have heq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      subst heq; exact ⟨hi, by simpa [snocFin] using hgi⟩
  · rintro (⟨i, hi, hgi⟩ | ⟨hlS, rfl⟩)
    · exact ⟨i.castSucc, (hmem i).mp hi, by simpa [snocFin, i.isLt] using hgi⟩
    · exact ⟨Fin.last k, hlS, by simp [snocFin]⟩

theorem any_finRange_snoc {n W : Nat} (g : Fin n → Fin W) (u l : Fin W) :
    (List.finRange (n + 1)).any (fun i => snocFin g u i == l) =
    ((List.finRange n).any (fun i => g i == l) || (u == l)) := by
  have h := any_snocFin_eq (S := List.finRange (n + 1)) (S' := List.finRange n)
    (fun i => by simp) g u l
  simpa using h

theorem allFinMaps_restrict_pair_masks (v : Rat) {P W : Nat} :
    ∀ (mA mB : Fin W → Bool) (A B : List (Fin P)),
      A.Nodup → B.Nodup → (∀ i ∈ A, i ∉ B) →
      sumListRat (fun c => v ^ dhMasks mA mB A B c) (allFinMaps P W) =
      (W : Rat) ^ (P - (A.length + B.length)) * GMasks v mA mB A.length B.length := by
  induction P with
  | zero =>
    intro mA mB A B _ _ _
    cases A with
    | cons a _ => exact Fin.elim0 a
    | nil =>
      cases B with
      | cons b _ => exact Fin.elim0 b
      | nil =>
        simp only [allFinMaps, sumListRat, dhMasks, GMasks, List.length_nil, Nat.add_zero, Nat.sub_zero,
          Rat.pow_zero, Rat.one_mul, Rat.add_zero, List.any_nil, Bool.or_false, List.finRange_zero]
  | succ k ih =>
    intro mA mB A B hA hB hdisj
    rw [allFinMaps_succ_sum]
    obtain ⟨hA'nd, hA'mem, hAlen⟩ := nodup_filter_castSucc_len A hA
    obtain ⟨hB'nd, hB'mem, hBlen⟩ := nodup_filter_castSucc_len B hB
    let A' := (List.finRange k).filter (fun i => A.any (· == i.castSucc))
    let B' := (List.finRange k).filter (fun i => B.any (· == i.castSucc))
    have hdisj' : ∀ i ∈ A', i ∉ B' := fun i hiA hiB => hdisj i.castSucc ((hA'mem i).mp hiA) ((hB'mem i).mp hiB)
    have hle' : A'.length + B'.length ≤ k := nodup_disj_len_le hA'nd hB'nd hdisj'
    by_cases hlastA : Fin.last k ∈ A
    · have hlastB : Fin.last k ∉ B := hdisj (Fin.last k) hlastA
      simp only [hlastA, hlastB, ↓reduceIte, Nat.add_zero] at hAlen hBlen
      have hcon : ∀ u : Fin W, sumListRat (fun g => v ^ dhMasks mA mB A B (snocFin g u)) (allFinMaps k W) =
          (W : Rat) ^ (k - (A'.length + B'.length)) * GMasks v (fun l => mA l || (u == l)) mB A'.length B'.length := fun u => by
        rw [← ih _ _ A' B' hA'nd hB'nd hdisj']
        refine sumListRat_congr fun g _ => ?_; congr 1; unfold dhMasks; apply List.countP_congr; intro l _
        rw [any_snocFin_eq hA'mem g u l, any_snocFin_eq hB'mem g u l]
        simp only [decide_eq_true hlastA, decide_eq_false hlastB, Bool.true_and, Bool.false_and, Bool.or_false]
        cases mA l <;> cases A'.any (fun i => g i == l) <;> cases (u == l) <;> rfl
      rw [sumListRat_congr fun u _ => hcon u, sumListRat_smul, hAlen, hBlen,
          show k + 1 - (A'.length + 1 + B'.length) = k - (A'.length + B'.length) by omega]
      congr 1; unfold GMasks; rw [allFinMaps_succ_sum]
      refine sumListRat_congr fun u _ => sumListRat_congr fun cA _ => sumListRat_congr fun cB _ => ?_
      congr 1; apply List.countP_congr; intro l _; rw [any_finRange_snoc]; dsimp only
      cases mA l <;> cases (List.finRange A'.length).any (fun i => cA i == l) <;> cases (u == l) <;> rfl
    · by_cases hlastB : Fin.last k ∈ B
      · simp only [hlastA, hlastB, ↓reduceIte, Nat.add_zero] at hAlen hBlen
        have hcon : ∀ u : Fin W, sumListRat (fun g => v ^ dhMasks mA mB A B (snocFin g u)) (allFinMaps k W) =
            (W : Rat) ^ (k - (A'.length + B'.length)) * GMasks v mA (fun l => mB l || (u == l)) A'.length B'.length := fun u => by
          rw [← ih _ _ A' B' hA'nd hB'nd hdisj']
          refine sumListRat_congr fun g _ => ?_; congr 1; unfold dhMasks; apply List.countP_congr; intro l _
          rw [any_snocFin_eq hA'mem g u l, any_snocFin_eq hB'mem g u l]
          simp only [decide_eq_false hlastA, decide_eq_true hlastB, Bool.true_and, Bool.false_and, Bool.or_false]
          cases mB l <;> cases B'.any (fun i => g i == l) <;> cases (u == l) <;> rfl
        rw [sumListRat_congr fun u _ => hcon u, sumListRat_smul, hAlen, hBlen,
            show k + 1 - (A'.length + (B'.length + 1)) = k - (A'.length + B'.length) by omega]
        congr 1; unfold GMasks; rw [sumListRat_swap]
        refine sumListRat_congr fun cA _ => ?_; rw [allFinMaps_succ_sum]
        refine sumListRat_congr fun u _ => sumListRat_congr fun cB _ => ?_
        congr 1; apply List.countP_congr; intro l _; rw [any_finRange_snoc]; dsimp only
        cases mB l <;> cases (List.finRange B'.length).any (fun i => cB i == l) <;> cases (u == l) <;> rfl
      · simp only [hlastA, hlastB, ↓reduceIte, Nat.add_zero] at hAlen hBlen
        have hcon : ∀ u : Fin W, sumListRat (fun g => v ^ dhMasks mA mB A B (snocFin g u)) (allFinMaps k W) =
            (W : Rat) ^ (k - (A'.length + B'.length)) * GMasks v mA mB A'.length B'.length := fun u => by
          rw [← ih _ _ A' B' hA'nd hB'nd hdisj']
          refine sumListRat_congr fun g _ => ?_; congr 1; unfold dhMasks; apply List.countP_congr; intro l _
          rw [any_snocFin_eq hA'mem g u l, any_snocFin_eq hB'mem g u l]
          simp only [decide_eq_false hlastA, decide_eq_false hlastB, Bool.false_and, Bool.or_false]; rfl
        rw [sumListRat_congr fun u _ => hcon u, sumListRat_const, List.length_finRange, hAlen, hBlen,
            show k + 1 - (A'.length + B'.length) = (k - (A'.length + B'.length)) + 1 by omega, Rat.pow_succ]; grind

theorem allFinMaps_restrict_pair (v : Rat) {P W : Nat} {A B : List (Fin P)}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ i ∈ A, i ∉ B) :
    sumListRat (fun c => v ^ doubleHits A B c) (allFinMaps P W) =
    (W : Rat) ^ (P - (A.length + B.length)) * G v A.length B.length W := by
  have h := allFinMaps_restrict_pair_masks v (fun _ : Fin W => false) (fun _ : Fin W => false) A B hA hB hdisj
  simpa only [dhMasks, GMasks, G, dhPair, doubleHits, Bool.false_or] using h

end ReserveLiftLaneRestrict

end
