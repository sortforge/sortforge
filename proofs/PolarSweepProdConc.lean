module

public import PolarSweepConc

/-!
# `PolarSweepProdConc`: Independent Product-Space MGF Factorization & List-Sum Helpers

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides `prodSpace`, `evalSum`, `prodSpace_mgf_bound`, and `sumListRat_nodup_eq`.
-/

@[expose] public section

namespace PolarSweepProdConc

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords PolarSweepConc

theorem sumListRat_erase {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (hnd : l.Nodup) (ha : a ∈ l) (f : α → Rat) :
    sumListRat f l = f a + sumListRat f (l.erase a) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [sumListRat, List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have ha' : a ∈ xs := by cases ha with | head => exact absurd rfl hxa | tail _ h => exact h
      simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte, sumListRat]
      rw [ih hnd.2 ha']; grind

theorem sumListRat_nodup_eq {α : Type} [BEq α] [LawfulBEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Rat) :
    sumListRat f l1 = sumListRat f l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons b _ => exact absurd ((heq b).mpr (List.Mem.head _)) (by simp)
  | cons a as ih =>
    rw [List.nodup_cons] at h1; have ha2 : a ∈ l2 := (heq a).mp (List.Mem.head _)
    rw [sumListRat, sumListRat_erase h2 ha2 f]
    congr 1; refine ih h1.2 (h2.erase _) (fun x => ?_)
    by_cases hxa : x = a
    · subst hxa; exact ⟨fun hx => absurd hx h1.1, fun hx => absurd hx h2.not_mem_erase⟩
    · rw [List.mem_erase_of_ne hxa]
      exact ⟨fun hx => (heq x).mp (List.Mem.tail _ hx),
             fun hx => by cases (heq x).mpr hx with | head => exact absurd rfl hxa | tail _ h => exact h⟩

def prodSpace {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun x => (prodSpace Ls).map (x :: ·)

theorem prodSpace_length {α : Type} : ∀ Ls : List (List α),
    (prodSpace Ls).length = (Ls.map List.length).prod
  | [] => rfl
  | L :: Ls => by
    simp only [prodSpace, List.length_flatMap, List.map_cons, List.prod_cons]
    have hmap : (L.map fun x => ((prodSpace Ls).map (x :: ·)).length) =
        List.replicate L.length (prodSpace Ls).length := by apply List.ext_getElem <;> simp
    have hrep : ∀ a b : Nat, (List.replicate a b).sum = a * b := fun a b => by
      induction a with | zero => simp | succ t ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega
    rw [hmap, hrep, prodSpace_length Ls]

def evalSum {α : Type} : List (α → Nat) → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | f :: fs, x :: xs => f x + evalSum fs xs

theorem prodSpace_pos {α : Type} : ∀ (Ls : List (List α)),
    (∀ L ∈ Ls, 0 < L.length) → 0 < (prodSpace Ls).length
  | [], _ => by simp [prodSpace]
  | L :: Ls, h => by
    rw [prodSpace_length, List.map_cons, List.prod_cons, ← prodSpace_length]
    exact Nat.mul_pos (h L (List.Mem.head _)) (prodSpace_pos Ls fun L' hL' => h L' (List.Mem.tail _ hL'))

theorem prodSpace_mgf_bound {α : Type} {δ : Rat} (hδ : 0 < δ) :
    ∀ (Ls : List (List α)) (fs : List (α → Nat)) (Bs : List QReal),
      Ls.length = fs.length → Ls.length = Bs.length →
      (∀ i (hi : i < Ls.length), 0 < Ls[i].length) →
      (∀ i (hi1 : i < Ls.length) (hi2 : i < fs.length) (hi3 : i < Bs.length),
        ln (sumListRat (fun x => (1 + δ) ^ fs[i] x) Ls[i] / (Ls[i].length : Rat)) ≤
          (sumListRat (fun x => (fs[i] x : Rat)) Ls[i] / (Ls[i].length : Rat)) • ln (1 + δ) + Bs[i]) →
      ln (sumListRat (fun xs => (1 + δ) ^ evalSum fs xs) (prodSpace Ls) / ((prodSpace Ls).length : Rat)) ≤
        (sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) / ((prodSpace Ls).length : Rat)) • ln (1 + δ) +
        QReal.sumListQ id Bs
  | [], [], [], _, _, _, _ => by
    simp only [prodSpace, evalSum, sumListRat, List.length_cons, List.length_nil, Nat.zero_add,
      show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl,
      Rat.pow_zero, Rat.add_zero, QReal.sumListQ]
    rw [show (1 : Rat) / 1 = 1 by grind, show (0 : Rat) / 1 = 0 by grind, ln_one, QReal.zero_smul, QReal.add_zero]
    exact QReal.le_refl _
  | L :: Ls, f :: fs, B :: Bs, hlen1, hlen2, hpos, hih => by
    have hLpos : 0 < L.length := hpos 0 (by simp)
    have hLs_pos : ∀ i (hi : i < Ls.length), 0 < Ls[i].length := fun i hi => hpos (i + 1) (by simp; omega)
    have hPpos : 0 < (prodSpace Ls).length := prodSpace_pos Ls fun L' hL' => by
      rcases List.mem_iff_getElem.mp hL' with ⟨i, hi, rfl⟩; exact hLs_pos i hi
    have hrec := prodSpace_mgf_bound hδ Ls fs Bs (by simp at hlen1; omega) (by simp at hlen2; omega) hLs_pos
      fun i h1 h2 h3 => hih (i + 1) (by simp; omega) (by simp; omega) (by simp; omega)
    have hhead := hih 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at hhead
    have hP_len : (prodSpace (L :: Ls)).length = L.length * (prodSpace Ls).length := by
      rw [prodSpace_length, prodSpace_length, List.map_cons, List.prod_cons]
    have hM_mul : sumListRat (fun xs => (1 + δ) ^ evalSum (f :: fs) xs) (prodSpace (L :: Ls)) =
        sumListRat (fun x => (1 + δ) ^ f x) L * sumListRat (fun xs => (1 + δ) ^ evalSum fs xs) (prodSpace Ls) := by
      change sumListRat (fun xs => (1 + δ) ^ evalSum (f :: fs) xs) (L.flatMap fun x => (prodSpace Ls).map (x :: ·)) = _
      rw [sumListRat_flatMap]
      have h1 : sumListRat (fun x => sumListRat (fun xs => (1 + δ) ^ evalSum (f :: fs) xs) ((prodSpace Ls).map (x :: ·))) L =
          sumListRat (fun x => (1 + δ) ^ f x * sumListRat (fun xs => (1 + δ) ^ evalSum fs xs) (prodSpace Ls)) L :=
        sumListRat_congr fun x _ => by
          rw [sumListRat_map, ← sumListRat_smul]
          exact sumListRat_congr fun xs _ => by simp only [evalSum, rat_pow_add]
      rw [h1, Rat.mul_comm, ← sumListRat_smul]
      exact sumListRat_congr fun x _ => Rat.mul_comm _ _
    have hLp : (L.length : Rat) ≠ 0 := by have := rat_natCast_pos hLpos; grind
    have hPp : ((prodSpace Ls).length : Rat) ≠ 0 := by have := rat_natCast_pos hPpos; grind
    have hμ_add : sumListRat (fun xs => (evalSum (f :: fs) xs : Rat)) (prodSpace (L :: Ls)) / ((prodSpace (L :: Ls)).length : Rat) =
        sumListRat (fun x => (f x : Rat)) L / (L.length : Rat) +
        sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) / ((prodSpace Ls).length : Rat) := by
      have hsum_eq : sumListRat (fun xs => (evalSum (f :: fs) xs : Rat)) (prodSpace (L :: Ls)) =
          ((prodSpace Ls).length : Rat) * sumListRat (fun x => (f x : Rat)) L +
          (L.length : Rat) * sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) := by
        change sumListRat (fun xs => (evalSum (f :: fs) xs : Rat)) (L.flatMap fun x => (prodSpace Ls).map (x :: ·)) = _
        rw [sumListRat_flatMap]
        have h2 : sumListRat (fun x => sumListRat (fun xs => (evalSum (f :: fs) xs : Rat)) ((prodSpace Ls).map (x :: ·))) L =
            sumListRat (fun x => ((prodSpace Ls).length : Rat) * (f x : Rat) +
              sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls)) L :=
          sumListRat_congr fun x _ => by
            rw [sumListRat_map]; simp only [evalSum, Rat.natCast_add]
            rw [sumListRat_add, sumListRat_const]
        rw [h2, sumListRat_add, sumListRat_smul, sumListRat_const]
      rw [hsum_eq, hP_len, Rat.natCast_mul, ← rat_div_add_div]
      rw [show ((prodSpace Ls).length : Rat) * sumListRat (fun x => (f x : Rat)) L / ((L.length : Rat) * ((prodSpace Ls).length : Rat)) =
          sumListRat (fun x => (f x : Rat)) L / (L.length : Rat) by
            rw [Rat.mul_comm (L.length : Rat), rat_mul_div_mul_left hPp hLp],
          rat_mul_div_mul_left hLp hPp]
    have hM_div : sumListRat (fun xs => (1 + δ) ^ evalSum (f :: fs) xs) (prodSpace (L :: Ls)) / ((prodSpace (L :: Ls)).length : Rat) =
        (sumListRat (fun x => (1 + δ) ^ f x) L / (L.length : Rat)) *
        (sumListRat (fun xs => (1 + δ) ^ evalSum fs xs) (prodSpace Ls) / ((prodSpace Ls).length : Rat)) := by
      rw [hM_mul, hP_len, Rat.natCast_mul, ← rat_div_div hLp hPp]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have h1dp : (0 : Rat) < 1 + δ := by grind
    have hM1p := rat_div_pos (sumListRat_pos hLpos fun x _ => rat_pow_pos h1dp (f x)) (rat_natCast_pos hLpos)
    have hM2p := rat_div_pos (sumListRat_pos hPpos fun xs _ => rat_pow_pos h1dp (evalSum fs xs)) (rat_natCast_pos hPpos)
    rw [hM_div, ln_mul hM1p hM2p, hμ_add, QReal.add_smul, QReal.sumListQ]
    have hsum := QReal.add_le_add hhead hrec
    have hrhs : ((sumListRat (fun x => (f x : Rat)) L / (L.length : Rat)) • ln (1 + δ) + B) +
        ((sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) / ((prodSpace Ls).length : Rat)) • ln (1 + δ) + QReal.sumListQ id Bs) =
        ((sumListRat (fun x => (f x : Rat)) L / (L.length : Rat)) • ln (1 + δ) +
          (sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) / ((prodSpace Ls).length : Rat)) • ln (1 + δ)) +
        (B + QReal.sumListQ id Bs) := by ac_rfl
    rwa [hrhs] at hsum
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _ => by simp at h

end PolarSweepProdConc

end
