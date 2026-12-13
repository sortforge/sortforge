module

public import SubtreeBudgetSplit

/-!
# `SubtreeBudgetTree`: Binary Pairing Trees, Expectation, and Subtree Entropy Charge

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines complete binary trees of uniform wire permutations `Tree d m`, their uniform
expectation `treeExp`, exact rational cost `expSubtreeCost`, `QReal` charge `subtreeCharge`,
the `SubtreeOK` budget predicate, and its `DarbouxLog.ln` upper bound.
-/

@[expose] public section

namespace SubtreeBudgetTree

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetProb SubtreeBudgetWords SubtreeBudgetPerm SubtreeBudgetSplit

def width : Nat → Nat → Nat
  | 0, m => m
  | d + 1, m => 2 * width d m

theorem width_eq (d m : Nat) : width d m = 2 ^ d * m := by
  induction d with
  | zero => simp [width]
  | succ k ih =>
    unfold width; rw [ih, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

theorem width_pos {d m : Nat} (hm : 0 < m) : 0 < width d m := by
  rw [width_eq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hm

theorem weight_comp_perm {n : Nat} {π : Fin n → Fin n} (hmem : π ∈ perms n) (x : Fin n → Bool) :
    weight (x ∘ π) = weight x := by
  induction n with
  | zero =>
    have h1 : x ∘ π = x := by funext i; exact Fin.elim0 i
    rw [h1]
  | succ m ih =>
    unfold perms at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨pos, _, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨σ, hσ, rfl⟩
    have hcomp : x ∘ insertPerm pos σ = insertAt pos (x (Fin.last m)) (initWord x ∘ σ) := by
      funext i; unfold insertPerm insertAt initWord
      by_cases h1 : i.val < pos.val
      · simp only [Function.comp, h1, ↓reduceDIte]; congr 1
      · by_cases h2 : i.val = pos.val
        · simp only [Function.comp, h2, Nat.lt_irrefl, ↓reduceDIte]
        · simp only [Function.comp, h1, h2, ↓reduceDIte]; congr 1
    have hx : x = snocWord (initWord x) (x (Fin.last m)) := by
      funext i; unfold snocWord initWord
      by_cases hi : i.val < m
      · simp [hi]
      · have : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        simp [this]
    rw [hcomp, weight_insertAt, ih hσ (initWord x), ← weight_snoc, ← hx]

inductive Tree : Nat → Nat → Type where
  | leaf (m : Nat) : Tree 0 m
  | node {d m : Nat} (π : Fin (width (d + 1) m) → Fin (width (d + 1) m))
      (t0 t1 : Tree d m) : Tree (d + 1) m

def ValidTree : {d m : Nat} → Tree d m → Prop
  | 0, _, .leaf _ => True
  | d + 1, m, .node π t0 t1 => π ∈ perms (width (d + 1) m) ∧ ValidTree t0 ∧ ValidTree t1

def treeExp : {d m : Nat} → (Tree d m → Rat) → Rat
  | 0, m, f => f (.leaf m)
  | d + 1, m, f =>
      sumListRat (fun π =>
        treeExp (fun t0 => treeExp (fun t1 => f (.node π t0 t1)))) (perms (width (d + 1) m)) /
      (fact (width (d + 1) m) : Rat)

theorem treeExp_const {d m : Nat} (c : Rat) : treeExp (d := d) (m := m) (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ k ih =>
    unfold treeExp
    simp only [ih, sumListRat_const, perms_length]
    have hpos : (0 : Rat) < (fact (width (k + 1) m) : Rat) := rat_natCast_pos (fact_pos _)
    rw [Rat.div_def, Rat.mul_comm ((fact (width (k + 1) m) : Rat)) c, Rat.mul_assoc,
        Rat.mul_inv_cancel _ (by grind), Rat.mul_one]

theorem treeExp_add {d m : Nat} (f g : Tree d m → Rat) :
    treeExp (fun T => f T + g T) = treeExp f + treeExp g := by
  induction d with
  | zero => rfl
  | succ k ih =>
    unfold treeExp
    have h1 : ∀ π, treeExp (fun t0 => treeExp (fun t1 => f (.node π t0 t1) + g (.node π t0 t1))) =
        treeExp (fun t0 => treeExp (fun t1 => f (.node π t0 t1))) +
        treeExp (fun t0 => treeExp (fun t1 => g (.node π t0 t1))) := fun π => by
      simp only [ih]
    rw [sumListRat_congr (fun π _ => h1 π), sumListRat_add, rat_div_add_div]

theorem treeExp_smul {d m : Nat} (c : Rat) (f : Tree d m → Rat) :
    treeExp (fun T => c * f T) = c * treeExp f := by
  induction d with
  | zero => rfl
  | succ k ih =>
    unfold treeExp
    have h1 : ∀ π, treeExp (fun t0 => treeExp (fun t1 => c * f (.node π t0 t1))) =
        c * treeExp (fun t0 => treeExp (fun t1 => f (.node π t0 t1))) := fun π => by
      simp only [ih]
    rw [sumListRat_congr (fun π _ => h1 π), sumListRat_smul, Rat.div_def, Rat.div_def, Rat.mul_assoc]

theorem treeExp_mono {d m : Nat} {f g : Tree d m → Rat}
    (h : ∀ T, ValidTree T → f T ≤ g T) : treeExp f ≤ treeExp g := by
  induction d with
  | zero => exact h (.leaf m) trivial
  | succ k ih =>
    unfold treeExp
    have hpos : (0 : Rat) < (fact (width (k + 1) m) : Rat) := rat_natCast_pos (fact_pos _)
    refine rat_div_le_div_of_pos_right ?_ hpos
    refine sumListRat_mono fun π hπ => ?_
    exact ih fun t0 ht0 => ih fun t1 ht1 => h (.node π t0 t1) ⟨hπ, ht0, ht1⟩

theorem treeExp_sumList {α : Type} {d m : Nat} (l : List α) (f : α → Tree d m → Rat) :
    treeExp (fun T => sumListRat (fun a => f a T) l) = sumListRat (fun a => treeExp (f a)) l := by
  induction l with
  | nil => simp only [sumListRat]; exact treeExp_const 0
  | cons a as ih => simp only [sumListRat]; rw [treeExp_add, ih]

theorem exists_valid_of_treeExp_lt {d m : Nat} {f : Tree d m → Rat} {c : Rat}
    (hlt : treeExp f < c) : ∃ T : Tree d m, ValidTree T ∧ f T < c := by
  exact Classical.byContradiction fun hno => by
    have hall : ∀ T : Tree d m, ValidTree T → c ≤ f T := fun T hT =>
      Classical.byContradiction fun hlt' => hno ⟨T, hT, by grind⟩
    have hle := treeExp_mono hall
    rw [treeExp_const] at hle
    grind

def expSubtreeCost : {d m : Nat} → Tree d m → (Fin (width d m) → Bool) → Rat
  | 0, _, .leaf _, _ => 1
  | d + 1, m, .node π t0 t1, x =>
      let y : Fin (2 * width d m) → Bool := x ∘ π
      let x0 := leftHalf y
      let x1 := rightHalf y
      expCost (2 * width d m) (weight x) (weight x0) *
        expSubtreeCost t0 x0 * expSubtreeCost t1 x1

theorem expSubtreeCost_pos {d m : Nat} (T : Tree d m) (x : Fin (width d m) → Bool) :
    0 < expSubtreeCost T x := by
  induction T with
  | leaf _ => unfold expSubtreeCost; grind
  | node π t0 t1 ih0 ih1 =>
    simp only [expSubtreeCost]
    exact rat_mul_pos (rat_mul_pos (expCost_pos _ _ _) (ih0 _)) (ih1 _)

def subtreeCharge : {d m : Nat} → Tree d m → (Fin (width d m) → Bool) → QReal
  | 0, _, .leaf _, _ => 0
  | d + 1, m, .node π t0 t1, x =>
      let y : Fin (2 * width d m) → Bool := x ∘ π
      let x0 := leftHalf y
      let x1 := rightHalf y
      let n := 2 * width d m
      let k := weight x
      let a := weight x0
      IRat ((k : Rat) / (n : Rat)) (((k - 2 * a : Nat) : Rat) / (n : Rat)) +
        (1 / 2 : Rat) • (subtreeCharge t0 x0 + subtreeCharge t1 x1)

theorem ln_expSubtreeCost {d m : Nat} (hm : 0 < m) {T : Tree d m} (hT : ValidTree T)
    (x : Fin (width d m) → Bool) :
    ln (expSubtreeCost T x) = (width d m : Rat) • subtreeCharge T x := by
  induction T with
  | leaf _ =>
    simp only [expSubtreeCost, subtreeCharge]; rw [ln_one, QReal.smul_zero]
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    simp only [expSubtreeCost, subtreeCharge]
    let y : Fin (2 * width k m) → Bool := x ∘ π
    have hpos_c := expCost_pos (2 * width k m) (weight x) (weight (leftHalf y))
    have hpos_0 := expSubtreeCost_pos t0 (leftHalf y)
    have hpos_1 := expSubtreeCost_pos t1 (rightHalf y)
    change ln (expCost (2 * width k m) (weight x) (weight (leftHalf y)) *
      expSubtreeCost t0 (leftHalf y) * expSubtreeCost t1 (rightHalf y)) =
      ((2 * width k m : Nat) : Rat) • (IRat ((weight x : Rat) / ((2 * width k m : Nat) : Rat))
        (((weight x - 2 * weight (leftHalf y) : Nat) : Rat) / ((2 * width k m : Nat) : Rat)) +
        (1 / 2 : Rat) • (subtreeCharge t0 (leftHalf y) + subtreeCharge t1 (rightHalf y)))
    rw [ln_mul (rat_mul_pos hpos_c hpos_0) hpos_1, ln_mul hpos_c hpos_0,
        ih0 hm ht0 (leftHalf y), ih1 hm ht1 (rightHalf y)]
    have hw_eq : weight y = weight x := weight_comp_perm hπ x
    have hb := weight_leftHalf_bounds y
    rw [hw_eq] at hb
    rw [ln_expCost (h := width k m) (width_pos hm) hb.1 hb.2,
        QReal.smul_add, QReal.smul_smul, QReal.smul_add]
    have hhalf : ((2 * width k m : Nat) : Rat) * (1 / 2) = (width k m : Rat) := by
      rw [Rat.natCast_mul]; grind
    rw [hhalf, QReal.add_assoc]

def SubtreeOK (R : Nat) : {d m : Nat} → Tree d m → Prop
  | 0, _, .leaf _ => True
  | d + 1, m, .node π t0 t1 =>
      (∀ x : Fin (width (d + 1) m) → Bool,
        expSubtreeCost (.node π t0 t1) x ≤
          expH (width (d + 1) m) (weight x) * ((2 : Rat) ^ (2 ^ (d + 1) * 2 ^ (2 * R)))) ∧
      SubtreeOK R t0 ∧ SubtreeOK R t1

theorem subtreeCharge_le_of_ok {R d : Nat} {T : Tree d (2 ^ (4 * R))}
    (hT : ValidTree T) (hok : SubtreeOK R T) (x : Fin (width d (2 ^ (4 * R))) → Bool) :
    subtreeCharge T x ≤
      HRat ((weight x : Rat) / (width d (2 ^ (4 * R)) : Rat)) +
        QReal.ofRat (((2 ^ (2 * R) : Nat) : Rat)⁻¹) := by
  have hm_pos : 0 < 2 ^ (4 * R) := Nat.pow_pos (by decide)
  have hn_pos : 0 < width d (2 ^ (4 * R)) := width_pos hm_pos
  have hn_r : (0 : Rat) < (width d (2 ^ (4 * R)) : Rat) := rat_natCast_pos hn_pos
  cases T with
  | leaf _ =>
    unfold subtreeCharge
    have hk_le : weight x ≤ width 0 (2 ^ (4 * R)) := weight_le _ x
    have hp0 : (0 : Rat) ≤ (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) :=
      rat_div_nonneg (rat_natCast_nonneg _) hn_r
    have hp1 : (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) ≤ 1 := by
      rw [rat_div_le_iff hn_r]; have := Rat.natCast_le_natCast.mpr hk_le; grind
    have hH0 : (0 : QReal) ≤ HRat ((weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat)) := by
      unfold HRat
      have h1 := hRat_nonneg hp0 hp1
      have h2 := hRat_nonneg (by grind : 0 ≤ 1 - (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat)) (by grind)
      simpa only [QReal.add_zero] using QReal.add_le_add h1 h2
    have hη : (0 : QReal) ≤ QReal.ofRat (((2 ^ (2 * R) : Nat) : Rat)⁻¹) :=
      QReal.ofRat_le_ofRat.mpr
        (by have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (2 * R))); grind)
    simpa only [QReal.add_zero] using QReal.add_le_add hH0 hη
  | @node k _ π t0 t1 =>
    have hbound := hok.1 x
    have hln_le := ln_mono (expSubtreeCost_pos (.node π t0 t1) x) hbound
    rw [ln_expSubtreeCost hm_pos hT x,
        ln_mul (expH_pos _ _) (rat_pow_pos (by grind : (0 : Rat) < 2) _),
        ln_expH hn_pos (weight_le _ x), ln_pow (by grind : (0 : Rat) < 2)] at hln_le
    have hln2 : ln 2 ≤ QReal.ofRat 1 := by
      have := ln_le_sub_one (by grind : (0 : Rat) < 2)
      rwa [show (2 : Rat) - 1 = 1 by grind] at this
    have hslack := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ (k + 1) * 2 ^ (2 * R))) hln2
    rw [← qreal_ofRat_mul, Rat.mul_one] at hslack
    have hcomb := QReal.le_trans hln_le (QReal.add_le_add (QReal.le_refl _) hslack)
    have hinv_pos : (0 : Rat) < (width (k + 1) (2 ^ (4 * R)) : Rat)⁻¹ := rat_inv_pos hn_r
    have hsc := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (width (k + 1) (2 ^ (4 * R)) : Rat)⁻¹) hcomb
    rw [QReal.smul_smul, Rat.inv_mul_cancel _ (by grind), QReal.one_smul,
        QReal.smul_add, QReal.smul_smul, Rat.inv_mul_cancel _ (by grind), QReal.one_smul,
        ← qreal_ofRat_mul] at hsc
    have hratio : (width (k + 1) (2 ^ (4 * R)) : Rat)⁻¹ * ((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) =
        ((2 ^ (2 * R) : Nat) : Rat)⁻¹ := by
      have hw : width (k + 1) (2 ^ (4 * R)) = (2 ^ (k + 1) * 2 ^ (2 * R)) * 2 ^ (2 * R) := by
        rw [width_eq, show 2 ^ (4 * R) = 2 ^ (2 * R) * 2 ^ (2 * R) by
          rw [← Nat.pow_add, show 2 * R + 2 * R = 4 * R by omega], ← Nat.mul_assoc]
      have h1_pos : (0 : Rat) < ((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) :=
        rat_natCast_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      have h2_pos : (0 : Rat) < ((2 ^ (2 * R) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
      rw [hw, Rat.natCast_mul]
      have hmul : (((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat)) *
          ((((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat))⁻¹ *
           ((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat)) =
          (((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat)) *
          ((2 ^ (2 * R) : Nat) : Rat)⁻¹ := by
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (by have := rat_mul_pos h1_pos h2_pos; grind), Rat.one_mul,
            Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      have hne : ((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat) ≠ 0 := by
        have := rat_mul_pos h1_pos h2_pos; grind
      have hcancel := congrArg (fun z => (((2 ^ (k + 1) * 2 ^ (2 * R) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat))⁻¹ * z) hmul
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul,
          ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul] at hcancel
      exact hcancel
    rwa [hratio] at hsc

end SubtreeBudgetTree

end