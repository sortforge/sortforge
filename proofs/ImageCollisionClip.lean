module

public import ImageCollisionAll

/-!
# `ImageCollisionClip`: Total Order on `QReal` and Depth-1 Child Budget Clipping

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Proves `qreal_le_total`, `clip_children_helper`, and `children_sum_le_B` used
to clip child subtree charges into the feasible Depth-1 polytope
`0 ≤ c0 ≤ H(l), 0 ≤ c1 ≤ H(r), c0 + c1 ≤ J(p, d) - 2 d ln 2` losing at most `3 η` per child.
-/

@[expose] public section

namespace ImageCollisionClip

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetSplit SubtreeBudgetTree
open ImageCollisionLog ImageCollisionAll

/-- Total order on `QReal`: for any `x y : QReal`, `x ≤ y ∨ y ≤ x`. -/
theorem qreal_le_total (x y : QReal) : x ≤ y ∨ y ≤ x := by
  refine QReal.ind₂ x y fun a b => ?_
  by_cases h : CSeq.Le a b
  · exact Or.inl h
  · right; intro δ hδ
    have hnot : ∃ ε : Rat, 0 < ε ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ b.seq n + ε < a.seq n := by
      refine Classical.byContradiction fun hall => h fun ε hε => ?_
      refine Classical.byContradiction fun hno => hall ⟨ε, hε, fun N => ?_⟩
      refine Classical.byContradiction fun hnone => hno ⟨N, fun n hn => ?_⟩
      exact Classical.byContradiction fun hgt => hnone ⟨n, hn, by grind⟩
    obtain ⟨ε, hε, hgt⟩ := hnot
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 4) (rat_div_pos hε (by decide))
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 4) (rat_div_pos hε (by decide))
    obtain ⟨m, hm, hbm⟩ := hgt (max N1 N2)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have ha := (rat_abs_lt_iff _ _).mp (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
    have hb := (rat_abs_lt_iff _ _).mp (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    grind

theorem qreal_smul_mono_left {q1 q2 : Rat} {x : QReal} (hq : q1 ≤ q2) (hx : (0 : QReal) ≤ x) :
    q1 • x ≤ q2 • x := by
  have hd := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ q2 - q1) hx
  rw [QReal.smul_zero] at hd
  have h1 := QReal.add_le_add (QReal.le_refl (q1 • x)) hd
  rwa [QReal.add_zero, ← QReal.add_smul, show q1 + (q2 - q1) = q2 by grind] at h1

theorem HRat_nonneg_aux {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (0 : QReal) ≤ HRat p := by
  unfold HRat
  have h1 := QReal.add_le_add (hRat_nonneg hp0 hp1) (hRat_nonneg (by grind : 0 ≤ 1 - p) (by grind : 1 - p ≤ 1))
  rwa [QReal.add_zero] at h1

private theorem clip_single {C H η : QReal} (hC0 : (0 : QReal) ≤ C) (hH0 : (0 : QReal) ≤ H)
    (hη0 : (0 : QReal) ≤ η) (hCH : C ≤ H + η) :
    ∃ a : QReal, (0 : QReal) ≤ a ∧ a ≤ C ∧ a ≤ H ∧ C ≤ a + η := by
  rcases qreal_le_total C H with hle | hge
  · exact ⟨C, hC0, QReal.le_refl C, hle, by simpa only [QReal.add_zero] using QReal.add_le_add (QReal.le_refl C) hη0⟩
  · exact ⟨H, hH0, hge, QReal.le_refl H, hCH⟩

theorem clip_children_helper {C0 C1 H0 H1 B η : QReal}
    (hC0 : (0 : QReal) ≤ C0) (hC1 : (0 : QReal) ≤ C1) (hH0 : (0 : QReal) ≤ H0) (hH1 : (0 : QReal) ≤ H1)
    (hB0 : (0 : QReal) ≤ B) (hη0 : (0 : QReal) ≤ η)
    (h0 : C0 ≤ H0 + η) (h1 : C1 ≤ H1 + η) (hsum : C0 + C1 ≤ B + (2 : Rat) • η) :
    ∃ c0 c1 : QReal, (0 : QReal) ≤ c0 ∧ (0 : QReal) ≤ c1 ∧
      c0 ≤ C0 ∧ c1 ≤ C1 ∧ c0 ≤ H0 ∧ c1 ≤ H1 ∧ c0 + c1 ≤ B ∧
      C0 ≤ c0 + (3 : Rat) • η ∧ C1 ≤ c1 + (3 : Rat) • η := by
  obtain ⟨a0, ha0_nn, ha0_C, ha0_H, hC0_a⟩ := clip_single hC0 hH0 hη0 h0
  obtain ⟨a1, ha1_nn, ha1_C, ha1_H, hC1_a⟩ := clip_single hC1 hH1 hη0 h1
  have hη_le3 : η ≤ (3 : Rat) • η := by have h := qreal_smul_mono_left (by grind : (1 : Rat) ≤ 3) hη0; rwa [QReal.one_smul] at h
  rcases qreal_le_total (a0 + a1) B with hleB | hgeB
  · exact ⟨a0, a1, ha0_nn, ha1_nn, ha0_C, ha1_C, ha0_H, ha1_H, hleB,
      QReal.le_trans hC0_a (QReal.add_le_add (QReal.le_refl a0) hη_le3),
      QReal.le_trans hC1_a (QReal.add_le_add (QReal.le_refl a1) hη_le3)⟩
  · let E := (a0 + a1) - B
    have hE_nn : (0 : QReal) ≤ E := by have h := QReal.add_le_add hgeB (QReal.le_refl (-B)); rwa [QReal.add_neg_cancel, ← QReal.sub_eq_add_neg] at h
    have hE_le2 : E ≤ (2 : Rat) • η := by
      have h := QReal.add_le_add (QReal.le_trans (QReal.add_le_add ha0_C ha1_C) hsum) (QReal.le_refl (-B))
      rw [← QReal.sub_eq_add_neg] at h
      have hr : B + (2 : Rat) • η + -B = (2 : Rat) • η := by calc _ = (B + -B) + (2 : Rat) • η := by ac_rfl
        _ = _ := by rw [QReal.add_neg_cancel, QReal.zero_add]
      rwa [hr] at h
    have hE_add : E + η ≤ (3 : Rat) • η := by
      have h := QReal.add_le_add hE_le2 (QReal.le_refl η)
      have h3 : (2 : Rat) • η + η = (3 : Rat) • η := by
        calc _ = (2 : Rat) • η + (1 : Rat) • η := by rw [QReal.one_smul]
          _ = (2 + 1 : Rat) • η := by rw [← QReal.add_smul]
          _ = (3 : Rat) • η := by congr 1; grind
      rwa [h3] at h
    rcases qreal_le_total E a0 with hEa0 | ha0E
    · have hsub_nn : (0 : QReal) ≤ a0 - E := by have h := QReal.add_le_add hEa0 (QReal.le_refl (-E)); rwa [QReal.add_neg_cancel, ← QReal.sub_eq_add_neg] at h
      have hsub_le : a0 - E ≤ a0 := by have h := QReal.add_le_add (QReal.le_refl a0) (qreal_neg_le_neg hE_nn); rwa [qreal_neg_zero, QReal.add_zero, ← QReal.sub_eq_add_neg] at h
      have hsum_eq : (a0 - E) + a1 = B := by
        dsimp only [E]; simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]
        calc _ = (a0 + -a0) + (a1 + -a1) + B := by ac_rfl
          _ = B := by rw [QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.zero_add, QReal.zero_add]
      have hC0' : C0 ≤ (a0 - E) + (3 : Rat) • η := by
        have hre : a0 + η = (a0 - E) + (E + η) := by
          simp only [QReal.sub_eq_add_neg]
          calc a0 + η = a0 + 0 + η := by rw [QReal.add_zero]
            _ = a0 + (-E + E) + η := by rw [QReal.add_comm (-E), QReal.add_neg_cancel]
            _ = _ := by ac_rfl
        exact QReal.le_trans hC0_a (by rw [hre]; exact QReal.add_le_add (QReal.le_refl _) hE_add)
      exact ⟨a0 - E, a1, hsub_nn, ha1_nn, QReal.le_trans hsub_le ha0_C, ha1_C, QReal.le_trans hsub_le ha0_H, ha1_H,
        by rw [hsum_eq]; exact QReal.le_refl B, hC0', QReal.le_trans hC1_a (QReal.add_le_add (QReal.le_refl a1) hη_le3)⟩
    · have hB_le_a1 : B ≤ a1 := by
        have h := QReal.add_le_add ha0E (QReal.le_refl (B - a0))
        have hl : a0 + (B - a0) = B := by rw [QReal.sub_eq_add_neg]; calc _ = (a0 + -a0) + B := by ac_rfl
          _ = B := by rw [QReal.add_neg_cancel, QReal.zero_add]
        have hr : E + (B - a0) = a1 := by dsimp only [E]; simp only [QReal.sub_eq_add_neg]; calc _ = (a0 + -a0) + (B + -B) + a1 := by ac_rfl
          _ = a1 := by rw [QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.zero_add, QReal.zero_add]
        rwa [hl, hr] at h
      have hC1' : C1 ≤ B + (3 : Rat) • η := by
        have ha1_le : a1 ≤ B + E := by
          have h := QReal.add_le_add ha0_nn (QReal.le_refl a1); rw [QReal.zero_add] at h
          have heq : a0 + a1 = B + E := by dsimp only [E]; rw [QReal.sub_eq_add_neg]; calc a0 + a1 = 0 + (a0 + a1) := by rw [QReal.zero_add]
            _ = (B + -B) + (a0 + a1) := by rw [QReal.add_neg_cancel]
            _ = _ := by ac_rfl
          rwa [heq] at h
        exact QReal.le_trans hC1_a (QReal.le_trans (QReal.add_le_add ha1_le (QReal.le_refl η)) (by rw [QReal.add_assoc]; exact QReal.add_le_add (QReal.le_refl B) hE_add))
      exact ⟨0, B, QReal.le_refl 0, hB0, hC0, QReal.le_trans hB_le_a1 ha1_C, hH0, QReal.le_trans hB_le_a1 ha1_H,
        by rw [QReal.zero_add]; exact QReal.le_refl B,
        by rw [QReal.zero_add]; exact QReal.le_trans hC0_a (QReal.le_trans (QReal.add_le_add ha0E (QReal.le_refl η)) hE_add), hC1'⟩

theorem children_sum_le_B {R k : Nat}
    {π : Fin (width (k + 1) (2 ^ (6 * R))) → Fin (width (k + 1) (2 ^ (6 * R)))}
    {t0 t1 : Tree k (2 ^ (6 * R))}
    (hT : ValidTree (Tree.node π t0 t1)) (hok : SubtreeOK_IC R (Tree.node π t0 t1))
    (x : Fin (width (k + 1) (2 ^ (6 * R))) → Bool) :
    let h := width k (2 ^ (6 * R)); let y : Fin (2 * h) → Bool := x ∘ π
    let p : Rat := (weight x : Rat) / ((2 * h : Nat) : Rat)
    let dd : Rat := ((weight x - 2 * weight (leftHalf y) : Nat) : Rat) / ((2 * h : Nat) : Rat)
    subtreeCharge t0 (leftHalf y) + subtreeCharge t1 (rightHalf y) ≤
      (JRat p dd - (2 * dd) • ln 2) + (2 : Rat) • QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by
  have hic := subtreeCharge_ic_le_of_ok hT hok x
  let h := width k (2 ^ (6 * R)); let y : Fin (2 * h) → Bool := x ∘ π
  let p : Rat := (weight x : Rat) / ((2 * h : Nat) : Rat)
  let dd : Rat := ((weight x - 2 * weight (leftHalf y) : Nat) : Rat) / ((2 * h : Nat) : Rat)
  let C0 := subtreeCharge t0 (leftHalf y); let C1 := subtreeCharge t1 (rightHalf y)
  let η := QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹)
  change (HRat p - (1 / 2 : Rat) • JRat p dd + (1 / 2 : Rat) • (C0 + C1)) + dd • ln 2 ≤ HRat p + η at hic
  have h1 := QReal.add_le_add hic (QReal.le_refl (-HRat p + (1 / 2 : Rat) • JRat p dd - dd • ln 2))
  have hl : (HRat p - (1 / 2 : Rat) • JRat p dd + (1 / 2 : Rat) • (C0 + C1)) + dd • ln 2 +
      (-HRat p + (1 / 2 : Rat) • JRat p dd - dd • ln 2) = (1 / 2 : Rat) • (C0 + C1) := by
    simp only [QReal.sub_eq_add_neg]
    calc _ = (HRat p + -HRat p) + ((1 / 2 : Rat) • JRat p dd + -((1 / 2 : Rat) • JRat p dd)) +
             (dd • ln 2 + -(dd • ln 2)) + (1 / 2 : Rat) • (C0 + C1) := by ac_rfl
      _ = _ := by rw [QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.zero_add, QReal.zero_add, QReal.zero_add]
  have hr : HRat p + η + (-HRat p + (1 / 2 : Rat) • JRat p dd - dd • ln 2) =
      (1 / 2 : Rat) • (JRat p dd - (2 * dd) • ln 2) + η := by
    simp only [QReal.sub_eq_add_neg, QReal.smul_add, QReal.smul_neg, QReal.smul_smul, show (1 / 2 : Rat) * (2 * dd) = dd by grind]
    calc _ = (HRat p + -HRat p) + ((1 / 2 : Rat) • JRat p dd + -(dd • ln 2) + η) := by ac_rfl
      _ = _ := by rw [QReal.add_neg_cancel, QReal.zero_add]
  rw [hl, hr] at h1
  have h2 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) h1
  simp only [QReal.smul_add, QReal.smul_smul, show (2 : Rat) * (1 / 2) = 1 by grind, QReal.one_smul] at h2; exact h2

end ImageCollisionClip

end
