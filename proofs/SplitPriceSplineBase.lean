module

public import SplitPriceCert
public import SplinePotential

/-!
# `SplitPriceSplineBase`: Segment Tree Bridge and Concave Envelope Foundation

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Connects `SplitPriceCert.hTree` to the rational potential `h : Rat → Rat`, proves
`evalFrac` matches `h(num / den)`, and proves the key min-of-lines inequality
`h p ≤ segLine s p` for every segment `s ∈ hTree.toSegs`.
-/

@[expose] public section

namespace SplitPriceSplineCore

open SplitPriceCert SplinePotential

abbrev Seg := Nat × Nat × Nat × Nat × Nat

def V : Rat := (Vn : Rat) / (Vd : Rat)
def B : Rat := (Bn : Rat) / (Vd : Rat)
def C : Rat := (Cn : Rat) / (Vd : Rat)
def Ddisc : Rat := (Dn : Rat) / (Vd : Rat)
def KHighQ : Rat := (KHigh : Rat) / (Vd : Rat)

theorem rat_natCast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have h1 : ((a - b + b : Nat) : Rat) = (a : Rat) := by rw [Nat.sub_add_cancel h]
  rw [Rat.natCast_add] at h1; grind

def segLine (s : Seg) (p : Rat) : Rat :=
  let (a, b, y0, y1, m) := s
  ((y0 : Rat) * ((b : Rat) - p * (D : Rat)) + (y1 : Rat) * (p * (D : Rat) - (a : Rat))) * (m : Rat) / ((Sh : Rat) * (D : Rat))

def segSlope (s : Seg) : Rat :=
  let (_, _, y0, y1, m) := s
  (((y1 : Rat) - (y0 : Rat)) * (m : Rat)) / (Sh : Rat)

theorem segLine_eq_point_slope {a b y0 y1 m : Nat} (hm : (b - a) * m = D) (hab : a < b) (p : Rat) :
    segLine (a, b, y0, y1, m) p = (y0 : Rat) / (Sh : Rat) + segSlope (a, b, y0, y1, m) * (p - (a : Rat) / (D : Rat)) := by
  have hbm : ((b : Rat) - (a : Rat)) * (m : Rat) = (D : Rat) := by
    have h1 : (((b - a) * m : Nat) : Rat) = (D : Rat) := by exact_mod_cast hm
    rw [Rat.natCast_mul, rat_natCast_sub (by omega)] at h1; exact h1
  unfold segLine segSlope
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hSh : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  apply rat_mul_right_cancel (show (Sh : Rat) * (D : Rat) ≠ 0 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  have hc1 := Rat.div_mul_cancel (a := (y0 : Rat)) hSh
  have hc2 := Rat.div_mul_cancel (a := ((y1 : Rat) - (y0 : Rat)) * (m : Rat)) hSh
  have hc3 := Rat.div_mul_cancel (a := (a : Rat)) hD
  grind

theorem segLine_at_left {a b y0 y1 m : Nat} (hm : (b - a) * m = D) (hab : a < b) :
    segLine (a, b, y0, y1, m) ((a : Rat) / (D : Rat)) = (y0 : Rat) / (Sh : Rat) := by
  rw [segLine_eq_point_slope hm hab]; grind

theorem segLine_at_right {a b y0 y1 m : Nat} (hm : (b - a) * m = D) (hab : a < b) :
    segLine (a, b, y0, y1, m) ((b : Rat) / (D : Rat)) = (y1 : Rat) / (Sh : Rat) := by
  rw [segLine_eq_point_slope hm hab]; unfold segSlope
  have hbm : ((b : Rat) - (a : Rat)) * (m : Rat) = (D : Rat) := by
    have h1 : (((b - a) * m : Nat) : Rat) = (D : Rat) := by exact_mod_cast hm
    rw [Rat.natCast_mul, rat_natCast_sub (by omega)] at h1; exact h1
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hSh : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  apply rat_mul_right_cancel (show (Sh : Rat) * (D : Rat) ≠ 0 by grind)
  have hc1 := Rat.div_mul_cancel (a := (b : Rat)) hD
  have hc2 := Rat.div_mul_cancel (a := (a : Rat)) hD
  have hc3 := Rat.div_mul_cancel (a := ((y1 : Rat) - (y0 : Rat)) * (m : Rat)) hSh
  have hc4 := Rat.div_mul_cancel (a := (y0 : Rat)) hSh
  have hc5 := Rat.div_mul_cancel (a := (y1 : Rat)) hSh
  grind

def evalTreeRat (t : HTree) (p : Rat) : Rat :=
  match t with
  | .leaf a b y0 y1 m => segLine (a, b, y0, y1, m) p
  | .node mid l r => if p * (D : Rat) < (mid : Rat) then evalTreeRat l p else evalTreeRat r p

def h (p : Rat) : Rat := evalTreeRat hTree p

theorem evalFrac_eq_evalTreeRat : ∀ (t : HTree) (lo hi num den : Nat),
    t.wellFormed lo hi = true → 0 < den → lo * den ≤ num * D → num * D ≤ hi * den →
    ((t.evalFrac num den : Nat) : Rat) / ((Sh : Rat) * (D : Rat) * (den : Rat)) =
      evalTreeRat t ((num : Rat) / (den : Rat)) := by
  intro t
  induction t with
  | leaf a b y0 y1 m =>
    intro lo hi num den hwf hden hlo hhi
    simp only [HTree.wellFormed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨rfl, rfl⟩, hab⟩, hm⟩ := hwf
    simp only [HTree.evalFrac, evalTreeRat, segLine]
    have hD : (D : Rat) ≠ 0 := by unfold D; decide
    have hSh : (Sh : Rat) ≠ 0 := by unfold Sh; decide
    have hden' : (den : Rat) ≠ 0 := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; grind
    have hnd : ((num : Rat) / (den : Rat)) * (den : Rat) = (num : Rat) := Rat.div_mul_cancel hden'
    have hcast : (((y0 * (b * den - num * D) + y1 * (num * D - a * den)) * m : Nat) : Rat) =
        ((y0 : Rat) * ((b : Rat) * (den : Rat) - (num : Rat) * (D : Rat)) +
         (y1 : Rat) * ((num : Rat) * (D : Rat) - (a : Rat) * (den : Rat))) * (m : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
          rat_natCast_sub hhi, rat_natCast_sub hlo, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
    rw [hcast]
    apply rat_mul_right_cancel (show (Sh : Rat) * (D : Rat) * (den : Rat) ≠ 0 by grind)
    rw [Rat.div_mul_cancel (by grind)]
    have hc := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - (num : Rat) / (den : Rat) * (D : Rat)) +
        (y1 : Rat) * ((num : Rat) / (den : Rat) * (D : Rat) - (a : Rat))) * (m : Rat)) (show (Sh : Rat) * (D : Rat) ≠ 0 by grind)
    grind
  | node mid l r ihl ihr =>
    intro lo hi num den hwf hden hlo hhi
    simp only [HTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hlm, hmh⟩, hwl⟩, hwr⟩ := hwf
    simp only [HTree.evalFrac, evalTreeRat]
    have hden' : (0 : Rat) < (den : Rat) := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; simpa using this
    have hnd : ((num : Rat) / (den : Rat)) * (den : Rat) = (num : Rat) := Rat.div_mul_cancel (by grind)
    have hiff : num * D < mid * den ↔ ((num : Rat) / (den : Rat)) * (D : Rat) < (mid : Rat) := by
      constructor
      · intro hlt
        have h1 : ((num * D : Nat) : Rat) < ((mid * den : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hlt
        rw [Rat.natCast_mul, Rat.natCast_mul] at h1
        by_cases hge : (mid : Rat) ≤ ((num : Rat) / (den : Rat)) * (D : Rat)
        · exfalso
          have hmul := rat_mul_nonneg (show 0 ≤ ((num : Rat) / (den : Rat)) * (D : Rat) - (mid : Rat) by grind) (show (0 : Rat) ≤ (den : Rat) by grind)
          have hre : (((num : Rat) / (den : Rat)) * (D : Rat) - (mid : Rat)) * (den : Rat) = (num : Rat) * (D : Rat) - (mid : Rat) * (den : Rat) := by grind
          grind
        · grind
      · intro hlt
        have h1 := Rat.mul_lt_mul_of_pos_right hlt hden'
        have hre : ((num : Rat) / (den : Rat)) * (D : Rat) * (den : Rat) = (num : Rat) * (D : Rat) := by grind
        have h2 : ((num * D : Nat) : Rat) < ((mid * den : Nat) : Rat) := by rw [Rat.natCast_mul, Rat.natCast_mul]; grind
        exact Rat.natCast_lt_natCast.mp h2
    by_cases hlt : num * D < mid * den
    · simp only [hlt, hiff.mp hlt, ↓reduceIte]; exact ihl lo mid num den hwl hden hlo (by omega)
    · simp only [hlt, show ¬((num : Rat) / (den : Rat)) * (D : Rat) < (mid : Rat) from fun h => hlt (hiff.mpr h), ↓reduceIte]
      exact ihr mid hi num den hwr hden (by omega) hhi

theorem tree_wf : hTree.wellFormed 0 D = true := by
  have h := tree_props_cert; unfold checkTreeProps at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem h_evalFrac_eq {num den : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((hTree.evalFrac num den : Nat) : Rat) / ((Sh : Rat) * (D : Rat) * (den : Rat)) =
      h ((num : Rat) / (den : Rat)) :=
  evalFrac_eq_evalTreeRat hTree 0 D num den tree_wf hden (by omega) (by rw [Nat.mul_comm D den]; exact Nat.mul_le_mul_right D hle)

theorem evalTreeRat_mem_seg : ∀ (t : HTree) (lo hi : Nat) (p : Rat),
    t.wellFormed lo hi = true → (lo : Rat) ≤ p * (D : Rat) → p * (D : Rat) ≤ (hi : Rat) →
    ∃ s ∈ t.toSegs, (s.1 : Rat) ≤ p * (D : Rat) ∧ p * (D : Rat) ≤ (s.2.1 : Rat) ∧ evalTreeRat t p = segLine s p := by
  intro t; induction t with
  | leaf a b y0 y1 m =>
    intro lo hi p hwf hlo hhi
    simp only [HTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hwf
    exact ⟨(a, b, y0, y1, m), by simp [HTree.toSegs], hlo, hhi, rfl⟩
  | node mid l r ihl ihr =>
    intro lo hi p hwf hlo hhi
    simp only [HTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨_, _⟩, hwl⟩, hwr⟩ := hwf
    simp only [evalTreeRat, HTree.toSegs]
    by_cases hlt : p * (D : Rat) < (mid : Rat)
    · simp only [hlt, ↓reduceIte]
      obtain ⟨s, hs, h1, h2, heq⟩ := ihl lo mid p hwl hlo (by grind)
      exact ⟨s, List.mem_append_left _ hs, h1, h2, heq⟩
    · simp only [hlt, ↓reduceIte]
      obtain ⟨s, hs, h1, h2, heq⟩ := ihr mid hi p hwr (by grind) hhi
      exact ⟨s, List.mem_append_right _ hs, h1, h2, heq⟩

theorem toSegs_valid : ∀ (t : HTree) (lo hi : Nat),
    t.wellFormed lo hi = true → ∀ s ∈ t.toSegs, s.1 < s.2.1 ∧ (s.2.1 - s.1) * s.2.2.2.2 = D ∧ s.2.1 ≤ hi := by
  intro t; induction t with
  | leaf a b y0 y1 m =>
    intro lo hi hwf s hs
    simp only [HTree.wellFormed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := hwf
    simp only [HTree.toSegs, List.mem_singleton] at hs; subst hs; exact ⟨h1, h2, Nat.le_refl _⟩
  | node mid l r ihl ihr =>
    intro lo hi hwf s hs
    simp only [HTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [HTree.toSegs, List.mem_append] at hs
    rcases hs with h1 | h2
    · have := ihl lo mid hwf.1.2 s h1; exact ⟨this.1, this.2.1, by omega⟩
    · exact ihr mid hi hwf.2 s h2

private theorem chain_ge_head : ∀ (L : List Seg), checkSegsChain L = true →
    (∀ s ∈ L, s.1 < s.2.1) → ∀ x, (∀ h0 t0, L = h0 :: t0 → x ≤ h0.1) → ∀ s ∈ L, x ≤ s.1 := by
  intro L; induction L with
  | nil => intro _ _ _ _ _ hs; cases hs
  | cons u us ihL =>
    intro hL hvL x hx s hs; simp only [List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact hx s us rfl
    · cases us with
      | nil => cases hs'
      | cons v vs =>
        simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hL
        have hvu := hvL u (List.mem_cons_self ..)
        have hxu := hx u (v :: vs) rfl
        have hbe : u.2.1 = v.1 := hL.1.1.1
        have hrec := ihL hL.2 (fun s hs => hvL s (List.mem_cons_of_mem _ hs)) v.1 (fun _ _ heq => by cases heq; exact Nat.le_refl _) s hs'
        omega

private theorem seg_step_cmp {a1 b1 y0 y1 m1 a2 b2 y0' y1' m2 : Nat}
    (hv1 : a1 < b1 ∧ (b1 - a1) * m1 = D) (hv2 : a2 < b2 ∧ (b2 - a2) * m2 = D)
    (hb : b1 = a2) (hy : y1 = y0') (hsl : segSlope (a2, b2, y0', y1', m2) ≤ segSlope (a1, b1, y0, y1, m1)) :
    (∀ p : Rat, p * (D : Rat) ≤ (b1 : Rat) → segLine (a1, b1, y0, y1, m1) p ≤ segLine (a2, b2, y0', y1', m2) p) ∧
    (∀ p : Rat, (b1 : Rat) ≤ p * (D : Rat) → segLine (a2, b2, y0', y1', m2) p ≤ segLine (a1, b1, y0, y1, m1) p) := by
  have hDpos : (0 : Rat) < (D : Rat) := by unfold D; decide
  have hDne : (D : Rat) ≠ 0 := by grind
  have hmeet : segLine (a1, b1, y0, y1, m1) ((b1 : Rat) / (D : Rat)) = segLine (a2, b2, y0', y1', m2) ((b1 : Rat) / (D : Rat)) := by
    rw [segLine_at_right hv1.2 hv1.1, hb, hy, segLine_at_left hv2.2 hv2.1]
  have h1b := segLine_eq_point_slope (y0 := y0) (y1 := y1) hv1.2 hv1.1 ((b1 : Rat) / (D : Rat))
  have h2b := segLine_eq_point_slope (y0 := y0') (y1 := y1') hv2.2 hv2.1 ((b1 : Rat) / (D : Rat))
  constructor
  · intro p hp
    have hpx : p ≤ (b1 : Rat) / (D : Rat) := by
      have hdiv := rat_div_nonneg (show 0 ≤ (b1 : Rat) - p * (D : Rat) by grind) hDpos
      have hre : ((b1 : Rat) - p * (D : Rat)) / (D : Rat) = (b1 : Rat) / (D : Rat) - p := by
        apply rat_mul_right_cancel hDne; rw [Rat.div_mul_cancel hDne]; have := Rat.div_mul_cancel (a := (b1 : Rat)) hDne; grind
      grind
    have h1 := segLine_eq_point_slope (y0 := y0) (y1 := y1) hv1.2 hv1.1 p
    have h2 := segLine_eq_point_slope (y0 := y0') (y1 := y1') hv2.2 hv2.1 p
    have := rat_mul_nonneg (show 0 ≤ segSlope (a1, b1, y0, y1, m1) - segSlope (a2, b2, y0', y1', m2) by grind)
                           (show 0 ≤ (b1 : Rat) / (D : Rat) - p by grind); grind
  · intro p hp
    have hpx : (b1 : Rat) / (D : Rat) ≤ p := by
      have hdiv := rat_div_nonneg (show 0 ≤ p * (D : Rat) - (b1 : Rat) by grind) hDpos
      have hre : (p * (D : Rat) - (b1 : Rat)) / (D : Rat) = p - (b1 : Rat) / (D : Rat) := by
        apply rat_mul_right_cancel hDne; rw [Rat.div_mul_cancel hDne]; have := Rat.div_mul_cancel (a := (b1 : Rat)) hDne; grind
      grind
    have h1 := segLine_eq_point_slope (y0 := y0) (y1 := y1) hv1.2 hv1.1 p
    have h2 := segLine_eq_point_slope (y0 := y0') (y1 := y1') hv2.2 hv2.1 p
    have := rat_mul_nonneg (show 0 ≤ segSlope (a1, b1, y0, y1, m1) - segSlope (a2, b2, y0', y1', m2) by grind)
                           (show 0 ≤ p - (b1 : Rat) / (D : Rat) by grind); grind

theorem chain_le_all : ∀ (segs : List Seg),
    checkSegsChain segs = true →
    (∀ s ∈ segs, s.1 < s.2.1 ∧ (s.2.1 - s.1) * s.2.2.2.2 = D) →
    (∀ s ∈ segs, ∀ p : Rat, (s.1 : Rat) ≤ p * (D : Rat) → p * (D : Rat) ≤ (s.2.1 : Rat) →
      ∀ s' ∈ segs, segLine s p ≤ segLine s' p) ∧
    (∀ a b y0 y1 m rest, segs = (a, b, y0, y1, m) :: rest →
      ∀ s' ∈ rest, segSlope s' ≤ segSlope (a, b, y0, y1, m) ∧
      ∀ p : Rat, p * (D : Rat) ≤ (b : Rat) → segLine (a, b, y0, y1, m) p ≤ segLine s' p) := by
  intro segs; induction segs with
  | nil => intro _ _; exact ⟨fun _ hs => (by cases hs), fun _ _ _ _ _ _ h => (by cases h)⟩
  | cons s1 rest ih =>
    intro hch hval; rcases s1 with ⟨a1, b1, y0, y1, m1⟩
    cases rest with
    | nil =>
      exact ⟨fun s hs p _ _ s' hs' => by simp only [List.mem_singleton] at hs hs'; subst hs; subst hs'; exact Rat.le_refl,
             fun _ _ _ _ _ _ heq _ hs' => by cases heq; cases hs'⟩
    | cons s2 rest2 =>
      rcases s2 with ⟨a2, b2, y0', y1', m2⟩
      simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hch
      obtain ⟨⟨⟨hb, hy⟩, hconc⟩, hch2⟩ := hch
      have hv1 := hval (a1, b1, y0, y1, m1) (List.mem_cons_self ..)
      have hv2 := hval (a2, b2, y0', y1', m2) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at hv1 hv2
      have hval2 : ∀ s ∈ (a2, b2, y0', y1', m2) :: rest2, s.1 < s.2.1 ∧ (s.2.1 - s.1) * s.2.2.2.2 = D :=
        fun s hs => hval s (List.mem_cons_of_mem _ hs)
      obtain ⟨ih_all, ih_head⟩ := ih hch2 hval2
      have hsl : segSlope (a2, b2, y0', y1', m2) ≤ segSlope (a1, b1, y0, y1, m1) := by
        unfold segSlope; dsimp only
        have h1 : (((y0 * m1 + y1' * m2 : Nat) : Rat)) ≤ (((y1 * m1 + y0' * m2 : Nat) : Rat)) := Rat.natCast_le_natCast.mpr hconc
        rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul] at h1
        have hSh : (0 : Rat) < (Sh : Rat) := by unfold Sh; decide
        have := rat_div_nonneg (show 0 ≤ ((y1 : Rat) - (y0 : Rat)) * (m1 : Rat) - ((y1' : Rat) - (y0' : Rat)) * (m2 : Rat) by grind) hSh
        rw [Rat.div_def] at this ⊢; grind
      obtain ⟨hstep_le, hstep_ge⟩ := seg_step_cmp hv1 hv2 hb hy hsl
      have hhead : ∀ s' ∈ (a2, b2, y0', y1', m2) :: rest2,
          segSlope s' ≤ segSlope (a1, b1, y0, y1, m1) ∧
          ∀ p : Rat, p * (D : Rat) ≤ (b1 : Rat) → segLine (a1, b1, y0, y1, m1) p ≤ segLine s' p := by
        intro s' hs'; rcases List.mem_cons.mp hs' with rfl | hs2
        · exact ⟨hsl, hstep_le⟩
        · have ⟨hsl2, hle2⟩ := ih_head a2 b2 y0' y1' m2 rest2 rfl s' hs2
          refine ⟨Rat.le_trans hsl2 hsl, fun p hp => Rat.le_trans (hstep_le p hp) (hle2 p ?_)⟩
          have : (b1 : Rat) ≤ (b2 : Rat) := Rat.natCast_le_natCast.mpr (by omega); grind
      refine ⟨?_, fun _ _ _ _ _ _ heq => by cases heq; exact hhead⟩
      intro s hs p hp1 hp2 s' hs'
      rcases List.mem_cons.mp hs with rfl | hs2
      · rcases List.mem_cons.mp hs' with rfl | hs2'
        · exact Rat.le_refl
        · exact (hhead s' hs2').2 p hp2
      · rcases List.mem_cons.mp hs' with rfl | hs2'
        · have hb1p : (b1 : Rat) ≤ p * (D : Rat) :=
            Rat.le_trans (Rat.natCast_le_natCast.mpr (chain_ge_head _ hch2 (fun u hu => (hval2 u hu).1) b1 (fun _ _ heq => by cases heq; omega) s hs2)) hp1
          exact Rat.le_trans (ih_all s hs2 p hp1 hp2 (a2, b2, y0', y1', m2) (List.mem_cons_self ..)) (hstep_ge p hb1p)
        · exact ih_all s hs2 p hp1 hp2 s' hs2'

theorem h_le_segLine {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : Seg} (hs : s ∈ hTree.toSegs) :
    h p ≤ segLine s p := by
  have htp := tree_props_cert; unfold checkTreeProps at htp
  rcases hsegs : hTree.toSegs with _ | ⟨s0, rest⟩
  · simp [hsegs] at htp
  · simp only [hsegs, Bool.and_eq_true] at htp
    have hDpos : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
    have ⟨s1, hs1, h1, h2, heq⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf (by have := rat_mul_nonneg hp0 hDpos; grind)
      (by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hDpos; grind)
    rw [h, heq]
    exact (chain_le_all hTree.toSegs (by rw [hsegs]; exact htp.2.1.2)
      (fun u hu => let x := toSegs_valid hTree 0 D tree_wf u hu; ⟨x.1, x.2.1⟩)).1 s1 hs1 p h1 h2 s hs

theorem h_eq_segLine {p : Rat} {s : Seg} (hs : s ∈ hTree.toSegs)
    (hp1 : (s.1 : Rat) ≤ p * (D : Rat)) (hp2 : p * (D : Rat) ≤ (s.2.1 : Rat)) :
    h p = segLine s p := by
  have hval := toSegs_valid hTree 0 D tree_wf
  have hDpos : (0 : Rat) < (D : Rat) := by unfold D; decide
  have hp0 : 0 ≤ p := by
    have : (0 : Rat) ≤ (s.1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have := rat_div_nonneg (show 0 ≤ p * (D : Rat) by grind) hDpos
    rw [Rat.mul_div_cancel (by grind)] at this; exact this
  have hp1' : p ≤ 1 := by
    have : (s.2.1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr (hval s hs).2.2
    have := rat_div_nonneg (show 0 ≤ (D : Rat) - p * (D : Rat) by grind) hDpos
    have hc : ((D : Rat) - p * (D : Rat)) / (D : Rat) = 1 - p := by
      apply rat_mul_right_cancel (show (D : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; grind
    grind
  have h1 := h_le_segLine hp0 hp1' hs
  have hloD : ((0 : Nat) : Rat) ≤ p * (D : Rat) := by
    have : (0 : Rat) ≤ (s.1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _); grind
  have hhiD : p * (D : Rat) ≤ (D : Rat) := by
    have : (s.2.1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr (hval s hs).2.2; grind
  have ⟨s1, hs1, _, _, heq1⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf hloD hhiD
  have htp := tree_props_cert; unfold checkTreeProps at htp
  rcases hsegs : hTree.toSegs with _ | ⟨s0, rest⟩
  · simp [hsegs] at htp
  · simp only [hsegs, Bool.and_eq_true] at htp
    have h2 := (chain_le_all hTree.toSegs (by rw [hsegs]; exact htp.2.1.2) (fun u hu => ⟨(hval u hu).1, (hval u hu).2.1⟩)).1 s hs p hp1 hp2 s1 hs1
    rw [h, heq1] at h1 ⊢; grind

end SplitPriceSplineCore
