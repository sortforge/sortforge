module

public import PeriodicMerge
public import YoungCornerSort
public import PGateDisjoint
public import B2Pair
public import CornerLiftCore

/-!
# Corner Lift Theorem 3: Sharp Scale-Transfer Equivalence

Pure-core Lean 4.35 formalization of Theorem 3 (`paper/corner_lift.tex`):
exact equivalence between `IsNearSorted` on `Q^+(b, L) \ Q(b, L)` and sorting every paired class
modulo `t` under `sliceNet (2*t) P ++ liftRowStride 4 t f4_2` on `Q(b*(2*t), 2*t*L)`.
-/

@[expose] public section

namespace CornerLift

open PeriodicMerge
open YoungCornerSort
open PGateDisjoint
open B2Pair

def quadVec (A B C D : Nat) : Nat → Bool :=
  ProfileInit 4 (fun c => if c = 0 then A else if c = 1 then B else if c = 2 then C else D)

def sliceMap (s i w : Nat) : Nat := ((w / 4) * s + i) * 4 + w % 4

def sliceNet (s : Nat) (P : List (Nat × Nat)) : List (Nat × Nat) := mapCopies s (sliceMap s) P

def IsExceptional (b L a b' c e : Nat) : Prop :=
  InQPlus b L a b' c e ∧ ¬ InQ b L a b' c e

theorem sliceMap_inj (s : Nat) (hs : 0 < s) :
    ∀ c1 i1 c2 i2, c1 < s → c2 < s → sliceMap s c1 i1 = sliceMap s c2 i2 → c1 = c2 ∧ i1 = i2 := by
  intro c1 i1 c2 i2 hc1 hc2 h; unfold sliceMap at h
  have hd : (i1 / 4) * s + c1 = (i2 / 4) * s + c2 := by omega
  have h1 := div_mod_mul_add (q := i1 / 4) hs hc1
  have h2 := div_mod_mul_add (q := i2 / 4) hs hc2
  have hc : c1 = c2 := by rw [← h1.2, ← h2.2, hd]
  have hq : i1 / 4 = i2 / 4 := by rw [← h1.1, ← h2.1, hd]
  omega

theorem sliceMap_lt (s L c i : Nat) (hc : c < s) (hi : i < 4 * L) : sliceMap s c i < 4 * (s * L) := by
  unfold sliceMap
  have h2 : (i / 4) * s + c < s * L := by
    have : (i / 4 + 1) * s ≤ L * s := Nat.mul_le_mul_right s (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm L s] at this; omega
  omega

theorem sliceNet_valid (s L : Nat) (P : List (Nat × Nat))
    (hP : ∀ g ∈ P, g.1 < g.2 ∧ g.2 < 4 * L) :
    ∀ g ∈ sliceNet s P, g.1 < g.2 ∧ g.2 < 4 * (s * L) := by
  intro g hg
  rcases mapCopies_mem s (sliceMap s) P g hg with ⟨c, hc, p, hp, rfl⟩
  have hpg := hP p hp
  refine ⟨?_, sliceMap_lt s L c p.2 hc hpg.2⟩
  unfold sliceMap
  by_cases hq : p.1 / 4 < p.2 / 4
  · have : (p.1 / 4 + 1) * s ≤ (p.2 / 4) * s := Nat.mul_le_mul_right s hq
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · have he : p.1 / 4 = p.2 / 4 := by omega
    dsimp only; rw [he]; omega

theorem quadVec_sliceMap (s i A B C D w : Nat) (hs : 0 < s) (hi : i < s) :
    quadVec A B C D (sliceMap s i w) = quadVec (proj s i A) (proj s i B) (proj s i C) (proj s i D) w := by
  unfold quadVec ProfileInit sliceMap
  have hdm := div_mod_mul_add (q := (w / 4) * s + i) (by omega : 0 < 4) (Nat.mod_lt w (by omega))
  rw [hdm.1, hdm.2]
  have hiff : ∀ x, decide (x ≤ (w / 4) * s + i) = decide (proj s i x ≤ w / 4) := fun x => by
    have hb := proj_bounds s i x hs hi; rw [decide_eq_decide]
    constructor
    · intro hle
      have hlt : s * proj s i x < s * (w / 4 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (w / 4) s] at *; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    · intro hle; have := Nat.mul_le_mul_left s hle; rw [Nat.mul_comm s (w / 4)] at this; omega
  by_cases h0 : w % 4 = 0
  · simp [h0, hiff A]
  · by_cases h1 : w % 4 = 1
    · simp [h1, hiff B]
    · by_cases h2 : w % 4 = 2
      · simp [h2, hiff C]
      · simp [h0, h1, h2, hiff D]

theorem sliceClass_after_sliceNet (t L r : Nat) (ht : 1 ≤ t) (hr : r < t)
    (P : List (Nat × Nat)) (hP : ∀ g ∈ P, g.1 < g.2 ∧ g.2 < 4 * L) (v : Nat → Bool) :
    ∀ w, w < 8 * L →
      sliceClass 4 t r (YoungCornerSort.applyCEs (sliceNet (2 * t) P) v) w =
        interleave2
          (YoungCornerSort.applyCEs P (fun x => v (sliceMap (2 * t) r x)))
          (YoungCornerSort.applyCEs P (fun x => v (sliceMap (2 * t) (r + t) x))) w := by
  intro w hw
  have hmc := (applyCEs_mapCopies (2 * t) (4 * L) (sliceMap (2 * t))
    (fun c1 i1 c2 i2 hc1 _ hc2 _ heq => sliceMap_inj (2 * t) (by omega) c1 i1 c2 i2 hc1 hc2 heq)
    P (fun g hg => ⟨Nat.lt_trans (hP g hg).1 (hP g hg).2, (hP g hg).2⟩) v).1
  unfold sliceClass embedClass interleave2
  have hcomm : 2 * (w / 8) * t = (w / 8) * (2 * t) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
  by_cases hp : (w / 4) % 2 = 0
  · simp only [hp, ↓reduceIte]
    have heq : ((w / 4) * t + r) * 4 + w % 4 = sliceMap (2 * t) r (4 * (w / 8) + w % 4) := by
      unfold sliceMap
      rw [show (4 * (w / 8) + w % 4) / 4 = w / 8 by omega, show (4 * (w / 8) + w % 4) % 4 = w % 4 by omega,
          show w / 4 = 2 * (w / 8) by omega, hcomm]
    rw [heq]; exact hmc r (4 * (w / 8) + w % 4) (by omega) (by omega)
  · simp only [hp, ↓reduceIte]
    have heq : ((w / 4) * t + r) * 4 + w % 4 = sliceMap (2 * t) (r + t) (4 * (w / 8) + w % 4) := by
      unfold sliceMap
      rw [show (4 * (w / 8) + w % 4) / 4 = w / 8 by omega, show (4 * (w / 8) + w % 4) % 4 = w % 4 by omega,
          show w / 4 = 2 * (w / 8) + 1 by omega, Nat.add_mul (2 * (w / 8)) 1 t, Nat.one_mul, hcomm]; omega
    rw [heq]; exact hmc (r + t) (4 * (w / 8) + w % 4) (by omega) (by omega)

theorem sliceClass_pair_congr (t L r A B C D : Nat) (ht : 1 ≤ t) (hr : r < t)
    (P : List (Nat × Nat)) (hP : ∀ g ∈ P, g.1 < g.2 ∧ g.2 < 4 * L) :
    ∀ w, w < 8 * L →
      sliceClass 4 t r (applyPNet 4 (2 * t * L) (liftRowStride 4 t f4_2)
        (YoungCornerSort.applyCEs (sliceNet (2 * t) P) (quadVec A B C D))) w =
      applyPNet 4 (2 * L) f4_2
        (interleave2
          (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) r A) (proj (2 * t) r B) (proj (2 * t) r C) (proj (2 * t) r D)))
          (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D)))) w := by
  intro w hw
  have hcr : classRows (2 * t * L) t r = 2 * L := by
    have h1 := proj_mul_eq t r (2 * L) (by omega) hr
    unfold classRows; unfold proj at h1
    rw [show 2 * t * L = t * (2 * L) by rw [Nat.mul_comm 2 t, Nat.mul_assoc]]; exact h1
  rw [sliceClass_applyPNet_lift' 4 (2 * t * L) t r (by omega) (by omega) hr f4_2 f4_2_wf, hcr]
  refine applyPNet_congr 4 (2 * L) f4_2 f4_2_wf _ _ (fun x hx => ?_) w (by omega)
  rw [sliceClass_after_sliceNet t L r ht hr P hP (quadVec A B C D) x (by omega)]
  have hfun : ∀ i, i < 2 * t → (fun y => quadVec A B C D (sliceMap (2 * t) i y)) =
      quadVec (proj (2 * t) i A) (proj (2 * t) i B) (proj (2 * t) i C) (proj (2 * t) i D) :=
    fun i hi => funext fun y => quadVec_sliceMap (2 * t) i A B C D y (by omega) hi
  rw [hfun r (by omega), hfun (r + t) (by omega)]

private theorem pair_sorted_of_both_sorted (L j0 j1 : Nat) (h0 : j0 ≤ 4 * L) (h1 : j1 ≤ 4 * L)
    (hdiff : j1 ≤ j0 ∧ j0 ≤ j1 + 4) (v0 v1 : Nat → Bool)
    (hv0 : ∀ x, x < 4 * L → v0 x = decide (j0 ≤ x))
    (hv1 : ∀ x, x < 4 * L → v1 x = decide (j1 ≤ x)) :
    ∀ w, w < 8 * L → applyPNet 4 (2 * L) f4_2 (interleave2 v0 v1) w = decide (j0 + j1 ≤ w) := by
  let z : Nat → Nat := fun c => (j0 + 3 - c) / 4 + (j1 + 3 - c) / 4
  have hmono : IsMonotoneProfile 4 2 (2 * L) z :=
    ⟨fun c1 c2 h12 hc2 => by simp only [z]; omega, fun _ => by simp only [z]; omega, fun _ => by simp only [z]; omega⟩
  have hsum : sumRange z 4 = j0 + j1 := by
    have h4 : ∀ j, sumRange (fun c => classRows j 4 c) 4 = j := fun j => sumRange_classRows 4 (by omega) j
    have hcr : sumRange z 4 = sumRange (fun c => classRows j0 4 c) 4 + sumRange (fun c => classRows j1 4 c) 4 := by
      rw [← sumRange_add]; exact sumRange_congr fun c _ => rfl
    rw [hcr, h4 j0, h4 j1]
  have hv_prof : ∀ w, w < 4 * (2 * L) → interleave2 v0 v1 w = ProfileInit 4 z w := fun w hw => by
    unfold interleave2 ProfileInit
    by_cases hp : (w / 4) % 2 = 0
    · simp only [hp, ↓reduceIte, z]; rw [hv0 _ (by omega), decide_eq_decide]; omega
    · simp only [hp, ↓reduceIte, z]; rw [hv1 _ (by omega), decide_eq_decide]; omega
  intro w hw
  rw [applyPNet_congr 4 (2 * L) f4_2 f4_2_wf _ _ hv_prof w (by omega), ← hsum]
  exact (f4_2_valid (2 * L) z hmono).2 w (by omega)

private theorem pair_total_diff (t r A B C D : Nat) (ht : 1 ≤ t) (hr : r < t) :
    proj (2 * t) (r + t) A + proj (2 * t) (r + t) B + proj (2 * t) (r + t) C + proj (2 * t) (r + t) D ≤
      proj (2 * t) r A + proj (2 * t) r B + proj (2 * t) r C + proj (2 * t) r D ∧
    proj (2 * t) r A + proj (2 * t) r B + proj (2 * t) r C + proj (2 * t) r D ≤
      proj (2 * t) (r + t) A + proj (2 * t) (r + t) B + proj (2 * t) (r + t) C + proj (2 * t) (r + t) D + 4 := by
  have hstep : ∀ x, proj (2 * t) (r + t) x ≤ proj (2 * t) r x ∧ proj (2 * t) r x ≤ proj (2 * t) (r + t) x + 1 := fun x => by
    have h1 := proj_bounds (2 * t) r x (by omega) (by omega)
    have h2 := proj_bounds (2 * t) (r + t) x (by omega) (by omega)
    have ha : 2 * t * proj (2 * t) (r + t) x < 2 * t * (proj (2 * t) r x + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hb : 2 * t * proj (2 * t) r x < 2 * t * (proj (2 * t) (r + t) x + 2) := by rw [Nat.mul_add]; omega
    exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left ha), Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hb)⟩
  have := hstep A; have := hstep B; have := hstep C; have := hstep D; omega

private theorem exceptional_char {b L a b' c e : Nat} (he : IsExceptional b L a b' c e) :
    ((e = 0 ∧ a + 2 = b' + c ∧ 2 ≤ b' ∧ 2 ≤ c ∧ a + 1 ≤ L ∧ a - b' + 2 ≤ b ∧ a - c + 2 ≤ b) ∨
     (a = L ∧ L + e = b' + c + 2 ∧ b' + 2 ≤ L ∧ c + 2 ≤ L ∧ 1 ≤ e ∧ b' - e + 2 ≤ b ∧ c - e + 2 ≤ b)) := by
  rcases he with ⟨⟨he1, h1a, he2, h2a, haL, hab, hac, hbe, hce, hlo, hhi⟩, hnotQ⟩
  rcases hlo with ⟨he0, himb⟩ | hloQ
  · left
    have htri2 : tri (quadAbs a b' c e) = 1 := by
      have : quadAbs a b' c e = 2 := by unfold quadAbs; split <;> omega
      rw [this]; rfl
    rcases hhi with ⟨hL', himb'⟩ | hhiQ <;> exact ⟨he0, himb, by omega, by omega, by omega, by omega, by omega⟩
  · rcases hhi with ⟨haL', himb⟩ | hhiQ
    · right
      have htri2 : tri (quadAbs a b' c e) = 1 := by
        have : quadAbs a b' c e = 2 := by unfold quadAbs; split <;> omega
        rw [this]; rfl
      exact ⟨haL', by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact False.elim (hnotQ ⟨he1, h1a, he2, h2a, haL, hab, hac, hbe, hce, hloQ, hhiQ⟩)

private theorem inQ_of_inQPlus_zero {b L a b' c e : Nat}
    (hP : InQPlus b L a b' c e) (hz : a + e = b' + c) : InQ b L a b' c e := by
  have hqa0 : quadAbs a b' c e = 0 := by unfold quadAbs; split <;> omega
  rcases hP with ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,_,_⟩
  exact ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9, by rw [hqa0]; simp [tri], by rw [hqa0]; simp [tri]⟩

private theorem theorem3_suff (b L t : Nat) (hL : 4 ≤ L) (ht : 1 ≤ t)
    (P : List (Nat × Nat)) (hPvalid : ∀ g ∈ P, g.1 < g.2 ∧ g.2 < 4 * L)
    (hPsorts : ∀ a b' c e, InQ b L a b' c e →
      ∀ w, w < 4 * L → YoungCornerSort.applyCEs P (quadVec a b' c e) w = decide (a + b' + c + e ≤ w))
    (hnear : ∀ a b' c e, IsExceptional b L a b' c e →
      IsNearSorted (4 * L) (a + b' + c + e) (YoungCornerSort.applyCEs P (quadVec a b' c e)))
    (A B C D : Nat) (hQ : InQ (b * (2 * t)) (2 * t * L) A B C D) (r : Nat) (hr : r < t) :
    let j0 := proj (2 * t) r A + proj (2 * t) r B + proj (2 * t) r C + proj (2 * t) r D
    let j1 := proj (2 * t) (r + t) A + proj (2 * t) (r + t) B + proj (2 * t) (r + t) C + proj (2 * t) (r + t) D
    ∀ w, w < 8 * L →
      sliceClass 4 t r (applyPNet 4 (2 * t * L) (liftRowStride 4 t f4_2)
        (YoungCornerSort.applyCEs (sliceNet (2 * t) P) (quadVec A B C D))) w = decide (j0 + j1 ≤ w) := by
  intro j0 j1 w hw
  rw [sliceClass_pair_congr t L r A B C D ht hr P hPvalid w hw]
  have hP0 := lemma1_round (2 * t) r b L A B C D (by omega) (by omega) hQ
  have hP1 := lemma1_round (2 * t) (r + t) b L A B C D (by omega) (by omega) hQ
  by_cases hQ0 : InQ b L (proj (2 * t) r A) (proj (2 * t) r B) (proj (2 * t) r C) (proj (2 * t) r D)
  · by_cases hQ1 : InQ b L (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D)
    · exact pair_sorted_of_both_sorted L j0 j1 (by rcases hQ0 with ⟨h1,h2,h3,h4,h5,_⟩; omega)
        (by rcases hQ1 with ⟨h1,h2,h3,h4,h5,_⟩; omega) (pair_total_diff t r A B C D ht hr)
        _ _ (hPsorts _ _ _ _ hQ0) (hPsorts _ _ _ _ hQ1) w hw
    · have hex := exceptional_char ⟨hP1, hQ1⟩
      have hns := hnear _ _ _ _ ⟨hP1, hQ1⟩
      have hj : j0 = j1 + 2 ∧ j1 % 2 = 0 ∧ 4 ≤ j1 ∧ j1 + 4 ≤ 4 * L := by
        rcases hex with ⟨he0, himb, _, _, _, _, _⟩ | ⟨haL, himb, _, _, _, _, _⟩
        · have hp := (lemma2_partner_low t (r + t) b L A B C D ht (by omega) hQ he0 himb).2 (by omega)
          rw [show r + t - t = r by omega] at hp; exact ⟨by omega, by omega, by omega, by omega⟩
        · have hp := (lemma2_partner_high t (r + t) b L A B C D ht (by omega) hQ haL himb).2 (by omega)
          rw [show r + t - t = r by omega] at hp; exact ⟨by omega, by omega, by omega, by omega⟩
      have hb2 := (b2_pair_iff L j1 (by omega) hj.2.1 hj.2.2.1 hj.2.2.2 true
        (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D)))).mpr hns
      simp only [↓reduceIte] at hb2
      have hc := applyPNet_congr 4 (2 * L) f4_2 f4_2_wf
        (interleave2
          (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) r A) (proj (2 * t) r B) (proj (2 * t) r C) (proj (2 * t) r D)))
          (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D))))
        (interleave2 (fun y => decide (j1 + 2 ≤ y))
          (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D))))
        (fun x hx => by unfold interleave2; split; { rw [hPsorts _ _ _ _ hQ0 _ (by omega), decide_eq_decide]; dsimp only [j0, j1] at hj; omega }; { rfl }) w (by omega)
      rw [hc, show j0 + j1 = j1 + (j1 + 2) by omega]; exact hb2 w hw
  · have hex := exceptional_char ⟨hP0, hQ0⟩
    have hns := hnear _ _ _ _ ⟨hP0, hQ0⟩
    have hp : InQ b L (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D) ∧
        j1 = j0 - 2 ∧ j0 % 2 = 0 ∧ 4 ≤ j0 ∧ j0 + 4 ≤ 4 * L := by
      rcases hex with ⟨he0, himb, _, _, _, _, _⟩ | ⟨haL, himb, _, _, _, _, _⟩
      · have h := (lemma2_partner_low t r b L A B C D ht (by omega) hQ he0 himb).1 hr
        exact ⟨inQ_of_inQPlus_zero hP1 (by omega), by omega, by omega, by omega, by omega⟩
      · have h := (lemma2_partner_high t r b L A B C D ht (by omega) hQ haL himb).1 hr
        exact ⟨inQ_of_inQPlus_zero hP1 (by omega), by omega, by omega, by omega, by omega⟩
    have hb2 := (b2_pair_iff L j0 (by omega) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 false
      (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) r A) (proj (2 * t) r B) (proj (2 * t) r C) (proj (2 * t) r D)))).mpr hns
    simp only [Bool.false_eq_true, ↓reduceIte] at hb2
    have hc := applyPNet_congr 4 (2 * L) f4_2 f4_2_wf
      (interleave2
        (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) r A) (proj (2 * t) r B) (proj (2 * t) r C) (proj (2 * t) r D)))
        (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) (r + t) A) (proj (2 * t) (r + t) B) (proj (2 * t) (r + t) C) (proj (2 * t) (r + t) D))))
      (interleave2 (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) r A) (proj (2 * t) r B) (proj (2 * t) r C) (proj (2 * t) r D)))
        (fun y => decide (j0 - 2 ≤ y)))
      (fun x hx => by unfold interleave2; split; { rfl }; { rw [hPsorts _ _ _ _ hp.1 _ (by omega), decide_eq_decide]; dsimp only [j0, j1] at hp; omega }) w (by omega)
    rw [hc, hp.2.1]; exact hb2 w hw

private theorem build_low_probe (b L t a b' c : Nat) (ht : 1 ≤ t)
    (he : a + 2 = b' + c ∧ b' ≤ a ∧ c ≤ a ∧ 2 ≤ b' ∧ 2 ≤ c ∧ a + 1 ≤ L ∧ a - b' + 2 ≤ b ∧ a - c + 2 ≤ b ∧ b' ≤ b ∧ c ≤ b) :
    let s := 2 * t
    let A := a * s + t; let B := (b' - 1) * s + t + 1; let C := (c - 1) * s + t + 1; let D := t
    InQ (b * s) (s * L) A B C D ∧ proj s t A = a ∧ proj s t B = b' ∧ proj s t C = c ∧ proj s t D = 0 := by
  intro s A B C D; have hs0 : 0 < s := by omega
  have hQ : InQ (b * s) (s * L) A B C D := by
    have hqa : quadAbs A B C D = 2 := by
      have : (b' - 1) * s + (c - 1) * s = a * s := by rw [← Nat.add_mul]; congr 1; omega
      unfold quadAbs; dsimp only [A, B, C, D]; split <;> omega
    have h1 : B ≤ A := by have := Nat.mul_le_mul_right s (show b' - 1 + 1 ≤ a by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : C ≤ A := by have := Nat.mul_le_mul_right s (show c - 1 + 1 ≤ a by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h3 : A ≤ s * L := by have := Nat.mul_le_mul_right s he.2.2.2.2.2.1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm L s] at this; omega
    have h4 : A - B ≤ b * s := by have := Nat.mul_le_mul_right s (show a - (b' - 1) ≤ b by omega); rw [Nat.sub_mul] at this; omega
    have h5 : A - C ≤ b * s := by have := Nat.mul_le_mul_right s (show a - (c - 1) ≤ b by omega); rw [Nat.sub_mul] at this; omega
    have h6 : B - D ≤ b * s := by have := Nat.mul_le_mul_right s (show b' - 1 + 1 ≤ b by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h7 : C - D ≤ b * s := by have := Nat.mul_le_mul_right s (show c - 1 + 1 ≤ b by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    refine ⟨by omega, h1, by omega, h2, h3, h4, h5, h6, h7, by rw [hqa]; change 1 ≤ t; omega, ?_⟩
    rw [hqa]; change 1 ≤ s * L - A
    have := Nat.mul_le_mul_right s he.2.2.2.2.2.1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm L s] at this; omega
  have hmul : ∀ u, 1 ≤ u → s * u = (u - 1) * s + s := fun u hu => by
    rw [Nat.mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, show u - 1 + 1 = u by omega]
  refine ⟨hQ,
    proj_eq_of_bounds s t A a hs0 (by omega) (by dsimp [A]; rw [Nat.mul_comm]; omega) (by dsimp [A]; rw [Nat.mul_comm]; omega),
    proj_eq_of_bounds s t B b' hs0 (by omega) (by dsimp [B]; rw [hmul b' (by omega)]; omega) (by dsimp [B]; rw [hmul b' (by omega)]; omega),
    proj_eq_of_bounds s t C c hs0 (by omega) (by dsimp [C]; rw [hmul c (by omega)]; omega) (by dsimp [C]; rw [hmul c (by omega)]; omega),
    proj_eq_of_bounds s t D 0 hs0 (by omega) (by dsimp [D]; omega) (by dsimp [D]; omega)⟩

/-- **Theorem 3 (Sharp Scale-Transfer Equivalence):** -/
theorem theorem3_scale_transfer_iff (b L t : Nat) (hL : 4 ≤ L) (ht : 1 ≤ t)
    (P : List (Nat × Nat)) (hPvalid : ∀ g ∈ P, g.1 < g.2 ∧ g.2 < 4 * L)
    (hPsorts : ∀ a b' c e, InQ b L a b' c e →
      ∀ w, w < 4 * L → YoungCornerSort.applyCEs P (quadVec a b' c e) w = decide (a + b' + c + e ≤ w)) :
    (∀ a b' c e, IsExceptional b L a b' c e →
      IsNearSorted (4 * L) (a + b' + c + e) (YoungCornerSort.applyCEs P (quadVec a b' c e))) ↔
    (∀ A B C D, InQ (b * (2 * t)) (2 * t * L) A B C D →
      ∀ r, r < t →
        let j0 := proj (2 * t) r A + proj (2 * t) r B + proj (2 * t) r C + proj (2 * t) r D
        let j1 := proj (2 * t) (r + t) A + proj (2 * t) (r + t) B + proj (2 * t) (r + t) C + proj (2 * t) (r + t) D
        ∀ w, w < 8 * L →
          sliceClass 4 t r (applyPNet 4 (2 * t * L) (liftRowStride 4 t f4_2)
            (YoungCornerSort.applyCEs (sliceNet (2 * t) P) (quadVec A B C D))) w = decide (j0 + j1 ≤ w)) := by
  refine ⟨fun hnear A B C D hQ r hr => theorem3_suff b L t hL ht P hPvalid hPsorts hnear A B C D hQ r hr, ?_⟩
  intro hall a b' c e hex
  rcases hex.1 with ⟨he1, h1a, he2, h2a, haL, hab, hac, hbe, hce, _, _⟩
  rcases exceptional_char hex with ⟨he0, himb, hu2, hv2, haL1, hab2, hac2⟩ | ⟨haLeq, himb, hu2, hv2, he1', hbe2, hce2⟩
  · let A := a * (2 * t) + t; let B := (b' - 1) * (2 * t) + t + 1; let C := (c - 1) * (2 * t) + t + 1; let D := t
    rcases build_low_probe b L t a b' c ht ⟨himb, h1a, h2a, hu2, hv2, haL1, hab2, hac2, by omega, by omega⟩ with ⟨hQ, hpA, hpB, hpC, hpD⟩
    have hpart := (lemma2_partner_low t t b L A B C D ht (by omega) hQ hpD (by rw [hpA, hpB, hpC]; exact himb)).2 (Nat.le_refl t)
    rw [Nat.sub_self, hpA, hpB, hpC] at hpart
    have hQ0 := inQ_of_inQPlus_zero (lemma1_round (2 * t) 0 b L A B C D (by omega) (by omega) hQ) (by omega)
    have hb2 := (b2_pair_iff L (a + b' + c + e) (by omega) (by omega) (by omega) (by omega) true
      (YoungCornerSort.applyCEs P (quadVec a b' c e))).mp
    simp only [↓reduceIte] at hb2; apply hb2; intro w hw
    have hrw := hall A B C D hQ 0 (by omega) w hw
    rw [sliceClass_pair_congr t L 0 A B C D ht (by omega) P hPvalid w hw, Nat.zero_add, hpA, hpB, hpC, hpD] at hrw
    have hc := applyPNet_congr 4 (2 * L) f4_2 f4_2_wf
      (interleave2 (fun y => decide (a + b' + c + e + 2 ≤ y)) (YoungCornerSort.applyCEs P (quadVec a b' c 0)))
      (interleave2 (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) 0 A) (proj (2 * t) 0 B) (proj (2 * t) 0 C) (proj (2 * t) 0 D)))
        (YoungCornerSort.applyCEs P (quadVec a b' c 0)))
      (fun x hx => by unfold interleave2; split; { rw [hPsorts _ _ _ _ hQ0 _ (by omega), decide_eq_decide]; omega }; { rfl }) w (by omega)
    rw [show quadVec a b' c e = quadVec a b' c 0 by rw [he0], hc, hrw, decide_eq_decide]; omega
  · rcases build_low_probe b L t (L - e) (L - c) (L - b') ht
        ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ with ⟨hQl, hAl, hBl, hCl, hDl⟩
    let A := 2 * t * L - t; let B := 2 * t * L - ((L - b' - 1) * (2 * t) + t + 1)
    let C := 2 * t * L - ((L - c - 1) * (2 * t) + t + 1); let D := 2 * t * L - ((L - e) * (2 * t) + t)
    have hQ : InQ (b * (2 * t)) (2 * t * L) A B C D := inQ_dual hQl
    have hs0 : 0 < 2 * t := by omega
    have hleA := hQl.2.2.2.2.1; have hleB := Nat.le_trans hQl.2.1 hleA
    have hleC := Nat.le_trans hQl.2.2.2.1 hleA; have hleD := Nat.le_trans hQl.1 hleB
    have hdu := fun x hx => proj_dual (2 * t) t L x hs0 (by omega) hx
    have hidx : 2 * t - 1 - t = t - 1 := by omega
    have hpA : proj (2 * t) (t - 1) A = L := by have := hdu _ hleD; rw [hDl, hidx] at this; dsimp only [A]; omega
    have hpB : proj (2 * t) (t - 1) B = b' := by have := hdu _ hleC; rw [hCl, hidx] at this; dsimp only [B]; omega
    have hpC : proj (2 * t) (t - 1) C = c := by have := hdu _ hleB; rw [hBl, hidx] at this; dsimp only [C]; omega
    have hpD : proj (2 * t) (t - 1) D = e := by have := hdu _ hleA; rw [hAl, hidx] at this; dsimp only [D]; omega
    have hpart := (lemma2_partner_high t (t - 1) b L A B C D ht (by omega) hQ hpA (by rw [hpB, hpC, hpD]; exact himb)).1 (by omega)
    rw [hpB, hpC, hpD] at hpart
    have hQ1 := inQ_of_inQPlus_zero (lemma1_round (2 * t) (t - 1 + t) b L A B C D (by omega) (by omega) hQ) (by omega)
    have hb2 := (b2_pair_iff L (a + b' + c + e) (by omega) (by omega) (by omega) (by omega) false
      (YoungCornerSort.applyCEs P (quadVec a b' c e))).mp
    simp only [Bool.false_eq_true, ↓reduceIte] at hb2; apply hb2; intro w hw
    have hrw := hall A B C D hQ (t - 1) (by omega) w hw
    rw [sliceClass_pair_congr t L (t - 1) A B C D ht (by omega) P hPvalid w hw, hpA, hpB, hpC, hpD] at hrw
    have hc := applyPNet_congr 4 (2 * L) f4_2 f4_2_wf
      (interleave2 (YoungCornerSort.applyCEs P (quadVec L b' c e)) (fun y => decide (a + b' + c + e - 2 ≤ y)))
      (interleave2 (YoungCornerSort.applyCEs P (quadVec L b' c e))
        (YoungCornerSort.applyCEs P (quadVec (proj (2 * t) (t - 1 + t) A) (proj (2 * t) (t - 1 + t) B) (proj (2 * t) (t - 1 + t) C) (proj (2 * t) (t - 1 + t) D))))
      (fun x hx => by unfold interleave2; split; { rfl }; { rw [hPsorts _ _ _ _ hQ1 _ (by omega), decide_eq_decide]; omega }) w (by omega)
    rw [show quadVec a b' c e = quadVec L b' c e by rw [haLeq], hc, hrw, decide_eq_decide]; omega

end CornerLift
