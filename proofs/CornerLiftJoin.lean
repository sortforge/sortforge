module

public import PeriodicMerge
public import YoungCornerSort
public import NetAlgebra
public import PGateDisjoint
public import B2Pair
public import CornerLiftCore
public import CornerLiftTransfer

/-!
# Corner Lift Full Join (Theorem 3 Corollary) & Explicit Radix-4 Failure Witness

Pure-core Lean 4.35 formalization:
- `theorem3_full_join`: appending any `ValidPeriodic 4 t F` after `sliceNet (2*t) P ++ lift B_2`
  sorts all `4 * (2*t*L)` wires on `Q(b*(2*t), 2*t*L)`.
- `radix4_failure_witness`: at `s = 4, b = 8, L = 64, z = (9, 6, 6, 1)`, applying `f4_4` directly
  fails (wires 21 and 22 are inverted!), whereas `liftRowStride 4 2 f4_2 ++ f4_2` sorts completely.
-/

@[expose] public section

namespace CornerLift

open PeriodicMerge
open YoungCornerSort
open NetAlgebra
open PGateDisjoint
open B2Pair

private theorem sumRange_proj_pairs (t x : Nat) (ht : 1 ≤ t) :
    sumRange (fun r => proj (2 * t) r x + proj (2 * t) (r + t) x) t = x := by
  have hcr : ∀ s i, proj s i x = classRows x s i := fun _ _ => rfl
  have htot := sumRange_classRows (2 * t) (by omega) x
  have hsplit : ∀ f : Nat → Nat, sumRange f (2 * t) = sumRange f t + sumRange (fun r => f (r + t)) t := by
    intro f
    have hrec : ∀ k, sumRange f (t + k) = sumRange f t + sumRange (fun r => f (r + t)) k := by
      intro k; induction k with
      | zero => simp [sumRange]
      | succ m ih =>
        rw [show t + (m + 1) = (t + m) + 1 by omega, sumRange, sumRange, ih, Nat.add_assoc]
        congr 1; rw [Nat.add_comm m t]
    rw [show 2 * t = t + t by omega]; exact hrec t
  calc sumRange (fun r => proj (2 * t) r x + proj (2 * t) (r + t) x) t
      = sumRange (fun r => classRows x (2 * t) r + classRows x (2 * t) (r + t)) t := rfl
    _ = sumRange (fun i => classRows x (2 * t) i) t + sumRange (fun r => classRows x (2 * t) (r + t)) t :=
        sumRange_add _ _ t
    _ = sumRange (fun i => classRows x (2 * t) i) (2 * t) := (hsplit _).symm
    _ = x := htot

private theorem pair_totals_mono (t A B C D : Nat) (ht : 1 ≤ t) :
    let J := fun r => (proj (2 * t) r A + proj (2 * t) r B + proj (2 * t) r C + proj (2 * t) r D) +
                      (proj (2 * t) (r + t) A + proj (2 * t) (r + t) B + proj (2 * t) (r + t) C + proj (2 * t) (r + t) D)
    (∀ r1 r2, r1 ≤ r2 → r2 < t → J r2 ≤ J r1) ∧ J 0 ≤ J (t - 1) + 4 := by
  intro J
  have hmono_x : ∀ x r1 r2, r1 ≤ r2 → r2 < 2 * t → proj (2 * t) r2 x ≤ proj (2 * t) r1 x :=
    fun x r1 r2 h12 _ => Nat.div_le_div_right (by omega)
  have hstep : ∀ x, proj (2 * t) 0 x ≤ proj (2 * t) (2 * t - 1) x + 1 := fun x => by
    have h1 := proj_bounds (2 * t) 0 x (by omega) (by omega)
    have h2 := proj_bounds (2 * t) (2 * t - 1) x (by omega) (by omega)
    have hlt : 2 * t * proj (2 * t) 0 x < 2 * t * (proj (2 * t) (2 * t - 1) x + 2) := by
      rw [Nat.mul_add]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  have hpair_gap : ∀ x, proj (2 * t) 0 x + proj (2 * t) t x ≤
      proj (2 * t) (t - 1) x + proj (2 * t) (t - 1 + t) x + 1 := fun x => by
    have h1 := hmono_x x (t - 1) t (by omega) (by omega)
    have h2 := hstep x
    rw [show t - 1 + t = 2 * t - 1 by omega]; omega
  constructor
  · intro r1 r2 h12 hr2
    have := hmono_x A r1 r2 h12 (by omega); have := hmono_x B r1 r2 h12 (by omega)
    have := hmono_x C r1 r2 h12 (by omega); have := hmono_x D r1 r2 h12 (by omega)
    have := hmono_x A (r1 + t) (r2 + t) (by omega) (by omega); have := hmono_x B (r1 + t) (r2 + t) (by omega) (by omega)
    have := hmono_x C (r1 + t) (r2 + t) (by omega) (by omega); have := hmono_x D (r1 + t) (r2 + t) (by omega) (by omega)
    dsimp only [J]; omega
  · have := hpair_gap A; have := hpair_gap B; have := hpair_gap C; have := hpair_gap D
    dsimp only [J]; simp only [Nat.zero_add]; omega

/-- **Theorem 3 Full Join:**
    Under the condition of Theorem 3, appending any valid periodic merger `F` of width 4 and skew `t`
    completes the join and sorts all `4 * (2 * t * L)` wires on `Q(b * (2 * t), 2 * t * L)`. -/
theorem theorem3_full_join (b L t : Nat) (hL : 4 ≤ L) (ht : 1 ≤ t)
    (P : List (Nat × Nat)) (hPvalid : ∀ g ∈ P, g.1 < g.2 ∧ g.2 < 4 * L)
    (hPsorts : ∀ a b' c e, InQ b L a b' c e →
      ∀ w, w < 4 * L → YoungCornerSort.applyCEs P (quadVec a b' c e) w = decide (a + b' + c + e ≤ w))
    (hnear : ∀ a b' c e, IsExceptional b L a b' c e →
      IsNearSorted (4 * L) (a + b' + c + e) (YoungCornerSort.applyCEs P (quadVec a b' c e)))
    (F : List PGate) (hFwf : ∀ gt ∈ F, gt.WellFormed 4) (hFvalid : ValidPeriodic 4 t F)
    (A B C D : Nat) (hQ : InQ (b * (2 * t)) (2 * t * L) A B C D) :
    let net := sliceNet (2 * t) P ++ instantiate 4 (2 * t * L) (liftRowStride 4 t f4_2 ++ F)
    ∀ w, w < 4 * (2 * t * L) →
      YoungCornerSort.applyCEs net (quadVec A B C D) w = decide (A + B + C + D ≤ w) := by
  intro net w hw
  have hpair := (theorem3_scale_transfer_iff b L t hL ht P hPvalid hPsorts).mp hnear A B C D hQ
  let v1 := applyPNet 4 (2 * t * L) (liftRowStride 4 t f4_2) (YoungCornerSort.applyCEs (sliceNet (2 * t) P) (quadVec A B C D))
  let J := fun r => (proj (2 * t) r A + proj (2 * t) r B + proj (2 * t) r C + proj (2 * t) r D) +
                    (proj (2 * t) (r + t) A + proj (2 * t) (r + t) B + proj (2 * t) (r + t) C + proj (2 * t) (r + t) D)
  let Z := fun c => sumRange (fun r => classRows (J r) 4 c) t
  have hJmono := pair_totals_mono t A B C D ht
  have hJle : ∀ r, r < t → J r ≤ 8 * L := fun r hr => by
    have hA := proj_mono (2 * t) r hQ.2.2.2.2.1; rw [proj_mul_eq (2 * t) r L (by omega) (by omega)] at hA
    have hA' := proj_mono (2 * t) (r + t) hQ.2.2.2.2.1; rw [proj_mul_eq (2 * t) (r + t) L (by omega) (by omega)] at hA'
    have := proj_mono (2 * t) r hQ.2.1; have := proj_mono (2 * t) r hQ.2.2.2.1
    have := proj_mono (2 * t) r (Nat.le_trans hQ.1 hQ.2.1)
    have := proj_mono (2 * t) (r + t) hQ.2.1; have := proj_mono (2 * t) (r + t) hQ.2.2.2.1
    have := proj_mono (2 * t) (r + t) (Nat.le_trans hQ.1 hQ.2.1)
    dsimp only [J]; omega
  have hZmono : IsMonotoneProfile 4 t (2 * t * L) Z := by
    refine ⟨fun c1 c2 h12 hc2 => sumRange_mono _ _ t fun r _ => by unfold classRows; omega,
            fun _ => ?_, fun _ => ?_⟩
    · have h1 := sumRange_mono (fun r => classRows (J r) 4 0) (fun _ => 2 * L) t fun r hr => by
        have := hJle r hr; unfold classRows; omega
      rw [sumRange_const] at h1; dsimp only [Z]
      rw [show 2 * t * L = t * (2 * L) by rw [Nat.mul_comm 2 t, Nat.mul_assoc]]; exact h1
    · have h1 : sumRange (fun r => classRows (J r) 4 0) t ≤ sumRange (fun r => classRows (J r) 4 3 + 1) t :=
        sumRange_mono _ _ t fun r _ => by unfold classRows; omega
      rw [sumRange_add, sumRange_const, Nat.mul_one] at h1; exact h1
  have hZsum : sumRange Z 4 = A + B + C + D := by
    have hsw := sumRange_swap (fun c r => classRows (J r) 4 c) 4 t
    have h1 : sumRange Z 4 = sumRange J t := by
      dsimp only [Z]; rw [hsw]; exact sumRange_congr fun r _ => sumRange_classRows 4 (by omega) (J r)
    rw [h1]
    have hadd : sumRange J t =
        sumRange (fun r => proj (2 * t) r A + proj (2 * t) (r + t) A) t +
        sumRange (fun r => proj (2 * t) r B + proj (2 * t) (r + t) B) t +
        sumRange (fun r => proj (2 * t) r C + proj (2 * t) (r + t) C) t +
        sumRange (fun r => proj (2 * t) r D + proj (2 * t) (r + t) D) t := by
      rw [← sumRange_add, ← sumRange_add, ← sumRange_add]
      exact sumRange_congr fun r _ => by dsimp only [J]; omega
    rw [hadd, sumRange_proj_pairs t A ht, sumRange_proj_pairs t B ht,
        sumRange_proj_pairs t C ht, sumRange_proj_pairs t D ht]
  have hv1_prof : ∀ x, x < 4 * (2 * t * L) → v1 x = ProfileInit 4 Z x := fun x hx => by
    let r := (x / 4) % t; let q := (x / 4) / t; let c := x % 4
    have hr : r < t := Nat.mod_lt _ (by omega)
    have hq : q < 2 * L := by
      have : x / 4 < t * (2 * L) := by rw [← Nat.mul_assoc, Nat.mul_comm t 2]; omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
    have hc4 : c < 4 := Nat.mod_lt x (by omega)
    have hx_emb : x = embedClass 4 t r (4 * q + c) := by
      unfold embedClass
      rw [show (4 * q + c) / 4 = q by omega, show (4 * q + c) % 4 = c by omega]
      have h1 : q * t + r = x / 4 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (x / 4) t
      rw [h1]; have := Nat.div_add_mod x 4; rw [Nat.mul_comm] at this; omega
    have hv1x : v1 x = decide (J r ≤ 4 * q + c) := by
      rw [hx_emb]; exact hpair r hr (4 * q + c) (by omega)
    rw [hv1x]; unfold ProfileInit; rw [decide_eq_decide]
    have hcr_iff : J r ≤ 4 * q + c ↔ classRows (J r) 4 c ≤ q := by unfold classRows; omega
    rw [hcr_iff]
    have hcm : ∀ r1 r2, r1 ≤ r2 → r2 < t → classRows (J r2) 4 c ≤ classRows (J r1) 4 c :=
      fun r1 r2 h12 hr2 => by have h : J r2 ≤ J r1 := hJmono.1 r1 r2 h12 hr2; unfold classRows; omega
    have hcrange : classRows (J 0) 4 c ≤ classRows (J (t - 1)) 4 c + 1 := by
      have h : J 0 ≤ J (t - 1) + 4 := hJmono.2; unfold classRows; omega
    have hdivx : x / 4 = q * t + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod (x / 4) t).symm
    rw [hdivx]
    constructor
    · intro hle
      have hbd : ∀ j, j < t → classRows (J j) 4 c ≤ q + (if j < r then 1 else 0) := fun j hj => by
        by_cases hjr : j < r
        · have h1 := hcm 0 j (Nat.zero_le _) hj; have h2 := hcm r (t - 1) (by omega) (by omega)
          simp only [hjr, ↓reduceIte]; omega
        · have h1 := hcm r j (by omega) hj; simp only [hjr, ↓reduceIte]; omega
      have h1 := sumRange_mono (fun j => classRows (J j) 4 c) (fun j => q + (if j < r then 1 else 0)) t hbd
      rw [sumRange_add, sumRange_const, sumRange_lt t r (by omega), Nat.mul_comm] at h1
      exact h1
    · intro hle
      by_cases hlt : q < classRows (J r) 4 c
      · exfalso
        have hbd : ∀ j, j < t → q + (if j < r + 1 then 1 else 0) ≤ classRows (J j) 4 c := fun j hj => by
          by_cases hjr : j ≤ r
          · have h1 := hcm j r hjr hr; simp [show j < r + 1 by omega]; omega
          · have h1 := hcm 0 r (Nat.zero_le _) hr; have h2 := hcm j (t - 1) (by omega) (by omega)
            simp [show ¬ (j < r + 1) by omega]; omega
        have h1 := sumRange_mono (fun j => q + (if j < r + 1 then 1 else 0)) (fun j => classRows (J j) 4 c) t hbd
        rw [sumRange_add, sumRange_const, sumRange_lt t (r + 1) (by omega), Nat.mul_comm t q] at h1
        change q * t + (r + 1) ≤ Z (x % 4) at h1; omega
      · omega
  have hYCE : ∀ cs u, YoungCornerSort.applyCEs cs u = PeriodicMerge.applyCEs cs u := by
    intro cs; induction cs with | nil => intro _; rfl | cons g rest ih => intro u; exact ih _
  change YoungCornerSort.applyCEs (sliceNet (2 * t) P ++ instantiate 4 (2 * t * L) (liftRowStride 4 t f4_2 ++ F)) _ w = _
  rw [YoungCornerSort.applyCEs_append, hYCE, show PeriodicMerge.applyCEs (instantiate 4 (2 * t * L) (liftRowStride 4 t f4_2 ++ F)) _ =
      applyPNet 4 (2 * t * L) F v1 from applyPNet_append 4 (2 * t * L) (liftRowStride 4 t f4_2) F _]
  rw [applyPNet_congr 4 (2 * t * L) F hFwf v1 (ProfileInit 4 Z) hv1_prof w hw, ← hZsum]
  exact (hFvalid (2 * t * L) Z hZmono).2 w hw

/-! ### Explicit Radix-4 Failure Witness (`s = 4, b = 8, L = 64, z = (9, 6, 6, 1)`) -/

def radix4WitnessVec (w : Nat) : Bool :=
  let s := (w / 4) % 4
  let x := 4 * (w / 16) + w % 4
  if s = 0 then decide (8 ≤ x)
  else if s = 1 then if x = 5 then true else if x = 6 then false else decide (6 ≤ x)
  else decide (4 ≤ x)

private theorem radix4_f4_4_inverts_21_22 :
    let u := applyPNet 4 10 f4_4 radix4WitnessVec
    u 21 = true ∧ u 22 = false := by decide +kernel

private theorem radix4_b2_fold_sorts_10 :
    let u := applyPNet 4 10 (liftRowStride 4 2 f4_2 ++ f4_2) radix4WitnessVec
    (List.range 40).all (fun w => u w == decide (22 ≤ w)) = true := by decide +kernel

/-- **Explicit Radix-4 Failure Witness (`s = 4, b = 8, L = 64, z = (9, 6, 6, 1)`):**
    1. `z = (9, 6, 6, 1) ∈ Q(32, 256)` with `proj 4 1 z = (2, 2, 2, 0)` (exceptional) and
       `proj 4 0 z = (3, 2, 2, 1)`, `proj 4 2 z = (2, 1, 1, 0)`, `proj 4 3 z = (2, 1, 1, 0)`.
    2. When slice 1 has the `(5, 6)` transposition (`radix4WitnessVec`), applying `f4_4` directly
       on `256` rows (`1024` wires) FAILS: wire 21 is `true` while wire 22 is `false`.
    3. Applying `liftRowStride 4 2 f4_2 ++ f4_2` SUCCEEDS and sorts all `1024` wires. -/
theorem radix4_failure_witness :
    InQ 32 256 9 6 6 1 ∧
    (proj 4 0 9 = 3 ∧ proj 4 0 6 = 2 ∧ proj 4 0 1 = 1) ∧
    (proj 4 1 9 = 2 ∧ proj 4 1 6 = 2 ∧ proj 4 1 1 = 0) ∧
    (applyPNet 4 256 f4_4 radix4WitnessVec 21 = true ∧
     applyPNet 4 256 f4_4 radix4WitnessVec 22 = false) ∧
    (∀ w, w < 1024 → applyPNet 4 256 (liftRowStride 4 2 f4_2 ++ f4_2) radix4WitnessVec w = decide (22 ≤ w)) := by
  have hhi : ∀ w, 40 ≤ w → radix4WitnessVec w = true := fun w hw => by
    unfold radix4WitnessVec; dsimp only; split <;> (try split) <;> (try split) <;> (try split) <;> simp <;> omega
  have hYCE : ∀ cs u, YoungCornerSort.applyCEs cs u = PeriodicMerge.applyCEs cs u := by
    intro cs; induction cs with | nil => intro _; rfl | cons g rest ih => intro u; exact ih _
  have hband_f4 : bandFilter 0 40 (instantiate 4 256 f4_4) = instantiate 4 10 f4_4 := by decide +kernel
  have hband_b2 : bandFilter 0 40 (instantiate 4 256 (liftRowStride 4 2 f4_2 ++ f4_2)) =
      instantiate 4 10 (liftRowStride 4 2 f4_2 ++ f4_2) := by decide +kernel
  have hfail : applyPNet 4 256 f4_4 radix4WitnessVec = applyPNet 4 10 f4_4 radix4WitnessVec := by
    unfold applyPNet; rw [← hYCE, ← hYCE, applyCEs_bandFilter 0 40 _ (fun g hg => (instantiate_valid_gates 4 256 f4_4 f4_4_wf g hg).1)
      radix4WitnessVec (fun _ h => by omega) hhi, hband_f4]
  have hsuc : applyPNet 4 256 (liftRowStride 4 2 f4_2 ++ f4_2) radix4WitnessVec =
      applyPNet 4 10 (liftRowStride 4 2 f4_2 ++ f4_2) radix4WitnessVec := by
    have hwf' : ∀ gt ∈ liftRowStride 4 2 f4_2 ++ f4_2, gt.WellFormed 4 := fun gt hgt => by
      rcases List.mem_append.mp hgt with h1 | h2
      · exact liftRowStride_wf 4 2 (by omega) f4_2 f4_2_wf gt h1
      · exact f4_2_wf gt h2
    unfold applyPNet; rw [← hYCE, ← hYCE, applyCEs_bandFilter 0 40 _ (fun g hg => (instantiate_valid_gates 4 256 _ hwf' g hg).1)
      radix4WitnessVec (fun _ h => by omega) hhi, hband_b2]
  refine ⟨by unfold InQ quadAbs tri; decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    by rw [hfail]; exact radix4_f4_4_inverts_21_22, fun w hw => ?_⟩
  rw [hsuc]
  by_cases hw40 : w < 40
  · have h := List.all_eq_true.mp radix4_b2_fold_sorts_10 w (List.mem_range.mpr hw40)
    exact beq_iff_eq.mp h
  · have hwf' : ∀ gt ∈ liftRowStride 4 2 f4_2 ++ f4_2, gt.WellFormed 4 := fun gt hgt => by
      rcases List.mem_append.mp hgt with h1 | h2
      · exact liftRowStride_wf 4 2 (by omega) f4_2 f4_2_wf gt h1
      · exact f4_2_wf gt h2
    have hunt : ∀ cs : List (Nat × Nat), (∀ g ∈ cs, g.1 < 40 ∧ g.2 < 40) → ∀ u,
        PeriodicMerge.applyCEs cs u w = u w := by
      intro cs hcs; induction cs with
      | nil => intro _; rfl
      | cons g rest ih =>
        intro u; have hg := hcs g (List.mem_cons_self ..)
        rw [show PeriodicMerge.applyCEs (g :: rest) u w = PeriodicMerge.applyCEs rest (PeriodicMerge.applyCE g.1 g.2 u) w from rfl,
            ih (fun q hq => hcs q (List.mem_cons_of_mem _ hq))]
        unfold PeriodicMerge.applyCE; simp [show w ≠ g.1 by omega, show w ≠ g.2 by omega]
    rw [show applyPNet 4 10 (liftRowStride 4 2 f4_2 ++ f4_2) radix4WitnessVec w = radix4WitnessVec w from
        hunt _ (fun g hg => ⟨Nat.lt_trans (instantiate_valid_gates 4 10 _ hwf' g hg).1 (instantiate_valid_gates 4 10 _ hwf' g hg).2,
                             (instantiate_valid_gates 4 10 _ hwf' g hg).2⟩) _, hhi w (by omega)]
    simp [show 22 ≤ w by omega]

end CornerLift
