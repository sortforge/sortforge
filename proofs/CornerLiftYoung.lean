module

/-
  CornerLiftYoung.lean — Complete unconditional recursive `2^r × 2^r` Young-diagram
  merger `cornerLiftYoung r` (`r ≥ 3`) via `CornerLift` scale transfer (`Theorem 3`),
  `splice_sorts_inQ` / `splice_nearSorted_exc`, and `PeriodicMerge.youngQuarterSplit_parityCorner`.
-/

public import CornerLiftBand
public import CornerLiftJoin
public import GridSort
public import LeafYoung
public import PeriodicMerge

@[expose] public section

namespace CornerLiftYoung

open CornerLift CornerLiftCert GridSort LeafYoung NetAlgebra PeriodicMerge TerminalCapsLeavesCert YoungCornerSort

/-! ### 1. General Power-of-Two Radix-4 Periodic Merger `f4Pow2 k` (`d = 2^k`) -/

def f4Pow2 (k : Nat) : List PGate :=
  if k % 2 = 0 then promotedF4Pow4 (k / 2) else promotedF4Odd (k / 2)

theorem f4Pow2_length (k : Nat) : (f4Pow2 k).length = 4 * k := by
  unfold f4Pow2; split
  · next h => rw [promotedF4Pow4_length]; omega
  · next h => unfold promotedF4Odd; rw [List.length_append, liftRowStride_length, promotedF4Pow4_length]; simp [f4_2]; omega

theorem f4Pow2_wf (k : Nat) : ∀ gt ∈ f4Pow2 k, gt.WellFormed 4 := by
  unfold f4Pow2; split
  · exact promotedF4Pow4_wf (k / 2)
  · intro gt hgt; unfold promotedF4Odd at hgt; rcases List.mem_append.mp hgt with h1 | h2
    · exact liftRowStride_wf 4 2 (by omega) _ (promotedF4Pow4_wf (k / 2)) gt h1
    · exact f4_2_wf gt h2

theorem f4Pow2_valid (k : Nat) : ValidPeriodic 4 (2 ^ k) (f4Pow2 k) := by
  unfold f4Pow2; split
  · next h =>
    have hpow : 4 ^ (k / 2) = 2 ^ k := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, show 2 * (k / 2) = k by omega]
    rw [← hpow]; exact promotedF4Pow4_valid (k / 2)
  · next h =>
    have hpow : 4 ^ (k / 2) * 2 = 2 ^ k := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_succ]; congr 1; omega
    rw [← hpow]; exact promotedF4Odd_valid (k / 2)

theorem f4Pow2_sigma (k : Nat) :
    3 * sigma 4 (f4Pow2 k) + (if k % 2 = 0 then 11 else 13) = 11 * 2 ^ k := by
  unfold f4Pow2; split
  · next h =>
    have hpow : 4 ^ (k / 2) = 2 ^ k := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, show 2 * (k / 2) = k by omega]
    have hs := promotedF4Pow4_sigma (k / 2); rw [hpow] at hs
    have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
    omega
  · next h =>
    have hpow : 2 * 4 ^ (k / 2) = 2 ^ k := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    have hs := promotedF4Odd_sigma (k / 2)
    have hpos : 1 ≤ 4 ^ (k / 2) := Nat.pow_pos (by omega)
    omega

private theorem delta_le_sigma (g : Nat) (net : List PGate) : ∀ gt ∈ net, gt.delta g ≤ sigma g net := by
  induction net with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro gt hgt; simp only [sigma]
    rcases List.mem_cons.mp hgt with rfl | hr
    · omega
    · have := ih gt hr; omega

/-! ### 2. Quarter-Split Bridge from `IsYoung (2^(r+1)) (2^(r+1)) (cell (r+1))` to `InQ` -/

private theorem countZeros_cell_eq_2D (r : Nat) (hr : 3 ≤ r) (v : Nat → Bool) :
    countZeros (4 ^ r) v = countZeros2D (2 ^ r) (2 ^ r) (fun i j => v (cell r i j)) := by
  have hsq : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← Nat.mul_pow]
  have hbij := cell_gridBijection r hr
  have h1 := countZeros_grid_eq_sumRows (2 ^ r) (2 ^ r) (cell r) hbij v
  rw [hsq] at h1; exact h1

theorem young_cell_quarter_inQ (r : Nat) (hr : 3 ≤ r) (v : Nat → Bool)
    (hv : IsYoung (2 ^ (r + 1)) (2 ^ (r + 1)) (cell (r + 1)) v) :
    (∀ q, q < 4 → IsYoung (2 ^ r) (2 ^ r) (cell r) (fun a => v (4 * a + q))) ∧
    InQ (2 ^ r) (4 ^ r)
      (countZeros (4 ^ r) (fun a => v (4 * a)))
      (countZeros (4 ^ r) (fun a => v (4 * a + 1)))
      (countZeros (4 ^ r) (fun a => v (4 * a + 2)))
      (countZeros (4 ^ r) (fun a => v (4 * a + 3))) := by
  have h2p : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hcell_step : ∀ i j, cell (r + 1) i j = 4 * cell r (i / 2) (j / 2) + 2 * (j % 2) + i % 2 := fun i j => by
    match r, hr with | m + 3, _ => rfl
  let M : Nat → Nat → Bool := fun i j => v (cell (r + 1) i j)
  have hYM : IsYoungDiagram (2 * 2 ^ r) (2 * 2 ^ r) M := by
    intro r1 r2 c1 c2 hr12 hr2 hc12 hc2 h1
    have hrow := hv.1 r1 c1 c2 (by rw [h2p]; omega) hc12 (by rw [h2p]; omega) h1
    exact hv.2 r1 r2 c2 hr12 (by rw [h2p]; omega) (by rw [h2p]; omega) hrow
  have hqM : ∀ ro co, ro < 2 → co < 2 → ∀ i j, M (2 * i + ro) (2 * j + co) = v (4 * cell r i j + (2 * co + ro)) := fun ro co hro hco i j => by
    dsimp only [M]; rw [hcell_step, show (2 * i + ro) / 2 = i by omega, show (2 * j + co) / 2 = j by omega,
      show (2 * i + ro) % 2 = ro by omega, show (2 * j + co) % 2 = co by omega]; congr 1; omega
  have hcz : ∀ ro co, ro < 2 → co < 2 →
      countZeros (4 ^ r) (fun a => v (4 * a + (2 * co + ro))) = countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + ro) (2 * j + co)) := by
    intro ro co hro hco; rw [countZeros_cell_eq_2D r hr]
    unfold countZeros2D countZeros1D
    exact sumRange_congr fun i _ => sumRange_congr fun j _ => by simp [hqM ro co hro hco i j]
  have hsk := youngQuarterSplit_skew (2 ^ r) (2 ^ r) M hYM
  have hpc := youngQuarterSplit_parityCorner (2 ^ r) (2 ^ r) M hYM
  have hcz0 := hcz 0 0 (by omega) (by omega); simp only [Nat.add_zero, Nat.mul_zero] at hcz0
  have hcz1 := hcz 1 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hcz1
  have hcz2 := hcz 0 1 (by omega) (by omega); simp only [Nat.mul_one, Nat.add_zero] at hcz2
  have hcz3 := hcz 1 1 (by omega) (by omega)
  refine ⟨fun q hq => ?_, ?_⟩
  · have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have hsub : ∀ ro co, ro < 2 → co < 2 → IsYoung (2 ^ r) (2 ^ r) (cell r) (fun a => v (4 * a + (2 * co + ro))) := fun ro co hro hco =>
      ⟨fun i j1 j2 hi h12 h2 h => by
        dsimp only at h ⊢; rw [← hqM ro co hro hco i j1] at h; rw [← hqM ro co hro hco i j2]
        exact hYM _ _ _ _ (Nat.le_refl _) (by omega) (by omega) (by omega) h,
       fun i1 i2 j h12 h2 hj h => by
        dsimp only at h ⊢; rw [← hqM ro co hro hco i1 j] at h; rw [← hqM ro co hro hco i2 j]
        exact hYM _ _ _ _ (by omega) (by omega) (Nat.le_refl _) (by omega) h⟩
    rcases hq4 with rfl | rfl | rfl | rfl
    · simpa using hsub 0 0 (by omega) (by omega)
    · simpa using hsub 1 0 (by omega) (by omega)
    · simpa using hsub 0 1 (by omega) (by omega)
    · simpa using hsub 1 1 (by omega) (by omega)
  · rw [hcz0, hcz1, hcz2, hcz3]
    have hsq : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← Nat.mul_pow]
    have hle : countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j)) ≤ 4 ^ r := by
      rw [← hsq]; exact countZeros2D_le (2 ^ r) (2 ^ r) _
    have hqa : quadAbs (countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j)))
        (countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j)))
        (countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j + 1)))
        (countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j + 1))) =
        (if countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j)) +
            countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j + 1)) ≥
            countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j + 1)) +
            countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j))
         then countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j)) +
              countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j + 1)) -
              (countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j + 1)) +
               countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j)))
         else countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j + 1)) +
              countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j)) -
              (countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i) (2 * j)) +
               countZeros2D (2 ^ r) (2 ^ r) (fun i j => M (2 * i + 1) (2 * j + 1)))) := by
      unfold quadAbs; split <;> split <;> omega
    refine ⟨by omega, by omega, by omega, by omega, hle, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · unfold tri; rw [hqa]; dsimp only at hpc; omega
    · unfold tri; rw [hqa]; dsimp only at hpc; rw [hsq] at hpc; omega

/-! ### 3. Recursive `CornerLift` Young Merger `cornerLiftYoung r` (`r ≥ 3`) -/

def cornerLiftJoin (r : Nat) : List (Nat × Nat) :=
  if r ≤ 4 then splice 64
  else
    let s := 2 ^ (r - 4)
    let t := 2 ^ (r - 5)
    sliceNet s (splice (64 * s)) ++ instantiate 4 (4 ^ (r - 1)) (liftRowStride 4 t f4_2 ++ f4Pow2 (r - 5))

def cornerLiftYoung : Nat → List (Nat × Nat)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => y8Gates
  | r + 4 => mapCopies 4 (fun q a => 4 * a + q) (cornerLiftYoung (r + 3)) ++ cornerLiftJoin (r + 4)

theorem cornerLiftJoin_valid (r : Nat) (hr : 4 ≤ r) :
    ∀ g ∈ cornerLiftJoin r, g.1 < g.2 ∧ g.2 < 4 ^ r := by
  unfold cornerLiftJoin; split
  · next h4 =>
    have hr4 : r = 4 := by omega
    subst hr4; exact fun g hg => splice_valid 64 (Or.inl rfl) g hg
  · next h4 =>
    let s := 2 ^ (r - 4); let t := 2 ^ (r - 5)
    have hs2 : 2 ≤ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ r - 4)
    have h4r : 4 * (64 * s * s) = 4 ^ r := by
      have h1 : 4 ^ r = 256 * 4 ^ (r - 4) := by rw [show (256 : Nat) = 4 ^ 4 by decide, ← Nat.pow_add, show 4 + (r - 4) = r by omega]
      have h2 : s * s = 4 ^ (r - 4) := by dsimp [s]; rw [← Nat.mul_pow]
      rw [Nat.mul_assoc, h2, ← Nat.mul_assoc, show 4 * 64 = 256 by decide, h1]
    have h4r1 : 4 * 4 ^ (r - 1) = 4 ^ r := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    intro g hg; rcases List.mem_append.mp hg with h1 | h2
    · unfold sliceNet at h1; rcases List.mem_flatMap.mp h1 with ⟨i, hi, hm⟩
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have hi' := List.mem_range.mp hi
      have he' := splice_valid (64 * s) (Or.inr (by omega)) e he
      unfold sliceMap; dsimp only
      have hlt : e.1 / 4 < e.2 / 4 ∨ (e.1 / 4 = e.2 / 4 ∧ e.1 % 4 < e.2 % 4) := by omega
      have ha_lt : i + (e.2 / 4) * s < s * (64 * s) := by
        have : s * (e.2 / 4) + s ≤ s * (64 * s) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left s (by omega)
        rw [Nat.mul_comm (e.2 / 4) s]; omega
      refine ⟨?_, ?_⟩
      · rcases hlt with hdiv | ⟨hdiv, hmod⟩
        · have : s * (e.1 / 4) + s ≤ s * (e.2 / 4) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left s hdiv
          rw [Nat.mul_comm (e.1 / 4) s, Nat.mul_comm (e.2 / 4) s]; omega
        · rw [hdiv]; omega
      · rw [← h4r]; have : 4 * (i + (e.2 / 4) * s) + 4 ≤ 4 * (s * (64 * s)) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 ha_lt
        rw [Nat.mul_comm s (64 * s)] at this; dsimp only [s] at this ⊢; omega
    · rcases List.mem_flatMap.mp h2 with ⟨gt, hgt, hm⟩
      rw [instantiateOne_eq_map 4 (4 ^ (r - 1)) (by omega) gt] at hm
      rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      have ht_pos : 0 < t := Nat.pow_pos (by omega)
      have hwf : gt.WellFormed 4 := by
        rcases List.mem_append.mp hgt with ha | hb
        · exact liftRowStride_wf 4 t ht_pos f4_2 f4_2_wf gt ha
        · exact f4Pow2_wf (r - 5) gt hb
      have hlt := (gate_lt_rows_iff 4 (4 ^ (r - 1)) k (by omega) gt).mpr (by have := List.mem_range.mp hk; omega)
      unfold PGate.WellFormed at hwf; exact ⟨by omega, by rw [← h4r1]; exact hlt⟩

theorem cornerLiftYoung_sorts : ∀ r, 3 ≤ r → IsYoungMerger (2 ^ r) (2 ^ r) (cell r) (cornerLiftYoung r) := by
  intro r; induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    match k with
    | 0 | 1 => omega
    | 2 => exact y8_sorts_young.1
    | m + 3 =>
      have hih := ih (by omega)
      have hsq : 2 ^ (m + 4) * 2 ^ (m + 4) = 4 ^ (m + 4) := by rw [← Nat.mul_pow]
      have hsq1 : 2 ^ (m + 3) * 2 ^ (m + 3) = 4 ^ (m + 3) := by rw [← Nat.mul_pow]
      have h4r : 4 * 4 ^ (m + 3) = 4 ^ (m + 4) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      simp only [cornerLiftYoung]
      refine ⟨fun g hg => ?_, fun v hv => ?_⟩
      · rw [hsq]; rcases List.mem_append.mp hg with h1 | h2
        · unfold mapCopies relabelNet at h1; rcases List.mem_flatMap.mp h1 with ⟨q, hq, hm⟩
          rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
          have hq' := List.mem_range.mp hq; have he' := hih.1 e he; rw [hsq1] at he'; dsimp only; omega
        · exact cornerLiftJoin_valid (m + 4) (by omega) g h2
      · rw [hsq, YoungCornerSort.applyCEs_append]
        have hq := young_cell_quarter_inQ (m + 3) (by omega) v hv
        let A := countZeros (4 ^ (m + 3)) (fun a => v (4 * a))
        let B := countZeros (4 ^ (m + 3)) (fun a => v (4 * a + 1))
        let C := countZeros (4 ^ (m + 3)) (fun a => v (4 * a + 2))
        let D := countZeros (4 ^ (m + 3)) (fun a => v (4 * a + 3))
        have hmc := (applyCEs_mapCopies 4 (4 ^ (m + 3)) (fun q a => 4 * a + q)
          (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
          (cornerLiftYoung (m + 3)) (fun g hg => by have := hih.1 g hg; rw [hsq1] at this; exact ⟨by omega, this.2⟩) v).1
        have hafter : ∀ w, w < 4 ^ (m + 4) →
            YoungCornerSort.applyCEs (mapCopies 4 (fun q a => 4 * a + q) (cornerLiftYoung (m + 3))) v w = quadVec A B C D w := fun w hw => by
          have heq := hmc (w % 4) (w / 4) (by omega) (by omega)
          rw [show 4 * (w / 4) + w % 4 = w by omega] at heq; rw [heq]
          have hs := hih.2 _ (hq.1 (w % 4) (by omega))
          rw [hsq1] at hs
          rw [isSorted_iff_decide_countZeros (4 ^ (m + 3)) _ hs (w / 4) (by omega),
              countZeros_applyCEs (4 ^ (m + 3)) (cornerLiftYoung (m + 3))
                (fun g hg => by have := hih.1 g hg; rw [hsq1] at this; exact ⟨by omega, this.2⟩)]
          unfold quadVec ProfileInit
          have hmod : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
          rcases hmod with h0 | h0 | h0 | h0 <;> simp [h0, A, B, C, D]
        have hcongr := YoungCornerSort.applyCEs_congr (4 ^ (m + 4)) (cornerLiftJoin (m + 4)) _ _
          (fun g hg => ⟨Nat.lt_trans (cornerLiftJoin_valid (m + 4) (by omega) g hg).1 (cornerLiftJoin_valid (m + 4) (by omega) g hg).2,
                        (cornerLiftJoin_valid (m + 4) (by omega) g hg).2⟩) hafter
        have hsort_quad : IsSorted (4 ^ (m + 4)) (YoungCornerSort.applyCEs (cornerLiftJoin (m + 4)) (quadVec A B C D)) := by
          cases m with
          | zero =>
            unfold cornerLiftJoin; simp only [Nat.zero_add, Nat.le_refl, ↓reduceIte]
            have hs := splice_sorts_inQ 64 (Or.inl rfl) A B C D hq.2
            intro i j hij hj hi; rw [hs i (by omega)] at hi; rw [hs j (by omega)]; simp only [decide_eq_true_eq] at hi ⊢; omega
          | succ n =>
            unfold cornerLiftJoin; simp only [show ¬ (n + 1 + 4 ≤ 4) by omega, ↓reduceIte]
            let s := 2 ^ (n + 1); let t := 2 ^ n
            have hs_eq : s = 2 * t := by dsimp [s, t]; rw [Nat.pow_succ, Nat.mul_comm]
            have hL_eq : 2 * t * (64 * s) = 4 ^ (n + 4) := by
              have h1 : 4 ^ (n + 4) = 64 * 4 ^ (n + 1) := by rw [show (64 : Nat) = 4 ^ 3 by decide, ← Nat.pow_add, show 3 + (n + 1) = n + 4 by omega]
              have h2 : s * s = 4 ^ (n + 1) := by dsimp [s]; rw [← Nat.mul_pow]
              rw [← hs_eq, Nat.mul_left_comm, h2, h1]
            have hb_eq : 8 * (2 * t) = 2 ^ (n + 4) := by
              rw [← hs_eq]; dsimp [s]; rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (n + 1) = n + 4 by omega]
            have hQ' : InQ (8 * (2 * t)) (2 * t * (64 * s)) A B C D := by rw [hb_eq, hL_eq]; exact hq.2
            have hs2 : 2 ≤ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n + 1)
            have ht1 : 1 ≤ t := Nat.pow_pos (by omega)
            have hjoin := theorem3_full_join 8 (64 * s) t (by omega) ht1
              (splice (64 * s)) (splice_valid (64 * s) (Or.inr (by omega)))
              (splice_sorts_inQ (64 * s) (Or.inr (by omega)))
              (splice_nearSorted_exc (64 * s) (Or.inr (by omega)))
              (f4Pow2 n) (f4Pow2_wf n) (f4Pow2_valid n) A B C D hQ'
            have hlen_eq : 4 * (2 * t * (64 * s)) = 4 ^ (n + 1 + 4) := by rw [hL_eq, Nat.mul_comm, ← Nat.pow_succ]
            simp only [show n + 1 + 4 - 4 = n + 1 by omega, show n + 1 + 4 - 1 = n + 4 by omega, show n + 1 + 4 - 5 = n by omega]
            rw [← hL_eq]
            change IsSorted (4 ^ (n + 1 + 4)) (YoungCornerSort.applyCEs
              (sliceNet s (splice (64 * s)) ++ instantiate 4 (2 * t * (64 * s)) (liftRowStride 4 t f4_2 ++ f4Pow2 n))
              (quadVec A B C D))
            rw [hs_eq] at hL_eq hlen_eq hjoin ⊢; dsimp only at hjoin
            intro i j hij hj hi
            rw [hjoin i (by omega)] at hi; rw [hjoin j (by omega)]
            simp only [decide_eq_true_eq] at hi ⊢; omega
        intro i j hij hj hi; rw [hcongr i (by omega)] at hi; rw [hcongr j hj]; exact hsort_quad i j hij hj hi

theorem cornerLiftYoung_length_base :
    (cornerLiftYoung 3).length = 221 ∧ (cornerLiftYoung 4).length = 1719 := by
  refine ⟨y8_sorts_young.2, ?_⟩
  change (mapCopies 4 (fun q a => 4 * a + q) y8Gates ++ splice 64).length = 1719
  rw [List.length_append, GridSort.mapCopies_length, y8_sorts_young.2, splice_length 64 (Or.inl rfl)]

theorem cornerLiftYoung_length_step (m : Nat) :
    (cornerLiftYoung (m + 5)).length + (61 * 2 ^ (m + 1) + 3 * 2 ^ m + sigma 4 (f4Pow2 m)) =
      4 * (cornerLiftYoung (m + 4)).length + (4 * (m + 5) - 2) * 4 ^ (m + 4) := by
  have hstep_def : cornerLiftYoung (m + 5) =
      mapCopies 4 (fun q a => 4 * a + q) (cornerLiftYoung (m + 4)) ++ cornerLiftJoin (m + 5) := rfl
  have hnot : ¬ (m + 5 ≤ 4) := by omega
  rw [hstep_def, List.length_append, GridSort.mapCopies_length]
  unfold cornerLiftJoin; simp only [hnot, ↓reduceIte,
    show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 5 - 1 = m + 4 by omega, List.length_append]
  let s := 2 ^ (m + 1); let t := 2 ^ m
  have hs2 : 2 ≤ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1)
  have hslice_len : (sliceNet s (splice (64 * s))).length = s * (14 * (64 * s) - 61) := by
    unfold sliceNet; rw [GridSort.mapCopies_length, splice_length (64 * s) (Or.inr (by omega))]
  have hinst_del : ∀ gt ∈ liftRowStride 4 t f4_2 ++ f4Pow2 m, gt.delta 4 ≤ 4 ^ (m + 4) := by
    intro gt hgt
    have hsig : sigma 4 (liftRowStride 4 t f4_2 ++ f4Pow2 m) = 3 * t + sigma 4 (f4Pow2 m) := by
      rw [rowStrideCompose_sigma 4 t (by omega) (by omega) f4_2 (f4Pow2 m) f4_2_wf, f4_2_sigma, Nat.mul_comm t 3]
    have hle := delta_le_sigma 4 _ gt hgt
    have hfs := f4Pow2_sigma m
    have h4big : 4 ^ (m + 4) = 256 * 4 ^ m := by rw [show (256 : Nat) = 4 ^ 4 by decide, ← Nat.pow_add, Nat.add_comm]
    have h2le : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
    omega
  have hinst := instantiate_length 4 (4 ^ (m + 4)) (by omega) (liftRowStride 4 t f4_2 ++ f4Pow2 m) hinst_del
  rw [rowStrideCompose_sigma 4 t (by omega) (by omega) f4_2 (f4Pow2 m) f4_2_wf, f4_2_sigma, Nat.mul_comm t 3,
      List.length_append, liftRowStride_length, f4Pow2_length] at hinst
  have hf42_len : f4_2.length = 4 := rfl
  rw [hf42_len] at hinst
  have h64ss : s * (64 * s) = 4 ^ (m + 4) := by
    have h1 : 4 ^ (m + 4) = 64 * 4 ^ (m + 1) := by rw [show (64 : Nat) = 4 ^ 3 by decide, ← Nat.pow_add, show 3 + (m + 1) = m + 4 by omega]
    have h2 : s * s = 4 ^ (m + 1) := by dsimp [s]; rw [← Nat.mul_pow]
    rw [h1, ← h2, Nat.mul_left_comm]
  have hmul_sub : s * (14 * (64 * s) - 61) + 61 * s = 14 * 4 ^ (m + 4) := by
    rw [Nat.mul_sub_left_distrib, show s * (14 * (64 * s)) = 14 * (s * (64 * s)) by rw [Nat.mul_left_comm], h64ss]
    have : 61 * s ≤ 14 * 4 ^ (m + 4) := by
      have : s * 61 ≤ s * (14 * (64 * s)) := Nat.mul_le_mul_left s (by omega)
      rw [Nat.mul_comm s 61] at this; rw [show s * (14 * (64 * s)) = 14 * (s * (64 * s)) by rw [Nat.mul_left_comm], h64ss] at this; exact this
    rw [Nat.mul_comm s 61]; omega
  have hcomb : (4 * (m + 5) - 2) * 4 ^ (m + 4) = 14 * 4 ^ (m + 4) + (4 + 4 * m) * 4 ^ (m + 4) := by
    rw [← Nat.add_mul]; congr 1; omega
  dsimp only [s, t] at hslice_len hinst hmul_sub
  rw [hslice_len, hcomb]; omega

end CornerLiftYoung
