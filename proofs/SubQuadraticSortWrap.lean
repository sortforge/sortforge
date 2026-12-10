module

public import SubQuadraticSortBase

/-!
# SubQuadraticSortWrap: Residual-Drop Primitives, Curve Soundness, & `SpecCert` (`RamEvS` / `MorgX`) `AttRec_2`

Pure core Lean 4.35.0 (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`,
standard axioms only):
1. Universal comparator-network prefix monotonicity, right-all-`true` invariance, exact sorting-net
   left-ones identity, and the 1-Lipschitz residual-drop lemma (`residual_drop_bound`,
   `scaled_residual_drop_bound`).
2. Algebraic two-step contraction helpers (`contraction_combine`, `attrec2_contraction_step`).
3. Monotonicity & operational soundness of `lookupHalfSym`, `lookupCurve1S`, and simultaneous
   multi-bound Chernoff-Pinsker halver existence (`exists_balanced_ch_curve_halver`,
   `exists_asym_1s_curve_halver`).
4. Soundness of `verifySpecMonoRow`, `lkSpec2D`, `verifySpecStepRow`, and full `SpecCert`
   `AttRec_2` + `ec2` existence (`exists_spec_ec2`) for `RamEvS` & `MorgX`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SubQuadraticSortWrap

open HalverCore AlgebraicHalvers SubQuadraticSortCert SubQuadraticSortBase

/-! ### Section 0: Shared Primitive Arithmetic & Boolean Unfolding Helpers -/

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

theorem beq_eq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h heq; subst heq; rw [Nat.beq_refl] at h; cases h
  · intro h; cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_eq_false {a b : Nat} : Nat.ble a b = false ↔ ¬ a ≤ b := by
  constructor
  · intro h hle; rw [Nat.ble_eq.mpr hle] at h; cases h
  · intro h; cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h

theorem blt_eq_false {a b : Nat} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_cases hlt : a < b; rw [Nat.blt_eq.mpr hlt] at h; cases h; omega
  · intro h; cases hb : Nat.blt a b; rfl; have := Nat.blt_eq.mp hb; omega

/-! ### Section 1: Universal Comparator-Network Primitives & Residual-Drop Lemma -/

theorem countOnesRange_applyCE_le_prefix {off len k a b : Nat}
    (_hk : k ≤ len) (ha : off ≤ a) (hab : a < b) (_hb : b < off + len) (v : Nat → Bool) :
    countOnesRange off k (applyCE a b v) ≤ countOnesRange off k v := by
  by_cases hbk : b < off + k
  · have := countOnesRange_applyCE_inside (lo := off) (len := k) (a := a) (b := b)
      ⟨ha, by omega⟩ ⟨by omega, hbk⟩ v
    omega
  · by_cases hak : a < off + k
    · unfold countOnesRange
      apply sumFin_le
      intro i hi
      by_cases hia : off + i = a
      · rw [hia]; unfold applyCE; simp; cases v a <;> cases v b <;> simp
      · have hib : off + i ≠ b := by omega
        unfold applyCE; simp [hia, hib]
    · have heq : countOnesRange off k (applyCE a b v) = countOnesRange off k v := by
        apply countOnesRange_congr
        intro i hi
        unfold applyCE
        have h1 : off + i ≠ a := by omega
        have h2 : off + i ≠ b := by omega
        simp [h1, h2]
      omega

theorem countOnesRange_applyCEs_le_prefix {off len k : Nat} {net : List (Nat × Nat)}
    (hk : k ≤ len)
    (hstd : ∀ g ∈ net, off ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < off + len)
    (v : Nat → Bool) :
    countOnesRange off k (applyCEs net v) ≤ countOnesRange off k v := by
  induction net generalizing v with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    have hg := hstd g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, off ≤ g'.1 ∧ g'.1 < g'.2 ∧ g'.2 < off + len :=
      fun g' hg' => hstd g' (List.mem_cons_of_mem _ hg')
    exact Nat.le_trans (ih hrest _) (countOnesRange_applyCE_le_prefix hk hg.1 hg.2.1 hg.2.2 v)

theorem countOnesRange_applyCEs_right_all_true {nL nR : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < nL + nR) (v : Nat → Bool)
    (hR : ∀ w, nL ≤ w → w < nL + nR → v w = true) :
    countOnesRange 0 nL (applyCEs net v) = countOnesRange 0 nL v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have hg := hstd g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, g'.1 < g'.2 ∧ g'.2 < nL + nR :=
      fun g' hg' => hstd g' (List.mem_cons_of_mem _ hg')
    have hR' : ∀ w, nL ≤ w → w < nL + nR → applyCE g.1 g.2 v w = true := by
      intro w hw1 hw2
      unfold applyCE
      by_cases h1 : w = g.1
      · rw [h1]; simp [hR g.1 (by omega) (by omega), hR g.2 (by omega) hg.2]
      · by_cases h2 : w = g.2
        · subst h2; have hne : g.2 ≠ g.1 := by omega
          simp [hne, hR g.2 hw1 hw2]
        · simp [h1, h2, hR w hw1 hw2]
    rw [applyCEs, ih hrest (applyCE g.1 g.2 v) hR']
    by_cases hgb : g.2 < nL
    · exact countOnesRange_applyCE_inside (lo := 0) (len := nL) (a := g.1) (b := g.2)
        ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ v
    · apply countOnesRange_congr
      intro i hi
      have hvb : v g.2 = true := hR g.2 (by omega) hg.2
      unfold applyCE
      simp only [Nat.zero_add]
      by_cases h1 : i = g.1
      · simp [h1, hvb]
      · have h2 : i ≠ g.2 := by omega
        simp [h1, h2]

theorem exists_drop_ones_range (v : Nat → Bool) (off len d : Nat)
    (hd : d ≤ countOnesRange off len v) :
    ∃ u : Nat → Bool,
      (∀ w, w < off ∨ off + len ≤ w → u w = v w) ∧
      (∀ w, u w = true → v w = true) ∧
      countOnesRange off len u = countOnesRange off len v - d := by
  induction len generalizing d with
  | zero =>
    have hd0 : d = 0 := by simp [countOnesRange, sumFin] at hd; omega
    subst hd0
    exact ⟨v, fun _ _ => rfl, fun _ h => h, rfl⟩
  | succ l ih =>
    have hsp : countOnesRange off (l + 1) v = countOnesRange off l v + (if v (off + l) then 1 else 0) := by
      simp [countOnesRange, sumFin]
    by_cases hlast : v (off + l) = true ∧ 0 < d
    · rcases ih (d - 1) (by rw [hsp, hlast.1] at hd; simp at hd; omega) with ⟨u0, hout, hmono, hcnt⟩
      let u : Nat → Bool := fun w => if w = off + l then false else u0 w
      refine ⟨u, ?_, ?_, ?_⟩
      · intro w hw
        have hne : w ≠ off + l := by omega
        simp only [u, hne, ↓reduceIte]
        exact hout w (by omega)
      · intro w hw
        by_cases hwl : w = off + l
        · simp [u, hwl] at hw
        · simp only [u, hwl, ↓reduceIte] at hw
          exact hmono w hw
      · have hsp_u : countOnesRange off (l + 1) u = countOnesRange off l u + (if u (off + l) then 1 else 0) := by
          simp [countOnesRange, sumFin]
        have hcongr : countOnesRange off l u = countOnesRange off l u0 := by
          apply countOnesRange_congr; intro i hi
          have hne : off + i ≠ off + l := by omega
          simp only [u, hne, ↓reduceIte]
        rw [hsp_u, hcongr, hcnt, hsp, hlast.1]
        simp [u]
        omega
    · have hd_le : d ≤ countOnesRange off l v := by
        cases hv : v (off + l)
        · rw [hsp, hv] at hd; simp at hd; omega
        · have hd0 : d = 0 := by
            by_cases h0 : 0 < d
            · exact absurd ⟨hv, h0⟩ hlast
            · omega
          omega
      rcases ih d hd_le with ⟨u0, hout, hmono, hcnt⟩
      refine ⟨u0, fun w hw => hout w (by omega), hmono, ?_⟩
      have hsp_u : countOnesRange off (l + 1) u0 = countOnesRange off l u0 + (if u0 (off + l) then 1 else 0) := by
        simp [countOnesRange, sumFin]
      have hlast_eq : u0 (off + l) = v (off + l) := hout (off + l) (Or.inr (Nat.le_refl _))
      rw [hsp_u, hlast_eq, hcnt, hsp]
      omega

theorem net_one_lipschitz_interval {off len s l : Nat} {net : List (Nat × Nat)}
    (hrng : ∀ g ∈ net, off ≤ g.1 ∧ g.1 < off + len ∧ off ≤ g.2 ∧ g.2 < off + len)
    (hs1 : off ≤ s) (hs2 : s + l ≤ off + len)
    {u v : Nat → Bool} (huv : ∀ i, off ≤ i → i < off + len → u i = true → v i = true) :
    countOnesRange s l (applyCEs net v) ≤
      countOnesRange s l (applyCEs net u) +
        (countOnesRange off len v - countOnesRange off len u) := by
  let net0 := net.map fun g => (g.1 - off, g.2 - off)
  have hnet_eq : net = shiftNet off net0 := by
    dsimp only [net0, shiftNet]
    rw [List.map_map]
    symm
    have hcongr : List.map ((fun g => (g.1 + off, g.2 + off)) ∘ fun g => (g.1 - off, g.2 - off)) net = List.map id net := by
      apply List.map_congr_left
      intro g hg
      have h := hrng g hg
      exact Prod.ext (by dsimp only [Function.comp_apply, id_eq]; omega) (by dsimp only [Function.comp_apply, id_eq]; omega)
    rw [hcongr, List.map_id]
  have hrng0 : InRange len net0 := by
    intro g hg
    simp only [net0, List.mem_map] at hg
    rcases hg with ⟨g', hg', rfl⟩
    have h := hrng g' hg'
    exact ⟨by omega, by omega⟩
  have hlip := net_one_lipschitz_range (n := len) (start := s - off) (len := l)
    hrng0 (by omega) (u := fun i => u (off + i)) (v := fun i => v (off + i))
    (fun i hi h => huv (off + i) (by omega) (by omega) h)
  have hshift_eq : ∀ (f : Nat → Bool) (a b : Nat),
      countOnesRange a b (applyCEs net0 (fun i => f (off + i))) =
      countOnesRange (off + a) b (applyCEs net f) := by
    intro f a b
    rw [hnet_eq]
    apply sumFin_congr
    intro i _
    have h1 := applyCEs_shift off net0 f (a + i)
    have hfn : (fun j => f (j + off)) = (fun j => f (off + j)) := funext fun j => by rw [Nat.add_comm]
    rw [hfn] at h1
    rw [show off + a + i = a + i + off by omega, h1]
  have hshift_raw : ∀ (f : Nat → Bool),
      countOnesRange 0 len (fun i => f (off + i)) = countOnesRange off len f := by
    intro f; apply sumFin_congr; intro i _; simp
  rw [hshift_eq v (s - off) l, hshift_eq u (s - off) l,
      show off + (s - off) = s by omega, hshift_raw v, hshift_raw u] at hlip
  exact hlip

theorem residual_drop_bound {off lenA lenB : Nat} {net : List (Nat × Nat)}
    (hrng : ∀ g ∈ net, off ≤ g.1 ∧ g.1 < off + (lenA + lenB) ∧ off ≤ g.2 ∧ g.2 < off + (lenA + lenB))
    (v : Nat → Bool) {a1 A1 A T F : Nat}
    (ha1 : a1 ≤ A1)
    (hA : a1 + countOnesRange off lenA v ≤ A)
    (hT : a1 + countOnesRange off (lenA + lenB) v ≤ T)
    (hF : ∀ u : Nat → Bool,
      countOnesRange off lenA u ≤ A - A1 →
      countOnesRange off (lenA + lenB) u ≤ T - A1 →
      countOnesRange off lenA (applyCEs net u) ≤ F) :
    a1 + countOnesRange off lenA (applyCEs net v) ≤ A1 + F := by
  let E := A1 - a1
  let cA := countOnesRange off lenA v
  let cB := countOnesRange (off + lenA) lenB v
  have hsp_v : countOnesRange off (lenA + lenB) v = cA + cB := countOnesRange_add off lenA lenB v
  let dA := min cA E
  let dB := min cB (E - dA)
  rcases exists_drop_ones_range v off lenA dA (Nat.min_le_left ..) with ⟨u1, hu1_out, hu1_mono, hu1_cnt⟩
  have hcB_u1 : countOnesRange (off + lenA) lenB u1 = cB := by
    apply countOnesRange_congr; intro i _; exact hu1_out (off + lenA + i) (Or.inr (by omega))
  rcases exists_drop_ones_range u1 (off + lenA) lenB dB (by rw [hcB_u1]; exact Nat.min_le_left ..) with
    ⟨u2, hu2_out, hu2_mono, hu2_cnt⟩
  have hu2_A : countOnesRange off lenA u2 = cA - dA := by
    rw [← hu1_cnt]
    apply countOnesRange_congr; intro i hi; exact hu2_out (off + i) (Or.inl (by omega))
  have hu2_B : countOnesRange (off + lenA) lenB u2 = cB - dB := by
    rw [hu2_cnt, hcB_u1]
  have hu2_tot : countOnesRange off (lenA + lenB) u2 = (cA - dA) + (cB - dB) := by
    rw [countOnesRange_add, hu2_A, hu2_B]
  have hu2_le_A : countOnesRange off lenA u2 ≤ A - A1 := by
    rw [hu2_A]; dsimp only [dA, E]; omega
  have hu2_le_T : countOnesRange off (lenA + lenB) u2 ≤ T - A1 := by
    rw [hu2_tot]; rw [hsp_v] at hT; dsimp only [dB, dA, E]; omega
  have hlip := net_one_lipschitz_interval (off := off) (len := lenA + lenB) (s := off) (l := lenA)
    hrng (Nat.le_refl off) (by omega)
    (fun i _ _ h => hu1_mono i (hu2_mono i h))
  have hFu2 := hF u2 hu2_le_A hu2_le_T
  rw [hsp_v, hu2_tot] at hlip
  have hdiff : cA + cB - (cA - dA + (cB - dB)) ≤ E := by
    dsimp only [dB, dA, E]; omega
  omega

theorem scaled_residual_drop_bound {off lenA lenB m : Nat} {net : List (Nat × Nat)}
    (hSCm : SC ∣ m)
    (hrng : ∀ g ∈ net, off ≤ g.1 ∧ g.1 < off + (lenA + lenB) ∧ off ≤ g.2 ∧ g.2 < off + (lenA + lenB))
    (v : Nat → Bool) {a1 A1 A T F : Nat}
    (ha1 : a1 * SC ≤ A1 * m)
    (hA : (a1 + countOnesRange off lenA v) * SC ≤ A * m)
    (hT : (a1 + countOnesRange off (lenA + lenB) v) * SC ≤ T * m)
    (hF : ∀ u : Nat → Bool,
      countOnesRange off lenA u * SC ≤ (A - A1) * m →
      countOnesRange off (lenA + lenB) u * SC ≤ (T - A1) * m →
      countOnesRange off lenA (applyCEs net u) * SC ≤ F * m) :
    (a1 + countOnesRange off lenA (applyCEs net v)) * SC ≤ (A1 + F) * m := by
  have hSC_pos : 0 < SC := by decide
  rcases hSCm with ⟨q, hq⟩
  subst hq
  have hcancel : ∀ x y : Nat, x * SC ≤ y * (SC * q) ↔ x ≤ y * q := by
    intro x y
    rw [show y * (SC * q) = (y * q) * SC by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h hSC_pos, fun h => Nat.mul_le_mul_right SC h⟩
  rw [hcancel] at ha1 hA hT ⊢
  have hres := residual_drop_bound hrng v ha1 hA hT (F := F * q) (by
    intro u huA huT
    have huA' : countOnesRange off lenA u * SC ≤ (A - A1) * (SC * q) := by
      rw [hcancel, Nat.sub_mul]; exact huA
    have huT' : countOnesRange off (lenA + lenB) u * SC ≤ (T - A1) * (SC * q) := by
      rw [hcancel, Nat.sub_mul]; exact huT
    exact (hcancel _ _).mp (hF u huA' huT'))
  rwa [Nat.add_mul]

theorem sortingNet_ones_left {nL nR : Nat} {net : List (Nat × Nat)}
    (hs : IsSortingNet (nL + nR) net) (v : Nat → Bool) :
    countOnesRange 0 nL (applyCEs net v) = countOnesRange 0 (nL + nR) v - nR := by
  have hrng : InRange (nL + nR) net :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  let y := applyCEs net v
  have hsort : IsSorted (nL + nR) y := hs.2 v
  have htot : countOnesRange 0 (nL + nR) y = countOnesRange 0 (nL + nR) v :=
    countOnesRange_applyCEs hrng v
  have hsp : countOnesRange 0 (nL + nR) y = countOnesRange 0 nL y + countOnesRange nL nR y := by
    simpa using countOnesRange_add 0 nL nR y
  have hleR : countOnesRange nL nR y ≤ nR := countOnesRange_le nL nR y
  by_cases h0 : countOnesRange 0 nL y = 0
  · dsimp only [y] at h0 htot hsp hleR ⊢; omega
  · have hex : ∃ i, i < nL ∧ y i = true := by
      apply Classical.byContradiction; intro hno
      have hall : countOnesRange 0 nL y = 0 := by
        unfold countOnesRange
        rw [sumFin_congr (g := fun _ => 0) fun i hi => by
          have : y (0 + i) = false := by
            cases hy : y (0 + i)
            · rfl
            · exact absurd ⟨i, hi, by simpa using hy⟩ hno
          simp only [this, Bool.false_eq_true, ↓reduceIte], sumFin_zero]
      exact h0 hall
    rcases hex with ⟨i, hi, hyi⟩
    have hRfull : countOnesRange nL nR y = nR := by
      unfold countOnesRange
      rw [sumFin_congr (g := fun _ => 1) fun j hj => by
        have htrue : y (nL + j) = true := hsort i (nL + j) (by omega) (by omega) hyi
        simp only [htrue, ↓reduceIte], sumFin_const, Nat.mul_one]
    dsimp only [y] at htot hsp hRfull ⊢; omega

/-! ### Section 2: Algebraic Two-Step Contraction Helpers -/

theorem muSC_le_left {a b : Nat} (hb : b ≤ SC) : muSC a b ≤ a := by
  rw [muSC_le_iff, Nat.mul_comm SC a]
  exact Nat.mul_le_mul_left a hb

theorem contraction_combine {P dx a0 a1 a2out : Nat}
    (hP : P ≤ SC) (hdx : dx ≤ SC) (ha1_le : a1 ≤ a0)
    (ha1 : a1 * SC ≤ P * a0) (ha2 : a2out * SC ≤ dx * (a0 - a1)) :
    (a1 + a2out) * SC ≤ (P + muSC (SC - P) dx) * a0 := by
  have hSC_pos : 0 < SC := by decide
  apply Nat.le_of_mul_le_mul_right _ hSC_pos
  have h1 : (a1 + a2out) * SC ≤ (SC - dx) * a1 + dx * a0 := by
    rw [Nat.add_mul, Nat.sub_mul]
    rw [Nat.mul_sub] at ha2
    have : dx * a1 ≤ dx * a0 := Nat.mul_le_mul_left dx ha1_le
    have : dx * a1 ≤ SC * a1 := Nat.mul_le_mul_right a1 hdx
    have : a1 * SC = SC * a1 := Nat.mul_comm ..
    omega
  have h2 : ((SC - dx) * a1 + dx * a0) * SC ≤ (P * SC + (SC - P) * dx) * a0 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hsub : (SC - dx) * (a1 * SC) ≤ (SC - dx) * (P * a0) := Nat.mul_le_mul_left _ ha1
    have heq : (SC - dx) * (P * a0) + dx * a0 * SC = (P * SC + (SC - P) * dx) * a0 := by
      have e1 : (SC - dx) * P + dx * SC = P * SC + (SC - P) * dx := by
        rw [Nat.sub_mul, Nat.sub_mul]
        have : dx * P ≤ SC * P := Nat.mul_le_mul_right P hdx
        have : P * dx ≤ SC * dx := Nat.mul_le_mul_right dx hP
        have : P * dx = dx * P := Nat.mul_comm ..
        have : P * SC = SC * P := Nat.mul_comm ..
        have : dx * SC = SC * dx := Nat.mul_comm ..
        omega
      calc (SC - dx) * (P * a0) + dx * a0 * SC
          = ((SC - dx) * P + dx * SC) * a0 := by
              rw [Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = (P * SC + (SC - P) * dx) * a0 := by rw [e1]
    omega
  have h3 : (P * SC + (SC - P) * dx) * a0 ≤ (P + muSC (SC - P) dx) * a0 * SC := by
    have hmu := muSC_spec (SC - P) dx
    calc (P * SC + (SC - P) * dx) * a0
        ≤ (P * SC + SC * muSC (SC - P) dx) * a0 := Nat.mul_le_mul_right a0 (Nat.add_le_add_left hmu _)
      _ = (P + muSC (SC - P) dx) * a0 * SC := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right SC h1) (Nat.le_trans h2 h3)

theorem attrec2_contraction_step {P1 P2 dx a0 a1 a2_1 a21 a22out : Nat}
    (hP1 : P1 ≤ SC) (hP2 : P2 ≤ SC) (hdx : dx ≤ SC)
    (ha1_le : a1 ≤ a0) (ha1 : a1 * SC ≤ P1 * a0)
    (ha2_1 : a2_1 * SC ≤ dx * (a0 - a1))
    (ha21_le : a21 ≤ a2_1) (ha21 : a21 * SC ≤ P2 * a2_1)
    (ha22 : a22out * SC ≤ dx * (a2_1 - a21))
    (hfp : P1 + muSC (muSC (SC - P1) dx) (P2 + muSC (SC - P2) dx) ≤ dx) :
    (a1 + (a21 + a22out)) * SC ≤ dx * a0 := by
  have hSC_pos : 0 < SC := by decide
  let B := P2 + muSC (SC - P2) dx
  have hB_le : B ≤ SC := by
    have := muSC_le_left (a := SC - P2) hdx; dsimp only [B]; omega
  have hstep2 : (a21 + a22out) * SC ≤ B * a2_1 :=
    contraction_combine hP2 hdx ha21_le ha21 ha22
  apply Nat.le_of_mul_le_mul_right _ hSC_pos
  apply Nat.le_of_mul_le_mul_right _ hSC_pos
  have h1 : (a21 + a22out) * SC * SC ≤ (dx * B) * (a0 - a1) := by
    calc (a21 + a22out) * SC * SC ≤ (B * a2_1) * SC := Nat.mul_le_mul_right SC hstep2
      _ = B * (a2_1 * SC) := Nat.mul_assoc ..
      _ ≤ B * (dx * (a0 - a1)) := Nat.mul_le_mul_left B ha2_1
      _ = (dx * B) * (a0 - a1) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hdxB_le : dx * B ≤ SC * SC := Nat.mul_le_mul hdx hB_le
  have h2 : (a1 + (a21 + a22out)) * SC * SC ≤ (SC * SC - dx * B) * a1 + (dx * B) * a0 := by
    have e1 : (a1 + (a21 + a22out)) * SC * SC = a1 * (SC * SC) + (a21 + a22out) * SC * SC := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    rw [e1, Nat.sub_mul]
    rw [Nat.mul_sub] at h1
    have : (dx * B) * a1 ≤ (dx * B) * a0 := Nat.mul_le_mul_left _ ha1_le
    have : (dx * B) * a1 ≤ (SC * SC) * a1 := Nat.mul_le_mul_right a1 hdxB_le
    have : a1 * (SC * SC) = (SC * SC) * a1 := Nat.mul_comm ..
    omega
  have h3 : ((SC * SC - dx * B) * a1 + (dx * B) * a0) * SC ≤
      (P1 * (SC * SC) + (SC - P1) * dx * B) * a0 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hs1 : (SC * SC - dx * B) * (a1 * SC) ≤ (SC * SC - dx * B) * (P1 * a0) :=
      Nat.mul_le_mul_left _ ha1
    have heq : (SC * SC - dx * B) * (P1 * a0) + (dx * B) * a0 * SC =
        (P1 * (SC * SC) + (SC - P1) * dx * B) * a0 := by
      have ec : (SC * SC - dx * B) * P1 + dx * B * SC = P1 * (SC * SC) + (SC - P1) * dx * B := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.sub_mul]
        have : dx * B * P1 ≤ SC * SC * P1 := Nat.mul_le_mul_right P1 hdxB_le
        have : P1 * dx * B ≤ SC * dx * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_right dx hP1)
        have : dx * B * P1 = P1 * dx * B := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have : SC * SC * P1 = P1 * (SC * SC) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have : dx * B * SC = SC * dx * B := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        omega
      calc (SC * SC - dx * B) * (P1 * a0) + (dx * B) * a0 * SC
          = ((SC * SC - dx * B) * P1 + dx * B * SC) * a0 := by
              rw [Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = (P1 * (SC * SC) + (SC - P1) * dx * B) * a0 := by rw [ec]
    omega
  have h4 : (P1 * (SC * SC) + (SC - P1) * dx * B) * a0 ≤ dx * a0 * SC * SC := by
    have hm1 := muSC_spec (SC - P1) dx
    have hm2 := muSC_spec (muSC (SC - P1) dx) B
    have hchain : (SC - P1) * dx * B ≤ SC * SC * muSC (muSC (SC - P1) dx) B := by
      calc (SC - P1) * dx * B ≤ (SC * muSC (SC - P1) dx) * B := Nat.mul_le_mul_right B hm1
        _ = SC * (muSC (SC - P1) dx * B) := Nat.mul_assoc ..
        _ ≤ SC * (SC * muSC (muSC (SC - P1) dx) B) := Nat.mul_le_mul_left SC hm2
        _ = SC * SC * muSC (muSC (SC - P1) dx) B := (Nat.mul_assoc ..).symm
    calc (P1 * (SC * SC) + (SC - P1) * dx * B) * a0
        ≤ (P1 * (SC * SC) + SC * SC * muSC (muSC (SC - P1) dx) B) * a0 :=
            Nat.mul_le_mul_right a0 (Nat.add_le_add_left hchain _)
      _ = (P1 + muSC (muSC (SC - P1) dx) B) * (a0 * SC * SC) := by
            rw [Nat.add_mul, Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ dx * (a0 * SC * SC) := Nat.mul_le_mul_right _ hfp
      _ = dx * a0 * SC * SC := by simp [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right SC h2) (Nat.le_trans h3 h4)

/-! ### Section 3: Curve & Halver Existence Bridges (`lookupHalfSym`, `lookupCurve1S`) -/

theorem getCol_mono_of_adj {bits mask packed G : Nat}
    (hstep : ∀ i, 1 ≤ i → i ≤ G → getCol bits mask packed (i - 1) ≤ getCol bits mask packed i) :
    ∀ i1 i2, i1 ≤ i2 → i2 ≤ G → getCol bits mask packed i1 ≤ getCol bits mask packed i2 := by
  intro i1 i2 hle hG
  induction i2 with
  | zero =>
    have : i1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : i1 = k + 1
    · subst h; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (hstep (k + 1) (by omega) hG)

theorem lookupHalfPart_mono {G packed : Nat} (_hG : 0 < G)
    (hmono : ∀ i1 i2, i1 ≤ i2 → i2 ≤ G → getCol BITS_V MASK_V packed i1 ≤ getCol BITS_V MASK_V packed i2)
    {x1 x2 : Nat} (hx : x1 ≤ x2) :
    lookupHalfPart G packed x1 ≤ lookupHalfPart G packed x2 := by
  have hSC_pos : 0 < SC := by decide
  unfold lookupHalfPart
  repeat rw [eagerReduce_eq]
  simp only [nat_mul_eq]
  rw [natMin_eq_min, natMin_eq_min, natMin_eq_min, natMin_eq_min]
  have h1 : ceilDiv x1 2 ≤ ceilDiv x2 2 := ceilDiv_mono_left (by omega) hx
  have h2 : min G (ceilDiv (x1 * G) SC) ≤ min G (ceilDiv (x2 * G) SC) := by
    have := ceilDiv_mono_left hSC_pos (Nat.mul_le_mul_right G hx)
    omega
  have h3 := hmono _ _ h2 (Nat.min_le_left ..)
  have h4 : min SC (ceilDiv x1 2) ≤ min SC (ceilDiv x2 2) := by omega
  omega

theorem lookupCurve1S_mono {knum kden xnum xden G packed : Nat}
    (hxn : 1 ≤ xnum) (_hG : 0 < G)
    (hmono : ∀ i1 i2, i1 ≤ i2 → i2 ≤ G → getCol BITS_V MASK_V packed i1 ≤ getCol BITS_V MASK_V packed i2)
    {v1 v2 : Nat} (hv : v1 ≤ v2) :
    lookupCurve1S knum kden xnum xden G packed v1 ≤ lookupCurve1S knum kden xnum xden G packed v2 := by
  have hSC_pos : 0 < SC := by decide
  unfold lookupCurve1S
  cases hb1 : Nat.beq v1 0
  · have hv1_pos : 0 < v1 := by have := beq_eq_false.mp hb1; omega
    have hb2 : Nat.beq v2 0 = false := beq_eq_false.mpr (by omega)
    rw [hb2]
    repeat rw [eagerReduce_eq]
    dsimp only
    simp only [nat_mul_eq, natMin_eq_min]
    have hcap : min (ceilDiv (knum * SC) kden) v1 ≤ min (ceilDiv (knum * SC) kden) v2 := by omega
    have hidx : ceilDiv (v1 * G * xden) (SC * xnum) ≤ ceilDiv (v2 * G * xden) (SC * xnum) :=
      ceilDiv_mono_left (Nat.mul_pos hSC_pos hxn) (Nat.mul_le_mul_right xden (Nat.mul_le_mul_right G hv))
    cases hG1 : Nat.blt G (ceilDiv (v1 * G * xden) (SC * xnum))
    · have hi1_le : ceilDiv (v1 * G * xden) (SC * xnum) ≤ G := blt_eq_false.mp hG1
      cases hG2 : Nat.blt G (ceilDiv (v2 * G * xden) (SC * xnum))
      · have hi2_le : ceilDiv (v2 * G * xden) (SC * xnum) ≤ G := blt_eq_false.mp hG2
        have hcol := hmono _ _ hidx hi2_le
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) hcap, Nat.le_trans (Nat.min_le_right ..) hcol⟩
      · exact Nat.le_trans (Nat.min_le_left ..) hcap
    · have hi1_gt : G < ceilDiv (v1 * G * xden) (SC * xnum) := Nat.blt_eq.mp hG1
      have hG2 : Nat.blt G (ceilDiv (v2 * G * xden) (SC * xnum)) = true := Nat.blt_eq.mpr (by omega)
      rw [hG2]; exact hcap
  · exact Nat.zero_le _

theorem lookupHalfSym_eq_part (G packed val : Nat) (h0 : val ≠ 0) (hle : val ≤ SC) :
    lookupHalfSym G packed val = lookupHalfPart G packed val := by
  have hnot2 : ¬ (2 * SC ≤ val) := by
    have hlt : SC < 2 * SC := by decide
    exact Nat.not_le.mpr (Nat.lt_of_le_of_lt hle hlt)
  unfold lookupHalfSym
  rw [beq_eq_false.mpr h0]; dsimp only
  rw [nat_mul_eq, ble_eq_false.mpr hnot2]; dsimp only
  rw [blt_eq_false.mpr hle]

theorem lookupHalfSym_apply_sound_gen {G packed m : Nat} {H : List (Nat × Nat)}
    (hG : 0 < G)
    (hmono : ∀ i1 i2, i1 ≤ i2 → i2 ≤ G → getCol BITS_V MASK_V packed i1 ≤ getCol BITS_V MASK_V packed i2)
    (hm : 0 < m) (hSC_m : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (hbnd : ∀ v : Nat → Bool, ∀ k ≤ m,
      (countOnesRange 0 (2 * m) v ≤ k →
        countOnesRange 0 m (applyCEs H v) ≤ (lookupHalfSym G packed (ceilDiv (k * SC) m) * m) / SC) ∧
      (countZerosRange 0 (2 * m) v ≤ k →
        countZerosRange m m (applyCEs H v) ≤ (lookupHalfSym G packed (ceilDiv (k * SC) m) * m) / SC))
    (v : Nat → Bool) {X : Nat}
    (hX : countOnesRange 0 (2 * m) v * SC ≤ X * m) :
    countOnesRange 0 m (applyCEs H v) * SC ≤ lookupHalfSym G packed X * m := by
  have hSC_pos : 0 < SC := by decide
  have hrng : InRange (2 * m) H := fun g hg => ⟨Nat.lt_trans (hstd g hg).1 (hstd g hg).2, (hstd g hg).2⟩
  let k := countOnesRange 0 (2 * m) v
  let s := countOnesRange 0 m (applyCEs H v)
  have hsc_div : ∀ val : Nat, s ≤ (val * m) / SC → s * SC ≤ val * m := by
    intro val h
    have h1 := Nat.mul_le_mul_right SC h
    have h2 := Nat.div_mul_le_self (val * m) SC
    omega
  by_cases hX0 : X = 0
  · subst hX0
    have hk0 : k = 0 := by
      dsimp only [k] at hX ⊢
      cases hc : countOnesRange 0 (2 * m) v with
      | zero => rfl
      | succ k' =>
        rw [hc, Nat.zero_mul] at hX
        have := Nat.mul_pos (by omega : 0 < k' + 1) hSC_pos
        omega
    have hs0 : s = 0 := by
      have h1 := countOnesRange_applyCEs_le_prefix (off := 0) (len := 2 * m) (k := m) (by omega)
        (fun g hg => ⟨Nat.zero_le _, (hstd g hg).1, by have := (hstd g hg).2; omega⟩) v
      have hle : countOnesRange 0 m v ≤ k := by
        dsimp only [k]; rw [show 2 * m = m + m by omega, countOnesRange_add]; omega
      dsimp only [s]; omega
    simp [s, hs0]
  · have hb0 : Nat.beq X 0 = false := beq_eq_false.mpr hX0
    by_cases hX2 : 2 * SC ≤ X
    · have hb2 : Nat.ble (2 * SC) X = true := Nat.ble_eq.mpr hX2
      have hlk : lookupHalfSym G packed X = SC := by
        unfold lookupHalfSym; rw [hb0]; dsimp only; rw [nat_mul_eq, hb2]
      rw [hlk, Nat.mul_comm SC m]
      exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m _)
    · have hb2 : Nat.ble (2 * SC) X = false := ble_eq_false.mpr (by omega)
      by_cases hX1 : SC < X
      · have hb1 : Nat.blt SC X = true := Nat.blt_eq.mpr hX1
        have hlk : lookupHalfSym G packed X = min SC ((X - SC) + lookupHalfPart G packed (2 * SC - X)) := by
          unfold lookupHalfSym; rw [hb0]; dsimp only; rw [nat_mul_eq, hb2]; dsimp only; rw [hb1]; dsimp only
          rw [natMin_eq_min, nat_add_eq, nat_sub_eq, nat_sub_eq]
        rw [hlk]
        by_cases hmin : SC ≤ (X - SC) + lookupHalfPart G packed (2 * SC - X)
        · rw [Nat.min_eq_left hmin, Nat.mul_comm SC m]
          exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m _)
        · rw [Nat.min_eq_right (by omega)]
          rcases hSC_m with ⟨qm, hqm⟩
          let z := countZerosRange 0 (2 * m) v
          have hkz : k + z = 2 * m := countOnes_add_countZeros 0 (2 * m) v
          let z' := (2 * SC - X) * qm
          have hz'_SC : z' * SC = (2 * SC - X) * m := by
            dsimp only [z']; rw [hqm]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have hz'_le_z : z' ≤ z := by
            have hsum : z * SC + k * SC = 2 * SC * m := by
              rw [Nat.add_comm, ← Nat.add_mul, hkz]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            have h1 : (2 * SC - X) * m + X * m = 2 * SC * m := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have h2 : z' * SC + X * m ≤ z * SC + X * m := by
              rw [hz'_SC, h1, ← hsum]
              exact Nat.add_le_add_left (by dsimp only [k]; exact hX) _
            exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h2) hSC_pos
          have hz'_le_m : z' ≤ m := by
            dsimp only [z']; rw [hqm]; exact Nat.mul_le_mul_right qm (by omega)
          let w : Nat → Bool := fun i => !v i
          have hw_ones : countOnesRange 0 (2 * m) w = z := by
            apply sumFin_congr; intro i _; simp only [w, Nat.zero_add]; cases v i <;> rfl
          rcases exists_drop_ones_range w 0 (2 * m) (z - z') (by rw [hw_ones]; exact Nat.sub_le z z') with
            ⟨w', _, hw'_mono, hw'_cnt⟩
          let u : Nat → Bool := fun i => !w' i
          have hvu : ∀ i, i < 2 * m → v i = true → u i = true := by
            intro i _ hvi; dsimp only [u]
            cases hw' : w' i with
            | false => rfl
            | true => have := hw'_mono i hw'; simp [w, hvi] at this
          have hs_le_su : s ≤ countOnesRange 0 m (applyCEs H u) := by
            apply sumFin_le; intro i hi
            simp only [Nat.zero_add]
            cases hv1 : applyCEs H v i with
            | false => exact Nat.zero_le _
            | true => rw [net_monotone hrng hvu i (by omega) hv1]; exact Nat.le_refl 1
          have hu_z : countZerosRange 0 (2 * m) u = z' := by
            have h1 : countZerosRange 0 (2 * m) u = countOnesRange 0 (2 * m) w' := by
              apply sumFin_congr; intro i _; simp only [u, Nat.zero_add]; cases w' i <;> rfl
            rw [h1, hw'_cnt, hw_ones]; omega
          have hu_tot : countOnesRange 0 (2 * m) (applyCEs H u) = countOnesRange 0 (2 * m) u :=
            countOnesRange_applyCEs hrng u
          have hu_sp : countOnesRange 0 (2 * m) (applyCEs H u) =
              countOnesRange 0 m (applyCEs H u) + countOnesRange m m (applyCEs H u) := by
            rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add]
          have hu_kz : countOnesRange 0 (2 * m) u + z' = 2 * m := by
            rw [← hu_z]; exact countOnes_add_countZeros 0 (2 * m) u
          have hu_rz : countOnesRange m m (applyCEs H u) + countZerosRange m m (applyCEs H u) = m :=
            countOnes_add_countZeros m m (applyCEs H u)
          have hsu_eq : countOnesRange 0 m (applyCEs H u) = (m - z') + countZerosRange m m (applyCEs H u) := by omega
          have hmz'_SC : (m - z') * SC = (X - SC) * m := by
            rw [Nat.sub_mul, hz'_SC, Nat.mul_comm m SC, ← Nat.sub_mul, show SC - (2 * SC - X) = X - SC by omega]
          have hzr_b := (hbnd u z' hz'_le_m).2 (by rw [hu_z]; exact Nat.le_refl _)
          have hceil : ceilDiv (z' * SC) m = 2 * SC - X := by
            apply Nat.le_antisymm
            · exact (ceilDiv_le_iff hm).mpr (by rw [hz'_SC, Nat.mul_comm]; exact Nat.le_refl _)
            · exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm m, ← hz'_SC]; exact ceilDiv_spec hm) hm
          rw [hceil] at hzr_b
          have hzr_SC : countZerosRange m m (applyCEs H u) * SC ≤ lookupHalfSym G packed (2 * SC - X) * m :=
            Nat.le_trans (Nat.mul_le_mul_right SC hzr_b) (Nat.div_mul_le_self _ SC)
          have hlk_2X : lookupHalfSym G packed (2 * SC - X) = lookupHalfPart G packed (2 * SC - X) :=
            lookupHalfSym_eq_part G packed (2 * SC - X) (by omega) (by omega)
          rw [hlk_2X] at hzr_SC
          calc s * SC ≤ countOnesRange 0 m (applyCEs H u) * SC := Nat.mul_le_mul_right SC hs_le_su
            _ = (m - z') * SC + countZerosRange m m (applyCEs H u) * SC := by rw [hsu_eq, Nat.add_mul]
            _ = (X - SC) * m + countZerosRange m m (applyCEs H u) * SC := by rw [hmz'_SC]
            _ ≤ (X - SC) * m + lookupHalfPart G packed (2 * SC - X) * m := Nat.add_le_add_left hzr_SC _
            _ = ((X - SC) + lookupHalfPart G packed (2 * SC - X)) * m := (Nat.add_mul ..).symm
      · have hX_le_SC : X ≤ SC := by omega
        have hb1 : Nat.blt SC X = false := blt_eq_false.mpr hX_le_SC
        have hk_le_m : k ≤ m := by
          have : k * SC ≤ SC * m := Nat.le_trans hX (Nat.mul_le_mul_right m hX_le_SC)
          rw [Nat.mul_comm SC m] at this
          exact Nat.le_of_mul_le_mul_right this hSC_pos
        have hs_b := (hbnd v k hk_le_m).1 (Nat.le_refl k)
        have hs_SC := hsc_div _ hs_b
        have hq_le : ceilDiv (k * SC) m ≤ X := (ceilDiv_le_iff hm).mpr (by rw [Nat.mul_comm m X]; exact hX)
        have hlk_X : lookupHalfSym G packed X = lookupHalfPart G packed X :=
          lookupHalfSym_eq_part G packed X hX0 hX_le_SC
        rw [hlk_X]
        have hlk_k : lookupHalfSym G packed (ceilDiv (k * SC) m) ≤ lookupHalfPart G packed X := by
          by_cases hk0 : ceilDiv (k * SC) m = 0
          · rw [hk0]
            have hz : lookupHalfSym G packed 0 = 0 := by unfold lookupHalfSym; rfl
            rw [hz]; exact Nat.zero_le _
          · rw [lookupHalfSym_eq_part G packed _ hk0 (Nat.le_trans hq_le hX_le_SC)]
            exact lookupHalfPart_mono hG hmono hq_le
        exact Nat.le_trans hs_SC (Nat.mul_le_mul_right m hlk_k)

theorem lookupHalfSym_apply_sound_zeros_gen {G packed m : Nat} {H : List (Nat × Nat)}
    (hG : 0 < G)
    (hmono : ∀ i1 i2, i1 ≤ i2 → i2 ≤ G → getCol BITS_V MASK_V packed i1 ≤ getCol BITS_V MASK_V packed i2)
    (hm : 0 < m) (hSC_m : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (hbnd : ∀ v : Nat → Bool, ∀ k ≤ m,
      (countOnesRange 0 (2 * m) v ≤ k →
        countOnesRange 0 m (applyCEs H v) ≤ (lookupHalfSym G packed (ceilDiv (k * SC) m) * m) / SC) ∧
      (countZerosRange 0 (2 * m) v ≤ k →
        countZerosRange m m (applyCEs H v) ≤ (lookupHalfSym G packed (ceilDiv (k * SC) m) * m) / SC))
    (v : Nat → Bool) {X : Nat}
    (hX : countZerosRange 0 (2 * m) v * SC ≤ X * m) :
    countZerosRange m m (applyCEs H v) * SC ≤ lookupHalfSym G packed X * m := by
  have hrev_std : ∀ g ∈ revNet (2 * m) H, g.1 < g.2 ∧ g.2 < 2 * m := revNet_valid hstd
  have hrev_inv : ∀ u i, i < 2 * m → revVec (2 * m) (revVec (2 * m) u) i = u i := by
    intro u i hi; simp [revVec, show 2 * m - 1 - (2 * m - 1 - i) = i by omega]
  have hrev_bnd : ∀ u : Nat → Bool, ∀ k ≤ m,
      (countOnesRange 0 (2 * m) u ≤ k →
        countOnesRange 0 m (applyCEs (revNet (2 * m) H) u) ≤ (lookupHalfSym G packed (ceilDiv (k * SC) m) * m) / SC) ∧
      (countZerosRange 0 (2 * m) u ≤ k →
        countZerosRange m m (applyCEs (revNet (2 * m) H) u) ≤ (lookupHalfSym G packed (ceilDiv (k * SC) m) * m) / SC) := by
    intro u k hk
    have hu_eq : ∀ i, i < 2 * m → applyCEs (revNet (2 * m) H) u i = revVec (2 * m) (applyCEs H (revVec (2 * m) u)) i :=
      fun i hi => applyCEs_revNet hstd u i hi
    constructor
    · intro hu1
      have hz : countZerosRange 0 (2 * m) (revVec (2 * m) u) ≤ k := by
        rw [countZerosRange_revVec (by omega) u]; simpa using hu1
      have h2 := (hbnd (revVec (2 * m) u) k hk).2 hz
      have hcnt : countOnesRange 0 m (applyCEs (revNet (2 * m) H) u) =
          countZerosRange m m (applyCEs H (revVec (2 * m) u)) := by
        rw [countOnesRange_congr (fun i hi => hu_eq (0 + i) (by omega)),
            countOnesRange_revVec (by omega), show 2 * m - (0 + m) = m by omega]
      rwa [hcnt]
    · intro hu0
      have ho : countOnesRange 0 (2 * m) (revVec (2 * m) u) ≤ k := by
        rw [countOnesRange_revVec (by omega) u]; simpa using hu0
      have h2 := (hbnd (revVec (2 * m) u) k hk).1 ho
      have hcnt : countZerosRange m m (applyCEs (revNet (2 * m) H) u) =
          countOnesRange 0 m (applyCEs H (revVec (2 * m) u)) := by
        rw [countZerosRange_congr (fun i hi => hu_eq (m + i) (by omega)),
            countZerosRange_revVec (by omega), show 2 * m - (m + m) = 0 by omega]
      rwa [hcnt]
  have hmain := lookupHalfSym_apply_sound_gen hG hmono hm hSC_m hrev_std hrev_bnd (revVec (2 * m) v) (by
    rw [countOnesRange_revVec (by omega) v]; simpa using hX)
  have hcnt : countOnesRange 0 m (applyCEs (revNet (2 * m) H) (revVec (2 * m) v)) =
      countZerosRange m m (applyCEs H v) := by
    have hstep : ∀ i, i < m → applyCEs (revNet (2 * m) H) (revVec (2 * m) v) (0 + i) =
        revVec (2 * m) (applyCEs H v) (0 + i) := by
      intro i hi
      have h1 := applyCEs_revNet hstd (revVec (2 * m) v) (0 + i) (by omega)
      have h2 := applyCEs_congr_on (lo := 0) (len := 2 * m) (net := H)
        (fun g hg => ⟨Nat.zero_le _, by have := (hstd g hg).1; have := (hstd g hg).2; omega,
          Nat.zero_le _, by have := (hstd g hg).2; omega⟩)
        (fun j _ hj => hrev_inv v j (by omega)) (2 * m - 1 - (0 + i)) (Nat.zero_le _) (by omega)
      dsimp only [revVec] at h1 ⊢; rw [h1, h2]
    rw [countOnesRange_congr hstep, countOnesRange_revVec (by omega), show 2 * m - (0 + m) = m by omega]
  rwa [hcnt] at hmain

/-- Helper extracting per-index monotonicity + entry check from `verifyCurveChunk`. -/
theorem verifyCurveChunk_extract {twoSided : Bool} {d knum kden xnum xden G packed lo hi : Nat}
    (h : verifyCurveChunk twoSided d knum kden xnum xden G packed lo hi = true) :
    ∀ i, lo ≤ i → i < hi →
      let v := getCol BITS_V MASK_V packed i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * xnum * SC) (G * xden)
          let pN := match twoSided with | true => 100 | false => 400
          let pD := match twoSided with | true => 33 | false => 199
          let cap := match twoSided with
            | true => natMin SC (ceilDiv xSC 2)
            | false => natMin (ceilDiv (knum * SC) kden) xSC
          Nat.ble cap v || chEntryOk d knum kden pN pD SC xSC v) = true := by
  intro i hlo hhi
  have hall := allRange_true h i hlo hhi
  cases i with
  | zero =>
    dsimp only at hall ⊢
    repeat rw [eagerReduce_eq] at hall
    simp only [Bool.and_eq_true] at hall
    exact ⟨hall.1, rfl⟩
  | succ k =>
    cases twoSided <;> (
      dsimp only at hall ⊢
      repeat rw [eagerReduce_eq] at hall
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, Bool.and_eq_true] at hall
      exact hall)

private def balCHBound (G packed : Nat) (extra? : Option (Nat × Nat)) (m' k : Nat) : Nat :=
  let base := (lookupHalfSym G packed (ceilDiv (k * SC) m') * m') / SC
  match extra? with
  | none => base
  | some (X0, S0) => if k * SC ≤ X0 * m' then min base ((S0 * m') / SC) else base

/-- Existence of a balanced `(m, m)` Chernoff-Pinsker halver certified by `verifyCurveChunk true`
    plus an optional extra `chEntryOk` point `(X0, S0)` with `X0 ≤ SC`. -/
theorem exists_balanced_ch_curve_halver {d G packed : Nat}
    (hd : 1 ≤ d) (hG : 0 < G)
    (hcurve : ∀ i, i ≤ G →
      let v := getCol BITS_V MASK_V packed i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * SC) G
          let cap := natMin SC (ceilDiv xSC 2)
          Nat.ble cap v || chEntryOk d 1 1 100 33 SC xSC v) = true)
    (m : Nat) (hm : 0 < m) (hSC_m : SC ∣ m)
    (extra? : Option (Nat × Nat))
    (hextra : ∀ X0 S0, extra? = some (X0, S0) → X0 ≤ SC ∧ chEntryOk d 1 1 100 33 SC X0 S0 = true) :
    ∃ H : List (Nat × Nat),
      IsMatchingFirstBipartite m H ∧
      H.length ≤ d * m ∧
      (∀ v : Nat → Bool, ∀ X : Nat,
        (countOnesRange 0 (2 * m) v * SC ≤ X * m →
          countOnesRange 0 m (applyCEs H v) * SC ≤ lookupHalfSym G packed X * m) ∧
        (countZerosRange 0 (2 * m) v * SC ≤ X * m →
          countZerosRange m m (applyCEs H v) * SC ≤ lookupHalfSym G packed X * m)) ∧
      (∀ X0 S0, extra? = some (X0, S0) → ∀ v : Nat → Bool,
        countOnesRange 0 (2 * m) v * SC ≤ X0 * m →
        countOnesRange 0 m (applyCEs H v) * SC ≤ S0 * m) := by
  have hSC_pos : 0 < SC := by decide
  have hmono_col : ∀ i1 i2, i1 ≤ i2 → i2 ≤ G →
      getCol BITS_V MASK_V packed i1 ≤ getCol BITS_V MASK_V packed i2 :=
    getCol_mono_of_adj fun i hi1 hi2 => by
      have h := (hcurve i hi2).1
      cases i with | zero => omega | succ k => exact Nat.ble_eq.mp h
  let sBase (m' k : Nat) : Nat := (lookupHalfSym G packed (ceilDiv (k * SC) m') * m') / SC
  have hcond : ∀ s t, 1 ≤ s → s ≤ t → s + t ≤ m → balCHBound G packed extra? m (s + t) < s →
      100 ^ s * choose m s * choose m t * t ^ (d * s) ≤ 33 ^ s * m ^ (d * s) := by
    intro s t hs hst hsm hlt
    have hdiv_lt : ∀ val : Nat, (val * m) / SC < s → val * m < s * SC := by
      intro val h
      have hdm := Nat.div_add_mod (val * m) SC
      have hmd := Nat.mod_lt (val * m) hSC_pos
      have h1 : SC * ((val * m) / SC + 1) ≤ SC * s := Nat.mul_le_mul_left SC h
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm SC s] at h1; omega
    unfold balCHBound at hlt
    cases hex : extra? with
    | none =>
      rw [hex] at hlt
      exact lookupHalfSym_ch_sound hG hcurve hm hs hst hsm (hdiv_lt _ hlt)
    | some p =>
      rcases p with ⟨X0, S0⟩
      rw [hex] at hlt
      dsimp only at hlt
      by_cases hX0 : (s + t) * SC ≤ X0 * m
      · simp only [hX0, ↓reduceIte] at hlt
        by_cases hmin : (lookupHalfSym G packed (ceilDiv ((s + t) * SC) m) * m) / SC ≤ (S0 * m) / SC
        · rw [Nat.min_eq_left hmin] at hlt
          exact lookupHalfSym_ch_sound hG hcurve hm hs hst hsm (hdiv_lt _ hlt)
        · rw [Nat.min_eq_right (by omega)] at hlt
          exact chEntryOk_sound (hextra X0 S0 hex).2 (by omega) (by omega) (by omega) (by omega)
            hSC_pos (by decide) (by decide) (by decide) hm (by simp) hs (by omega) (by omega)
            (by simpa using hst) hX0 (hdiv_lt _ hlt)
      · simp only [hX0, ↓reduceIte] at hlt
        exact lookupHalfSym_ch_sound hG hcurve hm hs hst hsm (hdiv_lt _ hlt)
  rcases exists_balanced_ch_halver m d hm hd (balCHBound G packed extra?) hcond with ⟨H, hcert⟩
  have hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m :=
    fun g hg => ⟨Nat.lt_of_lt_of_le (hcert.1.1 g hg).1 (hcert.1.1 g hg).2.1, (hcert.1.1 g hg).2.2⟩
  have hbnd_base : ∀ v : Nat → Bool, ∀ k ≤ m,
      (countOnesRange 0 (2 * m) v ≤ k → countOnesRange 0 m (applyCEs H v) ≤ sBase m k) ∧
      (countZerosRange 0 (2 * m) v ≤ k → countZerosRange m m (applyCEs H v) ≤ sBase m k) := by
    intro v k hk
    have hsb_le : balCHBound G packed extra? m k ≤ sBase m k := by
      unfold balCHBound; dsimp only [sBase]
      cases extra? with
      | none => exact Nat.le_refl _
      | some p =>
        rcases p with ⟨X0, S0⟩
        by_cases h : k * SC ≤ X0 * m
        · simp only [h, ↓reduceIte]; exact Nat.min_le_left ..
        · simp only [h, ↓reduceIte]; exact Nat.le_refl _
    exact ⟨fun h => Nat.le_trans ((hcert.2.2 v k hk).1 h) hsb_le,
           fun h => Nat.le_trans ((hcert.2.2 v k hk).2 h) hsb_le⟩
  refine ⟨H, hcert.1, hcert.2.1, fun v X => ⟨lookupHalfSym_apply_sound_gen hG hmono_col hm hSC_m hstd hbnd_base v,
    lookupHalfSym_apply_sound_zeros_gen hG hmono_col hm hSC_m hstd hbnd_base v⟩, ?_⟩
  intro X0 S0 hex v hX0
  have hX0_le := (hextra X0 S0 hex).1
  let k := countOnesRange 0 (2 * m) v
  have hkm : k ≤ m := by
    have : k * SC ≤ SC * m := Nat.le_trans hX0 (Nat.mul_le_mul_right m hX0_le)
    rw [Nat.mul_comm SC m] at this
    exact Nat.le_of_mul_le_mul_right this hSC_pos
  have h1 := (hcert.2.2 v k hkm).1 (Nat.le_refl k)
  unfold balCHBound at h1
  rw [hex] at h1
  simp only [show k * SC ≤ X0 * m from hX0, ↓reduceIte] at h1
  have h2 : countOnesRange 0 m (applyCEs H v) ≤ (S0 * m) / SC := Nat.le_trans h1 (Nat.min_le_right ..)
  have h3 := Nat.mul_le_mul_right SC h2
  have h4 := Nat.div_mul_le_self (S0 * m) SC
  omega

private def asymCurveBound (knum kden nR : Nat) (curve? : Option (Nat × Nat × Nat × Nat)) (k : Nat) : Nat :=
  match curve? with
  | none => k
  | some (xnum, xden, G, packed) => (lookupCurve1S knum kden xnum xden G packed (ceilDiv (k * SC) nR) * nR) / SC

private def asymSlopeBound (nR : Nat) (slope? : Option (Nat × Nat × Nat × Nat × List (Nat × Nat × Nat))) (k : Nat) : Nat :=
  match slope? with
  | none => k
  | some (xmNum, xmDen, P, _, _) => if k * xmDen ≤ xmNum * nR then min k ((P * k) / SC) else k

private def asymPointBound (nR : Nat) (point? : Option (Nat × Nat)) (k : Nat) : Nat :=
  match point? with
  | none => k
  | some (X0, S0) => if k * SC ≤ X0 * nR then min k ((S0 * nR) / SC) else k

/-- Existence of an asymmetric 1-sided `(nL, nR)` Chernoff-Pinsker halver simultaneously satisfying:
    1. An optional `verifyCurveChunk false` curve `lookupCurve1S`,
    2. An optional `verifySlopeBoxes` slope bound `(xmNum, xmDen, P, SC)`,
    3. An optional single `chEntryOk` point `(X0, S0)`. -/
theorem exists_asym_1s_multi_halver {nL nR d knum kden : Nat}
    (hnL : 0 < nL) (hnR : 0 < nR) (hd : 1 ≤ d) (hkn : 1 ≤ knum) (hkd : 1 ≤ kden)
    (hrat : nL * kden = nR * knum)
    (hshape : kden = 1 ∨ (knum ∣ kden ∧ (kden / knum) ∣ d))
    (curve? : Option (Nat × Nat × Nat × Nat))
    (hcurve : ∀ xnum xden G packed, curve? = some (xnum, xden, G, packed) →
      1 ≤ xnum ∧ 1 ≤ xden ∧ 0 < G ∧
      ∀ i, i ≤ G →
        let v := getCol BITS_V MASK_V packed i
        (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
        (match i with
          | 0 => true
          | _ =>
            let xSC := ceilDiv (i * xnum * SC) (G * xden)
            let cap := natMin (ceilDiv (knum * SC) kden) xSC
            Nat.ble cap v || chEntryOk d knum kden 400 199 SC xSC v) = true)
    (slope? : Option (Nat × Nat × Nat × Nat × List (Nat × Nat × Nat)))
    (hslope : ∀ xmNum xmDen P tinyA boxes, slope? = some (xmNum, xmDen, P, tinyA, boxes) →
      0 < xmDen ∧ 3 * knum < 2 ^ 64 ∧ kden < 2 ^ 64 ∧ tinyA < 2 ^ 64 ∧
      (∀ b ∈ boxes, 1 ≤ b.1 ∧ b.1 < 2 ^ 64) ∧
      verifySlopeBoxes d knum kden xmNum xmDen P SC tinyA boxes = true)
    (point? : Option (Nat × Nat))
    (hpoint : ∀ X0 S0, point? = some (X0, S0) → chEntryOk d knum kden 400 199 SC X0 S0 = true) :
    ∃ H : List (Nat × Nat),
      IsAsymBipNet nL nR H ∧
      H.length ≤ d * nL ∧
      (∀ xnum xden G packed, curve? = some (xnum, xden, G, packed) → ∀ v : Nat → Bool, ∀ X : Nat,
        countOnesRange 0 (nL + nR) v * SC ≤ X * nR →
        countOnesRange 0 nL (applyCEs H v) * SC ≤ lookupCurve1S knum kden xnum xden G packed X * nR) ∧
      (∀ xmNum xmDen P tinyA boxes, slope? = some (xmNum, xmDen, P, tinyA, boxes) → ∀ v : Nat → Bool,
        countOnesRange 0 (nL + nR) v * xmDen ≤ xmNum * nR →
        countOnesRange 0 nL (applyCEs H v) * SC ≤ P * countOnesRange 0 (nL + nR) v) ∧
      (∀ X0 S0, point? = some (X0, S0) → ∀ v : Nat → Bool,
        countOnesRange 0 (nL + nR) v * SC ≤ X0 * nR →
        countOnesRange 0 nL (applyCEs H v) * SC ≤ S0 * nR) := by
  have hSC_pos : 0 < SC := by decide
  let sBound (k : Nat) : Nat :=
    min (asymCurveBound knum kden nR curve? k)
        (min (asymSlopeBound nR slope? k) (asymPointBound nR point? k))
  have hmono_c : ∀ k1 k2, k1 ≤ k2 → asymCurveBound knum kden nR curve? k1 ≤ asymCurveBound knum kden nR curve? k2 := by
    intro k1 k2 hk
    unfold asymCurveBound
    cases hc : curve? with
    | none => exact hk
    | some t =>
      rcases t with ⟨xnum, xden, G, packed⟩
      have ⟨hxn, _, hG, hcrv⟩ := hcurve xnum xden G packed hc
      have hmc := getCol_mono_of_adj fun i hi1 hi2 => by
        have h := (hcrv i hi2).1; cases i with | zero => omega | succ _ => exact Nat.ble_eq.mp h
      exact Nat.div_le_div_right (Nat.mul_le_mul_right nR
        (lookupCurve1S_mono hxn hG hmc (ceilDiv_mono_left hnR (Nat.mul_le_mul_right SC hk))))
  have hmono_s : ∀ k1 k2, k1 ≤ k2 → asymSlopeBound nR slope? k1 ≤ asymSlopeBound nR slope? k2 := by
    intro k1 k2 hk
    unfold asymSlopeBound
    cases hs : slope? with
    | none => exact hk
    | some t =>
      rcases t with ⟨xmNum, xmDen, P, tinyA, boxes⟩
      by_cases h2 : k2 * xmDen ≤ xmNum * nR
      · have h1 : k1 * xmDen ≤ xmNum * nR := Nat.le_trans (Nat.mul_le_mul_right xmDen hk) h2
        simp only [h1, h2, ↓reduceIte]
        have := Nat.div_le_div_right (c := SC) (Nat.mul_le_mul_left P hk)
        omega
      · by_cases h1 : k1 * xmDen ≤ xmNum * nR
        · simp only [h1, h2, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left ..) hk
        · simp only [h1, h2, ↓reduceIte]; exact hk
  have hmono_p : ∀ k1 k2, k1 ≤ k2 → asymPointBound nR point? k1 ≤ asymPointBound nR point? k2 := by
    intro k1 k2 hk
    unfold asymPointBound
    cases hp : point? with
    | none => exact hk
    | some t =>
      rcases t with ⟨X0, S0⟩
      by_cases h2 : k2 * SC ≤ X0 * nR
      · have h1 : k1 * SC ≤ X0 * nR := Nat.le_trans (Nat.mul_le_mul_right SC hk) h2
        simp only [h1, h2, ↓reduceIte]; omega
      · by_cases h1 : k1 * SC ≤ X0 * nR
        · simp only [h1, h2, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left ..) hk
        · simp only [h1, h2, ↓reduceIte]; exact hk
  have hmono : ∀ k1 k2, k1 ≤ k2 → sBound k1 ≤ sBound k2 := by
    intro k1 k2 hk
    have := hmono_c k1 k2 hk; have := hmono_s k1 k2 hk; have := hmono_p k1 k2 hk
    dsimp only [sBound]; omega
  have hdiv_lt : ∀ a s : Nat, a / SC < s → a < s * SC := by
    intro a s h
    have hdm := Nat.div_add_mod a SC
    have hmd := Nat.mod_lt a hSC_pos
    have h1 : SC * (a / SC + 1) ≤ SC * s := Nat.mul_le_mul_left SC h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm SC s] at h1; omega
  have hcond : ∀ s t, 1 ≤ s → s ≤ nL → t ≤ nR → s * kden ≤ t * knum → sBound (s + t) < s →
      400 ^ s * choose nL s * choose nR t * t ^ (d * s) ≤ 199 ^ s * nR ^ (d * s) := by
    intro s t hs hsle htle hhall hlt
    dsimp only [sBound] at hlt
    have hdisj : asymCurveBound knum kden nR curve? (s + t) < s ∨
        asymSlopeBound nR slope? (s + t) < s ∨ asymPointBound nR point? (s + t) < s := by omega
    rcases hdisj with hC | hS | hP
    · unfold asymCurveBound at hC
      cases hc : curve? with
      | none => rw [hc] at hC; dsimp only at hC; omega
      | some q =>
        rcases q with ⟨xnum, xden, G, packed⟩
        rw [hc] at hC
        have ⟨hxn, hxd, hG, hcrv⟩ := hcurve xnum xden G packed hc
        exact lookupCurve1S_ch_sound hkn hkd hxn hxd hG hcrv hnR hrat hs hsle htle hhall (hdiv_lt _ _ hC)
    · unfold asymSlopeBound at hS
      cases hsl : slope? with
      | none => rw [hsl] at hS; dsimp only at hS; omega
      | some q =>
        rcases q with ⟨xmNum, xmDen, P, tinyA, boxes⟩
        rw [hsl] at hS
        by_cases hxm : (s + t) * xmDen ≤ xmNum * nR
        · simp only [hxm, ↓reduceIte] at hS
          have hP_lt : (P * (s + t)) / SC < s := by omega
          have ⟨hxmD, hkn_lt, hkd_lt, hA_lt, hQ_lt, hchk⟩ := hslope xmNum xmDen P tinyA boxes hsl
          have hSC_lt : SC < 2 ^ 64 := by decide
          have hsl_lt : P * (s + t) < SC * s := by rw [Nat.mul_comm SC s]; exact hdiv_lt _ _ hP_lt
          exact verifySlopeBoxes_sound hchk hd hkn hkd hxmD hkn_lt hkd_lt hSC_lt hA_lt hQ_lt
            hnR hrat hs hsle htle hhall hxm hsl_lt
        · simp only [hxm, ↓reduceIte] at hS; omega
    · unfold asymPointBound at hP
      cases hpt : point? with
      | none => rw [hpt] at hP; dsimp only at hP; omega
      | some q =>
        rcases q with ⟨X0, S0⟩
        rw [hpt] at hP
        by_cases hX0 : (s + t) * SC ≤ X0 * nR
        · simp only [hX0, ↓reduceIte] at hP
          have hS0_lt : (S0 * nR) / SC < s := by omega
          exact chEntryOk_sound (hpoint X0 S0 hpt) hkn hkd (by omega) (by omega) hSC_pos
            (by decide) (by decide) (by decide) hnR hrat hs hsle htle hhall hX0 (hdiv_lt _ _ hS0_lt)
        · simp only [hX0, ↓reduceIte] at hP; omega
  rcases exists_asym_1s_halver nL nR d knum kden hnL hnR hd hkn hkd hrat hshape sBound hmono hcond with ⟨H, hH⟩
  refine ⟨H, hH.1, hH.2.1, ?_, ?_, ?_⟩
  · intro xnum xden G packed hc v X hX
    have ⟨hxn, _, hG, hcrv⟩ := hcurve xnum xden G packed hc
    have hmc := getCol_mono_of_adj fun i hi1 hi2 => by
      have h := (hcrv i hi2).1; cases i with | zero => omega | succ _ => exact Nat.ble_eq.mp h
    have hb := Nat.le_trans (hH.2.2 v) (Nat.min_le_left ..)
    unfold asymCurveBound at hb; rw [hc] at hb
    have h1 := Nat.mul_le_mul_right SC hb
    have h2 := Nat.div_mul_le_self (lookupCurve1S knum kden xnum xden G packed (ceilDiv (countOnesRange 0 (nL + nR) v * SC) nR) * nR) SC
    have hq : ceilDiv (countOnesRange 0 (nL + nR) v * SC) nR ≤ X := (ceilDiv_le_iff hnR).mpr (by rw [Nat.mul_comm nR X]; exact hX)
    have hlk := lookupCurve1S_mono (knum := knum) (kden := kden) (xden := xden) hxn hG hmc hq
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul_right nR hlk))
  · intro xmNum xmDen P tinyA boxes hsl v hxm
    have hb := Nat.le_trans (hH.2.2 v) (Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..))
    unfold asymSlopeBound at hb; rw [hsl] at hb
    simp only [hxm, ↓reduceIte] at hb
    have hb2 := Nat.le_trans hb (Nat.min_le_right ..)
    have h1 := Nat.mul_le_mul_right SC hb2
    have h2 := Nat.div_mul_le_self (P * countOnesRange 0 (nL + nR) v) SC
    omega
  · intro X0 S0 hpt v hX0
    have hb := Nat.le_trans (hH.2.2 v) (Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..))
    unfold asymPointBound at hb; rw [hpt] at hb
    simp only [hX0, ↓reduceIte] at hb
    have hb2 := Nat.le_trans hb (Nat.min_le_right ..)
    have h1 := Nat.mul_le_mul_right SC hb2
    have h2 := Nat.div_mul_le_self (S0 * nR) SC
    omega

/-! ### Section 4: `SpecCert` (`RamEvS` & `MorgX`) 2D Table & `AttRec_2` Soundness -/

theorem bpPeelRight_valid {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m : Nat) (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) :
    ∀ g ∈ bpPeelRight oracle ds hP off m hm hdiv, g.1 < g.2 := by
  induction ds generalizing off m with
  | nil => intro g hg; cases hg
  | cons d rest ih =>
    intro g hg
    simp only [bpPeelRight, List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [shiftNet, List.mem_map] at h1
      rcases h1 with ⟨g', hg', rfl⟩
      have hmf := (oracle (m / 2) d (half_pos_of_pow_succ_dvd hm hdiv) (hP d (List.mem_cons_self ..))).2.1
      have hbip := hmf.1 g' hg'
      omega
    · exact ih (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')) (off + m / 2) (m / 2)
        (half_pos_of_pow_succ_dvd hm hdiv) (half_pow_dvd_of_pow_succ_dvd hdiv) g h2

theorem bpPeelLeft_valid {P : Nat → Prop} (oracle : TannerOracle P)
    (ds : List Nat) (hP : ∀ d ∈ ds, P d) (off m : Nat) (hm : 0 < m) (hdiv : 2 ^ ds.length ∣ m) :
    ∀ g ∈ bpPeelLeft oracle ds hP off m hm hdiv, g.1 < g.2 := by
  induction ds generalizing off m with
  | nil => intro g hg; cases hg
  | cons d rest ih =>
    intro g hg
    simp only [bpPeelLeft, List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [shiftNet, List.mem_map] at h1
      rcases h1 with ⟨g', hg', rfl⟩
      have hmf := (oracle (m / 2) d (half_pos_of_pow_succ_dvd hm hdiv) (hP d (List.mem_cons_self ..))).2.1
      have hbip := hmf.1 g' hg'
      omega
    · exact ih (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')) off (m / 2)
        (half_pos_of_pow_succ_dvd hm hdiv) (half_pow_dvd_of_pow_succ_dvd hdiv) g h2

theorem verifySpecMonoRow_go_props (EG : Nat) (checkBase : Bool) (i aDn : Nat) :
    ∀ rem j prevJ cur pcur,
      verifySpecMonoRow.go EG checkBase i aDn cur pcur rem j prevJ = true →
      ∀ k, k < rem →
        let v := Nat.land (Nat.shiftRight cur (k * BITS_R)) MASK_R
        let pv := Nat.land (Nat.shiftRight pcur (k * BITS_R)) MASK_R
        v ≤ SC ∧
        (i ≠ 0 → pv ≤ v) ∧
        (checkBase = true → min aDn (((j + k) * SC) / EG - SC) ≤ v) ∧
        (∀ k', k' + 1 = k → Nat.land (Nat.shiftRight cur (k' * BITS_R)) MASK_R ≤ v) ∧
        (k = 0 → j ≠ 0 → prevJ ≤ v) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ r ih =>
    intro j prevJ cur pcur htrue k hk
    unfold verifySpecMonoRow.go at htrue
    repeat rw [eagerReduce_eq] at htrue
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at htrue
    split at htrue
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hokJ, hokI⟩, hokS⟩, hokB⟩
      have hcur0 : Nat.land cur MASK_R ≤ SC := Nat.ble_eq.mp hokS
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.add_zero]
        refine ⟨hcur0, ?_, ?_, fun _ h => by omega, fun _ hj => ?_⟩
        · intro hi0; cases i with | zero => exact absurd rfl hi0 | succ _ => exact Nat.ble_eq.mp hokI
        · intro hcb; subst hcb; rw [← natMin_eq_min]; exact Nat.ble_eq.mp hokB
        · cases j with | zero => exact absurd rfl hj | succ _ => exact Nat.ble_eq.mp hokJ
      | succ k' =>
        have hstep := ih (j + 1) (Nat.land cur MASK_R) (Nat.shiftRight cur BITS_R) (Nat.shiftRight pcur BITS_R) htrue k' (by omega)
        have hshr : ∀ x n, Nat.shiftRight (Nat.shiftRight x BITS_R) (n * BITS_R) = Nat.shiftRight x ((n + 1) * BITS_R) := by
          intro x n
          rw [nat_shr_eq, nat_shr_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
              show BITS_R + n * BITS_R = (n + 1) * BITS_R by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
        rw [hshr, hshr, show j + 1 + k' = j + (k' + 1) by omega] at hstep
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_, fun h => by omega⟩
        intro k0 hk0
        have hk0_eq : k0 = k' := by omega
        subst hk0_eq
        cases k0 with
        | zero =>
          simpa [Nat.zero_mul, Nat.shiftRight_zero] using hstep.2.2.2.2 rfl (by omega)
        | succ k'' =>
          have hprev := hstep.2.2.2.1 k'' rfl
          rwa [hshr] at hprev
    · cases htrue

theorem verifySpecMonoRow_props {EG rdepth : Nat} {T : QTree} {checkBase : Bool}
    (hmono : ∀ i, i ≤ EG → verifySpecMonoRow EG rdepth T checkBase i = true) :
    (∀ i1 i2 j1 j2, i1 ≤ i2 → i2 ≤ EG → j1 ≤ j2 → j2 ≤ 2 * EG →
      getCol BITS_R MASK_R (QTree.get rdepth T i1) j1 ≤ getCol BITS_R MASK_R (QTree.get rdepth T i2) j2) ∧
    (∀ i j, i ≤ EG → j ≤ 2 * EG → getCol BITS_R MASK_R (QTree.get rdepth T i) j ≤ SC) ∧
    (checkBase = true → ∀ i j, i ≤ EG → j ≤ 2 * EG →
      min ((i * SC) / EG) ((j * SC) / EG - SC) ≤ getCol BITS_R MASK_R (QTree.get rdepth T i) j) := by
  have hcell : ∀ i j, i ≤ EG → j ≤ 2 * EG →
      getCol BITS_R MASK_R (QTree.get rdepth T i) j ≤ SC ∧
      (1 ≤ i → getCol BITS_R MASK_R (QTree.get rdepth T (i - 1)) j ≤ getCol BITS_R MASK_R (QTree.get rdepth T i) j) ∧
      (1 ≤ j → getCol BITS_R MASK_R (QTree.get rdepth T i) (j - 1) ≤ getCol BITS_R MASK_R (QTree.get rdepth T i) j) ∧
      (checkBase = true → min ((i * SC) / EG) ((j * SC) / EG - SC) ≤ getCol BITS_R MASK_R (QTree.get rdepth T i) j) := by
    intro i j hi hj
    have hrow := hmono i hi
    unfold verifySpecMonoRow at hrow
    repeat rw [eagerReduce_eq] at hrow
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hrow
    have hg := verifySpecMonoRow_go_props EG checkBase i ((i * SC) / EG) (2 * EG + 1) 0 0
      (QTree.get rdepth T i) _ hrow j (by omega)
    simp only [Nat.zero_add] at hg
    have hgc : ∀ row c, getCol BITS_R MASK_R row c = Nat.land (Nat.shiftRight row (c * BITS_R)) MASK_R := by
      intro row c; rfl
    refine ⟨by rw [hgc]; exact hg.1, ?_, ?_, by intro hcb; rw [hgc]; exact hg.2.2.1 hcb⟩
    · intro hi1
      rw [hgc, hgc]
      have h1 := hg.2.1 (by omega)
      cases i with | zero => omega | succ i' => exact h1
    · intro hj1
      rw [hgc, hgc]
      exact hg.2.2.2.1 (j - 1) (by omega)
  refine ⟨?_, fun i j hi hj => (hcell i j hi hj).1, fun hcb i j hi hj => (hcell i j hi hj).2.2.2 hcb⟩
  intro i1 i2 j1 j2 hi12 hi2 hj12 hj2
  have hmono_j : ∀ i, i ≤ EG → getCol BITS_R MASK_R (QTree.get rdepth T i) j1 ≤
      getCol BITS_R MASK_R (QTree.get rdepth T i) j2 := fun i hi =>
    getCol_mono_of_adj (fun j hj1 hj2' => (hcell i j hi hj2').2.2.1 hj1) j1 j2 hj12 hj2
  have hmono_i : ∀ i1' i2', i1' ≤ i2' → i2' ≤ EG →
      getCol BITS_R MASK_R (QTree.get rdepth T i1') j2 ≤ getCol BITS_R MASK_R (QTree.get rdepth T i2') j2 := by
    intro i1' i2' h1 h2
    induction i2' with
    | zero =>
      have h0 : i1' = 0 := by omega
      subst h0; exact Nat.le_refl _
    | succ k ih =>
      by_cases he : i1' = k + 1
      · subst he; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) (by omega)) ((hcell (k + 1) j2 h2 hj2).2.1 (by omega))
  exact Nat.le_trans (hmono_j i1 (by omega)) (hmono_i i1 i2 hi12 hi2)

/-- Base-case exact sorting network satisfies `lkSpec2D` whenever `verifySpecMonoRow ... true` holds. -/
theorem lkSpec2D_base_sort {EG rdepth m : Nat} {T : QTree} {sortNet : List (Nat × Nat)}
    (hEG : 0 < EG) (hm : 0 < m)
    (hmono : ∀ i, i ≤ EG → verifySpecMonoRow EG rdepth T true i = true)
    (hs : IsSortingNet (2 * m) sortNet) (v : Nat → Bool) {a t : Nat}
    (ha : countOnesRange 0 m v * SC ≤ a * m)
    (ht : countOnesRange 0 (2 * m) v * SC ≤ t * m) :
    countOnesRange 0 m (applyCEs sortNet v) * SC ≤ lkSpec2D EG rdepth T a t * m := by
  have hSC_pos : 0 < SC := by decide
  have hstd : ∀ g ∈ sortNet, g.1 < g.2 ∧ g.2 < 2 * m := hs.1
  have hpref := countOnesRange_applyCEs_le_prefix (off := 0) (len := 2 * m) (k := m) (by omega)
    (fun g hg => ⟨Nat.zero_le _, (hstd g hg).1, by have := (hstd g hg).2; omega⟩) v
  have hsort_eq : countOnesRange 0 m (applyCEs sortNet v) = countOnesRange 0 (2 * m) v - m := by
    have h := sortingNet_ones_left (nL := m) (nR := m) (by simpa [show m + m = 2 * m by omega] using hs) v
    simpa [show m + m = 2 * m by omega] using h
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : countOnesRange 0 m v = 0 := by
      simp at ha; cases hc : countOnesRange 0 m v with
      | zero => rfl | succ k => rw [hc] at ha; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
    have : countOnesRange 0 m (applyCEs sortNet v) = 0 := by omega
    simp [this]
  · by_cases ht0 : t = 0
    · subst ht0
      have h0 : countOnesRange 0 (2 * m) v = 0 := by
        simp at ht; cases hc : countOnesRange 0 (2 * m) v with
        | zero => rfl | succ k => rw [hc] at ht; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
      have : countOnesRange 0 m (applyCEs sortNet v) = 0 := by omega
      simp [this]
    · unfold lkSpec2D
      rw [beq_eq_false.mpr ha0, beq_eq_false.mpr ht0, Bool.or_self]
      repeat rw [eagerReduce_eq]
      simp only [nat_mul_eq, natMin_eq_min]
      let i := min EG (ceilDiv (min a SC * EG) SC)
      let j := min (2 * EG) (ceilDiv (min t (2 * SC) * EG) SC)
      have hi_le : i ≤ EG := Nat.min_le_left ..
      have hj_le : j ≤ 2 * EG := Nat.min_le_left ..
      have hbase := (verifySpecMonoRow_props hmono).2.2 rfl i j hi_le hj_le
      have ha_le_i : min a SC ≤ (i * SC) / EG := by
        have hi_eq : i = ceilDiv (min a SC * EG) SC := by
          dsimp only [i]; apply Nat.min_eq_right
          rw [ceilDiv_le_iff hSC_pos]; exact Nat.mul_le_mul_right EG (Nat.min_le_right ..)
        rw [hi_eq, Nat.le_div_iff_mul_le hEG]
        have hsp := ceilDiv_spec (a := min a SC * EG) (b := SC) hSC_pos
        rw [Nat.mul_comm SC _] at hsp; exact hsp
      have ht_le_j : min t (2 * SC) ≤ (j * SC) / EG := by
        have hj_eq : j = ceilDiv (min t (2 * SC) * EG) SC := by
          dsimp only [j]; apply Nat.min_eq_right
          rw [ceilDiv_le_iff hSC_pos, show SC * (2 * EG) = 2 * SC * EG by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
          exact Nat.mul_le_mul_right EG (Nat.min_le_right ..)
        rw [hj_eq, Nat.le_div_iff_mul_le hEG]
        have hsp := ceilDiv_spec (a := min t (2 * SC) * EG) (b := SC) hSC_pos
        rw [Nat.mul_comm SC _] at hsp; exact hsp
      have hs_le_a : countOnesRange 0 m (applyCEs sortNet v) * SC ≤ min a SC * m := by
        have h1 : countOnesRange 0 m (applyCEs sortNet v) * SC ≤ a * m :=
          Nat.le_trans (Nat.mul_le_mul_right SC hpref) ha
        have h2 : countOnesRange 0 m (applyCEs sortNet v) * SC ≤ SC * m := by
          rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m _)
        by_cases h : a ≤ SC
        · rw [Nat.min_eq_left h]; exact h1
        · rw [Nat.min_eq_right (by omega)]; exact h2
      have hs_le_t : countOnesRange 0 m (applyCEs sortNet v) * SC ≤ (min t (2 * SC) - SC) * m := by
        rw [hsort_eq]
        have htot_le : countOnesRange 0 (2 * m) v * SC ≤ min t (2 * SC) * m := by
          have h2 : countOnesRange 0 (2 * m) v * SC ≤ (2 * SC) * m := by
            have := countOnesRange_le 0 (2 * m) v
            calc countOnesRange 0 (2 * m) v * SC ≤ (2 * m) * SC := Nat.mul_le_mul_right SC this
              _ = (2 * SC) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          by_cases h : t ≤ 2 * SC
          · rw [Nat.min_eq_left h]; exact ht
          · rw [Nat.min_eq_right (by omega)]; exact h2
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm SC m]
        omega
      have hs_le_min : countOnesRange 0 m (applyCEs sortNet v) * SC ≤
          min ((i * SC) / EG) ((j * SC) / EG - SC) * m := by
        have h1 := Nat.le_trans hs_le_a (Nat.mul_le_mul_right m ha_le_i)
        have h2 := Nat.le_trans hs_le_t (Nat.mul_le_mul_right m (Nat.sub_le_sub_right ht_le_j SC))
        by_cases h : (i * SC) / EG ≤ (j * SC) / EG - SC
        · rw [Nat.min_eq_left h]; exact h1
        · rw [Nat.min_eq_right (by omega)]; exact h2
      have hs_le_tab : countOnesRange 0 m (applyCEs sortNet v) * SC ≤
          getCol BITS_R MASK_R (QTree.get rdepth T i) j * m :=
        Nat.le_trans hs_le_min (Nat.mul_le_mul_right m hbase)
      have hs_le_a0 : countOnesRange 0 m (applyCEs sortNet v) * SC ≤ a * m :=
        Nat.le_trans (Nat.mul_le_mul_right SC hpref) ha
      by_cases h : a ≤ getCol BITS_R MASK_R (QTree.get rdepth T i) j
      · rw [Nat.min_eq_left h]; exact hs_le_a0
      · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hs_le_tab

/-- Clean extraction of `verifySpecStepRow.goQ` loop guarantee (zero duplication, fast elaboration). -/
theorem verifySpecStepRow_goQ_sound (EG rdepth NS s dH : Nat) (dsB : List Nat)
    (Rin : QTree) (Rnxt? : Option QTree) (invs a1v a2m dst remT : Nat) :
    ∀ qrem q,
      verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt? invs a1v a2m dst remT qrem q = true →
      ∀ q', q ≤ q' → q' < q + qrem →
        let xh := ceilDiv (a2m * (q' + 1)) NS
        let xl := (a2m * q') / NS
        let yh := remT - xl
        let st := min (2 * invs) (xh + min yh (bpSpill dsB yh))
        let sa := if dH = 0 then xh else min xh (ceilDiv (specEvalTab dH (s * st)) s)
        let v0 := ceilDiv (lkSpec2D EG rdepth Rin (s * sa) (s * st)) s
        a1v + xh ≤ dst ∨ a1v + sa ≤ dst ∨ a1v + v0 ≤ dst ∨
          (∃ Rn, Rnxt? = some Rn ∧ a1v + ceilDiv (lkSpec2D EG rdepth Rn (s * v0) (s * st)) s ≤ dst) := by
  intro qrem
  induction qrem with
  | zero => intro q _ q' h1 h2; omega
  | succ r ih =>
    intro q hgo q' h1 h2
    unfold verifySpecStepRow.goQ at hgo
    repeat rw [eagerReduce_eq] at hgo
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, natMin_eq_min] at hgo
    let xh := ceilDiv (a2m * (q + 1)) NS
    let xl := (a2m * q) / NS
    let yh := remT - xl
    let st := min (2 * invs) (xh + min yh (bpSpill dsB yh))
    let sa := if dH = 0 then xh else min xh (ceilDiv (specEvalTab dH (s * st)) s)
    let v0 := ceilDiv (lkSpec2D EG rdepth Rin (s * sa) (s * st)) s
    have htail : ∀ (Rnxt?' : Option QTree) (sa' : Nat),
        (match Nat.ble (a1v + sa') dst with
          | true => verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt?' invs a1v a2m dst remT r (q + 1)
          | false =>
            match Nat.ble (a1v + ceilDiv (lkSpec2D EG rdepth Rin (s * sa') (s * st)) s) dst with
            | true => verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt?' invs a1v a2m dst remT r (q + 1)
            | false =>
              match Rnxt?' with
              | none => false
              | some Rn =>
                match Nat.ble (a1v + eagerReduce (ceilDiv (lkSpec2D EG rdepth Rn (s * ceilDiv (lkSpec2D EG rdepth Rin (s * sa') (s * st)) s) (s * st)) s)) dst with
                | true => verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt?' invs a1v a2m dst remT r (q + 1)
                | false => false) = true →
        (a1v + xh ≤ dst ∨ a1v + sa' ≤ dst ∨ a1v + ceilDiv (lkSpec2D EG rdepth Rin (s * sa') (s * st)) s ≤ dst ∨
          (∃ Rn, Rnxt?' = some Rn ∧ a1v + ceilDiv (lkSpec2D EG rdepth Rn (s * ceilDiv (lkSpec2D EG rdepth Rin (s * sa') (s * st)) s) (s * st)) s ≤ dst)) ∧
        verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt?' invs a1v a2m dst remT r (q + 1) = true := by
      intro Rnxt?' sa' htm
      cases hb2 : Nat.ble (a1v + sa') dst
      · rw [hb2] at htm; dsimp only at htm
        cases hb3 : Nat.ble (a1v + ceilDiv (lkSpec2D EG rdepth Rin (s * sa') (s * st)) s) dst
        · rw [hb3] at htm; dsimp only at htm
          cases Rnxt?' with
          | none => cases htm
          | some Rn =>
            dsimp only at htm
            repeat rw [eagerReduce_eq] at htm
            cases hb4 : Nat.ble (a1v + ceilDiv (lkSpec2D EG rdepth Rn (s * ceilDiv (lkSpec2D EG rdepth Rin (s * sa') (s * st)) s) (s * st)) s) dst
            · rw [hb4] at htm; cases htm
            · rw [hb4] at htm; exact ⟨Or.inr (Or.inr (Or.inr ⟨Rn, rfl, Nat.ble_eq.mp hb4⟩)), htm⟩
        · rw [hb3] at htm; exact ⟨Or.inr (Or.inr (Or.inl (Nat.ble_eq.mp hb3))), htm⟩
      · rw [hb2] at htm; exact ⟨Or.inr (Or.inl (Nat.ble_eq.mp hb2)), htm⟩
    have hcur_and_next : (a1v + xh ≤ dst ∨ a1v + sa ≤ dst ∨ a1v + v0 ≤ dst ∨
        (∃ Rn, Rnxt? = some Rn ∧ a1v + ceilDiv (lkSpec2D EG rdepth Rn (s * v0) (s * st)) s ≤ dst)) ∧
        verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt? invs a1v a2m dst remT r (q + 1) = true := by
      cases hb1 : Nat.ble (a1v + xh) dst
      · rw [hb1] at hgo
        dsimp only at hgo
        repeat rw [eagerReduce_eq] at hgo
        cases hdH : dH with
        | zero =>
          subst hdH; exact htail Rnxt? xh hgo
        | succ dH' =>
          subst hdH; exact htail Rnxt? (min xh (ceilDiv (specEvalTab (dH' + 1) (s * st)) s)) hgo
      · rw [hb1] at hgo; exact ⟨Or.inl (Nat.ble_eq.mp hb1), hgo⟩
    by_cases hqq' : q' = q
    · subst hqq'; exact hcur_and_next.1
    · exact ih (q + 1) hcur_and_next.2 q' (by omega) (by omega)

/-- Non-exponential single-cell extraction from `verifySpecStepRow` (keeps all 11 `let`s shared). -/
theorem verifySpecStepRow_cell (EG rdepth NS s dH : Nat) (dsA dsB : List Nat)
    (Rin : QTree) (Rnxt? : Option QTree) (outT : QTree)
    (clampBox : Bool) (rADn rtDn dx i j : Nat)
    (hrow : verifySpecStepRow EG rdepth NS s dH dsA dsB Rin Rnxt? outT clampBox rADn rtDn dx i = true)
    (hj : j ≤ 2 * EG) :
    let invs := ceilDiv SC s
    let wA := ceilDiv ((s - 1) * SC) s
    let aGrid := ceilDiv (i * SC) EG
    let tGrid := ceilDiv (j * SC) EG
    let a1v := min aGrid (min wA (bpLeak dsA aGrid))
    let a2m := min (aGrid - a1v) invs
    let capRow := a1v + a2m
    let dst := getCol BITS_R MASK_R (QTree.get rdepth outT i) j
    (Nat.ble aGrid dst || Nat.ble tGrid dst || Nat.ble capRow dst ||
      (clampBox && Nat.ble aGrid rADn && Nat.ble tGrid rtDn && Nat.ble (muSC dx aGrid) dst)) = true ∨
    verifySpecStepRow.goQ EG rdepth NS s dH dsB Rin Rnxt? invs a1v a2m dst (tGrid - a1v) NS 0 = true := by
  intro invs wA aGrid tGrid a1v a2m capRow dst
  unfold verifySpecStepRow at hrow
  extract_lets invs0 wA0 a0 a1v0 a2m0 capRow0 inBoxA0 dxA0 outRow0 at hrow
  have hcell := allRange_true hrow j (Nat.zero_le j) (by simp only [nat_add_eq, nat_mul_eq]; omega)
  extract_lets dst0 t0 remT0 at hcell
  have e1 : invs0 = invs := eagerReduce_eq _
  have e2 : wA0 = wA := by dsimp only [wA0, wA]; rw [eagerReduce_eq, nat_mul_eq, nat_sub_eq]
  have e3 : a0 = aGrid := by dsimp only [a0, aGrid]; rw [eagerReduce_eq, nat_mul_eq]
  have e4 : a1v0 = a1v := by
    dsimp only [a1v0, a1v]; rw [eagerReduce_eq, natMin_eq_min, natMin_eq_min, e2, e3]
  have e5 : a2m0 = a2m := by
    dsimp only [a2m0, a2m]; rw [eagerReduce_eq, natMin_eq_min, nat_sub_eq, e1, e3, e4]
  have e6 : capRow0 = capRow := by
    dsimp only [capRow0, capRow]; rw [eagerReduce_eq, nat_add_eq, e4, e5]
  have e7 : inBoxA0 = (clampBox && Nat.ble aGrid rADn) := by
    dsimp only [inBoxA0]; rw [eagerReduce_eq, e3]
  have e8 : dxA0 = muSC dx aGrid := by
    dsimp only [dxA0]; rw [eagerReduce_eq, e3]
  have e9 : outRow0 = QTree.get rdepth outT i := eagerReduce_eq _
  have e10 : dst0 = dst := by dsimp only [dst0, dst]; rw [eagerReduce_eq, e9]
  have e11 : t0 = tGrid := by dsimp only [t0, tGrid]; rw [eagerReduce_eq, nat_mul_eq]
  cases htr : Nat.ble a0 dst0 || Nat.ble t0 dst0 || Nat.ble capRow0 dst0 ||
      (inBoxA0 && Nat.ble t0 rtDn && Nat.ble dxA0 dst0)
  · rw [htr] at hcell
    dsimp -zeta only at hcell
    have e12 : remT0 = tGrid - a1v := by dsimp only [remT0]; rw [eagerReduce_eq, nat_sub_eq, e11, e4]
    right
    rw [e1, e4, e5, e10, e12] at hcell
    exact hcell
  · left
    rw [e3, e6, e7, e8, e10, e11] at htr
    exact htr

/-- Soundness of one verified `verifySpecStepRow` step (handles both Step 2 with `Rnxt? = none`
    and Step 1 + Step 2 with `Rnxt? = some R2`!). -/
theorem verifySpecStepRow_sound {P : Nat → Prop} (oracle : TannerOracle P)
    {EG rdepth NS s dH : Nat} {dsA dsB : List Nat}
    {Rin outT : QTree} {Rnxt? : Option QTree} {clampBox : Bool} {rADn rtDn dx : Nat}
    (hEG : 0 < EG) (hNS : 0 < NS) (hs_eqA : 2 ^ dsA.length = s) (hs_eqB : 2 ^ dsB.length = s)
    (hPA : ∀ d ∈ dsA, P d) (hPB : ∀ d ∈ dsB, P d) (_hPH : dH ≠ 0 → P dH)
    (hstep : ∀ i, i ≤ EG →
      verifySpecStepRow EG rdepth NS s dH dsA dsB Rin Rnxt? outT clampBox rADn rtDn dx i = true)
    {m : Nat} (hm : 0 < m) (hSCm : SC ∣ m) (hdivA : 2 ^ dsA.length ∣ m) (hdivB : 2 ^ dsB.length ∣ m)
    {sub1 : List (Nat × Nat)}
    (hsub1_std : ∀ g ∈ sub1, g.1 < g.2 ∧ g.2 < 2 * (m / s))
    (hsub1_tab : ∀ u : Nat → Bool, ∀ a' t',
      countOnesRange 0 (m / s) u * SC ≤ a' * (m / s) →
      countOnesRange 0 (2 * (m / s)) u * SC ≤ t' * (m / s) →
      countOnesRange 0 (m / s) (applyCEs sub1 u) * SC ≤ lkSpec2D EG rdepth Rin a' t' * (m / s))
    {sub2 : List (Nat × Nat)}
    (hsub2_std : ∀ g ∈ sub2, g.1 < g.2 ∧ g.2 < 2 * (m / s))
    (hsub2_tab : ∀ Rn, Rnxt? = some Rn → ∀ u : Nat → Bool, ∀ a' t',
      countOnesRange 0 (m / s) u * SC ≤ a' * (m / s) →
      countOnesRange 0 (2 * (m / s)) u * SC ≤ t' * (m / s) →
      countOnesRange 0 (m / s) (applyCEs sub2 u) * SC ≤ lkSpec2D EG rdepth Rn a' t' * (m / s))
    (_hsub2_none : Rnxt? = none → sub2 = [])
    (hH_net : List (Nat × Nat))
    (hH_std : ∀ g ∈ hH_net, g.1 < g.2 ∧ g.2 < 2 * (m / s))
    (hH_spec : dH ≠ 0 → ∀ u : Nat → Bool, ∀ X,
      countOnesRange 0 (2 * (m / s)) u * SC ≤ X * (m / s) →
      countOnesRange 0 (m / s) (applyCEs hH_net u) * SC ≤ specEvalTab dH X * (m / s))
    (_hH_zero : dH = 0 → hH_net = [])
    (net : List (Nat × Nat))
    (hnet_eq : net =
      bpPeelRight oracle dsA hPA 0 m hm hdivA ++
      bpPeelLeft oracle dsB hPB m m hm hdivB ++
      shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2))
    (hbox : clampBox = true → ∀ v : Nat → Bool,
      countOnesRange 0 m v * SC ≤ rADn * m →
      countOnesRange 0 (2 * m) v * SC ≤ rtDn * m →
      countOnesRange 0 m (applyCEs net v) * SC ≤ dx * countOnesRange 0 m v)
    (v : Nat → Bool) {a t : Nat}
    (ha : countOnesRange 0 m v * SC ≤ a * m)
    (ht : countOnesRange 0 (2 * m) v * SC ≤ t * m) :
    countOnesRange 0 m (applyCEs net v) * SC ≤ lkSpec2D EG rdepth outT a t * m := by
  have hSC_pos : 0 < SC := by decide
  have hs_pos : 0 < s := by rw [← hs_eqA]; exact Nat.two_pow_pos _
  have hm_div : s * (m / s) = m := Nat.mul_div_cancel' (by rwa [← hs_eqA])
  have hms_pos : 0 < m / s := by
    cases h : m / s with | zero => rw [h, Nat.mul_zero] at hm_div; omega | succ _ => omega
  have hms_le : m / s ≤ m := Nat.div_le_self m s
  -- Standardness of `net` on `[0, 2*m)`
  have htail_std : ∀ g ∈ shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2),
      m - m / s ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < m + m / s := by
    intro g hg
    simp only [shiftNet, List.mem_map] at hg
    rcases hg with ⟨g', hg', rfl⟩
    have hgb : g'.1 < g'.2 ∧ g'.2 < 2 * (m / s) := by
      simp only [List.mem_append] at hg'
      rcases hg' with (h1 | h2) | h3
      · exact hH_std g' h1
      · exact hsub1_std g' h2
      · exact hsub2_std g' h3
    exact ⟨by omega, by omega, by omega⟩
  have hpeelA_rng := bpPeelRight_range oracle dsA hPA 0 m hm hdivA
  have hpeelB_rng := bpPeelLeft_range oracle dsB hPB m m hm hdivB
  have hnet_pref : countOnesRange 0 m (applyCEs net v) ≤ countOnesRange 0 m v := by
    rw [hnet_eq, applyCEs_append, applyCEs_append]
    let v1 := applyCEs (bpPeelRight oracle dsA hPA 0 m hm hdivA) v
    let v2 := applyCEs (bpPeelLeft oracle dsB hPB m m hm hdivB) v1
    have h1 : countOnesRange 0 m v1 = countOnesRange 0 m v := countOnesRange_applyCEs_inside hpeelA_rng v
    have h2 : countOnesRange 0 m v2 = countOnesRange 0 m v1 :=
      countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB_rng g hg; omega), Or.inr (by have := hpeelB_rng g hg; omega)⟩) v1
    have hsp_v2 : countOnesRange 0 m v2 = countOnesRange 0 (m - m / s) v2 + countOnesRange (m - m / s) (m / s) v2 := by
      simpa [Nat.sub_add_cancel hms_le] using countOnesRange_add 0 (m - m / s) (m / s) v2
    have hsp_out : countOnesRange 0 m (applyCEs (shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)) v2) =
        countOnesRange 0 (m - m / s) (applyCEs (shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)) v2) +
        countOnesRange (m - m / s) (m / s) (applyCEs (shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)) v2) := by
      simpa [Nat.sub_add_cancel hms_le] using countOnesRange_add 0 (m - m / s) (m / s) _
    have hout_A1 : countOnesRange 0 (m - m / s) (applyCEs (shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)) v2) =
        countOnesRange 0 (m - m / s) v2 :=
      countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := htail_std g hg; omega), Or.inr (by have := htail_std g hg; omega)⟩) v2
    have hle_A2 : countOnesRange (m - m / s) (m / s) (applyCEs (shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)) v2) ≤
        countOnesRange (m - m / s) (m / s) v2 :=
      countOnesRange_applyCEs_le_prefix (off := m - m / s) (len := 2 * (m / s)) (k := m / s) (by omega)
        (fun g hg => ⟨(htail_std g hg).1, (htail_std g hg).2.1, by have := (htail_std g hg).2.2; omega⟩) v2
    dsimp only [v1, v2] at h1 h2 hsp_v2 hsp_out hout_A1 hle_A2
    omega
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : countOnesRange 0 m v = 0 := by
      simp at ha; cases hc : countOnesRange 0 m v with
      | zero => rfl | succ k => rw [hc] at ha; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
    have : countOnesRange 0 m (applyCEs net v) = 0 := by omega
    simp [this]
  · by_cases ht0 : t = 0
    · subst ht0
      have h0 : countOnesRange 0 (2 * m) v = 0 := by
        simp at ht; cases hc : countOnesRange 0 (2 * m) v with
        | zero => rfl | succ k => rw [hc] at ht; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
      have hle : countOnesRange 0 m v ≤ countOnesRange 0 (2 * m) v := by
        rw [show 2 * m = m + m by omega, countOnesRange_add]; omega
      have : countOnesRange 0 m (applyCEs net v) = 0 := by omega
      simp [this]
    · unfold lkSpec2D
      rw [beq_eq_false.mpr ha0, beq_eq_false.mpr ht0, Bool.or_self]
      repeat rw [eagerReduce_eq]
      simp only [nat_mul_eq, natMin_eq_min]
      generalize hi_def : min EG (ceilDiv (min a SC * EG) SC) = i
      generalize hj_def : min (2 * EG) (ceilDiv (min t (2 * SC) * EG) SC) = j
      have hi_le : i ≤ EG := by rw [← hi_def]; exact Nat.min_le_left ..
      have hj_le : j ≤ 2 * EG := by rw [← hj_def]; exact Nat.min_le_left ..
      generalize hdst_def : getCol BITS_R MASK_R (QTree.get rdepth outT i) j = dst
      by_cases hmin_a : a ≤ dst
      · rw [Nat.min_eq_left hmin_a]
        exact Nat.le_trans (Nat.mul_le_mul_right SC hnet_pref) ha
      · rw [Nat.min_eq_right (by omega)]
        -- Extract cell `(i, j)` from `verifySpecStepRow` (non-exponential)!
        have hcell_or := verifySpecStepRow_cell EG rdepth NS s dH dsA dsB Rin Rnxt? outT clampBox rADn rtDn dx i j
          (hstep i hi_le) hj_le
        dsimp only at hcell_or
        rw [hdst_def] at hcell_or
        let invs := ceilDiv SC s
        let wA := ceilDiv ((s - 1) * SC) s
        let aGrid := ceilDiv (i * SC) EG
        let tGrid := ceilDiv (j * SC) EG
        let a1v := min aGrid (min wA (bpLeak dsA aGrid))
        let a2m := min (aGrid - a1v) invs
        let capRow := a1v + a2m
        -- Grid monotonicity: `min a SC ≤ aGrid` and `min t (2 * SC) ≤ tGrid`!
        have ha_grid : countOnesRange 0 m v * SC ≤ aGrid * m := by
          have h1 : countOnesRange 0 m v * SC ≤ min a SC * m := by
            have h2 : countOnesRange 0 m v * SC ≤ SC * m := by
              rw [Nat.mul_comm SC m]; exact Nat.mul_le_mul_right SC (countOnesRange_le 0 m v)
            by_cases h : a ≤ SC
            · rw [Nat.min_eq_left h]; exact ha
            · rw [Nat.min_eq_right (by omega)]; exact h2
          have h2 : min a SC ≤ aGrid := by
            have hi_eq : i = ceilDiv (min a SC * EG) SC := by
              rw [← hi_def]; apply Nat.min_eq_right
              rw [ceilDiv_le_iff hSC_pos]; exact Nat.mul_le_mul_right EG (Nat.min_le_right ..)
            have hsp1 := ceilDiv_spec (a := min a SC * EG) (b := SC) hSC_pos
            have hsp2 := ceilDiv_spec (a := i * SC) (b := EG) hEG
            rw [← hi_eq] at hsp1
            have : min a SC * EG ≤ aGrid * EG := by
              calc min a SC * EG ≤ SC * i := hsp1
                _ = i * SC := Nat.mul_comm ..
                _ ≤ EG * aGrid := hsp2
                _ = aGrid * EG := Nat.mul_comm ..
            exact Nat.le_of_mul_le_mul_right this hEG
          exact Nat.le_trans h1 (Nat.mul_le_mul_right m h2)
        have ht_grid : countOnesRange 0 (2 * m) v * SC ≤ tGrid * m := by
          have h1 : countOnesRange 0 (2 * m) v * SC ≤ min t (2 * SC) * m := by
            have h2 : countOnesRange 0 (2 * m) v * SC ≤ (2 * SC) * m := by
              have := countOnesRange_le 0 (2 * m) v
              calc countOnesRange 0 (2 * m) v * SC ≤ (2 * m) * SC := Nat.mul_le_mul_right SC this
                _ = (2 * SC) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            by_cases h : t ≤ 2 * SC
            · rw [Nat.min_eq_left h]; exact ht
            · rw [Nat.min_eq_right (by omega)]; exact h2
          have h2 : min t (2 * SC) ≤ tGrid := by
            have hj_eq : j = ceilDiv (min t (2 * SC) * EG) SC := by
              rw [← hj_def]; apply Nat.min_eq_right
              rw [ceilDiv_le_iff hSC_pos, show SC * (2 * EG) = 2 * SC * EG by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
              exact Nat.mul_le_mul_right EG (Nat.min_le_right ..)
            have hsp1 := ceilDiv_spec (a := min t (2 * SC) * EG) (b := SC) hSC_pos
            have hsp2 := ceilDiv_spec (a := j * SC) (b := EG) hEG
            rw [← hj_eq] at hsp1
            have : min t (2 * SC) * EG ≤ tGrid * EG := by
              calc min t (2 * SC) * EG ≤ SC * j := hsp1
                _ = j * SC := Nat.mul_comm ..
                _ ≤ EG * tGrid := hsp2
                _ = tGrid * EG := Nat.mul_comm ..
            exact Nat.le_of_mul_le_mul_right this hEG
          exact Nat.le_trans h1 (Nat.mul_le_mul_right m h2)
        rcases hcell_or.symm with hcell | htriv
        · -- Main non-trivial `goQ` branch!
          -- Split `net` execution: first `bpPeelRight dsA` on `[0, m)`, leaving `v1`!
          rw [hnet_eq, List.append_assoc, applyCEs_append]
          let v1 := applyCEs (bpPeelRight oracle dsA hPA 0 m hm hdivA) v
          let restNet := bpPeelLeft oracle dsB hPB m m hm hdivB ++ shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)
          have hrest_rng : ∀ g ∈ restNet,
              m - m / s ≤ g.1 ∧ g.1 < (m - m / s) + (m / s + m) ∧
              m - m / s ≤ g.2 ∧ g.2 < (m - m / s) + (m / s + m) := by
            intro g hg
            simp only [restNet, List.mem_append] at hg
            rcases hg with hB | hT
            · have := hpeelB_rng g hB; omega
            · have := htail_std g hT; omega
          have hv1_A1_untouched : countOnesRange 0 (m - m / s) (applyCEs restNet v1) =
              countOnesRange 0 (m - m / s) v1 :=
            countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hrest_rng g hg; omega), Or.inr (by have := hrest_rng g hg; omega)⟩) v1
          have hsp_final : countOnesRange 0 m (applyCEs restNet v1) =
              countOnesRange 0 (m - m / s) v1 + countOnesRange (m - m / s) (m / s) (applyCEs restNet v1) := by
            have := countOnesRange_add 0 (m - m / s) (m / s) (applyCEs restNet v1)
            rw [Nat.zero_add, Nat.sub_add_cancel hms_le] at this
            rw [this, hv1_A1_untouched]
          rw [hsp_final]
          -- Bound `a1 := countOnesRange 0 (m - m / s) v1` by `a1v * m`!
          have hv1_A : countOnesRange 0 m v1 = countOnesRange 0 m v := countOnesRange_applyCEs_inside hpeelA_rng v
          have hv1_B : countOnesRange m m v1 = countOnesRange m m v :=
            countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpeelA_rng g hg; omega), Or.inl (by have := hpeelA_rng g hg; omega)⟩) v
          have hv1_tot : countOnesRange 0 (2 * m) v1 = countOnesRange 0 (2 * m) v := by
            rw [show 2 * m = m + m by omega, countOnesRange_add, countOnesRange_add, Nat.zero_add, hv1_A, hv1_B]
          have ha1_le_a1v : countOnesRange 0 (m - m / s) v1 * SC ≤ a1v * m := by
            have h1 : countOnesRange 0 (m - m / s) v1 * SC ≤ aGrid * m := by
              have hle : countOnesRange 0 (m - m / s) v1 ≤ countOnesRange 0 m v1 := by
                have := countOnesRange_add 0 (m - m / s) (m / s) v1
                rw [Nat.sub_add_cancel hms_le] at this; omega
              exact Nat.le_trans (Nat.mul_le_mul_right SC hle) (by rw [hv1_A]; exact ha_grid)
            have h2 : countOnesRange 0 (m - m / s) v1 * SC ≤ wA * m := by
              have hle := countOnesRange_le 0 (m - m / s) v1
              have hsp := ceilDiv_spec (a := (s - 1) * SC) (b := s) hs_pos
              have hm_sub : s * (m - m / s) = (s - 1) * m := by
                rw [Nat.mul_sub, hm_div, Nat.sub_mul, Nat.one_mul]
              apply Nat.le_of_mul_le_mul_left _ hs_pos
              calc s * (countOnesRange 0 (m - m / s) v1 * SC)
                  = (s * countOnesRange 0 (m - m / s) v1) * SC := (Nat.mul_assoc ..).symm
                _ ≤ (s * (m - m / s)) * SC := Nat.mul_le_mul_right SC (Nat.mul_le_mul_left s hle)
                _ = ((s - 1) * SC) * m := by rw [hm_sub]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ ≤ (s * wA) * m := Nat.mul_le_mul_right m hsp
                _ = s * (wA * m) := Nat.mul_assoc ..
            have h3 : countOnesRange 0 (m - m / s) v1 * SC ≤ bpLeak dsA aGrid * m := by
              have := bpLeak_sound oracle dsA hPA 0 m aGrid hm hdivA v ha_grid
              rwa [hs_eqA] at this
            dsimp only [a1v]
            by_cases c1 : aGrid ≤ min wA (bpLeak dsA aGrid)
            · rw [Nat.min_eq_left c1]; exact h1
            · rw [Nat.min_eq_right (Nat.le_of_not_ge c1)]
              by_cases c2 : wA ≤ bpLeak dsA aGrid
              · rw [Nat.min_eq_left c2]; exact h2
              · rw [Nat.min_eq_right (Nat.le_of_not_ge c2)]; exact h3
          -- Apply `scaled_residual_drop_bound` to `restNet` on `[m - m / s, 2 * m)`!
          have ha_sp : countOnesRange 0 (m - m / s) v1 + countOnesRange (m - m / s) (m / s) v1 = countOnesRange 0 m v := by
            rw [← hv1_A]; simpa [Nat.sub_add_cancel hms_le] using (countOnesRange_add 0 (m - m / s) (m / s) v1).symm
          have ht_sp : countOnesRange 0 (m - m / s) v1 + countOnesRange (m - m / s) (m / s + m) v1 = countOnesRange 0 (2 * m) v := by
            rw [← hv1_tot]
            have h1 := countOnesRange_add 0 (m - m / s) (m / s + m) v1
            rw [Nat.zero_add, show (m - m / s) + (m / s + m) = 2 * m by omega] at h1; omega
          have hq_all : ∀ q', q' < NS →
              let xh := ceilDiv (a2m * (q' + 1)) NS
              let xl := (a2m * q') / NS
              let yh := (tGrid - a1v) - xl
              let st := min (2 * invs) (xh + min yh (bpSpill dsB yh))
              let sa := if dH = 0 then xh else min xh (ceilDiv (specEvalTab dH (s * st)) s)
              let v0 := ceilDiv (lkSpec2D EG rdepth Rin (s * sa) (s * st)) s
              a1v + xh ≤ dst ∨ a1v + sa ≤ dst ∨ a1v + v0 ≤ dst ∨
                (∃ Rn, Rnxt? = some Rn ∧ a1v + ceilDiv (lkSpec2D EG rdepth Rn (s * v0) (s * st)) s ≤ dst) :=
            fun q' hq' => verifySpecStepRow_goQ_sound EG rdepth NS s dH dsB Rin Rnxt? invs a1v a2m dst (tGrid - a1v)
              NS 0 hcell q' (Nat.zero_le _) (by rw [Nat.zero_add]; exact hq')
          have hdst_ge_a1v : a1v ≤ dst := by
            rcases hq_all 0 hNS with h | h | h | ⟨_, _, h⟩ <;> exact Nat.le_of_add_right_le h
          -- Now apply `scaled_residual_drop_bound` with `F := dst - a1v`!
          have hdrop := scaled_residual_drop_bound (off := m - m / s) (lenA := m / s) (lenB := m)
            hSCm hrest_rng v1 ha1_le_a1v (by rw [ha_sp]; exact ha_grid) (by rw [ht_sp]; exact ht_grid)
            (F := dst - a1v) (by
              intro u huA huT
              have huA_invs : countOnesRange (m - m / s) (m / s) u * SC ≤ invs * m := by
                have hle := countOnesRange_le (m - m / s) (m / s) u
                have hsp := ceilDiv_spec (a := SC) (b := s) hs_pos
                apply Nat.le_of_mul_le_mul_left _ hs_pos
                calc s * (countOnesRange (m - m / s) (m / s) u * SC)
                    = (s * countOnesRange (m - m / s) (m / s) u) * SC := (Nat.mul_assoc ..).symm
                  _ ≤ (s * (m / s)) * SC := Nat.mul_le_mul_right SC (Nat.mul_le_mul_left s hle)
                  _ = SC * m := by rw [hm_div, Nat.mul_comm]
                  _ ≤ (s * invs) * m := Nat.mul_le_mul_right m hsp
                  _ = s * (invs * m) := Nat.mul_assoc ..
              have huA_a2m : countOnesRange (m - m / s) (m / s) u * SC ≤ a2m * m := by
                dsimp only [a2m]
                by_cases h : aGrid - a1v ≤ invs
                · rw [Nat.min_eq_left h]; exact huA
                · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact huA_invs
              -- Choose slice `q < NS`:
              by_cases ha2m0 : a2m = 0
              · have hu0 : countOnesRange (m - m / s) (m / s) u = 0 := by
                  rw [ha2m0, Nat.zero_mul] at huA_a2m
                  cases hc : countOnesRange (m - m / s) (m / s) u with
                  | zero => rfl | succ k => rw [hc] at huA_a2m; have := Nat.mul_pos (by omega : 0 < k + 1) hSC_pos; omega
                have hle : countOnesRange (m - m / s) (m / s) (applyCEs restNet u) ≤ countOnesRange (m - m / s) (m / s) u := by
                  dsimp only [restNet]
                  rw [applyCEs_append]
                  have h1 : countOnesRange (m - m / s) (m / s) (applyCEs (bpPeelLeft oracle dsB hPB m m hm hdivB) u) =
                      countOnesRange (m - m / s) (m / s) u :=
                    countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB_rng g hg; omega), Or.inr (by have := hpeelB_rng g hg; omega)⟩) u
                  have h2 := countOnesRange_applyCEs_le_prefix (off := m - m / s) (len := 2 * (m / s)) (k := m / s) (by omega)
                    (fun g hg => ⟨(htail_std g hg).1, (htail_std g hg).2.1, by have := (htail_std g hg).2.2; omega⟩)
                    (applyCEs (bpPeelLeft oracle dsB hPB m m hm hdivB) u)
                  omega
                have : countOnesRange (m - m / s) (m / s) (applyCEs restNet u) = 0 := by omega
                simp [this]
              · have ha2mm_pos : 0 < a2m * m := Nat.mul_pos (by omega) hm
                let cA2 := countOnesRange (m - m / s) (m / s) u
                let q := min (NS - 1) ((cA2 * SC * NS) / (a2m * m))
                have hq_lt : q < NS := by have : q ≤ NS - 1 := Nat.min_le_left ..; omega
                let xh := ceilDiv (a2m * (q + 1)) NS
                let xl := (a2m * q) / NS
                let yh := (tGrid - a1v) - xl
                let st := min (2 * invs) (xh + min yh (bpSpill dsB yh))
                let sa := if dH = 0 then xh else min xh (ceilDiv (specEvalTab dH (s * st)) s)
                let v0 := ceilDiv (lkSpec2D EG rdepth Rin (s * sa) (s * st)) s
                have hxl : xl * m ≤ cA2 * SC := by
                  have hq_le : q * (a2m * m) ≤ cA2 * SC * NS :=
                    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)
                  apply Nat.le_of_mul_le_mul_right _ hNS
                  calc xl * m * NS = ((a2m * q) / NS * NS) * m := by simp [xl, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    _ ≤ (a2m * q) * m := Nat.mul_le_mul_right m (Nat.div_mul_le_self ..)
                    _ = q * (a2m * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    _ ≤ cA2 * SC * NS := hq_le
                have hxh : cA2 * SC ≤ xh * m := by
                  apply Nat.le_of_mul_le_mul_right _ hNS
                  have h1 : cA2 * SC * NS ≤ a2m * (q + 1) * m := by
                    dsimp only [q]
                    by_cases hcap : NS - 1 ≤ (cA2 * SC * NS) / (a2m * m)
                    · rw [Nat.min_eq_left hcap, Nat.sub_add_cancel (by omega)]
                      calc cA2 * SC * NS ≤ (a2m * m) * NS := Nat.mul_le_mul_right NS huA_a2m
                        _ = a2m * NS * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]
                      have hdm := Nat.div_add_mod (cA2 * SC * NS) (a2m * m)
                      have hmd := Nat.mod_lt (cA2 * SC * NS) ha2mm_pos
                      have : cA2 * SC * NS < ((cA2 * SC * NS) / (a2m * m) + 1) * (a2m * m) := by
                        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (a2m * m)]; omega
                      calc cA2 * SC * NS ≤ ((cA2 * SC * NS) / (a2m * m) + 1) * (a2m * m) := Nat.le_of_lt this
                        _ = a2m * ((cA2 * SC * NS) / (a2m * m) + 1) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  calc cA2 * SC * NS ≤ a2m * (q + 1) * m := h1
                    _ ≤ (NS * xh) * m := Nat.mul_le_mul_right m (ceilDiv_spec hNS)
                    _ = xh * m * NS := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                -- Execute `bpPeelLeft dsB` on `[m, 2*m)`, obtaining `uB`!
                let uB := applyCEs (bpPeelLeft oracle dsB hPB m m hm hdivB) u
                have huB_A2 : countOnesRange (m - m / s) (m / s) uB = cA2 :=
                  countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB_rng g hg; omega), Or.inr (by have := hpeelB_rng g hg; omega)⟩) u
                have hu_B_le : countOnesRange m m u * SC ≤ yh * m := by
                  have hsp_u : countOnesRange (m - m / s) (m / s + m) u = cA2 + countOnesRange m m u := by
                    simpa [Nat.sub_add_cancel hms_le] using countOnesRange_add (m - m / s) (m / s) m u
                  rw [hsp_u, Nat.add_mul] at huT
                  by_cases hle : xl ≤ tGrid - a1v
                  · have e1 : yh * m + xl * m = (tGrid - a1v) * m := by
                      rw [← Nat.add_mul]; dsimp only [yh]; rw [Nat.sub_add_cancel hle]
                    omega
                  · have hgt : (tGrid - a1v) * m < xl * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
                    omega
                have huB_B1 : countOnesRange m (m / s) uB * SC ≤ min yh (bpSpill dsB yh) * m := by
                  have h1 : countOnesRange m (m / s) uB * SC ≤ yh * m := by
                    have hle : countOnesRange m (m / s) uB ≤ countOnesRange m m uB := by
                      have := countOnesRange_add m (m / s) (m - m / s) uB
                      rw [Nat.add_sub_of_le hms_le] at this; omega
                    have hpres : countOnesRange m m uB = countOnesRange m m u :=
                      countOnesRange_applyCEs_inside hpeelB_rng u
                    exact Nat.le_trans (Nat.mul_le_mul_right SC (by omega)) hu_B_le
                  have h2 : countOnesRange m (m / s) uB * SC ≤ bpSpill dsB yh * m := by
                    have := bpSpill_sound oracle dsB hPB m m yh hm hdivB u hu_B_le
                    rwa [hs_eqB] at this
                  by_cases h : yh ≤ bpSpill dsB yh
                  · rw [Nat.min_eq_left h]; exact h1
                  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact h2
                -- Shift `uB` down to `0` (`uS i := uB (m - m / s + i)`) for `hH_net ++ sub1 ++ sub2`!
                let uS : Nat → Bool := fun i => uB (m - m / s + i)
                have huS_A2 : countOnesRange 0 (m / s) uS = cA2 := by
                  rw [← huB_A2]; apply sumFin_congr; intro k _; simp [uS]
                have huS_B1 : countOnesRange (m / s) (m / s) uS = countOnesRange m (m / s) uB := by
                  apply sumFin_congr; intro k _; simp [uS, show m - m / s + (m / s + k) = m + k by omega]
                have huS_tot : countOnesRange 0 (2 * (m / s)) uS * SC ≤ st * m := by
                  have hsp : countOnesRange 0 (2 * (m / s)) uS = cA2 + countOnesRange m (m / s) uB := by
                    rw [show 2 * (m / s) = m / s + m / s by omega, countOnesRange_add, Nat.zero_add, huS_A2, huS_B1]
                  have h1 : countOnesRange 0 (2 * (m / s)) uS * SC ≤ (xh + min yh (bpSpill dsB yh)) * m := by
                    rw [hsp, Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hxh huB_B1
                  have h2 : countOnesRange 0 (2 * (m / s)) uS * SC ≤ (2 * invs) * m := by
                    have hle := countOnesRange_le 0 (2 * (m / s)) uS
                    have hsp2 := ceilDiv_spec (a := SC) (b := s) hs_pos
                    apply Nat.le_of_mul_le_mul_left _ hs_pos
                    calc s * (countOnesRange 0 (2 * (m / s)) uS * SC)
                        = (s * countOnesRange 0 (2 * (m / s)) uS) * SC := (Nat.mul_assoc ..).symm
                      _ ≤ (s * (2 * (m / s))) * SC := Nat.mul_le_mul_right SC (Nat.mul_le_mul_left s hle)
                      _ = 2 * (SC * m) := by rw [← Nat.mul_left_comm, hm_div]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                      _ ≤ 2 * ((s * invs) * m) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hsp2)
                      _ = s * ((2 * invs) * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  dsimp only [st]
                  by_cases h : 2 * invs ≤ xh + min yh (bpSpill dsB yh)
                  · rw [Nat.min_eq_left h]; exact h2
                  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact h1
                -- Chain: `uS -> uH (after hH_net) -> u1 (after sub1) -> u2 (after sub2)`!
                let uH := applyCEs hH_net uS
                let u1 := applyCEs sub1 uH
                let u2 := applyCEs sub2 u1
                have hfin_eq : countOnesRange (m - m / s) (m / s) (applyCEs restNet u) = countOnesRange 0 (m / s) u2 := by
                  dsimp only [restNet, u2, u1, uH]
                  apply sumFin_congr; intro k _
                  have hsh := applyCEs_shift (m - m / s) (hH_net ++ sub1 ++ sub2) uB k
                  have hfun : (fun i => uB (i + (m - m / s))) = uS := by funext i; simp [uS, Nat.add_comm]
                  rw [hfun, Nat.add_comm k (m - m / s)] at hsh
                  simp only [Nat.zero_add, applyCEs_append] at hsh ⊢
                  rw [hsh]
                have hchain_le1 : countOnesRange 0 (m / s) u2 ≤ countOnesRange 0 (m / s) u1 :=
                  countOnesRange_applyCEs_le_prefix (off := 0) (len := 2 * (m / s)) (k := m / s) (by omega)
                    (fun g hg => ⟨Nat.zero_le _, (hsub2_std g hg).1, by have := (hsub2_std g hg).2; omega⟩) u1
                have hchain_le2 : countOnesRange 0 (m / s) u1 ≤ countOnesRange 0 (m / s) uH :=
                  countOnesRange_applyCEs_le_prefix (off := 0) (len := 2 * (m / s)) (k := m / s) (by omega)
                    (fun g hg => ⟨Nat.zero_le _, (hsub1_std g hg).1, by have := (hsub1_std g hg).2; omega⟩) uH
                have hchain_le3 : countOnesRange 0 (m / s) uH ≤ countOnesRange 0 (m / s) uS :=
                  countOnesRange_applyCEs_le_prefix (off := 0) (len := 2 * (m / s)) (k := m / s) (by omega)
                    (fun g hg => ⟨Nat.zero_le _, (hH_std g hg).1, by have := (hH_std g hg).2; omega⟩) uS
                have htot_uH : countOnesRange 0 (2 * (m / s)) uH = countOnesRange 0 (2 * (m / s)) uS :=
                  countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hH_std g hg).1 (hH_std g hg).2, (hH_std g hg).2⟩) uS
                have htot_u1 : countOnesRange 0 (2 * (m / s)) u1 = countOnesRange 0 (2 * (m / s)) uH :=
                  countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hsub1_std g hg).1 (hsub1_std g hg).2, (hsub1_std g hg).2⟩) uH
                -- Bound `uH`: `≤ sa * m`
                have huH_sa : countOnesRange 0 (m / s) uH * SC ≤ sa * m := by
                  dsimp only [sa]
                  by_cases hd0 : dH = 0
                  · simp only [hd0, ↓reduceIte]; exact Nat.le_trans (Nat.mul_le_mul_right SC hchain_le3) (by rw [huS_A2]; exact hxh)
                  · simp only [hd0, ↓reduceIte]
                    have h1 : countOnesRange 0 (m / s) uH * SC ≤ xh * m :=
                      Nat.le_trans (Nat.mul_le_mul_right SC hchain_le3) (by rw [huS_A2]; exact hxh)
                    have h2 : countOnesRange 0 (m / s) uH * SC ≤ ceilDiv (specEvalTab dH (s * st)) s * m := by
                      have hspec := hH_spec hd0 uS (s * st) (by
                        rw [show (s * st) * (m / s) = st * m by rw [Nat.mul_comm s st, Nat.mul_assoc, hm_div]]; exact huS_tot)
                      apply Nat.le_of_mul_le_mul_left _ hs_pos
                      calc s * (countOnesRange 0 (m / s) uH * SC)
                          ≤ s * (specEvalTab dH (s * st) * (m / s)) := Nat.mul_le_mul_left s hspec
                        _ = specEvalTab dH (s * st) * m := by rw [← Nat.mul_left_comm, hm_div]
                        _ ≤ (s * ceilDiv (specEvalTab dH (s * st)) s) * m := Nat.mul_le_mul_right m (ceilDiv_spec hs_pos)
                        _ = s * (ceilDiv (specEvalTab dH (s * st)) s * m) := Nat.mul_assoc ..
                    by_cases hm' : xh ≤ ceilDiv (specEvalTab dH (s * st)) s
                    · rw [Nat.min_eq_left hm']; exact h1
                    · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h2
                -- Bound `u1`: `≤ v0 * m`
                have hu1_v0 : countOnesRange 0 (m / s) u1 * SC ≤ v0 * m := by
                  have hsub := hsub1_tab uH (s * sa) (s * st)
                    (by rw [show (s * sa) * (m / s) = sa * m by rw [Nat.mul_comm s sa, Nat.mul_assoc, hm_div]]; exact huH_sa)
                    (by rw [htot_uH, show (s * st) * (m / s) = st * m by rw [Nat.mul_comm s st, Nat.mul_assoc, hm_div]]; exact huS_tot)
                  apply Nat.le_of_mul_le_mul_left _ hs_pos
                  calc s * (countOnesRange 0 (m / s) u1 * SC)
                      ≤ s * (lkSpec2D EG rdepth Rin (s * sa) (s * st) * (m / s)) := Nat.mul_le_mul_left s hsub
                    _ = lkSpec2D EG rdepth Rin (s * sa) (s * st) * m := by rw [← Nat.mul_left_comm, hm_div]
                    _ ≤ (s * v0) * m := Nat.mul_le_mul_right m (ceilDiv_spec hs_pos)
                    _ = s * (v0 * m) := Nat.mul_assoc ..
                rw [hfin_eq]
                rcases hq_all q hq_lt with h1 | h2 | h3 | ⟨Rn, hRn, h4⟩
                · exact Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hchain_le1 (Nat.le_trans hchain_le2 (Nat.le_trans hchain_le3 (by rw [huS_A2]; exact Nat.le_refl _)))))
                    (Nat.le_trans hxh (Nat.mul_le_mul_right m (Nat.le_sub_of_add_le' h1)))
                · exact Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hchain_le1 hchain_le2))
                    (Nat.le_trans huH_sa (Nat.mul_le_mul_right m (Nat.le_sub_of_add_le' h2)))
                · exact Nat.le_trans (Nat.mul_le_mul_right SC hchain_le1)
                    (Nat.le_trans hu1_v0 (Nat.mul_le_mul_right m (Nat.le_sub_of_add_le' h3)))
                · have hsub2 := hsub2_tab Rn hRn u1 (s * v0) (s * st)
                    (by rw [show (s * v0) * (m / s) = v0 * m by rw [Nat.mul_comm s v0, Nat.mul_assoc, hm_div]]; exact hu1_v0)
                    (by rw [htot_u1, htot_uH, show (s * st) * (m / s) = st * m by rw [Nat.mul_comm s st, Nat.mul_assoc, hm_div]]; exact huS_tot)
                  have hu2_v : countOnesRange 0 (m / s) u2 * SC ≤ ceilDiv (lkSpec2D EG rdepth Rn (s * v0) (s * st)) s * m := by
                    apply Nat.le_of_mul_le_mul_left _ hs_pos
                    calc s * (countOnesRange 0 (m / s) u2 * SC)
                        ≤ s * (lkSpec2D EG rdepth Rn (s * v0) (s * st) * (m / s)) := Nat.mul_le_mul_left s hsub2
                      _ = lkSpec2D EG rdepth Rn (s * v0) (s * st) * m := by rw [← Nat.mul_left_comm, hm_div]
                      _ ≤ (s * ceilDiv (lkSpec2D EG rdepth Rn (s * v0) (s * st)) s) * m := Nat.mul_le_mul_right m (ceilDiv_spec hs_pos)
                      _ = s * (ceilDiv (lkSpec2D EG rdepth Rn (s * v0) (s * st)) s * m) := Nat.mul_assoc ..
                  exact Nat.le_trans hu2_v (Nat.mul_le_mul_right m (Nat.le_sub_of_add_le' h4)))
          rw [Nat.add_sub_of_le hdst_ge_a1v] at hdrop
          exact hdrop
        · -- Early-exit trivial branches!
          simp only [Bool.or_eq_true, Bool.and_eq_true] at htriv
          rcases htriv with ((hA_le | hT_le) | hCap) | ⟨⟨⟨hcb, ha_box⟩, ht_box⟩, hdx_le⟩
          · exact Nat.le_trans (Nat.mul_le_mul_right SC hnet_pref)
              (Nat.le_trans ha_grid (Nat.mul_le_mul_right m (Nat.ble_eq.mp hA_le)))
          · have hle : countOnesRange 0 m v ≤ countOnesRange 0 (2 * m) v := by
              rw [show 2 * m = m + m by omega, countOnesRange_add]; omega
            exact Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hnet_pref hle))
              (Nat.le_trans ht_grid (Nat.mul_le_mul_right m (Nat.ble_eq.mp hT_le)))
          · -- `capRow = a1v + a2m ≤ dst`: note `ones(A)_out = a1 + a2_out ≤ a1 + min(a2, m/s)`!
            -- Since `a1 * SC ≤ a1v * m` and `a2_out ≤ m/s` (so `a2_out * SC ≤ invs * m`),
            -- and `a1 + a2_out ≤ a1 + a2 = ones(A) ≤ aGrid * m / SC`,
            -- either `aGrid - a1v ≤ invs` (so `capRow = aGrid`!) or `invs < aGrid - a1v` (so `capRow = a1v + invs`!).
            have hcap_le : capRow ≤ dst := Nat.ble_eq.mp hCap
            by_cases hcmp : aGrid - a1v ≤ invs
            · have ha1v_le_aG : a1v ≤ aGrid := Nat.min_le_left ..
              have hcap_eq : capRow = aGrid := by
                dsimp only [capRow, a2m]; rw [Nat.min_eq_left hcmp]; exact Nat.add_sub_of_le ha1v_le_aG
              rw [hcap_eq] at hcap_le
              exact Nat.le_trans (Nat.mul_le_mul_right SC hnet_pref)
                (Nat.le_trans ha_grid (Nat.mul_le_mul_right m hcap_le))
            · have hcap_eq : capRow = a1v + invs := by
                dsimp only [capRow, a2m]; rw [Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
              rw [hcap_eq] at hcap_le
              rw [hnet_eq, List.append_assoc, applyCEs_append]
              let v1 := applyCEs (bpPeelRight oracle dsA hPA 0 m hm hdivA) v
              let restNet := bpPeelLeft oracle dsB hPB m m hm hdivB ++ shiftNet (m - m / s) (hH_net ++ sub1 ++ sub2)
              have hrest_rng : ∀ g ∈ restNet,
                  m - m / s ≤ g.1 ∧ g.1 < (m - m / s) + (m / s + m) ∧
                  m - m / s ≤ g.2 ∧ g.2 < (m - m / s) + (m / s + m) := by
                intro g hg; simp only [restNet, List.mem_append] at hg
                rcases hg with hB | hT
                · have := hpeelB_rng g hB; omega
                · have := htail_std g hT; omega
              have hsp_f : countOnesRange 0 m (applyCEs restNet v1) =
                  countOnesRange 0 (m - m / s) v1 + countOnesRange (m - m / s) (m / s) (applyCEs restNet v1) := by
                have := countOnesRange_add 0 (m - m / s) (m / s) (applyCEs restNet v1)
                rw [Nat.zero_add, Nat.sub_add_cancel hms_le] at this
                rw [this, countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hrest_rng g hg; omega), Or.inr (by have := hrest_rng g hg; omega)⟩) v1]
              have ha1_le : countOnesRange 0 (m - m / s) v1 * SC ≤ a1v * m := by
                have h1 : countOnesRange 0 (m - m / s) v1 * SC ≤ aGrid * m := by
                  have hle : countOnesRange 0 (m - m / s) v1 ≤ countOnesRange 0 m v1 := by
                    have := countOnesRange_add 0 (m - m / s) (m / s) v1; rw [Nat.sub_add_cancel hms_le] at this; omega
                  exact Nat.le_trans (Nat.mul_le_mul_right SC hle) (by rw [countOnesRange_applyCEs_inside hpeelA_rng v]; exact ha_grid)
                have h2 : countOnesRange 0 (m - m / s) v1 * SC ≤ wA * m := by
                  have hle := countOnesRange_le 0 (m - m / s) v1
                  have hsp := ceilDiv_spec (a := (s - 1) * SC) (b := s) hs_pos
                  have hm_sub : s * (m - m / s) = (s - 1) * m := by rw [Nat.mul_sub, hm_div, Nat.sub_mul, Nat.one_mul]
                  apply Nat.le_of_mul_le_mul_left _ hs_pos
                  calc s * (countOnesRange 0 (m - m / s) v1 * SC) = (s * countOnesRange 0 (m - m / s) v1) * SC := (Nat.mul_assoc ..).symm
                    _ ≤ (s * (m - m / s)) * SC := Nat.mul_le_mul_right SC (Nat.mul_le_mul_left s hle)
                    _ = ((s - 1) * SC) * m := by rw [hm_sub]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    _ ≤ (s * wA) * m := Nat.mul_le_mul_right m hsp
                    _ = s * (wA * m) := Nat.mul_assoc ..
                have h3 : countOnesRange 0 (m - m / s) v1 * SC ≤ bpLeak dsA aGrid * m := by
                  have := bpLeak_sound oracle dsA hPA 0 m aGrid hm hdivA v ha_grid; rwa [hs_eqA] at this
                dsimp only [a1v]
                by_cases c1 : aGrid ≤ min wA (bpLeak dsA aGrid)
                · rw [Nat.min_eq_left c1]; exact h1
                · rw [Nat.min_eq_right (Nat.le_of_not_ge c1)]
                  by_cases c2 : wA ≤ bpLeak dsA aGrid
                  · rw [Nat.min_eq_left c2]; exact h2
                  · rw [Nat.min_eq_right (Nat.le_of_not_ge c2)]; exact h3
              have ha2_le : countOnesRange (m - m / s) (m / s) (applyCEs restNet v1) * SC ≤ invs * m := by
                have hle := countOnesRange_le (m - m / s) (m / s) (applyCEs restNet v1)
                have hsp := ceilDiv_spec (a := SC) (b := s) hs_pos
                apply Nat.le_of_mul_le_mul_left _ hs_pos
                calc s * (countOnesRange (m - m / s) (m / s) (applyCEs restNet v1) * SC)
                    = (s * countOnesRange (m - m / s) (m / s) (applyCEs restNet v1)) * SC := (Nat.mul_assoc ..).symm
                  _ ≤ (s * (m / s)) * SC := Nat.mul_le_mul_right SC (Nat.mul_le_mul_left s hle)
                  _ = SC * m := by rw [hm_div, Nat.mul_comm]
                  _ ≤ (s * invs) * m := Nat.mul_le_mul_right m hsp
                  _ = s * (invs * m) := Nat.mul_assoc ..
              rw [hsp_f, Nat.add_mul]
              exact Nat.le_trans (Nat.add_le_add ha1_le ha2_le) (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right m hcap_le)
          · -- Box contraction early exit!
            have hbx := hbox hcb v
              (Nat.le_trans ha_grid (Nat.mul_le_mul_right m (Nat.ble_eq.mp ha_box)))
              (Nat.le_trans ht_grid (Nat.mul_le_mul_right m (Nat.ble_eq.mp ht_box)))
            have hmul : countOnesRange 0 m (applyCEs net v) * SC ≤ muSC dx aGrid * m := by
              apply Nat.le_of_mul_le_mul_right _ hSC_pos
              calc countOnesRange 0 m (applyCEs net v) * SC * SC
                  ≤ (dx * countOnesRange 0 m v) * SC := Nat.mul_le_mul_right SC hbx
                _ = dx * (countOnesRange 0 m v * SC) := Nat.mul_assoc ..
                _ ≤ dx * (aGrid * m) := Nat.mul_le_mul_left dx ha_grid
                _ = (dx * aGrid) * m := (Nat.mul_assoc ..).symm
                _ ≤ (SC * muSC dx aGrid) * m := Nat.mul_le_mul_right m (muSC_spec dx aGrid)
                _ = muSC dx aGrid * m * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            exact Nat.le_trans hmul (Nat.mul_le_mul_right m (Nat.ble_eq.mp hdx_le))

/-- Bundled `SpecCert` certificate parameters for `RamEvS` and `MorgX` (`s1 = 2, s2 = 8`). -/
structure SpecCertBundle (P : Nat → Prop) where
  oracle : TannerOracle P
  d0 : Nat
  dH1 : Nat
  wA1 : List (Nat × Nat)
  dsB1 : List Nat
  wA2 : List (Nat × Nat)
  dsB2 : List Nat
  EG : Nat
  rdepth : Nat
  NS : Nat
  rADn : Nat
  rAUp : Nat
  rtDn : Nat
  rtUp : Nat
  a1 : Nat
  a2 : Nat
  dx : Nat
  R : QTree
  R2 : QTree
  stepCost16 : Nat
  hd0_P : P d0
  hdH1_P : P dH1
  hA1_len : wA1.length = 1
  hB1_len : dsB1.length = 1
  hA2_len : wA2.length = 3
  hB2_len : dsB2.length = 3
  hA1_P : ∀ d ∈ wA1.map Prod.fst, P d
  hB1_P : ∀ d ∈ dsB1, P d
  hA2_P : ∀ d ∈ wA2.map Prod.fst, P d
  hB2_P : ∀ d ∈ dsB2, P d
  hEG_pos : 0 < EG
  hNS_pos : 0 < NS
  hrA_le : rADn ≤ rAUp
  hrA_8 : rADn * 100 ≤ 8 * SC
  hrt_le : rtDn ≤ rtUp
  hrt_lt : rtDn < SC
  ha1_le : a1 ≤ SC
  ha2_le : a2 ≤ SC
  hdx_le : dx ≤ SC
  hcost_eq : ∀ m, 16 ∣ m →
    16 * (bpCost (wA1.map Prod.fst) m + bpCost dsB1 m + dH1 * (m / 2) +
          bpCost (wA2.map Prod.fst) (m / 2) + bpCost dsB2 (m / 2)) ≤ stepCost16 * m
  hspec_d0 : specEvalTab d0 rtUp ≤ rADn
  hspec_dH1 : specEvalTab dH1 rtUp ≤ rADn
  hslope1 : bpSlopeWithWits wA1 8 100 a1 = true
  hslope2 : bpSlopeWithWits wA2 (muSC dx rAUp) SC a2 = true
  hfp : a1 + muSC (muSC (SC - a1) dx) (a2 + muSC (SC - a2) dx) ≤ dx
  h8dx : 8 * dx ≤ SC
  hpeelB1 : checkSpecPeelB dsB1 2 rAUp rtUp rtDn 64 = true
  hpeelB2 : checkSpecPeelB dsB2 8 (muSC dx rAUp) rtUp rtDn 64 = true
  hMono : ∀ i, i ≤ EG →
    verifySpecMonoRow EG rdepth R true i = true ∧ verifySpecMonoRow EG rdepth R2 false i = true
  hKT1 : ∀ i, i ≤ EG →
    verifySpecStepRow EG rdepth NS 2 dH1 (wA1.map Prod.fst) dsB1 R (some R2) R true rADn rtDn dx i = true
  hKT2 : ∀ i, i ≤ EG →
    verifySpecStepRow EG rdepth NS 8 0 (wA2.map Prod.fst) dsB2 R none R2 false rADn rtDn dx i = true

/-- **Main `SpecCert` `AttRec_2` Theorem (all `e ≥ 20`, `m = 2^e`):**
    Produces `net` on `2 * 2^e` wires with exact cost bound `7 * net.length * 2^e ≤ stepCost16 * 2^e * 2^e + 7 * 225000 * 3^e`,
    box contraction `ones(A_out) * SC ≤ dx * ones(A_in)`, AND global 2D table bound `lkSpec2D EG rdepth R a t`! -/
theorem exists_spec_attrec2 {P : Nat → Prop} (B : SpecCertBundle P) :
    ∀ e : Nat, 20 ≤ e →
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
        7 * net.length * 2 ^ e ≤ B.stepCost16 * 2 ^ e * 2 ^ e + 7 * 225000 * 3 ^ e ∧
        (∀ v : Nat → Bool,
          countOnesRange 0 (2 ^ e) v * SC ≤ B.rADn * 2 ^ e →
          countOnesRange 0 (2 * 2 ^ e) v * SC ≤ B.rtDn * 2 ^ e →
          countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ B.dx * countOnesRange 0 (2 ^ e) v) ∧
        (∀ v : Nat → Bool, ∀ a t,
          countOnesRange 0 (2 ^ e) v * SC ≤ a * 2 ^ e →
          countOnesRange 0 (2 * 2 ^ e) v * SC ≤ t * 2 ^ e →
          countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ lkSpec2D B.EG B.rdepth B.R a t * 2 ^ e) := by
  have hSC_pos : 0 < SC := by decide
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro he20
    let m := 2 ^ e
    have hm_pos : 0 < m := Nat.two_pow_pos e
    have hSCm : SC ∣ m := by
      have : SC = 2 ^ 20 := by decide
      rw [this]; exact Nat.pow_dvd_pow 2 he20
    by_cases hbase : e < 24
    · -- Base case `20 ≤ e ≤ 23`: exact `bitonicSort 0 (e + 1)` on `2 * 2^e = 2^(e + 1)` wires!
      let net := bitonicSort 0 (e + 1)
      have h2m : 2 ^ (e + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ, Nat.mul_comm]
      have hsort : IsSortingNet (2 * m) net := by rw [← h2m]; exact bitonicSort_isSortingNet (e + 1)
      refine ⟨net, hsort.1, ?_, ?_, ?_⟩
      · -- Cost check for `e ∈ {20, 21, 22, 23}`: `net.length = (e + 1) * (e + 2) * 2^e / 2 ≤ 300 * 2^e`,
        -- and `300 * 2^e * 2^e ≤ 225000 * 3^e`!
        have hlen := bitonicSort_length 0 (e + 1)
        have hlen_le : net.length ≤ 300 * 2 ^ e := by
          rw [h2m] at hlen
          have he24 : (e + 1) * (e + 2) ≤ 24 * 25 := Nat.mul_le_mul (by omega) (by omega)
          have h1 : 4 * net.length ≤ (24 * 25) * (2 * 2 ^ e) := by
            rw [hlen]; exact Nat.mul_le_mul_right _ he24
          omega
        have hbase_num : 300 * 2 ^ e * 2 ^ e ≤ 225000 * 3 ^ e := by
          have : e = 20 ∨ e = 21 ∨ e = 22 ∨ e = 23 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        have h1 : 7 * net.length * 2 ^ e ≤ 7 * (300 * 2 ^ e) * 2 ^ e :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hlen_le)
        have h2 : 7 * (300 * 2 ^ e) * 2 ^ e ≤ 7 * 225000 * 3 ^ e := by
          calc 7 * (300 * 2 ^ e) * 2 ^ e = 7 * (300 * 2 ^ e * 2 ^ e) := by simp [Nat.mul_assoc]
            _ ≤ 7 * (225000 * 3 ^ e) := Nat.mul_le_mul_left 7 hbase_num
            _ = 7 * 225000 * 3 ^ e := (Nat.mul_assoc ..).symm
        omega
      · intro v _ ht
        have htot_lt : countOnesRange 0 (2 * m) v < m := by
          have h1 : countOnesRange 0 (2 * m) v * SC < SC * m :=
            Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_right B.hrt_lt hm_pos)
          rw [Nat.mul_comm SC m] at h1
          exact Nat.lt_of_mul_lt_mul_right h1
        have h0 : countOnesRange 0 m (applyCEs net v) = 0 := by
          have hs1 := sortingNet_ones_left (nL := m) (nR := m) (by simpa [show m + m = 2 * m by omega] using hsort) v
          rw [show m + m = 2 * m by omega] at hs1
          rw [hs1]; omega
        dsimp only [m] at h0; rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      · intro v a t ha ht
        exact lkSpec2D_base_sort B.hEG_pos hm_pos (fun i hi => (B.hMono i hi).1) hsort v ha ht
    · -- Recursive case `e ≥ 24`: Call 1 at `e - 1` (`m / 2`), Call 2 at `e - 4` (`m / 16`)!
      have he24 : 24 ≤ e := by omega
      rcases ih (e - 1) (by omega) (by omega) with ⟨sub1, hsub1_std, hsub1_len, hsub1_box, hsub1_tab⟩
      rcases ih (e - 4) (by omega) (by omega) with ⟨sub2core, hsub2c_std, hsub2c_len, hsub2c_box, hsub2c_tab⟩
      have hm2_eq : 2 ^ (e - 1) = m / 2 := by
        dsimp only [m]
        have : 2 ^ e = 2 ^ (e - 1) * 2 := by
          calc 2 ^ e = 2 ^ ((e - 1) + 1) := by congr 1; omega
            _ = 2 ^ (e - 1) * 2 := Nat.pow_succ ..
        rw [this, Nat.mul_div_cancel _ (by omega : 0 < 2)]
      have hm16_eq : 2 ^ (e - 4) = (m / 2) / 8 := by
        have : 2 ^ (e - 1) = 2 ^ (e - 4) * 8 := by
          calc 2 ^ (e - 1) = 2 ^ ((e - 4) + 3) := by congr 1; omega
            _ = 2 ^ (e - 4) * 2 ^ 3 := Nat.pow_add ..
        rw [← hm2_eq, this, Nat.mul_div_cancel _ (by omega : 0 < 8)]
      have hm2_pos : 0 < m / 2 := by rw [← hm2_eq]; exact Nat.two_pow_pos _
      have hm16_pos : 0 < (m / 2) / 8 := by rw [← hm16_eq]; exact Nat.two_pow_pos _
      have hdiv16 : 16 ∣ m := by
        have : (16 : Nat) = 2 ^ 4 := by decide
        rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
      have hdivA1 : 2 ^ (B.wA1.map Prod.fst).length ∣ m := by
        rw [List.length_map, B.hA1_len]; exact Nat.pow_dvd_pow 2 (by omega)
      have hdivB1 : 2 ^ B.dsB1.length ∣ m := by
        rw [B.hB1_len]; exact Nat.pow_dvd_pow 2 (by omega)
      have hdivA2 : 2 ^ (B.wA2.map Prod.fst).length ∣ m / 2 := by
        rw [List.length_map, B.hA2_len, ← hm2_eq]; exact Nat.pow_dvd_pow 2 (by omega)
      have hdivB2 : 2 ^ B.dsB2.length ∣ m / 2 := by
        rw [B.hB2_len, ← hm2_eq]; exact Nat.pow_dvd_pow 2 (by omega)
      have hSCm2 : SC ∣ m / 2 := by
        rw [← hm2_eq]
        have hSC20 : SC = 2 ^ 20 := by decide
        rw [hSC20]; exact Nat.pow_dvd_pow 2 (by omega)
      -- Fetch `dH1` halver on `(m / 2, m / 2)` from `B.oracle`:
      have hH1_spec := B.oracle (m / 2) B.dH1 hm2_pos B.hdH1_P
      let H1 := hH1_spec.1
      have hH1_mf := hH1_spec.2.1
      have hH1_len := hH1_spec.2.2.1
      have hH1_tan := hH1_spec.2.2.2
      have hH1_std : ∀ g ∈ H1, g.1 < g.2 ∧ g.2 < 2 * (m / 2) :=
        fun g hg => ⟨Nat.lt_of_lt_of_le (hH1_mf.1 g hg).1 (hH1_mf.1 g hg).2.1, (hH1_mf.1 g hg).2.2⟩
      -- Assemble Step 2 network `step2` on `2 * (m / 2)` wires!
      let peelA2 := bpPeelRight B.oracle (B.wA2.map Prod.fst) B.hA2_P 0 (m / 2) hm2_pos hdivA2
      let peelB2 := bpPeelLeft B.oracle B.dsB2 B.hB2_P (m / 2) (m / 2) hm2_pos hdivB2
      let step2 := peelA2 ++ peelB2 ++ shiftNet (m / 2 - (m / 2) / 8) ([] ++ sub2core ++ [])
      have hstep2_std : ∀ g ∈ step2, g.1 < g.2 ∧ g.2 < 2 * (m / 2) := by
        intro g hg
        simp only [step2, List.mem_append, List.nil_append, List.append_nil, shiftNet, List.mem_map] at hg
        rcases hg with (h1 | h2) | ⟨g', hg', rfl⟩
        · have h := bpPeelRight_valid B.oracle (B.wA2.map Prod.fst) B.hA2_P 0 (m / 2) hm2_pos hdivA2 g h1
          have hr := bpPeelRight_range B.oracle (B.wA2.map Prod.fst) B.hA2_P 0 (m / 2) hm2_pos hdivA2 g h1
          exact ⟨h, by omega⟩
        · have h := bpPeelLeft_valid B.oracle B.dsB2 B.hB2_P (m / 2) (m / 2) hm2_pos hdivB2 g h2
          have hr := bpPeelLeft_range B.oracle B.dsB2 B.hB2_P (m / 2) (m / 2) hm2_pos hdivB2 g h2
          exact ⟨h, by omega⟩
        · have h := hsub2c_std g' hg'
          rw [hm16_eq] at h
          have : (m / 2) / 8 ≤ m / 2 := Nat.div_le_self ..
          exact ⟨by omega, by omega⟩
      -- Prove Step 2 satisfies `R2` table via `verifySpecStepRow_sound`!
      have hstep2_tab : ∀ u : Nat → Bool, ∀ a' t',
          countOnesRange 0 (m / 2) u * SC ≤ a' * (m / 2) →
          countOnesRange 0 (2 * (m / 2)) u * SC ≤ t' * (m / 2) →
          countOnesRange 0 (m / 2) (applyCEs step2 u) * SC ≤ lkSpec2D B.EG B.rdepth B.R2 a' t' * (m / 2) := by
        intro u a' t' ha' ht'
        exact verifySpecStepRow_sound B.oracle B.hEG_pos B.hNS_pos
          (by rw [List.length_map, B.hA2_len]) (by rw [B.hB2_len])
          B.hA2_P B.hB2_P (fun h => absurd rfl h) B.hKT2 hm2_pos hSCm2 hdivA2 hdivB2
          (sub1 := sub2core) (by rw [← hm16_eq]; exact hsub2c_std)
          (by rw [← hm16_eq]; exact hsub2c_tab)
          (sub2 := []) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl)
          [] (fun _ h => by cases h) (fun h => absurd rfl h) (fun _ => rfl)
          step2 rfl (fun h => by cases h) u ha' ht'
      -- Assemble full `net` on `2 * m` wires!
      let peelA1 := bpPeelRight B.oracle (B.wA1.map Prod.fst) B.hA1_P 0 m hm_pos hdivA1
      let peelB1 := bpPeelLeft B.oracle B.dsB1 B.hB1_P m m hm_pos hdivB1
      let net := peelA1 ++ peelB1 ++ shiftNet (m - m / 2) (H1 ++ sub1 ++ step2)
      have hnet_std : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * m := by
        intro g hg
        simp only [net, List.mem_append, shiftNet, List.mem_map] at hg
        rcases hg with (h1 | h2) | ⟨g', hg', rfl⟩
        · have h := bpPeelRight_valid B.oracle (B.wA1.map Prod.fst) B.hA1_P 0 m hm_pos hdivA1 g h1
          have hr := bpPeelRight_range B.oracle (B.wA1.map Prod.fst) B.hA1_P 0 m hm_pos hdivA1 g h1
          exact ⟨h, by omega⟩
        · have h := bpPeelLeft_valid B.oracle B.dsB1 B.hB1_P m m hm_pos hdivB1 g h2
          have hr := bpPeelLeft_range B.oracle B.dsB1 B.hB1_P m m hm_pos hdivB1 g h2
          exact ⟨h, by omega⟩
        · have hgb : g'.1 < g'.2 ∧ g'.2 < 2 * (m / 2) := by
            rcases hg' with (ha | hb) | hc
            · exact hH1_std g' ha
            · rw [← hm2_eq]; exact hsub1_std g' hb
            · exact hstep2_std g' hc
          have : m / 2 ≤ m := Nat.div_le_self ..
          have : 2 * (m / 2) = m := Nat.mul_div_cancel' (Nat.dvd_trans (by decide : 2 ∣ 16) hdiv16)
          exact ⟨by omega, by omega⟩
      -- Prove box contraction of `net`!
      have hnet_box : ∀ v : Nat → Bool,
          countOnesRange 0 m v * SC ≤ B.rADn * m →
          countOnesRange 0 (2 * m) v * SC ≤ B.rtDn * m →
          countOnesRange 0 m (applyCEs net v) * SC ≤ B.dx * countOnesRange 0 m v := by
        intro v ha_box ht_box
        have hm_half2 : 2 * (m / 2) = m := Nat.mul_div_cancel' (Nat.dvd_trans (by decide : 2 ∣ 16) hdiv16)
        have hm2_oct8 : 8 * ((m / 2) / 8) = m / 2 :=
          Nat.mul_div_cancel' (by rw [show (8 : Nat) = 2 ^ B.dsB2.length by rw [B.hB2_len]]; exact hdivB2)
        have hpeelA1_rng := bpPeelRight_range B.oracle (B.wA1.map Prod.fst) B.hA1_P 0 m hm_pos hdivA1
        have hpeelB1_rng := bpPeelLeft_range B.oracle B.dsB1 B.hB1_P m m hm_pos hdivB1
        -- Step 1A: `peelA1` on `A` (`[0, m)`)
        let v1 := applyCEs peelA1 v
        have ha_8_100 : countOnesRange 0 m v * 100 ≤ 8 * m := by
          apply Nat.le_of_mul_le_mul_right _ hSC_pos
          calc countOnesRange 0 m v * 100 * SC = (countOnesRange 0 m v * SC) * 100 := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (B.rADn * m) * 100 := Nat.mul_le_mul_right 100 ha_box
            _ = (B.rADn * 100) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (8 * SC) * m := Nat.mul_le_mul_right m B.hrA_8
            _ = 8 * m * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hsl1 := bpSlopeWithWits_sound B.oracle B.wA1 B.hA1_P 8 100 B.a1 0 m hm_pos hdivA1 B.hslope1 v ha_8_100
        rw [List.length_map, B.hA1_len] at hsl1
        have hA1_le_a0 : countOnesRange 0 (m - m / 2) v1 ≤ countOnesRange 0 m v := by
          rw [← countOnesRange_applyCEs_inside hpeelA1_rng v]
          have := countOnesRange_add 0 (m - m / 2) (m / 2) v1
          rw [Nat.zero_add, Nat.sub_add_cancel (Nat.div_le_self ..)] at this
          dsimp only [v1, peelA1] at this ⊢; omega
        have hA2_eq : countOnesRange (m - m / 2) (m / 2) v1 = countOnesRange 0 m v - countOnesRange 0 (m - m / 2) v1 := by
          have := countOnesRange_add 0 (m - m / 2) (m / 2) v1
          rw [Nat.zero_add, Nat.sub_add_cancel (Nat.div_le_self ..), countOnesRange_applyCEs_inside hpeelA1_rng v] at this
          omega
        -- Step 1B: `peelB1` on `B` (`[m, 2 * m)`)
        let v2 := applyCEs peelB1 v1
        have hv1_B : countOnesRange m m v1 = countOnesRange m m v :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpeelA1_rng g hg; omega), Or.inl (by have := hpeelA1_rng g hg; omega)⟩) v
        have hv2_A1 : countOnesRange 0 (m - m / 2) v2 = countOnesRange 0 (m - m / 2) v1 :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB1_rng g hg; omega), Or.inr (by have := hpeelB1_rng g hg; omega)⟩) v1
        have hv2_A2 : countOnesRange (m - m / 2) (m / 2) v2 = countOnesRange (m - m / 2) (m / 2) v1 :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB1_rng g hg; omega), Or.inr (by have := hpeelB1_rng g hg; omega)⟩) v1
        have hA2_rAUp : countOnesRange (m - m / 2) (m / 2) v1 * SC ≤ B.rAUp * m :=
          Nat.le_trans (Nat.mul_le_mul_right SC (by omega : countOnesRange (m - m / 2) (m / 2) v1 ≤ countOnesRange 0 m v))
            (Nat.le_trans ha_box (Nat.mul_le_mul_right m B.hrA_le))
        have hA2B_rtUp : (countOnesRange (m - m / 2) (m / 2) v1 + countOnesRange m m v1) * SC ≤ B.rtUp * m := by
          have hle : countOnesRange (m - m / 2) (m / 2) v1 + countOnesRange m m v1 ≤ countOnesRange 0 (2 * m) v := by
            rw [hv1_B, show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add]; omega
          exact Nat.le_trans (Nat.mul_le_mul_right SC hle) (Nat.le_trans ht_box (Nat.mul_le_mul_right m B.hrt_le))
        have hpb1 := checkSpecPeelB_sound B.oracle B.dsB1 B.hB1_P B.rAUp B.rtUp B.rtDn 64 m m
          (countOnesRange (m - m / 2) (m / 2) v1) hm_pos (by omega) hdivB1 (by rw [B.hB1_len]; exact B.hpeelB1) v1 hA2_rAUp hA2B_rtUp
        rw [B.hB1_len] at hpb1
        -- Shift to `u0` on `2 * (m / 2)` wires at `m - m / 2`:
        let u0 : Nat → Bool := fun i => v2 (m - m / 2 + i)
        have hu0_A2 : countOnesRange 0 (m / 2) u0 = countOnesRange (m - m / 2) (m / 2) v1 := by
          rw [← hv2_A2]; apply sumFin_congr; intro k _; simp [u0]
        have hu0_B1 : countOnesRange (m / 2) (m / 2) u0 = countOnesRange m (m / 2) v2 := by
          apply sumFin_congr; intro k _; simp [u0, show m - m / 2 + (m / 2 + k) = m + k by omega]
        have hu0_tot_rtDn : countOnesRange 0 (2 * (m / 2)) u0 * SC ≤ B.rtDn * (m / 2) := by
          have hsp : countOnesRange 0 (2 * (m / 2)) u0 = countOnesRange (m - m / 2) (m / 2) v1 + countOnesRange m (m / 2) v2 := by
            rw [show 2 * (m / 2) = m / 2 + m / 2 by omega, countOnesRange_add, Nat.zero_add, hu0_A2, hu0_B1]
          rw [hsp]
          apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2)
          calc 2 * ((countOnesRange (m - m / 2) (m / 2) v1 + countOnesRange m (m / 2) v2) * SC)
              = 2 * (countOnesRange (m - m / 2) (m / 2) v1 + countOnesRange m (m / 2) v2) * SC := (Nat.mul_assoc ..).symm
            _ ≤ B.rtDn * m := hpb1
            _ = 2 * (B.rtDn * (m / 2)) := by rw [← hm_half2]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        -- Step 1C: `H1` on `u0` -> `u1`!
        let u1 := applyCEs H1 u0
        have hu1_le_u0 : countOnesRange 0 (m / 2) u1 ≤ countOnesRange 0 (m / 2) u0 :=
          Nat.le_trans (firstMatching_min_ones hH1_mf u0) (Nat.min_le_left ..)
        have hu1_rADn : countOnesRange 0 (m / 2) u1 * SC ≤ B.rADn * (m / 2) := by
          have h1 := (specEvalTab_sound hm2_pos hH1_mf hH1_tan u0).1
            (Nat.le_trans hu0_tot_rtDn (Nat.mul_le_mul_right _ B.hrt_le))
          exact Nat.le_trans h1 (Nat.mul_le_mul_right _ B.hspec_dH1)
        have hu1_tot_rtDn : countOnesRange 0 (2 * (m / 2)) u1 * SC ≤ B.rtDn * (m / 2) := by
          have := countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hH1_std g hg).1 (hH1_std g hg).2, (hH1_std g hg).2⟩) u0
          rw [this]; exact hu0_tot_rtDn
        -- Step 1D: Call 1 (`sub1`) on `u1` -> `u2`!
        let u2 := applyCEs sub1 u1
        have hu2_dx : countOnesRange 0 (m / 2) u2 * SC ≤ B.dx * countOnesRange 0 (m / 2) u1 := by
          rw [← hm2_eq] at hu1_rADn hu1_tot_rtDn ⊢
          exact hsub1_box u1 hu1_rADn hu1_tot_rtDn
        have hu2_dx_u0 : countOnesRange 0 (m / 2) u2 * SC ≤ B.dx * countOnesRange 0 (m / 2) u0 :=
          Nat.le_trans hu2_dx (Nat.mul_le_mul_left B.dx hu1_le_u0)
        have hu2_mu : countOnesRange 0 (m / 2) u2 * SC ≤ muSC B.dx B.rAUp * (m / 2) := by
          apply Nat.le_of_mul_le_mul_right _ hSC_pos
          calc countOnesRange 0 (m / 2) u2 * SC * SC
              ≤ (B.dx * countOnesRange 0 (m / 2) u1) * SC := Nat.mul_le_mul_right SC hu2_dx
            _ = B.dx * (countOnesRange 0 (m / 2) u1 * SC) := Nat.mul_assoc ..
            _ ≤ B.dx * (B.rAUp * (m / 2)) := Nat.mul_le_mul_left B.dx (Nat.le_trans hu1_rADn (Nat.mul_le_mul_right _ B.hrA_le))
            _ = (B.dx * B.rAUp) * (m / 2) := (Nat.mul_assoc ..).symm
            _ ≤ (SC * muSC B.dx B.rAUp) * (m / 2) := Nat.mul_le_mul_right _ (muSC_spec B.dx B.rAUp)
            _ = muSC B.dx B.rAUp * (m / 2) * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hu2_tot_rtDn : countOnesRange 0 (2 * (m / 2)) u2 * SC ≤ B.rtDn * (m / 2) := by
          have := countOnesRange_applyCEs (n := 2 * (m / 2)) (fun g hg => by rw [← hm2_eq]; exact ⟨Nat.lt_trans (hsub1_std g hg).1 (hsub1_std g hg).2, (hsub1_std g hg).2⟩) u1
          rw [this]; exact hu1_tot_rtDn
        -- Step 2 on `u2`: `peelA2 ++ peelB2 ++ shiftNet (m/2 - (m/2)/8) sub2core`!
        let w1 := applyCEs peelA2 u2
        let w2 := applyCEs peelB2 w1
        have hpeelA2_rng := bpPeelRight_range B.oracle (B.wA2.map Prod.fst) B.hA2_P 0 (m / 2) hm2_pos hdivA2
        have hpeelB2_rng := bpPeelLeft_range B.oracle B.dsB2 B.hB2_P (m / 2) (m / 2) hm2_pos hdivB2
        have hsl2 := bpSlopeWithWits_sound B.oracle B.wA2 B.hA2_P (muSC B.dx B.rAUp) SC B.a2 0 (m / 2) hm2_pos hdivA2 B.hslope2 u2 hu2_mu
        rw [List.length_map, B.hA2_len] at hsl2
        have hA21_le : countOnesRange 0 (m / 2 - (m / 2) / 8) w1 ≤ countOnesRange 0 (m / 2) u2 := by
          rw [← countOnesRange_applyCEs_inside hpeelA2_rng u2]
          have := countOnesRange_add 0 (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1
          rw [Nat.zero_add, Nat.sub_add_cancel (Nat.div_le_self ..)] at this
          dsimp only [w1, peelA2] at this ⊢; omega
        have hA22_eq : countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 =
            countOnesRange 0 (m / 2) u2 - countOnesRange 0 (m / 2 - (m / 2) / 8) w1 := by
          have := countOnesRange_add 0 (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1
          rw [Nat.zero_add, Nat.sub_add_cancel (Nat.div_le_self ..), countOnesRange_applyCEs_inside hpeelA2_rng u2] at this
          omega
        -- Free `Halver_2` deletion (`8 * dx ≤ SC`!):
        have hA22_rADn : countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 * SC ≤ B.rADn * ((m / 2) / 8) := by
          have h8le : 8 * countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 ≤ countOnesRange 0 (m / 2) u1 := by
            apply Nat.le_of_mul_le_mul_right _ hSC_pos
            calc 8 * countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 * SC
                ≤ 8 * (countOnesRange 0 (m / 2) u2 * SC) := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right SC (by omega))
              _ ≤ 8 * (B.dx * countOnesRange 0 (m / 2) u1) := Nat.mul_le_mul_left 8 hu2_dx
              _ = (8 * B.dx) * countOnesRange 0 (m / 2) u1 := (Nat.mul_assoc ..).symm
              _ ≤ SC * countOnesRange 0 (m / 2) u1 := Nat.mul_le_mul_right _ B.h8dx
              _ = countOnesRange 0 (m / 2) u1 * SC := Nat.mul_comm ..
          apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8)
          calc 8 * (countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 * SC)
              = (8 * countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1) * SC := (Nat.mul_assoc ..).symm
            _ ≤ countOnesRange 0 (m / 2) u1 * SC := Nat.mul_le_mul_right SC h8le
            _ ≤ B.rADn * (m / 2) := hu1_rADn
            _ = 8 * (B.rADn * ((m / 2) / 8)) := by rw [← hm2_oct8]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hw1_B : countOnesRange (m / 2) (m / 2) w1 = countOnesRange (m / 2) (m / 2) u2 :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inl (by have := hpeelA2_rng g hg; omega), Or.inl (by have := hpeelA2_rng g hg; omega)⟩) u2
        have hA22_mu : countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 * SC ≤ muSC B.dx B.rAUp * (m / 2) :=
          Nat.le_trans (Nat.mul_le_mul_right SC (by omega : countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 ≤ countOnesRange 0 (m / 2) u2)) hu2_mu
        have hA22B_rtUp : (countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 + countOnesRange (m / 2) (m / 2) w1) * SC ≤ B.rtUp * (m / 2) := by
          have hle : countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 + countOnesRange (m / 2) (m / 2) w1 ≤ countOnesRange 0 (2 * (m / 2)) u2 := by
            rw [hw1_B, show 2 * (m / 2) = m / 2 + m / 2 by omega, countOnesRange_add, Nat.zero_add]; omega
          exact Nat.le_trans (Nat.mul_le_mul_right SC hle) (Nat.le_trans hu2_tot_rtDn (Nat.mul_le_mul_right _ B.hrt_le))
        have hpb2 := checkSpecPeelB_sound B.oracle B.dsB2 B.hB2_P (muSC B.dx B.rAUp) B.rtUp B.rtDn 64 (m / 2) (m / 2)
          (countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1) hm2_pos (by omega) hdivB2 (by rw [B.hB2_len]; exact B.hpeelB2) w1 hA22_mu hA22B_rtUp
        rw [B.hB2_len] at hpb2
        -- Call 2 (`sub2core`) on `wS` (`2 * ((m/2)/8)` wires at `m/2 - (m/2)/8`)!
        let wS : Nat → Bool := fun i => w2 (m / 2 - (m / 2) / 8 + i)
        have hw2_A22 : countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w2 = countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 :=
          countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB2_rng g hg; omega), Or.inr (by have := hpeelB2_rng g hg; omega)⟩) w1
        have hwS_A22 : countOnesRange 0 ((m / 2) / 8) wS = countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 := by
          rw [← hw2_A22]; apply sumFin_congr; intro k _; simp [wS]
        have hwS_B11 : countOnesRange ((m / 2) / 8) ((m / 2) / 8) wS = countOnesRange (m / 2) ((m / 2) / 8) w2 := by
          apply sumFin_congr; intro k _; simp [wS, show m / 2 - (m / 2) / 8 + ((m / 2) / 8 + k) = m / 2 + k by omega]
        have hwS_tot : countOnesRange 0 (2 * ((m / 2) / 8)) wS * SC ≤ B.rtDn * ((m / 2) / 8) := by
          have hsp : countOnesRange 0 (2 * ((m / 2) / 8)) wS =
              countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 + countOnesRange (m / 2) ((m / 2) / 8) w2 := by
            rw [show 2 * ((m / 2) / 8) = (m / 2) / 8 + (m / 2) / 8 by omega, countOnesRange_add, Nat.zero_add, hwS_A22, hwS_B11]
          rw [hsp]
          apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8)
          calc 8 * ((countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 + countOnesRange (m / 2) ((m / 2) / 8) w2) * SC)
              = 8 * (countOnesRange (m / 2 - (m / 2) / 8) ((m / 2) / 8) w1 + countOnesRange (m / 2) ((m / 2) / 8) w2) * SC := (Nat.mul_assoc ..).symm
            _ ≤ B.rtDn * (m / 2) := hpb2
            _ = 8 * (B.rtDn * ((m / 2) / 8)) := by rw [← hm2_oct8]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hwS_box : countOnesRange 0 ((m / 2) / 8) (applyCEs sub2core wS) * SC ≤
            B.dx * countOnesRange 0 ((m / 2) / 8) wS := by
          have hwS_rADn : countOnesRange 0 ((m / 2) / 8) wS * SC ≤ B.rADn * ((m / 2) / 8) := by
            rw [hwS_A22]; exact hA22_rADn
          rw [← hm16_eq] at hwS_rADn hwS_tot ⊢
          exact hsub2c_box wS hwS_rADn hwS_tot
        -- Connect `countOnesRange 0 m (applyCEs net v)` to `A_1 + A_{2,1} + A_{2,2}_out`!
        have hfinal_decomp : countOnesRange 0 m (applyCEs net v) =
            countOnesRange 0 (m - m / 2) v1 +
            (countOnesRange 0 (m / 2 - (m / 2) / 8) w1 + countOnesRange 0 ((m / 2) / 8) (applyCEs sub2core wS)) := by
          have h1 : countOnesRange 0 m (applyCEs net v) =
              countOnesRange 0 (m - m / 2) v1 + countOnesRange 0 (m / 2) (applyCEs step2 u2) := by
            have hsp := countOnesRange_add 0 (m - m / 2) (m / 2) (applyCEs net v)
            rw [Nat.zero_add, Nat.sub_add_cancel (Nat.div_le_self ..)] at hsp
            rw [hsp]; congr 1
            · dsimp only [net]; rw [applyCEs_append, applyCEs_append, ← hv2_A1]
              exact countOnesRange_applyCEs_outside (fun g hg => by
                simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v2
            · dsimp only [net, u2, u1]
              apply sumFin_congr; intro k _
              have hsh := applyCEs_shift (m - m / 2) (H1 ++ sub1 ++ step2) v2 k
              have hfun : (fun i => v2 (i + (m - m / 2))) = u0 := by funext i; simp [u0, Nat.add_comm]
              rw [hfun, Nat.add_comm k (m - m / 2)] at hsh
              simp only [Nat.zero_add, applyCEs_append] at hsh ⊢
              rw [hsh]
          have h2 : countOnesRange 0 (m / 2) (applyCEs step2 u2) =
              countOnesRange 0 (m / 2 - (m / 2) / 8) w1 + countOnesRange 0 ((m / 2) / 8) (applyCEs sub2core wS) := by
            have hsp := countOnesRange_add 0 (m / 2 - (m / 2) / 8) ((m / 2) / 8) (applyCEs step2 u2)
            rw [Nat.zero_add, Nat.sub_add_cancel (Nat.div_le_self ..)] at hsp
            rw [hsp]; congr 1
            · dsimp only [step2]; rw [applyCEs_append, applyCEs_append]
              rw [countOnesRange_applyCEs_outside (fun g hg => by
                simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) w2]
              exact countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hpeelB2_rng g hg; omega), Or.inr (by have := hpeelB2_rng g hg; omega)⟩) w1
            · dsimp only [step2]; rw [applyCEs_append, applyCEs_append, List.nil_append, List.append_nil]
              apply sumFin_congr; intro k _
              have hsh := applyCEs_shift (m / 2 - (m / 2) / 8) sub2core w2 k
              have hfun : (fun i => w2 (i + (m / 2 - (m / 2) / 8))) = wS := by funext i; simp [wS, Nat.add_comm]
              rw [hfun, Nat.add_comm k (m / 2 - (m / 2) / 8)] at hsh
              simp only [Nat.zero_add]; rw [hsh]
          rw [h1, h2]
        rw [hfinal_decomp]
        exact attrec2_contraction_step B.ha1_le B.ha2_le B.hdx_le hA1_le_a0 hsl1.1
          (by rw [← hA2_eq, ← hu0_A2]; exact hu2_dx_u0) hA21_le hsl2.1
          (by rw [← hA22_eq, ← hwS_A22]; exact hwS_box) B.hfp
      -- Prove global 2D `R`-table bound for `net` via `verifySpecStepRow_sound`!
      have hnet_tab : ∀ v : Nat → Bool, ∀ a t,
          countOnesRange 0 m v * SC ≤ a * m →
          countOnesRange 0 (2 * m) v * SC ≤ t * m →
          countOnesRange 0 m (applyCEs net v) * SC ≤ lkSpec2D B.EG B.rdepth B.R a t * m := by
        intro v a t ha ht
        exact verifySpecStepRow_sound B.oracle B.hEG_pos B.hNS_pos
          (by rw [List.length_map, B.hA1_len]) (by rw [B.hB1_len])
          B.hA1_P B.hB1_P (fun _ => B.hdH1_P) B.hKT1 hm_pos hSCm hdivA1 hdivB1
          (sub1 := sub1) (by rw [← hm2_eq]; exact hsub1_std) (by rw [← hm2_eq]; exact hsub1_tab)
          (sub2 := step2) hstep2_std (fun Rn hRn => by cases hRn; exact hstep2_tab) (fun h => by cases h)
          H1 hH1_std (fun _ u X hX => (specEvalTab_sound hm2_pos hH1_mf hH1_tan u).1 hX)
          (fun h => by
            have h0 : H1.length = 0 := by
              have hle : H1.length ≤ B.dH1 * (m / 2) := hH1_len
              rw [h, Nat.zero_mul] at hle; omega
            exact List.eq_nil_of_length_eq_zero h0)
          net rfl (fun _ => hnet_box) v ha ht
      -- Prove exact recursive cost bound!
      have hnet_len : 7 * net.length * 2 ^ e ≤ B.stepCost16 * 2 ^ e * 2 ^ e + 7 * 225000 * 3 ^ e := by
        have hlen_net : net.length ≤
            (bpCost (B.wA1.map Prod.fst) m + bpCost B.dsB1 m + B.dH1 * (m / 2) +
             bpCost (B.wA2.map Prod.fst) (m / 2) + bpCost B.dsB2 (m / 2)) + sub1.length + sub2core.length := by
          have hl1 := bpPeelRight_length B.oracle (B.wA1.map Prod.fst) B.hA1_P 0 m hm_pos hdivA1
          have hl2 := bpPeelLeft_length B.oracle B.dsB1 B.hB1_P m m hm_pos hdivB1
          have hl3 := bpPeelRight_length B.oracle (B.wA2.map Prod.fst) B.hA2_P 0 (m / 2) hm2_pos hdivA2
          have hl4 := bpPeelLeft_length B.oracle B.dsB2 B.hB2_P (m / 2) (m / 2) hm2_pos hdivB2
          have hlH1 : H1.length ≤ B.dH1 * (m / 2) := hH1_len
          simp only [net, step2, peelA1, peelB1, peelA2, peelB2, List.length_append, shiftNet_length, List.nil_append, List.append_nil]
          omega
        have hstep_c := B.hcost_eq m hdiv16
        -- Scale `hsub1_len` (at `e - 1`) and `hsub2c_len` (at `e - 4`) up to `2^e`!
        have hp1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
          calc 2 ^ e = 2 ^ ((e - 1) + 1) := by congr 1; omega
            _ = 2 ^ (e - 1) * 2 := Nat.pow_succ ..
            _ = 2 * 2 ^ (e - 1) := Nat.mul_comm ..
        have hp4 : 2 ^ e = 16 * 2 ^ (e - 4) := by
          calc 2 ^ e = 2 ^ ((e - 4) + 4) := by congr 1; omega
            _ = 2 ^ (e - 4) * 16 := Nat.pow_add ..
            _ = 16 * 2 ^ (e - 4) := Nat.mul_comm ..
        have h3_1 : 3 ^ e = 3 * 3 ^ (e - 1) := by
          calc 3 ^ e = 3 ^ ((e - 1) + 1) := by congr 1; omega
            _ = 3 ^ (e - 1) * 3 := Nat.pow_succ ..
            _ = 3 * 3 ^ (e - 1) := Nat.mul_comm ..
        have h3_4 : 3 ^ e = 81 * 3 ^ (e - 4) := by
          calc 3 ^ e = 3 ^ ((e - 4) + 4) := by congr 1; omega
            _ = 3 ^ (e - 4) * 81 := Nat.pow_add ..
            _ = 81 * 3 ^ (e - 4) := Nat.mul_comm ..
        have hs1 : 16 * (7 * sub1.length * 2 ^ e) ≤ 8 * B.stepCost16 * 2 ^ e * 2 ^ e + 32 * (7 * 225000 * 3 ^ (e - 1)) := by
          have h := Nat.mul_le_mul_left 32 hsub1_len
          rw [Nat.mul_add] at h
          have eL : 32 * (7 * sub1.length * 2 ^ (e - 1)) = 16 * (7 * sub1.length * 2 ^ e) := by
            rw [hp1, show (32 : Nat) = 16 * 2 by rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have eR1 : 32 * (B.stepCost16 * 2 ^ (e - 1) * 2 ^ (e - 1)) = 8 * B.stepCost16 * 2 ^ e * 2 ^ e := by
            rw [hp1, show (32 : Nat) = 8 * 2 * 2 by rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [eL, eR1] at h; exact h
        have hs4 : 16 * (7 * sub2core.length * 2 ^ e) ≤ B.stepCost16 * 2 ^ e * 2 ^ e + 256 * (7 * 225000 * 3 ^ (e - 4)) := by
          have h := Nat.mul_le_mul_left 256 hsub2c_len
          rw [Nat.mul_add] at h
          have eL : 256 * (7 * sub2core.length * 2 ^ (e - 4)) = 16 * (7 * sub2core.length * 2 ^ e) := by
            rw [hp4, show (256 : Nat) = 16 * 16 by rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have eR1 : 256 * (B.stepCost16 * 2 ^ (e - 4) * 2 ^ (e - 4)) = B.stepCost16 * 2 ^ e * 2 ^ e := by
            rw [hp4, show (256 : Nat) = 16 * 16 by rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [eL, eR1] at h; exact h
        have hstep_16 : 16 * (7 * (bpCost (B.wA1.map Prod.fst) m + bpCost B.dsB1 m + B.dH1 * (m / 2) +
            bpCost (B.wA2.map Prod.fst) (m / 2) + bpCost B.dsB2 (m / 2)) * 2 ^ e) ≤ 7 * B.stepCost16 * 2 ^ e * 2 ^ e := by
          calc 16 * (7 * (bpCost (B.wA1.map Prod.fst) m + bpCost B.dsB1 m + B.dH1 * (m / 2) +
                bpCost (B.wA2.map Prod.fst) (m / 2) + bpCost B.dsB2 (m / 2)) * 2 ^ e)
              = 7 * (16 * (bpCost (B.wA1.map Prod.fst) m + bpCost B.dsB1 m + B.dH1 * (m / 2) +
                bpCost (B.wA2.map Prod.fst) (m / 2) + bpCost B.dsB2 (m / 2))) * 2 ^ e := by
                  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ 7 * (B.stepCost16 * m) * 2 ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hstep_c)
            _ = 7 * B.stepCost16 * 2 ^ e * 2 ^ e := by dsimp only [m]; simp [Nat.mul_assoc]
        -- Check `32 * 27 + 256 = 864 + 256 = 1120 ≤ 1296 = 16 * 81`!!
        have h3_dom : 32 * (7 * 225000 * 3 ^ (e - 1)) + 256 * (7 * 225000 * 3 ^ (e - 4)) ≤
            16 * (7 * 225000 * 3 ^ e) := by
          have h3_14 : 3 ^ (e - 1) = 27 * 3 ^ (e - 4) := by
            calc 3 ^ (e - 1) = 3 ^ ((e - 4) + 3) := by congr 1; omega
              _ = 3 ^ (e - 4) * 27 := Nat.pow_add ..
              _ = 27 * 3 ^ (e - 4) := Nat.mul_comm ..
          rw [h3_14, h3_4]
          calc 32 * (7 * 225000 * (27 * 3 ^ (e - 4))) + 256 * (7 * 225000 * 3 ^ (e - 4))
              = (32 * 27 + 256) * (7 * 225000 * 3 ^ (e - 4)) := by
                  rw [Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (16 * 81) * (7 * 225000 * 3 ^ (e - 4)) := Nat.mul_le_mul_right _ (by omega)
            _ = 16 * (7 * 225000 * (81 * 3 ^ (e - 4))) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have htot16 : 16 * (7 * net.length * 2 ^ e) ≤ 16 * (B.stepCost16 * 2 ^ e * 2 ^ e + 7 * 225000 * 3 ^ e) := by
          have hmul : 16 * (7 * net.length * 2 ^ e) ≤
              16 * (7 * (bpCost (B.wA1.map Prod.fst) m + bpCost B.dsB1 m + B.dH1 * (m / 2) +
                bpCost (B.wA2.map Prod.fst) (m / 2) + bpCost B.dsB2 (m / 2)) * 2 ^ e) +
              16 * (7 * sub1.length * 2 ^ e) + 16 * (7 * sub2core.length * 2 ^ e) := by
            have := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (2 ^ e) (Nat.mul_le_mul_left 7 hlen_net))
            simp only [Nat.mul_add, Nat.add_mul] at this ⊢; exact this
          rw [Nat.mul_add]
          have h16_eq : 7 * B.stepCost16 * 2 ^ e * 2 ^ e + 8 * B.stepCost16 * 2 ^ e * 2 ^ e +
              B.stepCost16 * 2 ^ e * 2 ^ e = 16 * (B.stepCost16 * 2 ^ e * 2 ^ e) := by
            simp only [Nat.mul_assoc]; omega
          omega
        exact Nat.le_of_mul_le_mul_left htot16 (by omega : 0 < 16)
      exact ⟨net, hnet_std, hnet_len, hnet_box, hnet_tab⟩

/-- Full `SpecCert` `ec2 = d0 ++ AttRec_2` existence & soundness for `RamEvS` and `MorgX`! -/
theorem exists_spec_ec2 {P : Nat → Prop} (B : SpecCertBundle P) (e : Nat) (he : 20 ≤ e) :
    ∃ ec2 : List (Nat × Nat),
      (∀ g ∈ ec2, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      7 * ec2.length * 2 ^ e ≤ (7 * B.d0 + B.stepCost16) * 2 ^ e * 2 ^ e + 7 * 225000 * 3 ^ e ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ B.rtDn * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs ec2 v) * SC ≤ B.dx * countOnesRange (2 ^ e) (2 ^ e) v) ∧
      (∀ v : Nat → Bool, ∀ a t,
        countOnesRange 0 (2 ^ e) v * SC ≤ a * 2 ^ e →
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ t * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs ec2 v) * SC ≤
          lkSpec2D B.EG B.rdepth B.R (min a (min (ceilDiv t 2) (specEvalTab B.d0 t))) t * 2 ^ e) := by
  let m := 2 ^ e
  have hm_pos : 0 < m := Nat.two_pow_pos e
  have hH0 := B.oracle m B.d0 hm_pos B.hd0_P
  let H0 := hH0.1
  have hH0_mf := hH0.2.1
  have hH0_len := hH0.2.2.1
  have hH0_tan := hH0.2.2.2
  have hH0_std : ∀ g ∈ H0, g.1 < g.2 ∧ g.2 < 2 * m :=
    fun g hg => ⟨Nat.lt_of_lt_of_le (hH0_mf.1 g hg).1 (hH0_mf.1 g hg).2.1, (hH0_mf.1 g hg).2.2⟩
  rcases exists_spec_attrec2 B e he with ⟨att, hatt_std, hatt_len, hatt_box, hatt_tab⟩
  let ec2 := H0 ++ att
  refine ⟨ec2, ?_, ?_, ?_, ?_⟩
  · intro g hg; simp only [ec2, List.mem_append] at hg
    rcases hg with h1 | h2; exact hH0_std g h1; exact hatt_std g h2
  · simp only [ec2, List.length_append, Nat.mul_add, Nat.add_mul]
    have h1 : 7 * H0.length * m ≤ 7 * B.d0 * m * m := by
      calc 7 * H0.length * m ≤ 7 * (B.d0 * m) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 7 hH0_len)
        _ = 7 * B.d0 * m * m := by simp [Nat.mul_assoc]
    dsimp only [m] at h1; omega
  · intro v ht
    rw [show applyCEs ec2 v = applyCEs att (applyCEs H0 v) by simp [ec2, applyCEs_append]]
    have hmin := firstMatching_min_ones hH0_mf v
    have hH0_rADn : countOnesRange 0 m (applyCEs H0 v) * SC ≤ B.rADn * m :=
      Nat.le_trans ((specEvalTab_sound hm_pos hH0_mf hH0_tan v).1 (Nat.le_trans ht (Nat.mul_le_mul_right m B.hrt_le)))
        (Nat.mul_le_mul_right m B.hspec_d0)
    have hH0_tot : countOnesRange 0 (2 * m) (applyCEs H0 v) * SC ≤ B.rtDn * m := by
      rw [countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hH0_std g hg).1 (hH0_std g hg).2, (hH0_std g hg).2⟩) v]
      exact ht
    exact Nat.le_trans (hatt_box (applyCEs H0 v) hH0_rADn hH0_tot)
      (Nat.mul_le_mul_left B.dx (Nat.le_trans hmin (Nat.min_le_right ..)))
  · intro v a t ha ht
    rw [show applyCEs ec2 v = applyCEs att (applyCEs H0 v) by simp [ec2, applyCEs_append]]
    have hmin := firstMatching_min_ones hH0_mf v
    have h1 : countOnesRange 0 m (applyCEs H0 v) * SC ≤ a * m :=
      Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hmin (Nat.min_le_left ..))) ha
    have h2 : countOnesRange 0 m (applyCEs H0 v) * SC ≤ ceilDiv t 2 * m := by
      have h2s : 2 * countOnesRange 0 m (applyCEs H0 v) ≤ countOnesRange 0 (2 * m) v := by
        have hsp : countOnesRange 0 (2 * m) v = countOnesRange 0 m v + countOnesRange m m v := by
          rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add]
        dsimp only [H0] at hmin ⊢; omega
      have hsp := ceilDiv_spec (a := t) (b := 2) (by omega)
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2)
      calc 2 * (countOnesRange 0 m (applyCEs H0 v) * SC)
          = (2 * countOnesRange 0 m (applyCEs H0 v)) * SC := (Nat.mul_assoc ..).symm
        _ ≤ countOnesRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC h2s
        _ ≤ t * m := ht
        _ ≤ (2 * ceilDiv t 2) * m := Nat.mul_le_mul_right m hsp
        _ = 2 * (ceilDiv t 2 * m) := Nat.mul_assoc ..
    have h3 : countOnesRange 0 m (applyCEs H0 v) * SC ≤ specEvalTab B.d0 t * m :=
      (specEvalTab_sound hm_pos hH0_mf hH0_tan v).1 ht
    have ha0 : countOnesRange 0 m (applyCEs H0 v) * SC ≤ min a (min (ceilDiv t 2) (specEvalTab B.d0 t)) * m := by
      by_cases c1 : a ≤ min (ceilDiv t 2) (specEvalTab B.d0 t)
      · rw [Nat.min_eq_left c1]; exact h1
      · rw [Nat.min_eq_right (by omega)]
        by_cases c2 : ceilDiv t 2 ≤ specEvalTab B.d0 t
        · rw [Nat.min_eq_left c2]; exact h2
        · rw [Nat.min_eq_right (by omega)]; exact h3
    have hH0_tot : countOnesRange 0 (2 * m) (applyCEs H0 v) * SC ≤ t * m := by
      rw [countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hH0_std g hg).1 (hH0_std g hg).2, (hH0_std g hg).2⟩) v]
      exact ht
    exact hatt_tab (applyCEs H0 v) _ t ha0 hH0_tot

end SubQuadraticSortWrap
