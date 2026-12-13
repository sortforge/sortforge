module

/-
  TerminalCapsRect4Half.lean — First half of Theorem 3 (`k = 4`):
  `halfRect4_sorts : IsYoungMerger 64 16 (rectCell 4) halfRect4` and the shared
  `rect4_cert_step` bridging `quads4Lit` (plus the unique `z1 = 16` tuple) to `checkMaskedEq`.
-/

public import CornerLiftCert
public import CornerLiftYoung
public import GridSort
public import LeafYoung
public import NetAlgebra
public import PeriodicMerge
public import PGateDisjoint
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsLeavesCert
public import TerminalCapsRect
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import TerminalCapsYoung
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsRect

open CornerLift CornerLiftCert CornerLiftYoung GridSort LeafYoung NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsAlgebra TerminalCapsCert TerminalCapsLeavesCert TerminalCapsYoung YoungCornerSort

/-! ### 1. `pre0_4`, `halfRect4`, and Base Young-Merger Proof -/

def pre0_4 : List (Nat × Nat) :=
  relabelNet (fun a => 4 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++
  relabelNet (fun a => 4 * a + 1) y16Gates ++
  relabelNet (fun a => 4 * a + 2) y16Gates ++
  relabelNet (fun a => 4 * a + 3) y16Gates

def halfRect4 : List (Nat × Nat) := pre0_4 ++ (relabelNet (fun a => 4 * a) spBody ++ b0cl_4) ++ cap0_4

theorem pre0_4_wf : ∀ g ∈ pre0_4, g.1 < g.2 ∧ g.2 < 1024 := fun g hg => by
  unfold pre0_4 at hg
  rcases List.mem_append.mp hg with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
        unfold mapCopies relabelNet at he; rcases List.mem_flatMap.mp he with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
        have := List.mem_range.mp hq; have := y8_sorts_young.1.1 f hf; dsimp only; omega
      · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩; have := y16_sorts.1 e he; dsimp only; omega
    · unfold relabelNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩; have := y16_sorts.1 e he; dsimp only; omega
  · unfold relabelNet at h4; rcases List.mem_map.mp h4 with ⟨e, he, rfl⟩; have := y16_sorts.1 e he; dsimp only; omega

theorem post0_4_wf : ∀ g ∈ post0_4, g.1 < g.2 ∧ g.2 < 1024 := fun g hg => by
  unfold post0_4 at hg; rcases List.mem_append.mp hg with h1 | h2
  · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩; have := splice_valid 64 (Or.inl rfl) e he; dsimp only; omega
  · have := instantiate_valid_gates 4 256 promotedF4_16 (promotedF4Pow4_wf 2) g h2; omega

theorem pre0_4_after (v : Nat → Bool) (hv : IsYoung 64 16 (rectCell 4) v) :
    ∀ w, w < 1024 → YoungCornerSort.applyCEs pre0_4 v w = tuple4Vec
      (countZeros 64 (fun a => v (4 * (4 * a)))) (countZeros 64 (fun a => v (4 * (4 * a + 1))))
      (countZeros 64 (fun a => v (4 * (4 * a + 2)))) (countZeros 64 (fun a => v (4 * (4 * a + 3))))
      (countZeros 256 (fun a => v (4 * a + 1))) (countZeros 256 (fun a => v (4 * a + 2)))
      (countZeros 256 (fun a => v (4 * a + 3))) w := by
  have hp := young_rect_class_props 4 (by omega) v hv
  have hq0 := young_cell_quarter_inQ 3 (by omega) (fun a => v (4 * a)) (by simpa using hp.1 0 (by omega))
  have hwf0 : ∀ g ∈ mapCopies 4 (fun q a => 4 * a + q) y8Gates, g.1 < 256 ∧ g.2 < 256 := fun g hg => by
    unfold mapCopies relabelNet at hg; rcases List.mem_flatMap.mp hg with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 e he; dsimp only; omega
  have hwf1 : ∀ g ∈ y16Gates, g.1 < 256 ∧ g.2 < 256 := fun g hg => ⟨Nat.lt_trans (y16_sorts.1 g hg).1 (y16_sorts.1 g hg).2, (y16_sorts.1 g hg).2⟩
  have hno : ∀ c net w u, (∀ g ∈ net, g.1 % 4 = c ∧ g.2 % 4 = c) → w % 4 ≠ c → YoungCornerSort.applyCEs net u w = u w := fun c net w u hc hne =>
    applyCEs_untouched net w (fun g hg => by have := hc g hg; omega) u
  have hrel_mod : ∀ c net, ∀ g ∈ relabelNet (fun a => 4 * a + c) net, g.1 % 4 = c % 4 ∧ g.2 % 4 = c % 4 := fun c net g hg => by
    unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; dsimp only; omega
  intro w hw; unfold pre0_4; simp only [YoungCornerSort.applyCEs_append]
  have hc4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases hc4 with hc | hc | hc | hc
  · rw [hno 3 _ w _ (hrel_mod 3 _) (by omega), hno 2 _ w _ (hrel_mod 2 _) (by omega), hno 1 _ w _ (hrel_mod 1 _) (by omega), show w = 4 * (w / 4) by omega]
    rw [applyCEs_relabelNet 256 (fun a => 4 * a) (fun a b _ _ h => by omega) _ hwf0 v (w / 4) (by omega)]
    have hmc := (applyCEs_mapCopies 4 64 (fun q a => 4 * a + q) (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      y8Gates (fun g hg => ⟨Nat.lt_trans (y8_sorts_young.1.1 g hg).1 (y8_sorts_young.1.1 g hg).2, (y8_sorts_young.1.1 g hg).2⟩) (fun a => v (4 * a))).1
    have h1 := hmc (w / 4 % 4) (w / 4 / 4) (by omega) (by omega)
    rw [show 4 * (w / 4 / 4) + w / 4 % 4 = w / 4 by omega] at h1; rw [h1]
    have hs := y8_sorts_young.1.2 _ (hq0.1 (w / 4 % 4) (by omega))
    rw [isSorted_iff_decide_countZeros 64 _ hs (w / 4 / 4) (by omega),
        countZeros_applyCEs 64 y8Gates (fun g hg => ⟨Nat.lt_trans (y8_sorts_young.1.1 g hg).1 (y8_sorts_young.1.1 g hg).2, (y8_sorts_young.1.1 g hg).2⟩)]
    unfold tuple4Vec; simp only [show 4 * (w / 4) % 4 = 0 by omega, show 4 * (w / 4) / 4 = w / 4 by omega, ↓reduceIte]
    have hq4 : w / 4 % 4 = 0 ∨ w / 4 % 4 = 1 ∨ w / 4 % 4 = 2 ∨ w / 4 % 4 = 3 := by omega
    rcases hq4 with hq | hq | hq | hq <;> simp [hq]
  · rw [hno 3 _ w _ (hrel_mod 3 _) (by omega), hno 2 _ w _ (hrel_mod 2 _) (by omega), show w = 4 * (w / 4) + 1 by omega]
    rw [applyCEs_relabelNet 256 (fun a => 4 * a + 1) (fun a b _ _ h => by omega) _ hwf1 _ (w / 4) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 y16Gates _ (fun a => v (4 * a + 1)) hwf1 (fun a _ => hno 0 _ _ _ (by simpa using hrel_mod 0 _) (by omega)) (w / 4) (by omega)]
    have hs := y16_sorts.2 _ (hp.1 1 (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 4) (by omega), countZeros_applyCEs 256 y16Gates hwf1]
    unfold tuple4Vec; simp [show (4 * (w / 4) + 1) % 4 = 1 by omega, show (4 * (w / 4) + 1) / 4 = w / 4 by omega]
  · rw [hno 3 _ w _ (hrel_mod 3 _) (by omega), show w = 4 * (w / 4) + 2 by omega]
    rw [applyCEs_relabelNet 256 (fun a => 4 * a + 2) (fun a b _ _ h => by omega) _ hwf1 _ (w / 4) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 y16Gates _ (fun a => v (4 * a + 2)) hwf1 (fun a _ => by
      rw [hno 1 _ _ _ (hrel_mod 1 _) (by omega), hno 0 _ _ _ (by simpa using hrel_mod 0 _) (by omega)]) (w / 4) (by omega)]
    have hs := y16_sorts.2 _ (hp.1 2 (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 4) (by omega), countZeros_applyCEs 256 y16Gates hwf1]
    unfold tuple4Vec; simp [show (4 * (w / 4) + 2) % 4 = 2 by omega, show (4 * (w / 4) + 2) / 4 = w / 4 by omega]
  · rw [show w = 4 * (w / 4) + 3 by omega]
    rw [applyCEs_relabelNet 256 (fun a => 4 * a + 3) (fun a b _ _ h => by omega) _ hwf1 _ (w / 4) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 y16Gates _ (fun a => v (4 * a + 3)) hwf1 (fun a _ => by
      rw [hno 2 _ _ _ (hrel_mod 2 _) (by omega), hno 1 _ _ _ (hrel_mod 1 _) (by omega), hno 0 _ _ _ (by simpa using hrel_mod 0 _) (by omega)]) (w / 4) (by omega)]
    have hs := y16_sorts.2 _ (hp.1 3 (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 4) (by omega), countZeros_applyCEs 256 y16Gates hwf1]
    unfold tuple4Vec; simp [show (4 * (w / 4) + 3) % 4 = 3 by omega, show (4 * (w / 4) + 3) / 4 = w / 4 by omega]

private theorem baseRect4_sorts (v : Nat → Bool) (hv : IsYoung 64 16 (rectCell 4) v) :
    IsSorted 1024 (YoungCornerSort.applyCEs (pre0_4 ++ post0_4) v) := by
  have hp := young_rect_class_props 4 (by omega) v hv
  have hwf1 : ∀ g ∈ y16Gates, g.1 < 256 ∧ g.2 < 256 := fun g hg => ⟨Nat.lt_trans (y16_sorts.1 g hg).1 (y16_sorts.1 g hg).2, (y16_sorts.1 g hg).2⟩
  unfold pre0_4 post0_4
  rw [show (relabelNet (fun a => 4 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++
        relabelNet (fun a => 4 * a + 1) y16Gates ++ relabelNet (fun a => 4 * a + 2) y16Gates ++ relabelNet (fun a => 4 * a + 3) y16Gates) ++
        (relabelNet (fun a => 4 * a) (splice 64) ++ instantiate 4 256 promotedF4_16) =
        ((relabelNet (fun a => 4 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++
        (relabelNet (fun a => 4 * a + 1) y16Gates ++ relabelNet (fun a => 4 * a + 2) y16Gates ++ relabelNet (fun a => 4 * a + 3) y16Gates)) ++
        relabelNet (fun a => 4 * a) (splice 64)) ++ instantiate 4 256 promotedF4_16 by simp [List.append_assoc]]
  rw [YoungCornerSort.applyCEs_append]
  have hdisj : ∀ a ∈ relabelNet (fun a => 4 * a + 1) y16Gates ++ relabelNet (fun a => 4 * a + 2) y16Gates ++ relabelNet (fun a => 4 * a + 3) y16Gates,
      ∀ b ∈ relabelNet (fun a => 4 * a) (splice 64), a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := fun a ha b hb => by
    unfold relabelNet at hb; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    rcases List.mem_append.mp ha with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; dsimp only; omega
      · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; dsimp only; omega
    · unfold relabelNet at h3; rcases List.mem_map.mp h3 with ⟨_, _, rfl⟩; dsimp only; omega
  have hafter : ∀ w, w < 1024 →
      YoungCornerSort.applyCEs ((relabelNet (fun a => 4 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++
        (relabelNet (fun a => 4 * a + 1) y16Gates ++ relabelNet (fun a => 4 * a + 2) y16Gates ++ relabelNet (fun a => 4 * a + 3) y16Gates)) ++
        relabelNet (fun a => 4 * a) (splice 64)) v w =
      ProfileInit 4 (fun r => countZeros 256 (fun a => v (4 * a + r))) w := fun w hw => by
    rw [List.append_assoc, YoungCornerSort.applyCEs_append, applyCEs_comm_disjoint_nets _ _ hdisj,
        ← YoungCornerSort.applyCEs_append, ← List.append_assoc]
    have hrel_app : relabelNet (fun a => 4 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ relabelNet (fun a => 4 * a) (splice 64) =
        relabelNet (fun a => 4 * a) y16Gates := by unfold relabelNet y16Gates; rw [List.map_append]
    rw [hrel_app]
    have hmc_eq : mapCopies 4 (fun r a => 4 * a + r) y16Gates =
        relabelNet (fun a => 4 * a) y16Gates ++ (relabelNet (fun a => 4 * a + 1) y16Gates ++ relabelNet (fun a => 4 * a + 2) y16Gates ++ relabelNet (fun a => 4 * a + 3) y16Gates) := by
      unfold mapCopies; simp [List.range_succ, List.append_assoc]
    rw [← hmc_eq]
    have hmc := (applyCEs_mapCopies 4 256 (fun r a => 4 * a + r) (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩) y16Gates hwf1 v).1
    have h1 := hmc (w % 4) (w / 4) (by omega) (by omega)
    rw [show 4 * (w / 4) + w % 4 = w by omega] at h1; rw [h1]
    have hs := y16_sorts.2 _ (hp.1 (w % 4) (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 4) (by omega), countZeros_applyCEs 256 y16Gates hwf1]; rfl
  have hcl_wf : ∀ g ∈ instantiate 4 256 promotedF4_16, g.1 < 1024 ∧ g.2 < 1024 := fun g hg => by
    have := instantiate_valid_gates 4 256 promotedF4_16 (promotedF4Pow4_wf 2) g hg; omega
  have hcongr := YoungCornerSort.applyCEs_congr 1024 (instantiate 4 256 promotedF4_16) _ _ hcl_wf hafter
  have hmp : IsMonotoneProfile 4 16 256 (fun r => countZeros 256 (fun a => v (4 * a + r))) :=
    ⟨hp.2.2.2.1, fun _ => countZeros_le 256 _, fun _ => by simpa using hp.2.2.2.2.2.1⟩
  have hval := (promotedF4Pow4_valid 2 256 _ hmp).2
  have hpm : ∀ (net : List (Nat × Nat)) (u : Nat → Bool) (w : Nat),
      YoungCornerSort.applyCEs net u w = PeriodicMerge.applyCEs net u w := by
    intro net; induction net with
    | nil => intro _ _; rfl
    | cons g rest ih =>
      intro u w; simp only [YoungCornerSort.applyCEs, PeriodicMerge.applyCEs]; rw [ih]; rfl
  intro i j hij hj hi
  rw [hcongr i (by omega), hpm] at hi; rw [hcongr j hj, hpm]
  change applyPNet 4 256 (promotedF4Pow4 2) _ i = true at hi
  change applyPNet 4 256 (promotedF4Pow4 2) _ j = true
  rw [hval i (by omega)] at hi; rw [hval j (by omega)]; simp only [decide_eq_true_eq] at hi ⊢; omega

/-! ### 2. `quads4Lit` Completeness & `rect4_cert_step` -/

theorem mem_quads4Lit (A B C D z1 z2 z3 : Nat) (hQ : InQ 8 64 A B C D)
    (hsum : A + B + C + D + z1 + z2 + z3 < 33) (h1 : z1 ≤ A + B + C + D) (h2 : z2 ≤ z1) (h3 : z3 ≤ z2)
    (hBD : B + D ≤ z3) (hgap : A + B + C + D ≤ z3 + 16) :
    (A, B, C, D) ∈ quads4Lit ∧ A ≤ 10 := by
  have hDB := hQ.1; have hBA := hQ.2.1; have hDC := hQ.2.2.1; have hCA := hQ.2.2.2.1
  have hAB8 := hQ.2.2.2.2.2.1; have hAC8 := hQ.2.2.2.2.2.2.1; have htri := hQ.2.2.2.2.2.2.2.2.2.1
  have hA10 : A ≤ 10 := by
    by_cases h11 : 11 ≤ A
    · have hD1 : D ≤ 1 := by omega
      have hBC : B + C ≤ 9 - D := by omega
      have hqa : 2 + 2 * D ≤ quadAbs A B C D := by unfold quadAbs; split <;> omega
      have htm : tri (2 + 2 * D) ≤ D := Nat.le_trans (by unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul hqa (by omega))) htri
      have : D = 0 ∨ D = 1 := by omega
      rcases this with rfl | rfl <;> simp [tri] at htm
    · omega
  have h1' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp quads4_complete
    A (List.mem_range.mpr (by omega))) B (List.mem_range.mpr (by omega)))
    C (List.mem_range.mpr (by omega))) D (List.mem_range.mpr (by omega))
  have hin : inQ8_64b A B C D = true := by
    unfold inQ8_64b
    exact decide_eq_true ⟨hDB, hBA, hDC, hCA, hQ.2.2.2.2.1, by omega, by omega,
      by have := hQ.2.2.2.2.2.2.2.1; omega, by have := hQ.2.2.2.2.2.2.2.2.1; omega,
      htri, hQ.2.2.2.2.2.2.2.2.2.2⟩
  have hcond : decide (A + B + C + D < 33 ∧ max (B + D) (A + B + C + D - 16) ≤ min (A + B + C + D) (32 - (A + B + C + D)) ∧
      3 * max (B + D) (A + B + C + D - 16) ≤ 32 - (A + B + C + D)) = true :=
    decide_eq_true ⟨by omega, by omega, by omega⟩
  rw [hin, hcond] at h1'; simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1'
  exact ⟨h1', hA10⟩

theorem testBit_rect4InitFn (qs : List (Nat × Nat × Nat × Nat)) (q z1 z2 z3 w : Nat)
    (hq : q < qs.length) (h1 : z1 < 16) (h2 : z2 < 16) (h3 : z3 < 16) :
    let t := qs[q]'hq
    Nat.testBit (rect4InitFn qs w) (q * 4096 + (z1 + 16 * z2 + 256 * z3)) = tuple4Vec t.1 t.2.1 t.2.2.1 t.2.2.2 z1 z2 z3 w := by
  have hz := testBit_z123Mask4096 (w / 4) z1 z2 z3 h1 h2 h3
  have hr : z1 + 16 * z2 + 256 * z3 < 4096 := by omega
  unfold rect4InitFn tuple4Vec
  have hc4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases hc4 with hc | hc | hc | hc
  · simp only [hc, beq_self_eq_true, ↓reduceIte]
    rw [testBit_packQuadsMask 4096 _ qs q (z1 + 16 * z2 + 256 * z3) hq hr]; simp only [beq_iff_eq]
  · simp only [hc, beq_iff_eq, show ¬ (1 = 0) by omega, ↓reduceIte]
    rw [testBit_repBlk 4096 qs.length _ q _ hz.2.2.2.1 hq hr]; exact hz.1
  · simp only [hc, beq_iff_eq, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
    rw [testBit_repBlk 4096 qs.length _ q _ hz.2.2.2.2.1 hq hr]; exact hz.2.1
  · simp only [hc, beq_iff_eq, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, ↓reduceIte]
    rw [testBit_repBlk 4096 qs.length _ q _ hz.2.2.2.2.2 hq hr]; exact hz.2.2.1

theorem rect4_cert_step (body tail cap : List (Nat × Nat))
    (hbody_wf : ∀ g ∈ body, g.1 < g.2 ∧ g.2 < 1024)
    (htail_wf : ∀ g ∈ tail, g.1 < g.2 ∧ g.2 < 33) (hcap_wf : ∀ g ∈ cap, g.1 < g.2 ∧ g.2 < 33)
    (hcert : (chunkList 16 quads4Lit).all (fun qs =>
      checkMaskedEq 8 192 33 (rect4InitFn qs) (packQuadsValid4 qs) (body.filter fun g => decide (g.2 < 192)) tail cap) = true ∧
      checkMaskedEq 8 192 33 rect4Special16Init 1 (body.filter fun g => decide (g.2 < 192)) tail cap = true)
    (v : Nat → Bool) (hv : IsYoung 64 16 (rectCell 4) v) (hcz : countZeros 1024 v < 33)
    (u : Nat → Bool)
    (hu : ∀ w, w < 1024 → u w = tuple4Vec
      (countZeros 64 (fun a => v (4 * (4 * a)))) (countZeros 64 (fun a => v (4 * (4 * a + 1))))
      (countZeros 64 (fun a => v (4 * (4 * a + 2)))) (countZeros 64 (fun a => v (4 * (4 * a + 3))))
      (countZeros 256 (fun a => v (4 * a + 1))) (countZeros 256 (fun a => v (4 * a + 2)))
      (countZeros 256 (fun a => v (4 * a + 3))) w) :
    YoungCornerSort.applyCEs cap (YoungCornerSort.applyCEs body u) =
    YoungCornerSort.applyCEs tail (YoungCornerSort.applyCEs body u) := by
  have hp := young_rect_class_props 4 (by omega) v hv
  let A := countZeros 64 (fun a => v (4 * (4 * a))); let B := countZeros 64 (fun a => v (4 * (4 * a + 1)))
  let C := countZeros 64 (fun a => v (4 * (4 * a + 2))); let D := countZeros 64 (fun a => v (4 * (4 * a + 3)))
  let z1 := countZeros 256 (fun a => v (4 * a + 1)); let z2 := countZeros 256 (fun a => v (4 * a + 2))
  let z3 := countZeros 256 (fun a => v (4 * a + 3))
  have hsum : countZeros 1024 v = A + B + C + D + z1 + z2 + z3 := by
    have h1 := hp.2.2.2.2.2.2; have h0 := hp.2.2.1; dsimp only at h1 h0
    simp only [sumRange, show 256 * 4 = 1024 by decide] at h1; omega
  have h1 : z1 ≤ A + B + C + D := by have := hp.2.2.2.1 0 1 (by omega) (by omega); have h0 := hp.2.2.1; dsimp only at this h0; omega
  have h2 : z2 ≤ z1 := hp.2.2.2.1 1 2 (by omega) (by omega)
  have h3 : z3 ≤ z2 := hp.2.2.2.1 2 3 (by omega) (by omega)
  have hBD : B + D ≤ z3 := by simpa [z3, B, D] using hp.2.2.2.2.1
  have hgap : A + B + C + D ≤ z3 + 16 := by
    have h := hp.2.2.2.2.2.1; have h0 := hp.2.2.1; simp only [show 4 - 1 = 3 by decide] at h; dsimp only at h h0; omega
  have hmem := mem_quads4Lit A B C D z1 z2 z3 hp.2.1 (by omega) h1 h2 h3 hBD hgap
  have hDB := hp.2.1.1; have hBA := hp.2.1.2.1; have hDC := hp.2.1.2.2.1; have hCA := hp.2.1.2.2.2.1; have hA10 := hmem.2
  have ht_hi : ∀ w, 192 ≤ w → tuple4Vec A B C D z1 z2 z3 w = true := fun w hw => by
    unfold tuple4Vec
    have hc4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
    rcases hc4 with hc | hc | hc | hc
    · simp only [hc, ↓reduceIte, decide_eq_true_eq]
      have hq4 : w / 4 % 4 = 0 ∨ w / 4 % 4 = 1 ∨ w / 4 % 4 = 2 ∨ w / 4 % 4 = 3 := by omega
      rcases hq4 with hq | hq | hq | hq <;> simp [hq] <;> omega
    · simp only [hc, show ¬ (1 = 0) by omega, ↓reduceIte, decide_eq_true_eq]; omega
    · simp only [hc, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte, decide_eq_true_eq]; omega
    · simp only [hc, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, ↓reduceIte, decide_eq_true_eq]; omega
  have hbf : ∀ g ∈ body.filter (fun g => decide (g.2 < 192)), g.1 < g.2 ∧ g.2 < 192 :=
    fun g hg => ⟨(hbody_wf g (List.mem_filter.mp hg).1).1, of_decide_eq_true (List.mem_filter.mp hg).2⟩
  have htf : ∀ g ∈ tail, g.1 < g.2 ∧ g.2 < 192 :=
    fun g hg => ⟨(htail_wf g hg).1, by have := (htail_wf g hg).2; omega⟩
  have hcf : ∀ g ∈ cap, g.1 < g.2 ∧ g.2 < 192 :=
    fun g hg => ⟨(hcap_wf g hg).1, by have := (hcap_wf g hg).2; omega⟩
  have hsame : ∀ w, w < 33 →
      YoungCornerSort.applyCEs cap (YoungCornerSort.applyCEs (body.filter fun g => decide (g.2 < 192)) (tuple4Vec A B C D z1 z2 z3)) w =
      YoungCornerSort.applyCEs tail (YoungCornerSort.applyCEs (body.filter fun g => decide (g.2 < 192)) (tuple4Vec A B C D z1 z2 z3)) w := by
    by_cases hz16 : z1 < 16
    · rcases chunkList_mem 16 (by omega) quads4Lit (A, B, C, D) hmem.1 with ⟨qs, hqs, hmem_qs⟩
      rcases List.getElem_of_mem hmem_qs with ⟨q, hq, hget⟩
      have hck := List.all_eq_true.mp hcert.1 qs hqs
      have hval : Nat.testBit (packQuadsValid4 qs) (q * 4096 + (z1 + 16 * z2 + 256 * z3)) = true := by
        have := testBit_packQuadsValid4 qs q z1 z2 z3 hq hz16 (by omega) (by omega)
        rw [hget] at this; dsimp only at this; exact this h1 h2 h3 (by omega)
      have hs := checkMaskedEq_sound 8 192 33 (rect4InitFn qs) (packQuadsValid4 qs) _ tail cap (by decide) (by decide) hck hbf htf hcf _ hval
      have hfn : (fun x => if x < 192 then Nat.testBit (rect4InitFn qs x) (q * 4096 + (z1 + 16 * z2 + 256 * z3)) else true) = tuple4Vec A B C D z1 z2 z3 := by
        funext x; by_cases hx : x < 192
        · simp only [hx, ↓reduceIte]; have := testBit_rect4InitFn qs q z1 z2 z3 x hq hz16 (by omega) (by omega); rw [hget] at this; exact this
        · simp [hx, ht_hi x (by omega)]
      rw [← hfn]; exact hs
    · have hspec : A = 8 ∧ B = 0 ∧ C = 8 ∧ D = 0 ∧ z1 = 16 ∧ z2 = 0 ∧ z3 = 0 := by
        have hAB8 := hp.2.1.2.2.2.2.2.1; have hAC8 := hp.2.1.2.2.2.2.2.2.1; omega
      have hs := checkMaskedEq_sound 8 192 33 rect4Special16Init 1 _ tail cap (by decide) (by decide) hcert.2 hbf htf hcf 0 (by decide)
      have hfn : (fun x => if x < 192 then Nat.testBit (rect4Special16Init x) 0 else true) = tuple4Vec A B C D z1 z2 z3 := by
        funext x; by_cases hx : x < 192
        · simp only [hx, ↓reduceIte]; unfold rect4Special16Init tuple4Vec
          rcases hspec with ⟨hA, hB, hC, hD, hZ1, hZ2, hZ3⟩; rw [hA, hB, hC, hD, hZ1, hZ2, hZ3]
          have hc4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
          have htb0 : ∀ (p : Prop) [Decidable p], Nat.testBit (if p then 1 else 0) 0 = decide p := fun p _ => by by_cases hp : p <;> simp [hp]
          rcases hc4 with hc | hc | hc | hc
          · simp only [hc, beq_self_eq_true, ↓reduceIte]
            have hq4 : x / 4 % 4 = 0 ∨ x / 4 % 4 = 1 ∨ x / 4 % 4 = 2 ∨ x / 4 % 4 = 3 := by omega
            rcases hq4 with hq | hq | hq | hq <;> simp [hq, htb0]
          · simp only [hc, beq_iff_eq, show ¬ (1 = 0) by omega, ↓reduceIte]; rw [htb0]
          · simp [hc]
          · simp [hc]
        · simp [hx, ht_hi x (by omega)]
      rw [← hfn]; exact hs
  funext w
  by_cases hw : w < 33
  · have hbody_eq : ∀ x, x < 1024 → YoungCornerSort.applyCEs body u x = YoungCornerSort.applyCEs body (tuple4Vec A B C D z1 z2 z3) x :=
      YoungCornerSort.applyCEs_congr 1024 body u _ (fun g hg => ⟨Nat.lt_trans (hbody_wf g hg).1 (hbody_wf g hg).2, (hbody_wf g hg).2⟩) hu
    rw [YoungCornerSort.applyCEs_congr 1024 cap _ _ (fun g hg => by have := hcap_wf g hg; omega) hbody_eq w (by omega),
        YoungCornerSort.applyCEs_congr 1024 tail _ _ (fun g hg => by have := htail_wf g hg; omega) hbody_eq w (by omega),
        (applyCEs_dropHigh 192 body (fun g hg => (hbody_wf g hg).1) _ ht_hi).2]
    exact hsame w hw
  · rw [applyCEs_untouched cap w (fun g hg => by have := hcap_wf g hg; omega),
        applyCEs_untouched tail w (fun g hg => by have := htail_wf g hg; omega)]

theorem halfRect4_sorts : IsYoungMerger 64 16 (rectCell 4) halfRect4 := by
  have hlit := rect4_lit_eq; have hcut := cutNet_sound 33 post0_4; rw [cut0_4_eq] at hcut
  have hcap_wf : ∀ g ∈ cap0_4, g.1 < g.2 ∧ g.2 < 33 := fun g hg => by
    have := of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.1 g hg); omega
  have hbody_wf : ∀ g ∈ relabelNet (fun a => 4 * a) spBody ++ b0cl_4, g.1 < g.2 ∧ g.2 < 1024 := fun g hg =>
    post0_4_wf g (hcut.2.2.2 g (List.mem_append.mpr (Or.inl hg)))
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · unfold halfRect4 at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2; exact pre0_4_wf g h1; exact hbody_wf g h2
    · have := hcap_wf g h3; omega
  · have hbase : IsSorted 1024 (YoungCornerSort.applyCEs (pre0_4 ++ (relabelNet (fun a => 4 * a) spBody ++ b0cl_4) ++ cut0_4_t) v) := by
      rw [List.append_assoc, YoungCornerSort.applyCEs_append, hcut.1, ← YoungCornerSort.applyCEs_append]
      exact baseRect4_sorts v hv
    have hrep := terminal_cap_replace 1024 33 (by omega) (pre0_4 ++ (relabelNet (fun a => 4 * a) spBody ++ b0cl_4)) cut0_4_t cap0_4
      (fun g hg => by rcases List.mem_append.mp hg with h1 | h2; have := pre0_4_wf g h1; exact ⟨by omega, this.2⟩; have := hbody_wf g h2; exact ⟨by omega, this.2⟩)
      hcut.2.2.1 (fun g hg => ⟨Nat.lt_trans (hcap_wf g hg).1 (hcap_wf g hg).2, (hcap_wf g hg).2⟩) v hbase ?_
    · unfold halfRect4; rw [hrep]; exact hbase
    · intro hcz; rw [YoungCornerSort.applyCEs_append]
      have hck : (chunkList 16 quads4Lit).all (fun qs =>
          checkMaskedEq 8 192 33 (rect4InitFn qs) (packQuadsValid4 qs) ((relabelNet (fun a => 4 * a) spBody ++ b0cl_4).filter fun g => decide (g.2 < 192)) cut0_4_t cap0_4) = true ∧
          checkMaskedEq 8 192 33 rect4Special16Init 1 ((relabelNet (fun a => 4 * a) spBody ++ b0cl_4).filter fun g => decide (g.2 < 192)) cut0_4_t cap0_4 = true := by
        rw [hlit.1]; exact rect4_end0_cert
      exact rect4_cert_step _ cut0_4_t cap0_4 hbody_wf
        (fun g hg => ⟨(post0_4_wf g (hcut.2.2.2 g (List.mem_append.mpr (Or.inr hg)))).1, (hcut.2.2.1 g hg).2⟩)
        hcap_wf hck v hv hcz (YoungCornerSort.applyCEs pre0_4 v) (pre0_4_after v hv)

end TerminalCapsRect
