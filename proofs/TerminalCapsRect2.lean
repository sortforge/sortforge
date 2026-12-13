module

/-
  TerminalCapsRect2.lean — Complete unconditional proof of `rect2Net` (`H_2 = 4,445`):
  `rect2_sorts : IsYoungMerger 32 16 (rectCell 2) rect2Net ∧ rect2Net.length = 4445`.
-/

public import BinaryMerge
public import CornerLiftCert
public import CornerLiftYoung
public import GridSort
public import LeafYoung
public import NetAlgebra
public import PeriodicMerge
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

open BinaryMerge CornerLift CornerLiftCert CornerLiftYoung GridSort LeafYoung NetAlgebra PeriodicMerge TerminalCapsAlgebra TerminalCapsCert TerminalCapsLeavesCert TerminalCapsYoung YoungCornerSort

/-! ### 1. `halfRect2` (`end = 0`) -/

def pre0_2 : List (Nat × Nat) :=
  relabelNet (fun a => 2 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++
  relabelNet (fun a => 2 * a + 1) y16Gates

def halfRect2 : List (Nat × Nat) := pre0_2 ++ (relabelNet (fun a => 2 * a) spBody ++ b0cl_2) ++ cap0_2

private theorem pre0_2_wf : ∀ g ∈ pre0_2, g.1 < g.2 ∧ g.2 < 512 := fun g hg => by
  unfold pre0_2 at hg; rcases List.mem_append.mp hg with h1 | h2
  · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
    unfold mapCopies relabelNet at he; rcases List.mem_flatMap.mp he with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 f hf; dsimp only; omega
  · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩; have := y16_sorts.1 e he; dsimp only; omega

private theorem post0_2_wf : ∀ g ∈ post0_2, g.1 < g.2 ∧ g.2 < 512 := fun g hg => by
  unfold post0_2 at hg; rcases List.mem_append.mp hg with h1 | h2
  · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩; have := splice_valid 64 (Or.inl rfl) e he; dsimp only; omega
  · exact binaryNet_valid 256 4 g h2

private theorem pre0_2_after (v : Nat → Bool) (hv : IsYoung 32 16 (rectCell 2) v) :
    ∀ w, w < 512 → YoungCornerSort.applyCEs pre0_2 v w = tuple2Vec
      (countZeros 64 (fun a => v (2 * (4 * a)))) (countZeros 64 (fun a => v (2 * (4 * a + 1))))
      (countZeros 64 (fun a => v (2 * (4 * a + 2)))) (countZeros 64 (fun a => v (2 * (4 * a + 3))))
      (countZeros 256 (fun a => v (2 * a + 1))) w := by
  have hp := young_rect_class_props 2 (by omega) v hv
  have hq0 := young_cell_quarter_inQ 3 (by omega) (fun a => v (2 * a)) (by simpa using hp.1 0 (by omega))
  have hwf0 : ∀ g ∈ mapCopies 4 (fun q a => 4 * a + q) y8Gates, g.1 < 256 ∧ g.2 < 256 := fun g hg => by
    unfold mapCopies relabelNet at hg; rcases List.mem_flatMap.mp hg with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 e he; dsimp only; omega
  have hwf1 : ∀ g ∈ y16Gates, g.1 < 256 ∧ g.2 < 256 := fun g hg => ⟨Nat.lt_trans (y16_sorts.1 g hg).1 (y16_sorts.1 g hg).2, (y16_sorts.1 g hg).2⟩
  intro w hw; unfold pre0_2; rw [YoungCornerSort.applyCEs_append]
  by_cases h2 : w % 2 = 0
  · rw [applyCEs_untouched _ w (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp only; omega)]
    rw [show w = 2 * (w / 2) by omega]
    rw [applyCEs_relabelNet 256 (fun a => 2 * a) (fun a b _ _ h => by omega) _ hwf0 v (w / 2) (by omega)]
    have hmc := (applyCEs_mapCopies 4 64 (fun q a => 4 * a + q) (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      y8Gates (fun g hg => ⟨Nat.lt_trans (y8_sorts_young.1.1 g hg).1 (y8_sorts_young.1.1 g hg).2, (y8_sorts_young.1.1 g hg).2⟩) (fun a => v (2 * a))).1
    have h1 := hmc (w / 2 % 4) (w / 2 / 4) (by omega) (by omega)
    rw [show 4 * (w / 2 / 4) + w / 2 % 4 = w / 2 by omega] at h1; rw [h1]
    have hs := y8_sorts_young.1.2 _ (hq0.1 (w / 2 % 4) (by omega))
    rw [isSorted_iff_decide_countZeros 64 _ hs (w / 2 / 4) (by omega),
        countZeros_applyCEs 64 y8Gates (fun g hg => ⟨Nat.lt_trans (y8_sorts_young.1.1 g hg).1 (y8_sorts_young.1.1 g hg).2, (y8_sorts_young.1.1 g hg).2⟩)]
    unfold tuple2Vec; simp only [show 2 * (w / 2) % 2 = 0 by omega, show 2 * (w / 2) / 2 = w / 2 by omega, ↓reduceIte]
    have hq4 : w / 2 % 4 = 0 ∨ w / 2 % 4 = 1 ∨ w / 2 % 4 = 2 ∨ w / 2 % 4 = 3 := by omega
    rcases hq4 with hq | hq | hq | hq <;> simp [hq]
  · rw [show w = 2 * (w / 2) + 1 by omega]
    rw [applyCEs_relabelNet 256 (fun a => 2 * a + 1) (fun a b _ _ h => by omega) _ hwf1 _ (w / 2) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 y16Gates _ (fun a => v (2 * a + 1)) hwf1 (fun a _ =>
      applyCEs_untouched _ _ (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp only; omega) v) (w / 2) (by omega)]
    have hs := y16_sorts.2 _ (hp.1 1 (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 2) (by omega), countZeros_applyCEs 256 y16Gates hwf1]
    unfold tuple2Vec; simp [show (2 * (w / 2) + 1) / 2 = w / 2 by omega]

private theorem baseRect2_sorts (v : Nat → Bool) (hv : IsYoung 32 16 (rectCell 2) v) :
    IsSorted 512 (YoungCornerSort.applyCEs (pre0_2 ++ post0_2) v) := by
  have hp := young_rect_class_props 2 (by omega) v hv
  unfold pre0_2 post0_2
  rw [show (relabelNet (fun a => 2 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ relabelNet (fun a => 2 * a + 1) y16Gates) ++
      (relabelNet (fun a => 2 * a) (splice 64) ++ binaryNet 256 4) =
      ((relabelNet (fun a => 2 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ relabelNet (fun a => 2 * a + 1) y16Gates) ++
      relabelNet (fun a => 2 * a) (splice 64)) ++ binaryNet 256 4 by simp [List.append_assoc]]
  rw [YoungCornerSort.applyCEs_append]
  have hcomm := applyCEs_comm_disjoint_nets (relabelNet (fun a => 2 * a + 1) y16Gates) (relabelNet (fun a => 2 * a) (splice 64))
    (fun a ha b hb => by unfold relabelNet at ha hb; rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; dsimp only; omega)
  have hafter : ∀ w, w < 512 →
      YoungCornerSort.applyCEs ((relabelNet (fun a => 2 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ relabelNet (fun a => 2 * a + 1) y16Gates) ++
        relabelNet (fun a => 2 * a) (splice 64)) v w =
      ProfileInit 2 (fun r => countZeros 256 (fun a => v (2 * a + r))) w := fun w hw => by
    rw [List.append_assoc, YoungCornerSort.applyCEs_append, hcomm, ← YoungCornerSort.applyCEs_append, ← List.append_assoc]
    have hrel_app : relabelNet (fun a => 2 * a) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ relabelNet (fun a => 2 * a) (splice 64) =
        relabelNet (fun a => 2 * a) y16Gates := by unfold relabelNet y16Gates; rw [List.map_append]
    rw [hrel_app]
    have hmc := (applyCEs_mapCopies 2 256 (fun r a => 2 * a + r) (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      y16Gates (fun g hg => ⟨Nat.lt_trans (y16_sorts.1 g hg).1 (y16_sorts.1 g hg).2, (y16_sorts.1 g hg).2⟩) v).1
    have hmc_eq : mapCopies 2 (fun r a => 2 * a + r) y16Gates = relabelNet (fun a => 2 * a) y16Gates ++ relabelNet (fun a => 2 * a + 1) y16Gates := by
      unfold mapCopies; simp [List.range_succ]
    rw [← hmc_eq]
    have h1 := hmc (w % 2) (w / 2) (by omega) (by omega)
    rw [show 2 * (w / 2) + w % 2 = w by omega] at h1; rw [h1]
    have hs := y16_sorts.2 _ (hp.1 (w % 2) (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 2) (by omega),
        countZeros_applyCEs 256 y16Gates (fun g hg => ⟨Nat.lt_trans (y16_sorts.1 g hg).1 (y16_sorts.1 g hg).2, (y16_sorts.1 g hg).2⟩)]; rfl
  have hcongr := YoungCornerSort.applyCEs_congr 512 (binaryNet 256 4) _ _
    (fun g hg => ⟨Nat.lt_trans (binaryNet_valid 256 4 g hg).1 (binaryNet_valid 256 4 g hg).2, (binaryNet_valid 256 4 g hg).2⟩) hafter
  have hb := binaryNet_sorts 256 4 (countZeros 256 (fun a => v (2 * a))) (countZeros 256 (fun a => v (2 * a + 1)))
    (countZeros_le 256 _) (by simpa using hp.2.2.2.1 0 1 (by omega) (by omega)) (by simpa using hp.2.2.2.2.2.1)
  have hpi : ProfileInit 2 (fun r => countZeros 256 (fun a => v (2 * a + r))) =
      ProfileInit 2 (fun r => if r = 0 then countZeros 256 (fun a => v (2 * a)) else countZeros 256 (fun a => v (2 * a + 1))) := by
    funext w; unfold ProfileInit
    by_cases h0 : w % 2 = 0
    · simp [h0]
    · have h1 : w % 2 = 1 := by omega
      simp [h1]
  intro i j hij hj hi
  rw [hcongr i (by omega), hpi, hb i (by omega)] at hi; rw [hcongr j hj, hpi, hb j hj]
  simp only [decide_eq_true_eq] at hi ⊢; omega

theorem halfRect2_sorts : IsYoungMerger 32 16 (rectCell 2) halfRect2 := by
  have hlit := rect2_lit_eq; have hcut := cutNet_sound 17 post0_2; rw [cut0_2_eq] at hcut
  have hcap_wf : ∀ g ∈ cap0_2, g.1 < g.2 ∧ g.2 < 17 := fun g hg => by
    have := of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.1 g hg); omega
  have hbody_wf : ∀ g ∈ relabelNet (fun a => 2 * a) spBody ++ b0cl_2, g.1 < g.2 ∧ g.2 < 512 := fun g hg =>
    post0_2_wf g (hcut.2.2.2 g (List.mem_append.mpr (Or.inl hg)))
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · unfold halfRect2 at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2; exact pre0_2_wf g h1; exact hbody_wf g h2
    · have := hcap_wf g h3; omega
  · have hbase : IsSorted 512 (YoungCornerSort.applyCEs (pre0_2 ++ (relabelNet (fun a => 2 * a) spBody ++ b0cl_2) ++ cut0_2_t) v) := by
      rw [List.append_assoc, YoungCornerSort.applyCEs_append, hcut.1, ← YoungCornerSort.applyCEs_append]
      exact baseRect2_sorts v hv
    have hrep := terminal_cap_replace 512 17 (by omega) (pre0_2 ++ (relabelNet (fun a => 2 * a) spBody ++ b0cl_2)) cut0_2_t cap0_2
      (fun g hg => by rcases List.mem_append.mp hg with h1 | h2; have := pre0_2_wf g h1; exact ⟨by omega, this.2⟩; have := hbody_wf g h2; exact ⟨by omega, this.2⟩)
      hcut.2.2.1 (fun g hg => ⟨Nat.lt_trans (hcap_wf g hg).1 (hcap_wf g hg).2, (hcap_wf g hg).2⟩) v hbase ?_
    · unfold halfRect2; rw [hrep]; exact hbase
    · intro hcz; rw [YoungCornerSort.applyCEs_append]
      have hck : checkMaskedEq 6 64 17 (rect2InitFn quads2Lit) (packQuadsValid2 quads2Lit)
          ((relabelNet (fun a => 2 * a) spBody ++ b0cl_2).filter fun g => decide (g.2 < 64)) cut0_2_t cap0_2 = true := by
        rw [hlit.1]; exact rect2_end0_cert
      exact rect2_cert_step _ cut0_2_t cap0_2 hbody_wf
        (fun g hg => ⟨(post0_2_wf g (hcut.2.2.2 g (List.mem_append.mpr (Or.inr hg)))).1, (hcut.2.2.1 g hg).2⟩)
        hcap_wf hck v hv hcz (YoungCornerSort.applyCEs pre0_2 v) (pre0_2_after v hv)

/-! ### 2. `rect2Net` (`H_2 = 4,445`, `end = 1`) -/

def rect2Pre1 : List (Nat × Nat) :=
  relabelNet (fun x => 2 * x + 1) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
  relabelNet (fun x => 2 * x) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
  relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody)

def rect2Net : List (Nat × Nat) := rect2Pre1 ++ cut1_2_b ++ cap1_2

private theorem reflect_halfRect2_eq (v : Nat → Bool) :
    YoungCornerSort.applyCEs (rect2Pre1 ++ post1_2) v = YoungCornerSort.applyCEs (reflectNet 512 halfRect2) v := by
  have href_map : ∀ f g (net : List (Nat × Nat)),
      (∀ e ∈ net, e.1 < e.2 ∧ e.2 < 256 ∧ 511 - f e.2 = g (255 - e.2) ∧ 511 - f e.1 = g (255 - e.1)) →
      reflectNet 512 (relabelNet f net) = relabelNet g (reflectNet 256 net) := fun f g net hf => by
    unfold reflectNet relabelNet; rw [List.map_map, List.map_map]
    refine List.map_congr_left fun e he => ?_; have := hf e he
    simp only [Function.comp_apply, show 512 - 1 = 511 by decide, show 256 - 1 = 255 by decide]; ext <;> omega
  have h1 := href_map (fun a => 2 * a) (fun x => 2 * x + 1) (mapCopies 4 (fun q a => 4 * a + q) y8Gates) fun e he => by
    unfold mapCopies relabelNet at he; rcases List.mem_flatMap.mp he with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 p hp; dsimp only; omega
  have h2 := href_map (fun a => 2 * a + 1) (fun x => 2 * x) y16Gates fun e he => by have := y16_sorts.1 e he; omega
  have h3 := href_map (fun a => 2 * a) (fun x => 2 * x + 1) spBody fun e he => by have := spBody_valid e he; omega
  have h4 : reflectNet 256 y16Gates = reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ reflectNet 256 (splice 64) := by
    unfold reflectNet y16Gates; rw [List.map_append]
  have href_half : reflectNet 512 halfRect2 =
      relabelNet (fun x => 2 * x + 1) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
      relabelNet (fun x => 2 * x) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
      relabelNet (fun x => 2 * x) (reflectNet 256 (splice 64)) ++
      relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody) ++
      reflectNet 512 b0cl_2 ++ reflectNet 512 cap0_2 := by
    unfold halfRect2 pre0_2 reflectNet; simp only [List.map_append]
    change reflectNet 512 _ ++ reflectNet 512 _ ++ (reflectNet 512 _ ++ reflectNet 512 b0cl_2) ++ reflectNet 512 cap0_2 = _
    rw [h1, h2, h3, h4]; unfold relabelNet; simp only [List.map_append, List.append_assoc]; rfl
  rw [href_half]; unfold rect2Pre1 post1_2
  have hcomm := applyCEs_comm_disjoint_nets (relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody)) (relabelNet (fun x => 2 * x) (reflectNet 256 (splice 64)))
    (fun a ha b hb => by unfold relabelNet at ha hb; rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; dsimp only; omega)
  simp only [List.append_assoc, YoungCornerSort.applyCEs_append]
  have hmid : ∀ u, YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x) (reflectNet 256 (splice 64)))
      (YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody)) u) =
      YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody))
      (YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x) (reflectNet 256 (splice 64))) u) := fun u => by
    rw [← YoungCornerSort.applyCEs_append, hcomm, YoungCornerSort.applyCEs_append]
  rw [hmid]

private theorem rect2Pre1_after_small (v : Nat → Bool) (hv : IsYoung 32 16 (rectCell 2) v) (hcz : countZeros 512 v < 17) :
    ∀ w, w < 512 → YoungCornerSort.applyCEs rect2Pre1 v w = tuple2Vec
      (countZeros 64 (fun a => v (2 * (4 * a)))) (countZeros 64 (fun a => v (2 * (4 * a + 1))))
      (countZeros 64 (fun a => v (2 * (4 * a + 2)))) (countZeros 64 (fun a => v (2 * (4 * a + 3))))
      (countZeros 256 (fun a => v (2 * a + 1))) w := by
  have hp := young_rect_class_props 2 (by omega) v hv
  have hz1_le8 : countZeros 256 (fun a => v (2 * a + 1)) ≤ 8 := by
    have h1 := hp.2.2.2.2.2.2; have h2 := hp.2.2.2.1 0 1 (by omega) (by omega); dsimp only at h1 h2
    simp only [sumRange, show 256 * 2 = 512 by decide] at h1; omega
  have hwf_y8 : ∀ g ∈ reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates), g.1 < 256 ∧ g.2 < 256 := fun g hg => by
    unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
    unfold mapCopies relabelNet at he; rcases List.mem_flatMap.mp he with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 p hp; dsimp only; omega
  have hwf_sp : ∀ g ∈ reflectNet 256 spBody, g.1 < 256 ∧ g.2 < 256 := fun g hg => by
    unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := spBody_valid e he; dsimp only; omega
  intro w hw; unfold rect2Pre1
  have hcomm := applyCEs_comm_disjoint_nets (relabelNet (fun x => 2 * x) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)))
    (relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody))
    (fun a ha b hb => by unfold relabelNet at ha hb; rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; dsimp only; omega)
  rw [List.append_assoc, YoungCornerSort.applyCEs_append, hcomm, ← YoungCornerSort.applyCEs_append, ← List.append_assoc]
  have hcomb : relabelNet (fun x => 2 * x + 1) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
      relabelNet (fun x => 2 * x + 1) (reflectNet 256 spBody) =
      relabelNet (fun x => 2 * x + 1) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ reflectNet 256 spBody) := by
    unfold relabelNet; rw [List.map_append]
  rw [hcomb, YoungCornerSort.applyCEs_append]
  by_cases h2 : w % 2 = 0
  · rw [show w = 2 * (w / 2) by omega]
    rw [applyCEs_relabelNet 256 (fun x => 2 * x) (fun a b _ _ h => by omega) _ hwf_y8 _ (w / 2) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 _ _ (fun a => v (2 * a)) hwf_y8 (fun a _ =>
      applyCEs_untouched _ _ (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp only; omega) v) (w / 2) (by omega)]
    rw [reflect_mapCopies4_y8 (fun a => v (2 * a)) (by simpa using hp.1 0 (by omega)) (w / 2) (by omega)]
    unfold quadVec ProfileInit tuple2Vec; simp only [show 2 * (w / 2) % 2 = 0 by omega, show 2 * (w / 2) / 2 = w / 2 by omega, ↓reduceIte]
  · rw [applyCEs_untouched _ w (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp only; omega)]
    rw [show w = 2 * (w / 2) + 1 by omega]
    have hwf_both : ∀ g ∈ reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ reflectNet 256 spBody, g.1 < 256 ∧ g.2 < 256 := fun g hg => by
      rcases List.mem_append.mp hg with ha | hb; exact hwf_y8 g ha; exact hwf_sp g hb
    rw [applyCEs_relabelNet 256 (fun x => 2 * x + 1) (fun a b _ _ h => by omega) _ hwf_both v (w / 2) (by omega)]
    rw [reflect_spBody_sorts_small (fun a => v (2 * a + 1)) (hp.1 1 (by omega)) hz1_le8 (w / 2) (by omega)]
    unfold tuple2Vec; simp [show (2 * (w / 2) + 1) / 2 = w / 2 by omega]

/-- **Theorem 3 (`k = 2`):** `rect2Net` is a valid `32 × 16` Young merger of length `4,445`. -/
theorem rect2_sorts : IsYoungMerger 32 16 (rectCell 2) rect2Net ∧ rect2Net.length = 4445 := by
  have hlit := rect2_lit_eq
  have hcut0 := cutNet_sound 17 post0_2; rw [cut0_2_eq] at hcut0
  have hcut1 := cutNet_sound 17 post1_2; rw [cut1_2_eq] at hcut1
  have hpost1_wf : ∀ g ∈ post1_2, g.1 < g.2 ∧ g.2 < 512 := fun g hg => by
    unfold post1_2 at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
        unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := splice_valid 64 (Or.inl rfl) f hf; dsimp only; omega
      · unfold reflectNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
        have := post0_2_wf e (hcut0.2.2.2 e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))); dsimp only; omega
    · unfold reflectNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
      have := of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.1 e he); dsimp only; omega
  have hpre1_wf : ∀ g ∈ rect2Pre1, g.1 < g.2 ∧ g.2 < 512 := fun g hg => by
    unfold rect2Pre1 at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
        unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
        unfold mapCopies relabelNet at hf; rcases List.mem_flatMap.mp hf with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        have := List.mem_range.mp hq; have := y8_sorts_young.1.1 p hp; dsimp only; omega
      · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
        unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
        unfold mapCopies relabelNet at hf; rcases List.mem_flatMap.mp hf with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        have := List.mem_range.mp hq; have := y8_sorts_young.1.1 p hp; dsimp only; omega
    · unfold relabelNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
      unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := spBody_valid f hf; dsimp only; omega
  have hcap1_wf : ∀ g ∈ cap1_2, g.1 < g.2 ∧ g.2 < 17 := fun g hg => by
    have := of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.2 g hg); omega
  have hbody1_wf : ∀ g ∈ cut1_2_b, g.1 < g.2 ∧ g.2 < 512 := fun g hg =>
    hpost1_wf g (hcut1.2.2.2 g (List.mem_append.mpr (Or.inl hg)))
  refine ⟨⟨fun g hg => ?_, fun v hv => ?_⟩, ?_⟩
  · unfold rect2Net at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2; exact hpre1_wf g h1; exact hbody1_wf g h2
    · have := hcap1_wf g h3; omega
  · have hbase : IsSorted 512 (YoungCornerSort.applyCEs (rect2Pre1 ++ cut1_2_b ++ cut1_2_t) v) := by
      rw [List.append_assoc, YoungCornerSort.applyCEs_append, hcut1.1, ← YoungCornerSort.applyCEs_append, reflect_halfRect2_eq]
      exact (reflectNet_rectYoungMerger 2 (by omega) halfRect2 halfRect2_sorts).2 v hv
    have hrep := terminal_cap_replace 512 17 (by omega) (rect2Pre1 ++ cut1_2_b) cut1_2_t cap1_2
      (fun g hg => by rcases List.mem_append.mp hg with h1 | h2; have := hpre1_wf g h1; exact ⟨by omega, this.2⟩; have := hbody1_wf g h2; exact ⟨by omega, this.2⟩)
      hcut1.2.2.1 (fun g hg => ⟨Nat.lt_trans (hcap1_wf g hg).1 (hcap1_wf g hg).2, (hcap1_wf g hg).2⟩) v hbase ?_
    · unfold rect2Net; rw [hrep]; exact hbase
    · intro hcz; rw [YoungCornerSort.applyCEs_append]
      have hck : checkMaskedEq 6 64 17 (rect2InitFn quads2Lit) (packQuadsValid2 quads2Lit)
          (cut1_2_b.filter fun g => decide (g.2 < 64)) cut1_2_t cap1_2 = true := by
        rw [hlit.2.1]; exact rect2_end1_cert
      exact rect2_cert_step cut1_2_b cut1_2_t cap1_2 hbody1_wf
        (fun g hg => ⟨(hpost1_wf g (hcut1.2.2.2 g (List.mem_append.mpr (Or.inr hg)))).1, (hcut1.2.2.1 g hg).2⟩)
        hcap1_wf hck v hv hcz (YoungCornerSort.applyCEs rect2Pre1 v) (rect2Pre1_after_small v hv hcz)
  · unfold rect2Net rect2Pre1
    have hsp64 : (splice 64).length = 835 := splice_length 64 (Or.inl rfl)
    have hbin : (binaryNet 256 4).length = 1009 := by
      have := binaryNet_length 256 4 (by decide); revert this; generalize (binaryNet 256 4).length = L; intro h; omega
    have hpost0_len : post0_2.length = 1844 := by unfold post0_2 relabelNet; rw [List.length_append, List.length_map, hsp64, hbin]
    have hb0cl_len : b0cl_2.length = 988 := by
      have h0 := hcut0.2.1; simp only [List.length_append, relabelNet, List.length_map, spBody_length, hlit.2.2.2.2.1, hpost0_len] at h0
      revert h0; generalize b0cl_2.length = L; intro h; omega
    have hpost1_len : post1_2.length = 1850 := by
      unfold post1_2 relabelNet reflectNet; simp only [List.length_append, List.length_map, hsp64, hb0cl_len, hlit.2.2.2.2.2.1]
    have hy8_len : (mapCopies 4 (fun q a => 4 * a + q) y8Gates).length = 884 := by rw [GridSort.mapCopies_length, y8_sorts_young.2]
    have hcb1 : cut1_2_b.length = 1822 := by
      have hc1 := hcut1.2.1; dsimp only at hc1
      generalize cut1_2_b = B at hc1 ⊢
      rw [hlit.2.2.2.2.2.2.1, hpost1_len] at hc1; omega
    have hcap1_len : cap1_2.length = 27 := hlit.2.2.2.2.2.2.2.1
    generalize cut1_2_b = B at hcb1 ⊢
    simp only [List.length_append, relabelNet, reflectNet, List.length_map, hy8_len, spBody_length, hcb1, hcap1_len]

end TerminalCapsRect
