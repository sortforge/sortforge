module

/-
  TerminalCapsOuter4.lean — Generic 4-way reflected half-outer swap (`outer4_reflect_base`)
  and double-cap step (`outer4_double_sorts`) used for both `outer16_sorts` and `outer32_sorts`.
-/

public import BinaryMerge
public import CornerLiftCore
public import GridSort
public import NetAlgebra
public import PeriodicMerge
public import PGateDisjoint
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsOuter
public import TerminalCapsOuter8
public import TerminalCapsOuterHelper
public import TerminalCapsRect
public import TerminalCapsRect4
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsOuter

open BinaryMerge CornerLift GridSort NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsAlgebra TerminalCapsCert TerminalCapsRect YoungCornerSort

/-! ### 1. Disjointness & Swap Helper for 4-Way Reflected Half-Outer Networks -/

theorem outer4_reflect_base (k : Nat) (hk : 2 ≤ k) (sub subRef : List (Nat × Nat))
    (anchor newGate : Nat × Nat)
    (hsub_wf : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < 256 * k)
    (hsub_ne : ∀ g ∈ sub, 0 < g.1 ∧ g.2 < 256 * k - 1)
    (hsubRef_eq : ∀ v, YoungCornerSort.applyCEs subRef v = YoungCornerSort.applyCEs (reflectNet (256 * k) sub) v)
    (hsubRef_ne : ∀ g ∈ subRef, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 256 * k - 1)
    (hng : newGate.1 = 1 ∧ newGate.1 < newGate.2 ∧ newGate.2 < 256 * (4 * k) ∧ newGate.2 % 4 = 0)
    (h0 : IsYoungMerger (16 * (4 * k)) 16 (rectCell (4 * k))
      (insertBefore anchor newGate (relabelNet (fun a => 4 * a) sub) ++
       (relabelNet (fun a => 4 * a + 1) sub ++ relabelNet (fun a => 4 * a + 2) sub ++ relabelNet (fun a => 4 * a + 3) sub) ++
       dropTwo (1, 16) (1, 4) (instantiate 4 (256 * k) promotedF4_16))) :
    let N := 256 * (4 * k)
    IsYoungMerger (16 * (4 * k)) 16 (rectCell (4 * k))
      (relabelNet (fun a => 4 * a) subRef ++
       (relabelNet (fun a => 4 * a + 1) (reflectNet (256 * k) sub) ++
        relabelNet (fun a => 4 * a + 2) (reflectNet (256 * k) sub) ++
        reflectNet N (insertBefore anchor newGate (relabelNet (fun a => 4 * a) sub))) ++
       reflectNet N (dropTwo (1, 16) (1, 4) (instantiate 4 (256 * k) promotedF4_16))) := by
  let N := 256 * (4 * k)
  let halfNet := insertBefore anchor newGate (relabelNet (fun a => 4 * a) sub) ++
    (relabelNet (fun a => 4 * a + 1) sub ++ relabelNet (fun a => 4 * a + 2) sub ++ relabelNet (fun a => 4 * a + 3) sub) ++
    dropTwo (1, 16) (1, 4) (instantiate 4 (256 * k) promotedF4_16)
  let c0 := relabelNet (fun a => 4 * a) (reflectNet (256 * k) sub)
  let c1 := relabelNet (fun a => 4 * a + 1) (reflectNet (256 * k) sub)
  let c2 := relabelNet (fun a => 4 * a + 2) (reflectNet (256 * k) sub)
  let c3 := reflectNet N (insertBefore anchor newGate (relabelNet (fun a => 4 * a) sub))
  let cl := reflectNet N (dropTwo (1, 16) (1, 4) (instantiate 4 (256 * k) promotedF4_16))
  have href := reflectNet_rectYoungMerger (4 * k) (by omega) halfNet h0
  have href3 : reflectNet N (relabelNet (fun a => 4 * a + 3) sub) = c0 := by
    simpa [N, c0, show 256 * (4 * k) = 4 * (256 * k) by omega] using reflect_relabel_mul 4 (256 * k) 3 (by omega) sub hsub_wf
  have href2 : reflectNet N (relabelNet (fun a => 4 * a + 2) sub) = c1 := by
    simpa [N, c1, show 256 * (4 * k) = 4 * (256 * k) by omega] using reflect_relabel_mul 4 (256 * k) 2 (by omega) sub hsub_wf
  have href1 : reflectNet N (relabelNet (fun a => 4 * a + 1) sub) = c2 := by
    simpa [N, c2, show 256 * (4 * k) = 4 * (256 * k) by omega] using reflect_relabel_mul 4 (256 * k) 1 (by omega) sub hsub_wf
  have hmod : ∀ r, r < 3 → ∀ x ∈ relabelNet (fun a => 4 * a + r) (reflectNet (256 * k) sub),
      x.1 < x.2 ∧ x.1 % 4 = r ∧ x.2 % 4 = r ∧ x.2 < N - 2 := fun r hr x hx => by
    unfold relabelNet at hx; rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
    unfold reflectNet at hf; rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
    have := hsub_wf p hp; have := hsub_ne p hp; dsimp only; omega
  have hdisj_c3 : ∀ a ∈ c3, ∀ b ∈ c2 ++ c1 ++ c0, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := fun a ha b hb => by
    unfold c3 reflectNet at ha; rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
    have hb' : b.1 < b.2 ∧ b.1 % 4 ≠ 3 ∧ b.2 % 4 ≠ 3 ∧ b.2 < N - 2 := by
      rcases List.mem_append.mp hb with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have := hmod 2 (by omega) b h1; omega
        · have := hmod 1 (by omega) b h2; omega
      · have := hmod 0 (by omega) b h3; omega
    rcases insertBefore_mem anchor newGate _ e he with rfl | hmem
    · dsimp only; omega
    · unfold relabelNet at hmem; rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩; have := hsub_wf q hq; dsimp only; omega
  have hdisj_2 : ∀ a ∈ c2, ∀ b ∈ c1 ++ c0, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := fun a ha b hb => by
    have ha' := hmod 2 (by omega) a ha
    rcases List.mem_append.mp hb with h1 | h2
    · have := hmod 1 (by omega) b h1; omega
    · have := hmod 0 (by omega) b h2; omega
  have hdisj_1 : ∀ a ∈ c1, ∀ b ∈ c0, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := fun a ha b hb => by
    have ha' := hmod 1 (by omega) a ha; have hb' := hmod 0 (by omega) b hb; omega
  have hc0_eq : ∀ v, YoungCornerSort.applyCEs (relabelNet (fun a => 4 * a) subRef) v = YoungCornerSort.applyCEs c0 v := fun v => by
    funext w; by_cases hm4 : w % 4 = 0
    · by_cases hwN : w < N
      · rw [show w = 4 * (w / 4) by omega]
        rw [applyCEs_relabelNet (256 * k) (fun a => 4 * a) (fun _ _ _ _ h => by omega) subRef (fun g hg => ⟨by have := hsubRef_ne g hg; omega, by have := hsubRef_ne g hg; omega⟩) v (w / 4) (by omega),
            applyCEs_relabelNet (256 * k) (fun a => 4 * a) (fun _ _ _ _ h => by omega) (reflectNet (256 * k) sub) (fun g hg => by unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hsub_wf e he; dsimp only; omega) v (w / 4) (by omega),
            hsubRef_eq]
      · rw [applyCEs_untouched _ w (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hsubRef_ne e he; dsimp only; omega),
            applyCEs_untouched _ w (fun g hg => by unfold c0 relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hsub_wf f hf; dsimp only; omega)]
    · rw [applyCEs_untouched _ w (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp only; omega),
          applyCEs_untouched _ w (fun g hg => by unfold c0 relabelNet at hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp only; omega)]
  have hswap : ∀ v, YoungCornerSort.applyCEs (relabelNet (fun a => 4 * a) subRef ++ (c1 ++ c2 ++ c3) ++ cl) v =
      YoungCornerSort.applyCEs (reflectNet N halfNet) v := fun v => by
    unfold halfNet; rw [reflectNet_append, reflectNet_append, reflectNet_append, reflectNet_append, href1, href2, href3]
    change YoungCornerSort.applyCEs ((relabelNet (fun a => 4 * a) subRef ++ (c1 ++ c2 ++ c3)) ++ cl) v =
      YoungCornerSort.applyCEs ((c3 ++ (c2 ++ c1 ++ c0)) ++ cl) v
    rw [YoungCornerSort.applyCEs_append (xs := relabelNet (fun a => 4 * a) subRef ++ (c1 ++ c2 ++ c3)),
        YoungCornerSort.applyCEs_append (xs := c3 ++ (c2 ++ c1 ++ c0))]
    congr 1
    rw [YoungCornerSort.applyCEs_append, hc0_eq, ← YoungCornerSort.applyCEs_append,
        show c0 ++ (c1 ++ c2 ++ c3) = (c0 ++ c1 ++ c2) ++ c3 by simp [List.append_assoc],
        YoungCornerSort.applyCEs_append]
    have h12 : YoungCornerSort.applyCEs (c0 ++ c1 ++ c2) v = YoungCornerSort.applyCEs (c2 ++ c1 ++ c0) v := by
      rw [YoungCornerSort.applyCEs_append, ← applyCEs_comm_disjoint_nets c1 c0 hdisj_1, ← YoungCornerSort.applyCEs_append,
          ← applyCEs_comm_disjoint_nets c2 (c1 ++ c0) hdisj_2, List.append_assoc]
    rw [h12, ← YoungCornerSort.applyCEs_append, ← applyCEs_comm_disjoint_nets c3 (c2 ++ c1 ++ c0) hdisj_c3]
  refine ⟨fun g hg => ?_, fun v hv => by rw [hswap v]; exact href.2 v hv⟩
  rcases List.mem_append.mp hg with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩; have := hsubRef_ne e he; dsimp only; omega
    · rcases List.mem_append.mp h2 with h21 | h22
      · rcases List.mem_append.mp h21 with ha | hb
        · unfold relabelNet at ha; rcases List.mem_map.mp ha with ⟨e, he, rfl⟩; unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hsub_wf f hf; dsimp only; omega
        · unfold relabelNet at hb; rcases List.mem_map.mp hb with ⟨e, he, rfl⟩; unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hsub_wf f hf; dsimp only; omega
      · exact href.1 g (by unfold halfNet; simp only [reflectNet_append, List.mem_append]; exact Or.inl (Or.inl h22))
  · exact href.1 g (by unfold halfNet; simp only [reflectNet_append, List.mem_append]; exact Or.inr h3)

/-! ### 2. Generic 4-Way Double-Cap Step (`outer4_double_sorts`) -/

theorem outer4_double_sorts (d k hi : Nat) (hk : 2 ≤ k) (hhi_lo : 32 * (4 * k) ≤ hi)
    (hhi_N : hi + 2 ≤ 256 * (4 * k)) (hhi_d : hi ≤ 2 ^ d) (h4hi : 4 ∣ hi) (hhi_le : hi / 4 ≤ 256 * k)
    (sub subRef subHi subRefHi : List (Nat × Nat)) (anchor newGate : Nat × Nat)
    (hsub : IsYoungMerger (16 * k) 16 (rectCell k) sub)
    (hsub_ne : ∀ g ∈ sub, 0 < g.1 ∧ g.2 < 256 * k - 1)
    (hsubRef_eq : ∀ v, YoungCornerSort.applyCEs subRef v = YoungCornerSort.applyCEs (reflectNet (256 * k) sub) v)
    (hsubRef_len : subRef.length = sub.length)
    (hsubRef_ne : ∀ g ∈ subRef, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 256 * k - 1)
    (hsubHi : sub.filter (fun g => decide (g.2 < hi / 4)) = subHi)
    (hsubRefHi : subRef.filter (fun g => decide (g.2 < hi / 4)) = subRefHi)
    (hng : newGate.1 = 1 ∧ newGate.1 < newGate.2 ∧ newGate.2 < hi ∧ newGate.2 % 4 = 0)
    (hanc : anchor.1 < anchor.2 ∧ anchor.2 < hi ∧ anchor ∈ relabelNet (fun a => 4 * a) subHi ∧ anchor ∈ relabelNet (fun a => 4 * a) subRefHi)
    (hcert0 : checkOuterPair d hi (4 * k) (relabelNet (fun a => 4 * a) subHi ++ instantiate 4 (hi / 4) promotedF4_16)
      (insertBefore anchor newGate (relabelNet (fun a => 4 * a) subHi) ++ dropTwo (1, 16) (1, 4) (instantiate 4 (hi / 4) promotedF4_16)) = true)
    (hcert1 : checkOuterPair d hi (4 * k) (relabelNet (fun a => 4 * a) subRefHi ++ reflectNet hi (instantiate 4 (hi / 4) promotedF4_16))
      (insertBefore anchor newGate (relabelNet (fun a => 4 * a) subRefHi) ++ dropTwo (1, 16) (1, 4) (reflectNet hi (instantiate 4 (hi / 4) promotedF4_16))) = true) :
    ∃ net : List (Nat × Nat), IsYoungMerger (16 * (4 * k)) 16 (rectCell (4 * k)) net ∧
      net.length + 2 = 4 * sub.length + (instantiate 4 (256 * k) promotedF4_16).length := by
  have hsub_wf : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < 256 * k := fun g hg => by have := hsub.1 g hg; rw [show 16 * k * 16 = 256 * k by omega] at this; exact this
  have hclHi0 : (instantiate 4 (256 * k) promotedF4_16).filter (fun g => decide (g.2 < hi)) = instantiate 4 (hi / 4) promotedF4_16 := by
    rcases h4hi with ⟨q, hq⟩; rw [hq, Nat.mul_div_cancel_left q (by omega)]
    exact fourNet_filter_dropHigh (256 * k) q (by rw [hq, Nat.mul_div_cancel_left q (by omega)] at hhi_le; exact hhi_le)
  have hcl20_0 : (instantiate 4 (256 * k) promotedF4_16).filter (fun g => decide (g.2 < 20)) = instantiate 4 5 promotedF4_16 :=
    fourNet_filter_dropHigh (256 * k) 5 (by omega)
  have h0 := outerStep_sorts d (4 * k) 4 hi (by omega) (by omega) ⟨k, rfl⟩ hhi_lo (by omega) hhi_d
    (relabelNet (fun a => 4 * a) sub)
    (relabelNet (fun a => 4 * a + 1) sub ++ relabelNet (fun a => 4 * a + 2) sub ++ relabelNet (fun a => 4 * a + 3) sub)
    (instantiate 4 (256 * k) promotedF4_16)
    (relabelNet (fun a => 4 * a) subHi) (instantiate 4 (hi / 4) promotedF4_16)
    anchor newGate (1, 16) (1, 4) (combine4_sorts k (by omega) sub hsub) hng
    ⟨hanc.1, hanc.2.1, mem_of_mem_filter_relabel 4 (hi / 4) sub anchor (by rw [hsubHi]; exact hanc.2.2.1)⟩
    ⟨rfl, rfl, by decide,
      by rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 16) (by decide), hcl20_0]; decide,
      by rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 4) (by decide), hcl20_0]; decide⟩
    (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hsub_wf e he; have := hsub_ne e he; dsimp only; omega)
    (fun g hg => by rcases List.mem_append.mp hg with h12 | h3
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩; have := hsub_wf e he; have := hsub_ne e he; dsimp only; omega
                      · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩; have := hsub_wf e he; have := hsub_ne e he; dsimp only; omega
                    · unfold relabelNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩; have := hsub_wf e he; have := hsub_ne e he; dsimp only; omega)
    (fun g hg => ⟨(instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2) g hg).1,
                  by have := (instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2) g hg).2; omega,
                  fourNet_ne1 (256 * k) g hg⟩)
    (by rw [filter_relabelNet_mul 4 hi (by omega) h4hi, hsubHi]) hclHi0 hcert0
  let N := 256 * (4 * k)
  let copy0 := relabelNet (fun a => 4 * a) subRef
  let rest := relabelNet (fun a => 4 * a + 1) (reflectNet (256 * k) sub) ++
    relabelNet (fun a => 4 * a + 2) (reflectNet (256 * k) sub) ++
    reflectNet N (insertBefore anchor newGate (relabelNet (fun a => 4 * a) sub))
  let cl := reflectNet N (dropTwo (1, 16) (1, 4) (instantiate 4 (256 * k) promotedF4_16))
  have hbase1 := outer4_reflect_base k hk sub subRef anchor newGate hsub_wf hsub_ne hsubRef_eq hsubRef_ne ⟨hng.1, hng.2.1, by omega, hng.2.2.2⟩ h0.1
  have h4N : N = 4 * (256 * k) := by omega
  have hclHi1 : cl.filter (fun g => decide (g.2 < hi)) = reflectNet hi (instantiate 4 (hi / 4) promotedF4_16) := by
    rw [reflect_dropTwo_filter_hi N hi (1, 16) (1, 4) _ (by rw [h4N]; exact instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2)) (by omega) (by omega)]
    rcases h4hi with ⟨q, hq⟩; rw [h4N, hq, Nat.mul_div_cancel_left q (by omega)]
    exact reflect_fourNet_filter_dropHigh (256 * k) q (by rw [hq, Nat.mul_div_cancel_left q (by omega)] at hhi_le; exact hhi_le)
  have hcl20_1 : cl.filter (fun g => decide (g.2 < 20)) = reflectNet 20 (instantiate 4 5 promotedF4_16) := by
    rw [reflect_dropTwo_filter_hi N 20 (1, 16) (1, 4) _ (by rw [h4N]; exact instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2)) (by omega) (by omega), h4N]
    exact reflect_fourNet_filter_dropHigh (256 * k) 5 (by omega)
  have hne_end2 : ∀ e ∈ instantiate 4 (256 * k) promotedF4_16, e.1 ≠ 4 * (256 * k) - 2 := fun e he => by
    have h1 : promotedF4_16.all (fun gt => decide (gt.u ≠ 2 ∨ 2 ≤ gt.s)) = true := by decide
    unfold instantiate at he; rcases List.mem_flatMap.mp he with ⟨gt, hgt, hm⟩
    rw [instantiateOne_eq_map 4 (256 * k) (by omega) gt] at hm; rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
    have hlt := List.mem_range.mp hj; have hwf := promotedF4Pow4_wf 2 gt hgt; unfold PGate.WellFormed at hwf; unfold PGate.delta at hlt
    have := of_decide_eq_true (List.all_eq_true.mp h1 gt hgt); dsimp only; omega
  have h1 := outerStep_sorts d (4 * k) 4 hi (by omega) (by omega) ⟨k, rfl⟩ hhi_lo (by omega) hhi_d
    copy0 rest cl (relabelNet (fun a => 4 * a) subRefHi) (reflectNet hi (instantiate 4 (hi / 4) promotedF4_16))
    anchor newGate (1, 16) (1, 4) hbase1 hng
    ⟨hanc.1, hanc.2.1, mem_of_mem_filter_relabel 4 (hi / 4) subRef anchor (by rw [hsubRefHi]; exact hanc.2.2.2)⟩
    ⟨rfl, rfl, by decide,
      by rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 16) (by decide), hcl20_1]; decide,
      by rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 4) (by decide), hcl20_1]; decide⟩
    (fun g hg => by unfold copy0 relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hsubRef_ne e he; dsimp only; omega)
    (fun g hg => by rcases List.mem_append.mp hg with h12 | h3
                    · rcases List.mem_append.mp h12 with ha | hb
                      · unfold relabelNet at ha; rcases List.mem_map.mp ha with ⟨e, he, rfl⟩; unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hsub_wf f hf; have := hsub_ne f hf; dsimp only; omega
                      · unfold relabelNet at hb; rcases List.mem_map.mp hb with ⟨e, he, rfl⟩; unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hsub_wf f hf; have := hsub_ne f hf; dsimp only; omega
                    · unfold reflectNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
                      rcases insertBefore_mem anchor newGate _ e he with rfl | hm; dsimp only; omega
                      unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; have := hsub_wf f hf; have := hsub_ne f hf; dsimp only; omega)
    (fun g hg => by unfold cl reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
                    have hvw := instantiate_valid_gates 4 (256 * k) promotedF4_16 (promotedF4Pow4_wf 2) e (List.mem_filter.mp he).1
                    have hne := hne_end2 e (List.mem_filter.mp he).1; dsimp only; omega)
    (by rw [filter_relabelNet_mul 4 hi (by omega) h4hi, hsubRefHi]) hclHi1 hcert1
  refine ⟨_, h1.1, ?_⟩
  have hl0 := h0.2; have hl1 := h1.2
  dsimp only [copy0, rest, cl] at hl1 ⊢
  simp only [List.length_append, relabelNet, reflectNet, List.length_map, hsubRef_len] at hl0 hl1 ⊢
  omega

end TerminalCapsOuter
