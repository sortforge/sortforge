module

/-
  TerminalCapsOuterProofs.lean — Complete unconditional proofs of `outer16_sorts` (`59,987`)
  and `outer32_sorts` (`136,347`) via `outer4_double_sorts`.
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
public import TerminalCapsOuter4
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

/-! ### 1. `outer16_sorts` (`H_16 = 59,987`) -/

theorem outer16_sorts : ∃ net : List (Nat × Nat), IsYoungMerger 256 16 (rectCell 16) net ∧ net.length = 59987 := by
  have hr4 := rect4_sorts
  rcases outer4_double_sorts 9 4 512 (by omega) (by omega) (by omega) (by decide) ⟨128, rfl⟩ (by omega)
    rect4Net (reflectNet 1024 rect4Net) rect4_lo128_lit rect4_ref_lo128_lit (16, 32) (1, 32)
    hr4.1 hr4.2.2 (fun _ => rfl) (by simp [reflectNet])
    (fun g hg => by unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hr4.1.1 e he; have := hr4.2.2 e he; dsimp only; omega)
    rect4_lo128_eq.1 rect4_lo128_eq.2 (by decide)
    ⟨by omega, by omega,
      by unfold relabelNet; exact List.mem_map.mpr ⟨(4, 8), outer_anchors_mem_cert.2.2.1, rfl⟩,
      by unfold relabelNet; exact List.mem_map.mpr ⟨(4, 8), outer_anchors_mem_cert.2.2.2.1, rfl⟩⟩
    outer16_end0_cert outer16_end1_cert with ⟨net, hY, hlen⟩
  have hf4 : (instantiate 4 1024 promotedF4_16).length = 16329 := by
    have hi := instantiate_length 4 1024 (by omega) promotedF4_16 (by decide)
    have hp : promotedF4_16.length = 16 := promotedF4Pow4_length 2
    have hs : sigma 4 promotedF4_16 = 55 := by decide
    rw [hp, hs] at hi; omega
  have hr4l := hr4.2.1
  generalize rect4Net = R4 at hr4l hlen
  generalize instantiate 4 1024 promotedF4_16 = F4 at hf4 hlen
  exact ⟨net, hY, by omega⟩

/-! ### 2. `outer32_sorts` (`H_32 = 136,347`) -/

private def outer8RefNet : List (Nat × Nat) :=
  insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net) ++
  reflectNet 2048 (insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) (reflectNet 1024 rect4Net))) ++
  reflectNet 2048 (dropTwo (1, 16) (1, 8) (reflectNet 2048 (dropTwo (1, 16) (1, 8) (binaryNet 1024 4))))

private theorem outer8RefNet_props :
    outer8Net.filter (fun g => decide (g.2 < 256)) = outer8_lo256_copy0 ∧
    outer8RefNet.filter (fun g => decide (g.2 < 256)) = outer8_ref_lo256_copy0 ∧
    (∀ v, YoungCornerSort.applyCEs outer8RefNet v = YoungCornerSort.applyCEs (reflectNet 2048 outer8Net) v) ∧
    outer8RefNet.length = outer8Net.length ∧
    (∀ g ∈ outer8RefNet, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 2047) := by
  have hr4 := rect4_sorts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold outer8Net outer8_lo256_copy0; simp only [List.filter_append]
    have href_r4 : reflectNet 2048 (relabelNet (fun a => 2 * a) rect4Net) = relabelNet (fun a => 2 * a + 1) (reflectNet 1024 rect4Net) := by
      simpa using reflect_relabel_mul 2 1024 0 (by omega) rect4Net hr4.1.1
    rw [insertBefore_filter_keep (4, 64) (1, 64) _ (by decide) (by decide),
        filter_relabelNet_mul 2 256 (by omega) ⟨128, rfl⟩, show 256 / 2 = 128 by decide, rect4_lo128_eq.2,
        reflect_insertBefore_filter_hi 2048 256 (4, 64) (1, 64) _ (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hr4.1.1 e he; dsimp only; omega) (by decide),
        href_r4, filter_relabelNet_mul_add1 128, rect4_lo128_eq.2, dropTwo_filter_comm,
        reflect_dropTwo_filter_hi 2048 256 (1, 16) (1, 8) _ (binaryNet_valid 1024 4) (by omega) (by omega),
        reflect_binaryNet_filter_dropHigh 1024 128 (by omega) 4]
  · unfold outer8RefNet outer8_ref_lo256_copy0; simp only [List.filter_append]
    have hrm : ∀ g1 g2 (l : List (Nat × Nat)), g1.1 < g1.2 → g1.2 < 2048 → g2.1 < g2.2 → g2.2 < 2048 →
        (∀ g ∈ l, g.1 < g.2 ∧ g.2 < 2048) →
        reflectNet 2048 (dropTwo g1 g2 l) = dropTwo (2047 - g1.2, 2047 - g1.1) (2047 - g2.2, 2047 - g2.1) (reflectNet 2048 l) := fun g1 g2 l hg1a hg1b hg2a hg2b hl => by
      unfold reflectNet dropTwo; rw [List.filter_map]; congr 1
      induction l with
      | nil => rfl
      | cons e rest ih =>
        have he := hl e (List.mem_cons.mpr (Or.inl rfl))
        have heq : decide ((2047 - e.2, 2047 - e.1) ≠ (2047 - g1.2, 2047 - g1.1) ∧ (2047 - e.2, 2047 - e.1) ≠ (2047 - g2.2, 2047 - g2.1)) = decide (e ≠ g1 ∧ e ≠ g2) := by
          refine decide_eq_decide.mpr ⟨fun ⟨a, b⟩ => ⟨fun h => a (by rw [h]), fun h => b (by rw [h])⟩, fun ⟨a, b⟩ => ⟨fun h => a ?_, fun h => b ?_⟩⟩
          · rcases e with ⟨e1, e2⟩; rcases g1 with ⟨u1, u2⟩; simp only [Prod.mk.injEq] at h ⊢; omega
          · rcases e with ⟨e1, e2⟩; rcases g2 with ⟨u1, u2⟩; simp only [Prod.mk.injEq] at h ⊢; omega
        simp only [List.filter_cons, Function.comp_apply, show 2048 - 1 = 2047 by decide, heq]
        cases decide (e ≠ g1 ∧ e ≠ g2)
        · exact ih (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
        · exact congrArg (e :: ·) (ih (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx))))
    have hinv_b : reflectNet 2048 (dropTwo (1, 16) (1, 8) (reflectNet 2048 (dropTwo (1, 16) (1, 8) (binaryNet 1024 4)))) =
        dropTwo (2031, 2046) (2039, 2046) (dropTwo (1, 16) (1, 8) (binaryNet 1024 4)) := by
      have hbwf : ∀ g ∈ dropTwo (1, 16) (1, 8) (binaryNet 1024 4), g.1 < g.2 ∧ g.2 < 2048 := fun g hg => binaryNet_valid 1024 4 g (List.mem_filter.mp hg).1
      rw [hrm (1, 16) (1, 8) _ (by omega) (by omega) (by omega) (by omega) (fun g hg => by unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hbwf e he; dsimp only; omega),
          reflectNet_invol 2048 (dropTwo (1, 16) (1, 8) (binaryNet 1024 4)) hbwf]; rfl
    have href_r4' : reflectNet 2048 (relabelNet (fun a => 2 * a) (reflectNet 1024 rect4Net)) = relabelNet (fun a => 2 * a + 1) (reflectNet 1024 (reflectNet 1024 rect4Net)) := by
      simpa using reflect_relabel_mul 2 1024 0 (by omega) (reflectNet 1024 rect4Net)
        (fun g hg => by unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hr4.1.1 e he; dsimp only; omega)
    rw [insertBefore_filter_keep (4, 64) (1, 64) _ (by decide) (by decide),
        filter_relabelNet_mul 2 256 (by omega) ⟨128, rfl⟩, show 256 / 2 = 128 by decide, rect4_lo128_eq.1,
        reflect_insertBefore_filter_hi 2048 256 (4, 64) (1, 64) _ (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hr4.1.1 f hf; dsimp only; omega) (by decide),
        href_r4', reflectNet_invol 1024 rect4Net hr4.1.1,
        filter_relabelNet_mul_add1 128, rect4_lo128_eq.1, hinv_b, dropTwo_filter_comm, dropTwo_filter_comm,
        binaryNet_filter_dropHigh 1024 128 (by omega) 4]
    have hdrop_hi : dropTwo (2031, 2046) (2039, 2046) (dropTwo (1, 16) (1, 8) (binaryNet 128 4)) = dropTwo (1, 16) (1, 8) (binaryNet 128 4) := by
      unfold dropTwo; rw [List.filter_eq_self]; intro g hg
      have := binaryNet_valid 128 4 g (List.mem_filter.mp hg).1
      exact decide_eq_true ⟨fun h => by rw [h] at this; omega, fun h => by rw [h] at this; omega⟩
    exact congrArg _ hdrop_hi
  · intro v
    have hinv2 : reflectNet 2048 (reflectNet 2048 (insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net))) =
        insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net) :=
      reflectNet_invol 2048 _ fun g hg => by
        rcases insertBefore_mem (4, 64) (1, 64) _ g hg with rfl | hm; omega
        unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩; have := hr4.1.1 e he; dsimp only; omega
    have hdisj : ∀ a ∈ insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net),
        ∀ b ∈ reflectNet 2048 (insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) (reflectNet 1024 rect4Net))),
        a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := fun a ha b hb => by
      unfold reflectNet at hb; rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
      rcases insertBefore_mem (4, 64) (1, 64) _ a ha with rfl | hma
      · rcases insertBefore_mem (4, 64) (1, 64) _ e he with rfl | hme; dsimp only; omega
        unfold relabelNet at hme; rcases List.mem_map.mp hme with ⟨f, hf, rfl⟩; rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
        have := hr4.1.1 p hp; have := hr4.2.2 p hp; dsimp only; omega
      · unfold relabelNet at hma; rcases List.mem_map.mp hma with ⟨q, hq, rfl⟩; have := hr4.1.1 q hq; have := hr4.2.2 q hq
        rcases insertBefore_mem (4, 64) (1, 64) _ e he with rfl | hme; dsimp only; omega
        unfold relabelNet at hme; rcases List.mem_map.mp hme with ⟨f, hf, rfl⟩; rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
        have := hr4.1.1 p hp; dsimp only; omega
    unfold outer8Net outer8RefNet; rw [reflectNet_append, reflectNet_append, hinv2]
    rw [YoungCornerSort.applyCEs_append, applyCEs_comm_disjoint_nets _ _ hdisj, ← YoungCornerSort.applyCEs_append]
  · unfold outer8RefNet outer8Net
    generalize rect4Net = R4; generalize binaryNet 1024 4 = B
    simp only [List.length_append, reflectNet, List.length_map]; omega
  · intro g hg; unfold outer8RefNet at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases insertBefore_mem (4, 64) (1, 64) _ g h1 with rfl | hm; omega
        unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩; have := hr4.1.1 e he; have := hr4.2.2 e he; dsimp only; omega
      · unfold reflectNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
        rcases insertBefore_mem (4, 64) (1, 64) _ e he with rfl | hm; dsimp only; omega
        unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
        have := hr4.1.1 p hp; have := hr4.2.2 p hp; dsimp only; omega
    · unfold reflectNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
      have h3' := (List.mem_filter.mp he).1; unfold reflectNet at h3'; rcases List.mem_map.mp h3' with ⟨f, hf, rfl⟩
      have := binaryNet_valid 1024 4 f (List.mem_filter.mp hf).1; have := binaryNet_no_ends 1024 4 f (List.mem_filter.mp hf).1; dsimp only; omega

theorem outer32_sorts : ∃ net : List (Nat × Nat), IsYoungMerger 512 16 (rectCell 32) net ∧ net.length = 136347 := by
  have ho8 := outer8_sorts; have hp := outer8RefNet_props
  rcases outer4_double_sorts 10 8 1024 (by omega) (by omega) (by omega) (by decide) ⟨256, rfl⟩ (by omega)
    outer8Net outer8RefNet outer8_lo256_copy0 outer8_ref_lo256_copy0 (32, 64) (1, 64)
    ho8.1 ho8.2.2 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hp.1 hp.2.1 (by decide)
    ⟨by omega, by omega,
      by unfold relabelNet; exact List.mem_map.mpr ⟨(8, 16), outer_anchors_mem_cert.2.2.2.2.1, rfl⟩,
      by unfold relabelNet; exact List.mem_map.mpr ⟨(8, 16), outer_anchors_mem_cert.2.2.2.2.2, rfl⟩⟩
    outer32_end0_cert outer32_end1_cert with ⟨net, hY, hlen⟩
  have hf4 : (instantiate 4 2048 promotedF4_16).length = 32713 := by
    have hi := instantiate_length 4 2048 (by omega) promotedF4_16 (by decide)
    have hp' : promotedF4_16.length = 16 := promotedF4Pow4_length 2
    have hs : sigma 4 promotedF4_16 = 55 := by decide
    rw [hp', hs] at hi; omega
  have ho8l := ho8.2.1
  generalize outer8Net = N8 at ho8l hlen
  generalize instantiate 4 2048 promotedF4_16 = F4 at hf4 hlen
  exact ⟨net, hY, by omega⟩

end TerminalCapsOuter
