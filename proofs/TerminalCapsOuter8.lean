module

/-
  TerminalCapsOuter8.lean — Reusable reflection/filter helpers and complete unconditional
  proof of `outer8_sorts` (`128 × 16` Young merger, length `25,909`, no wire `0`/`2047`).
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
public import TerminalCapsOuterHelper
public import TerminalCapsRect
public import TerminalCapsRect4
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsOuter

open BinaryMerge CornerLift GridSort NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsAlgebra TerminalCapsCert TerminalCapsRect YoungCornerSort

/-! ### 1. Reusable Reflection, Filter, and Small-Window Count Helpers -/

theorem reflectNet_append (N : Nat) (a b : List (Nat × Nat)) :
    reflectNet N (a ++ b) = reflectNet N a ++ reflectNet N b := List.map_append

theorem reflectNet_invol (N : Nat) (net : List (Nat × Nat)) (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) :
    reflectNet N (reflectNet N net) = net := by
  unfold reflectNet; rw [List.map_map]; conv => rhs; rw [← List.map_id net]
  refine List.map_congr_left fun g hg => ?_; have := h g hg; simp only [Function.comp_apply, id_eq]; ext <;> omega

theorem reflect_relabel_mul (m N r : Nat) (hr : r < m) (net : List (Nat × Nat))
    (h : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) :
    reflectNet (m * N) (relabelNet (fun a => m * a + r) net) =
      relabelNet (fun a => m * a + (m - 1 - r)) (reflectNet N net) := by
  unfold reflectNet relabelNet; rw [List.map_map, List.map_map]
  refine List.map_congr_left fun g hg => ?_; have := h g hg; simp only [Function.comp_apply]
  have h1 : m * N - 1 - (m * g.2 + r) = m * (N - 1 - g.2) + (m - 1 - r) := by
    have : m * (N - 1 - g.2) + m * g.2 + m = m * N := by rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    omega
  have h2 : m * N - 1 - (m * g.1 + r) = m * (N - 1 - g.1) + (m - 1 - r) := by
    have : m * (N - 1 - g.1) + m * g.1 + m = m * N := by rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    omega
  ext; exact h1; exact h2

theorem reflect_dropTwo_filter_hi (N hi : Nat) (g1 g2 : Nat × Nat) (cl : List (Nat × Nat))
    (hcl : ∀ g ∈ cl, g.1 < g.2 ∧ g.2 < N) (h1 : g1.1 < N - hi) (h2 : g2.1 < N - hi) :
    (reflectNet N (dropTwo g1 g2 cl)).filter (fun g => decide (g.2 < hi)) =
      (reflectNet N cl).filter (fun g => decide (g.2 < hi)) := by
  have hdwf : ∀ g ∈ dropTwo g1 g2 cl, g.1 < g.2 ∧ g.2 < N := fun g hg => hcl g (List.mem_filter.mp hg).1
  rw [filter_reflectNet_dropHigh N hi (dropTwo g1 g2 cl) hdwf, filter_reflectNet_dropHigh N hi cl hcl]
  congr 1; rw [dropTwo_filter_comm]
  have hall : ∀ g ∈ cl.filter (fun g => decide (N - hi ≤ g.1)), g ≠ g1 ∧ g ≠ g2 := fun g hg => by
    have hge := of_decide_eq_true (List.mem_filter.mp hg).2
    exact ⟨fun heq => by rw [heq] at hge; omega, fun heq => by rw [heq] at hge; omega⟩
  unfold dropTwo; rw [List.filter_eq_self]; intro g hg; exact decide_eq_true (hall g hg)

theorem reflect_insertBefore_filter_hi (N hi : Nat) (a ng : Nat × Nat) (net : List (Nat × Nat))
    (hnet : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (hng : ng.1 < ng.2 ∧ ng.2 < N ∧ ng.1 < N - hi) :
    (reflectNet N (insertBefore a ng net)).filter (fun g => decide (g.2 < hi)) =
      (reflectNet N net).filter (fun g => decide (g.2 < hi)) := by
  rw [filter_reflectNet_dropHigh N hi _ (fun g hg => by rcases insertBefore_mem a ng net g hg with rfl | hm; exact ⟨hng.1, hng.2.1⟩; exact hnet g hm),
      filter_reflectNet_dropHigh N hi _ hnet]
  congr 1; exact insertBefore_filter_ne a ng _ (decide_eq_false (by omega)) net

theorem filter_relabelNet_mul_add1 (hi : Nat) (net : List (Nat × Nat)) :
    (relabelNet (fun a => 2 * a + 1) net).filter (fun g => decide (g.2 < 2 * hi)) =
      relabelNet (fun a => 2 * a + 1) (net.filter fun g => decide (g.2 < hi)) := by
  unfold relabelNet; induction net with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hlt : g.2 < hi
    · simp only [hlt, show 2 * g.2 + 1 < 2 * hi by omega, decide_true, ↓reduceIte, List.map_cons, ih]
    · simp only [hlt, show ¬ (2 * g.2 + 1 < 2 * hi) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

theorem binaryNet_ne1 (R p : Nat) : ∀ g ∈ binaryNet R p, g.2 ≠ 1 := by
  induction p with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg; unfold binaryNet at hg; rcases List.mem_append.mp hg with h1 | h2
    · unfold binaryStep at h1; rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; dsimp only; omega
    · exact ih g h2

theorem fourNet_ne1 (R : Nat) : ∀ g ∈ instantiate 4 R promotedF4_16, g.2 ≠ 1 := fun g hg => by
  have h1 : promotedF4_16.all (fun gt => decide (gt.u + gt.s ≠ 1)) = true := by decide
  unfold instantiate at hg; rcases List.mem_flatMap.mp hg with ⟨gt, hgt, hm⟩
  rw [instantiateOne_eq_map 4 R (by omega) gt] at hm; rcases List.mem_map.mp hm with ⟨k, _, rfl⟩
  have hne := of_decide_eq_true (List.all_eq_true.mp h1 gt hgt); dsimp only; omega

theorem binaryNet_no_ends (R : Nat) : ∀ p, ∀ g ∈ binaryNet R p, 0 < g.1 ∧ g.2 < 2 * R - 1 := by
  intro p; induction p with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg; unfold binaryNet at hg; rcases List.mem_append.mp hg with h1 | h2
    · unfold binaryStep at h1; rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
      have := List.mem_range.mp hi; have hp := Nat.pow_pos (a := 2) (n := m) (by omega); dsimp only; omega
    · exact ih g h2

theorem mem_of_mem_filter_relabel (m hi : Nat) (net : List (Nat × Nat)) (g : Nat × Nat)
    (h : g ∈ relabelNet (fun a => m * a) (net.filter fun e => decide (e.2 < hi))) :
    g ∈ relabelNet (fun a => m * a) net := by
  unfold relabelNet at h ⊢; rcases List.mem_map.mp h with ⟨e, he, rfl⟩
  exact List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩

/-! ### 2. `outer8Net` (`H_8 = 25,909`) -/

def halfOuter8 : List (Nat × Nat) :=
  insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net) ++
  relabelNet (fun a => 2 * a + 1) rect4Net ++
  dropTwo (1, 16) (1, 8) (binaryNet 1024 4)

def outer8Net : List (Nat × Nat) :=
  insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) (reflectNet 1024 rect4Net)) ++
  reflectNet 2048 (insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net)) ++
  dropTwo (1, 16) (1, 8) (reflectNet 2048 (dropTwo (1, 16) (1, 8) (binaryNet 1024 4)))

private theorem halfOuter8_sorts :
    IsYoungMerger 128 16 (rectCell 8) halfOuter8 ∧ halfOuter8.length = 25910 := by
  have hr4 := rect4_sorts
  have hbase := combine2_sorts 4 (by omega) rect4Net hr4.1
  have hcopy0Hi : (relabelNet (fun a => 2 * a) rect4Net).filter (fun g => decide (g.2 < 256)) =
      relabelNet (fun a => 2 * a) rect4_lo128_lit := by
    rw [filter_relabelNet_mul 2 256 (by omega) ⟨128, rfl⟩, show 256 / 2 = 128 by decide, rect4_lo128_eq.1]
  have hclHi : (binaryNet 1024 4).filter (fun g => decide (g.2 < 256)) = binaryNet 128 4 :=
    binaryNet_filter_dropHigh 1024 128 (by omega) 4
  have hanc : (4, 64) ∈ relabelNet (fun a => 2 * a) rect4Net := by
    refine mem_of_mem_filter_relabel 2 128 rect4Net (4, 64) ?_
    rw [rect4_lo128_eq.1]; unfold relabelNet; exact List.mem_map.mpr ⟨(2, 32), outer_anchors_mem_cert.1, rfl⟩
  have hcl20 : (binaryNet 1024 4).filter (fun g => decide (g.2 < 20)) = binaryNet 10 4 :=
    binaryNet_filter_dropHigh 1024 10 (by omega) 4
  have hc1 : (binaryNet 1024 4).count (1, 16) = 1 := by
    rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 16) (by decide), hcl20]; decide
  have hc2 : (binaryNet 1024 4).count (1, 8) = 1 := by
    rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 8) (by decide), hcl20]; decide
  have hstep := outerStep_sorts 8 8 2 256 (by omega) (by omega) ⟨4, rfl⟩ (by omega) (by omega) (by decide)
    (relabelNet (fun a => 2 * a) rect4Net) (relabelNet (fun a => 2 * a + 1) rect4Net) (binaryNet 1024 4)
    (relabelNet (fun a => 2 * a) rect4_lo128_lit) (binaryNet 128 4) (4, 64) (1, 64) (1, 16) (1, 8)
    hbase (by decide) ⟨by omega, by omega, hanc⟩ ⟨rfl, rfl, by decide, hc1, hc2⟩
    (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hr4.1.1 e he; have := hr4.2.2 e he; dsimp only; omega)
    (fun g hg => by unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := hr4.1.1 e he; have := hr4.2.2 e he; dsimp only; omega)
    (fun g hg => ⟨(binaryNet_valid 1024 4 g hg).1, (binaryNet_valid 1024 4 g hg).2, binaryNet_ne1 1024 4 g hg⟩)
    hcopy0Hi hclHi outer8_end0_cert
  refine ⟨hstep.1, ?_⟩
  have hbin : (binaryNet 1024 4).length = 4081 := by
    have := binaryNet_length 1024 4 (by decide); revert this; generalize (binaryNet 1024 4).length = L; intro h; omega
  have hlen := hstep.2; have hr4l := hr4.2.1; unfold halfOuter8
  generalize rect4Net = R4 at hr4l hlen ⊢
  generalize binaryNet 1024 4 = B at hbin hlen ⊢
  simp only [List.length_append, relabelNet, List.length_map, hr4l, hbin] at hlen ⊢; omega

theorem outer8_sorts :
    IsYoungMerger 128 16 (rectCell 8) outer8Net ∧ outer8Net.length = 25909 ∧
    ∀ g ∈ outer8Net, 0 < g.1 ∧ g.2 < 2047 := by
  have hr4 := rect4_sorts; have hh := halfOuter8_sorts
  let copy0 := relabelNet (fun a => 2 * a) (reflectNet 1024 rect4Net)
  let rest := reflectNet 2048 (insertBefore (4, 64) (1, 64) (relabelNet (fun a => 2 * a) rect4Net))
  let cl := reflectNet 2048 (dropTwo (1, 16) (1, 8) (binaryNet 1024 4))
  have href_c1 : reflectNet 2048 (relabelNet (fun a => 2 * a + 1) rect4Net) = copy0 := by
    simpa [copy0] using reflect_relabel_mul 2 1024 1 (by omega) rect4Net hr4.1.1
  have hbase : IsYoungMerger 128 16 (rectCell 8) (copy0 ++ rest ++ cl) := by
    have href := reflectNet_rectYoungMerger 8 (by omega) halfOuter8 hh.1
    have hdisj : ∀ a ∈ rest, ∀ b ∈ copy0, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := fun a ha b hb => by
      unfold rest reflectNet at ha; rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
      unfold copy0 relabelNet at hb; rcases List.mem_map.mp hb with ⟨f, hf, rfl⟩
      unfold reflectNet at hf; rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      have hp' := hr4.1.1 p hp; have hpe := hr4.2.2 p hp
      rcases insertBefore_mem (4, 64) (1, 64) _ e he with rfl | hm
      · dsimp only; omega
      · unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩; have := hr4.1.1 q hq; dsimp only; omega
    have hswap : ∀ v, YoungCornerSort.applyCEs (copy0 ++ rest ++ cl) v = YoungCornerSort.applyCEs (reflectNet 2048 halfOuter8) v := fun v => by
      unfold halfOuter8; rw [reflectNet_append, reflectNet_append, href_c1]
      change YoungCornerSort.applyCEs (copy0 ++ rest ++ cl) v = YoungCornerSort.applyCEs (rest ++ copy0 ++ cl) v
      rw [YoungCornerSort.applyCEs_append, ← applyCEs_comm_disjoint_nets rest copy0 hdisj, ← YoungCornerSort.applyCEs_append]
    refine ⟨fun g hg => ?_, fun v hv => by rw [hswap v]; exact href.2 v hv⟩
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [← href_c1] at h1; exact href.1 g (by unfold halfOuter8; simp only [reflectNet_append, List.mem_append]; exact Or.inl (Or.inr h1))
      · exact href.1 g (by unfold halfOuter8; simp only [reflectNet_append, List.mem_append]; exact Or.inl (Or.inl h2))
    · exact href.1 g (by unfold halfOuter8; simp only [reflectNet_append, List.mem_append]; exact Or.inr h3)
  have hcopy0Hi : copy0.filter (fun g => decide (g.2 < 256)) = relabelNet (fun a => 2 * a) rect4_ref_lo128_lit := by
    rw [filter_relabelNet_mul 2 256 (by omega) ⟨128, rfl⟩, show 256 / 2 = 128 by decide, rect4_lo128_eq.2]
  have hclHi : cl.filter (fun g => decide (g.2 < 256)) = reflectNet 256 (binaryNet 128 4) := by
    rw [reflect_dropTwo_filter_hi 2048 256 (1, 16) (1, 8) (binaryNet 1024 4) (binaryNet_valid 1024 4) (by omega) (by omega)]
    exact reflect_binaryNet_filter_dropHigh 1024 128 (by omega) 4
  have hcl20 : cl.filter (fun g => decide (g.2 < 20)) = reflectNet 20 (binaryNet 10 4) := by
    rw [reflect_dropTwo_filter_hi 2048 20 (1, 16) (1, 8) (binaryNet 1024 4) (binaryNet_valid 1024 4) (by omega) (by omega)]
    exact reflect_binaryNet_filter_dropHigh 1024 10 (by omega) 4
  have hanc : (4, 64) ∈ copy0 := by
    refine mem_of_mem_filter_relabel 2 128 (reflectNet 1024 rect4Net) (4, 64) ?_
    rw [rect4_lo128_eq.2]; unfold relabelNet; exact List.mem_map.mpr ⟨(2, 32), outer_anchors_mem_cert.2.1, rfl⟩
  have hc1 : cl.count (1, 16) = 1 := by rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 16) (by decide), hcl20]; decide
  have hc2 : cl.count (1, 8) = 1 := by rw [count_eq_count_filter_of_true (fun g => decide (g.2 < 20)) (1, 8) (by decide), hcl20]; decide
  have hstep := outerStep_sorts 8 8 2 256 (by omega) (by omega) ⟨4, rfl⟩ (by omega) (by omega) (by decide)
    copy0 rest cl (relabelNet (fun a => 2 * a) rect4_ref_lo128_lit) (reflectNet 256 (binaryNet 128 4))
    (4, 64) (1, 64) (1, 16) (1, 8) hbase (by decide) ⟨by omega, by omega, hanc⟩ ⟨rfl, rfl, by decide, hc1, hc2⟩
    (fun g hg => by unfold copy0 relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
                    unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hr4.1.1 f hf; have := hr4.2.2 f hf; dsimp only; omega)
    (fun g hg => by unfold rest reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
                    rcases insertBefore_mem (4, 64) (1, 64) _ e he with rfl | hm; dsimp only; omega
                    unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; have := hr4.1.1 f hf; have := hr4.2.2 f hf; dsimp only; omega)
    (fun g hg => by unfold cl reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
                    have hb := binaryNet_valid 1024 4 e (List.mem_filter.mp he).1; have hne := binaryNet_no_ends 1024 4 e (List.mem_filter.mp he).1; dsimp only; omega)
    hcopy0Hi hclHi outer8_end1_cert
  refine ⟨hstep.1, ?_, fun g hg => ?_⟩
  · have hlen := hstep.2; have hh' := hh.2
    unfold outer8Net; unfold halfOuter8 at hh'; dsimp only [copy0, rest, cl] at hlen
    generalize rect4Net = R4 at hh' hlen ⊢
    generalize binaryNet 1024 4 = B at hh' hlen ⊢
    simp only [List.length_append, relabelNet, reflectNet, List.length_map] at hh' hlen ⊢; omega
  · unfold outer8Net at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases insertBefore_mem (4, 64) (1, 64) _ g h1 with rfl | hm; omega
        unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
        unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hr4.1.1 f hf; have := hr4.2.2 f hf; dsimp only; omega
      · unfold reflectNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
        rcases insertBefore_mem (4, 64) (1, 64) _ e he with rfl | hm; dsimp only; omega
        unfold relabelNet at hm; rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; have := hr4.1.1 f hf; have := hr4.2.2 f hf; dsimp only; omega
    · unfold dropTwo at h3; have h3' := (List.mem_filter.mp h3).1
      unfold reflectNet at h3'; rcases List.mem_map.mp h3' with ⟨e, he, rfl⟩
      have := binaryNet_no_ends 1024 4 e (List.mem_filter.mp he).1; dsimp only; omega

end TerminalCapsOuter
