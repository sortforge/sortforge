module

/-
  TerminalCapsRect4.lean — Second half of Theorem 3 (`k = 4`):
  `rect4_sorts : IsYoungMerger 64 16 (rectCell 4) rect4Net ∧ rect4Net.length = 10915 ∧ ∀ g ∈ rect4Net, 0 < g.1 ∧ g.2 < 1023`.
-/

public import CornerLiftCert
public import GridSort
public import LeafYoung
public import NetAlgebra
public import PeriodicMerge
public import PGateDisjoint
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsLeavesCert
public import TerminalCapsRect
public import TerminalCapsRect4Half
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import TerminalCapsYoung
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsRect

open CornerLift CornerLiftCert GridSort LeafYoung NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsAlgebra TerminalCapsCert TerminalCapsLeavesCert TerminalCapsYoung YoungCornerSort

private theorem reflect_halfRect4_eq (v : Nat → Bool) :
    YoungCornerSort.applyCEs (rect4Pre1 ++ post1_4) v =
      YoungCornerSort.applyCEs (reflectNet 1024 halfRect4) v := by
  have href_map : ∀ f g (net : List (Nat × Nat)),
      (∀ e ∈ net, e.1 < e.2 ∧ e.2 < 256 ∧ 1023 - f e.2 = g (255 - e.2) ∧ 1023 - f e.1 = g (255 - e.1)) →
      reflectNet 1024 (relabelNet f net) = relabelNet g (reflectNet 256 net) := fun f g net hf => by
    unfold reflectNet relabelNet; rw [List.map_map, List.map_map]
    refine List.map_congr_left fun e he => ?_; have := hf e he
    simp only [Function.comp_apply, show 1024 - 1 = 1023 by decide, show 256 - 1 = 255 by decide]; ext <;> omega
  have hy8_wf : ∀ e ∈ mapCopies 4 (fun q a => 4 * a + q) y8Gates, e.1 < e.2 ∧ e.2 < 256 := fun e he => by
    unfold mapCopies relabelNet at he; rcases List.mem_flatMap.mp he with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 p hp; dsimp only; omega
  have h1 := href_map (fun a => 4 * a) (fun x => 4 * x + 3) _ fun e he => by have := hy8_wf e he; omega
  have h2 := href_map (fun a => 4 * a + 1) (fun x => 4 * x + 2) _ fun e he => by have := y16_sorts.1 e he; omega
  have h3 := href_map (fun a => 4 * a + 2) (fun x => 4 * x + 1) _ fun e he => by have := y16_sorts.1 e he; omega
  have h4 := href_map (fun a => 4 * a + 3) (fun x => 4 * x) _ fun e he => by have := y16_sorts.1 e he; omega
  have h5 := href_map (fun a => 4 * a) (fun x => 4 * x + 3) _ fun e he => by have := spBody_valid e he; omega
  have hy16_ref : reflectNet 256 y16Gates = reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ reflectNet 256 (splice 64) := by
    unfold reflectNet y16Gates; rw [List.map_append]
  have href_app : ∀ (a b : List (Nat × Nat)), reflectNet 1024 (a ++ b) = reflectNet 1024 a ++ reflectNet 1024 b := fun _ _ => List.map_append
  have hrel_app : ∀ f (a b : List (Nat × Nat)), relabelNet f (a ++ b) = relabelNet f a ++ relabelNet f b := fun _ _ _ => List.map_append
  have href_half : reflectNet 1024 halfRect4 =
      relabelNet (fun x => 4 * x + 3) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
      relabelNet (fun x => 4 * x + 2) (reflectNet 256 y16Gates) ++
      relabelNet (fun x => 4 * x + 1) (reflectNet 256 y16Gates) ++
      relabelNet (fun x => 4 * x) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) ++
      relabelNet (fun x => 4 * x) (reflectNet 256 (splice 64)) ++
      relabelNet (fun x => 4 * x + 3) (reflectNet 256 spBody) ++
      reflectNet 1024 b0cl_4 ++ reflectNet 1024 cap0_4 := by
    unfold halfRect4 pre0_4
    simp only [href_app, h1, h2, h3, h4, h5, hy16_ref, hrel_app, List.append_assoc]
  rw [href_half]; unfold rect4Pre1 post1_4
  have hcomm := applyCEs_comm_disjoint_nets (relabelNet (fun x => 4 * x + 3) (reflectNet 256 spBody)) (relabelNet (fun x => 4 * x) (reflectNet 256 (splice 64)))
    (fun a ha b hb => by unfold relabelNet at ha hb; rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; dsimp only; omega)
  simp only [List.append_assoc, YoungCornerSort.applyCEs_append]
  have hmid : ∀ u, YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x) (reflectNet 256 (splice 64)))
      (YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x + 3) (reflectNet 256 spBody)) u) =
      YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x + 3) (reflectNet 256 spBody))
      (YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x) (reflectNet 256 (splice 64))) u) := fun u => by
    rw [← YoungCornerSort.applyCEs_append, hcomm, YoungCornerSort.applyCEs_append]
  rw [hmid]

private theorem rect4Pre1_after_small (v : Nat → Bool) (hv : IsYoung 64 16 (rectCell 4) v)
    (hcz : countZeros 1024 v < 33) :
    ∀ w, w < 1024 → YoungCornerSort.applyCEs rect4Pre1 v w = tuple4Vec
      (countZeros 64 (fun a => v (4 * (4 * a)))) (countZeros 64 (fun a => v (4 * (4 * a + 1))))
      (countZeros 64 (fun a => v (4 * (4 * a + 2)))) (countZeros 64 (fun a => v (4 * (4 * a + 3))))
      (countZeros 256 (fun a => v (4 * a + 1))) (countZeros 256 (fun a => v (4 * a + 2)))
      (countZeros 256 (fun a => v (4 * a + 3))) w := by
  have hp := young_rect_class_props 4 (by omega) v hv
  have hz3_le8 : countZeros 256 (fun a => v (4 * a + 3)) ≤ 8 := by
    have h1 := hp.2.2.2.2.2.2; simp only [sumRange, show 256 * 4 = 1024 by decide] at h1
    have h03 := hp.2.2.2.1 0 3 (by omega) (by omega); have h13 := hp.2.2.2.1 1 3 (by omega) (by omega)
    have h23 := hp.2.2.2.1 2 3 (by omega) (by omega); dsimp only at h03 h13 h23; omega
  have hwf_y8 : ∀ g ∈ reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates), g.1 < 256 ∧ g.2 < 256 := fun g hg => by
    unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
    unfold mapCopies relabelNet at he; rcases List.mem_flatMap.mp he with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 p hp; dsimp only; omega
  have hwf_y16 : ∀ g ∈ reflectNet 256 y16Gates, g.1 < 256 ∧ g.2 < 256 := fun g hg =>
    ⟨Nat.lt_trans (reflect_y16_sorts.1 g hg).1 (reflect_y16_sorts.1 g hg).2, (reflect_y16_sorts.1 g hg).2⟩
  have hwf_sp : ∀ g ∈ reflectNet 256 spBody, g.1 < 256 ∧ g.2 < 256 := fun g hg => by
    unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := spBody_valid e he; dsimp only; omega
  have hno : ∀ c net w u, (∀ g ∈ net, g.1 % 4 = c ∧ g.2 % 4 = c) → w % 4 ≠ c → YoungCornerSort.applyCEs net u w = u w := fun c net w u hc hne =>
    applyCEs_untouched net w (fun g hg => by have := hc g hg; omega) u
  have hrel_mod : ∀ c net, ∀ g ∈ relabelNet (fun a => 4 * a + c) net, g.1 % 4 = c % 4 ∧ g.2 % 4 = c % 4 := fun c net g hg => by
    unfold relabelNet at hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; dsimp only; omega
  intro w hw; unfold rect4Pre1; simp only [YoungCornerSort.applyCEs_append]
  have hc4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases hc4 with hc | hc | hc | hc
  · rw [hno 3 _ w _ (hrel_mod 3 _) (by omega), show w = 4 * (w / 4) by omega]
    rw [applyCEs_relabelNet 256 (fun x => 4 * x) (fun a b _ _ h => by omega) _ hwf_y8 _ (w / 4) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 _ _ (fun a => v (4 * a)) hwf_y8 (fun a _ => by
      rw [hno 1 _ _ _ (hrel_mod 1 _) (by omega), hno 2 _ _ _ (hrel_mod 2 _) (by omega), hno 3 _ _ _ (hrel_mod 3 _) (by omega)]) (w / 4) (by omega)]
    rw [reflect_mapCopies4_y8 (fun a => v (4 * a)) (by simpa using hp.1 0 (by omega)) (w / 4) (by omega)]
    unfold quadVec ProfileInit tuple4Vec; simp only [show 4 * (w / 4) % 4 = 0 by omega, show 4 * (w / 4) / 4 = w / 4 by omega, ↓reduceIte]
  · rw [hno 3 _ w _ (hrel_mod 3 _) (by omega), hno 0 _ w _ (by simpa using hrel_mod 0 _) (by omega), show w = 4 * (w / 4) + 1 by omega]
    rw [applyCEs_relabelNet 256 (fun x => 4 * x + 1) (fun a b _ _ h => by omega) _ hwf_y16 _ (w / 4) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 _ _ (fun a => v (4 * a + 1)) hwf_y16 (fun a _ => by
      rw [hno 2 _ _ _ (hrel_mod 2 _) (by omega), hno 3 _ _ _ (hrel_mod 3 _) (by omega)]) (w / 4) (by omega)]
    have hs := reflect_y16_sorts.2 _ (hp.1 1 (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 4) (by omega), countZeros_applyCEs 256 _ hwf_y16]
    unfold tuple4Vec; simp [show (4 * (w / 4) + 1) % 4 = 1 by omega, show (4 * (w / 4) + 1) / 4 = w / 4 by omega]
  · rw [hno 3 _ w _ (hrel_mod 3 _) (by omega), hno 0 _ w _ (by simpa using hrel_mod 0 _) (by omega), hno 1 _ w _ (hrel_mod 1 _) (by omega), show w = 4 * (w / 4) + 2 by omega]
    rw [applyCEs_relabelNet 256 (fun x => 4 * x + 2) (fun a b _ _ h => by omega) _ hwf_y16 _ (w / 4) (by omega)]
    rw [YoungCornerSort.applyCEs_congr 256 _ _ (fun a => v (4 * a + 2)) hwf_y16 (fun a _ => hno 3 _ _ _ (hrel_mod 3 _) (by omega)) (w / 4) (by omega)]
    have hs := reflect_y16_sorts.2 _ (hp.1 2 (by omega))
    rw [isSorted_iff_decide_countZeros 256 _ hs (w / 4) (by omega), countZeros_applyCEs 256 _ hwf_y16]
    unfold tuple4Vec; simp [show (4 * (w / 4) + 2) % 4 = 2 by omega, show (4 * (w / 4) + 2) / 4 = w / 4 by omega]
  · rw [show w = 4 * (w / 4) + 3 by omega]
    rw [applyCEs_relabelNet 256 (fun x => 4 * x + 3) (fun a b _ _ h => by omega) _ hwf_sp _ (w / 4) (by omega)]
    have hstep3 : ∀ a, a < 256 → YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)))
        (YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x + 1) (reflectNet 256 y16Gates))
          (YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x + 2) (reflectNet 256 y16Gates))
            (YoungCornerSort.applyCEs (relabelNet (fun x => 4 * x + 3) (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates))) v))) (4 * a + 3) =
        YoungCornerSort.applyCEs (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) (fun x => v (4 * x + 3)) a := fun a ha => by
      rw [hno 0 _ _ _ (by simpa using hrel_mod 0 _) (by omega), hno 1 _ _ _ (hrel_mod 1 _) (by omega), hno 2 _ _ _ (hrel_mod 2 _) (by omega)]
      exact applyCEs_relabelNet 256 (fun x => 4 * x + 3) (fun x y _ _ h => by omega) _ hwf_y8 v a ha
    rw [YoungCornerSort.applyCEs_congr 256 _ _ _ hwf_sp hstep3 (w / 4) (by omega), ← YoungCornerSort.applyCEs_append]
    rw [reflect_spBody_sorts_small (fun a => v (4 * a + 3)) (hp.1 3 (by omega)) hz3_le8 (w / 4) (by omega)]
    unfold tuple4Vec; simp [show (4 * (w / 4) + 3) % 4 = 3 by omega, show (4 * (w / 4) + 3) / 4 = w / 4 by omega]

private theorem rect4Pre1_no_ends : ∀ g ∈ rect4Pre1, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 1023 := fun g hg => by
  have hy8e : ∀ p ∈ mapCopies 4 (fun q a => 4 * a + q) y8Gates, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 255 := fun p hp => by
    unfold mapCopies relabelNet at hp; rcases List.mem_flatMap.mp hp with ⟨q, hq, hm⟩; rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    have := List.mem_range.mp hq; have := y8_sorts_young.1.1 e he; have := y8Gates_no_ends e he; dsimp only; omega
  have hy16e : ∀ p ∈ y16Gates, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 255 := fun p hp => by
    unfold y16Gates at hp; rcases List.mem_append.mp hp with h1 | h2; exact hy8e p h1
    have := splice_valid 64 (Or.inl rfl) p h2; have := splice64_no_ends p h2; omega
  unfold rect4Pre1 at hg
  rcases List.mem_append.mp hg with h1234 | h5
  · rcases List.mem_append.mp h1234 with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hy8e f hf; dsimp only; omega
        · unfold relabelNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
          unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hy16e f hf; dsimp only; omega
      · unfold relabelNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
        unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hy16e f hf; dsimp only; omega
    · unfold relabelNet at h4; rcases List.mem_map.mp h4 with ⟨e, he, rfl⟩
      unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := hy8e f hf; dsimp only; omega
  · unfold relabelNet at h5; rcases List.mem_map.mp h5 with ⟨e, he, rfl⟩
    unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := spBody_valid f hf; dsimp only; omega

/-- **Theorem 3 (`k = 4`):** `rect4Net` is a valid `64 × 16` Young merger of length `10,915`,
    and never touches wire `0` or wire `1023`. -/
theorem rect4_sorts : IsYoungMerger 64 16 (rectCell 4) rect4Net ∧ rect4Net.length = 10915 ∧
    ∀ g ∈ rect4Net, 0 < g.1 ∧ g.2 < 1023 := by
  have hlit := rect4_lit_eq
  have hcut0 := cutNet_sound 33 post0_4; rw [cut0_4_eq] at hcut0
  have hcut1 := cutNet_sound 33 post1_4; rw [cut1_4_eq] at hcut1
  have hcap1_wf : ∀ g ∈ cap1_4, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 33 := fun g hg =>
    of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.2.1 g hg)
  have hbody1_ne : ∀ g ∈ cut1_4_b, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 1023 := fun g hg =>
    of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.2.2.2 g hg)
  have hpost1_wf : ∀ g ∈ post1_4, g.1 < g.2 ∧ g.2 < 1024 := fun g hg => by
    unfold post1_4 at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold relabelNet at h1; rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
        unfold reflectNet at he; rcases List.mem_map.mp he with ⟨f, hf, rfl⟩; have := splice_valid 64 (Or.inl rfl) f hf; dsimp only; omega
      · unfold reflectNet at h2; rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
        have := of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.2.2.1 e he); dsimp only; omega
    · unfold reflectNet at h3; rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
      have := of_decide_eq_true (List.all_eq_true.mp hlit.2.2.2.2.2.2.2.2.1 e he); dsimp only; omega
  have hno_ends : ∀ g ∈ rect4Net, 0 < g.1 ∧ g.1 < g.2 ∧ g.2 < 1023 := fun g hg => by
    unfold rect4Net at hg; rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2; exact rect4Pre1_no_ends g h1; exact hbody1_ne g h2
    · have := hcap1_wf g h3; omega
  refine ⟨⟨fun g hg => ⟨(hno_ends g hg).2.1, by have := (hno_ends g hg).2.2; omega⟩, fun v hv => ?_⟩, ?_, fun g hg => ⟨(hno_ends g hg).1, (hno_ends g hg).2.2⟩⟩
  · have hbase : IsSorted 1024 (YoungCornerSort.applyCEs (rect4Pre1 ++ cut1_4_b ++ cut1_4_t) v) := by
      rw [List.append_assoc, YoungCornerSort.applyCEs_append, hcut1.1, ← YoungCornerSort.applyCEs_append, reflect_halfRect4_eq]
      exact (reflectNet_rectYoungMerger 4 (by omega) halfRect4 halfRect4_sorts).2 v hv
    have hrep := terminal_cap_replace 1024 33 (by omega) (rect4Pre1 ++ cut1_4_b) cut1_4_t cap1_4
      (fun g hg => by rcases List.mem_append.mp hg with h1 | h2; have := rect4Pre1_no_ends g h1; omega; have := hbody1_ne g h2; omega)
      hcut1.2.2.1 (fun g hg => by have := hcap1_wf g hg; omega) v hbase ?_
    · unfold rect4Net; rw [hrep]; exact hbase
    · intro hcz; rw [YoungCornerSort.applyCEs_append]
      have hck : (chunkList 16 quads4Lit).all (fun qs =>
          checkMaskedEq 8 192 33 (rect4InitFn qs) (packQuadsValid4 qs) (cut1_4_b.filter fun g => decide (g.2 < 192)) cut1_4_t cap1_4) = true ∧
          checkMaskedEq 8 192 33 rect4Special16Init 1 (cut1_4_b.filter fun g => decide (g.2 < 192)) cut1_4_t cap1_4 = true := by
        rw [hlit.2.1]; exact rect4_end1_cert
      exact rect4_cert_step cut1_4_b cut1_4_t cap1_4
        (fun g hg => ⟨(hbody1_ne g hg).2.1, by have := (hbody1_ne g hg).2.2; omega⟩)
        (fun g hg => ⟨(hpost1_wf g (hcut1.2.2.2 g (List.mem_append.mpr (Or.inr hg)))).1, (hcut1.2.2.1 g hg).2⟩)
        (fun g hg => ⟨(hcap1_wf g hg).2.1, (hcap1_wf g hg).2.2⟩)
        hck v hv hcz (YoungCornerSort.applyCEs rect4Pre1 v) (rect4Pre1_after_small v hv hcz)
  · unfold rect4Net rect4Pre1
    have hsp64 : (splice 64).length = 835 := splice_length 64 (Or.inl rfl)
    have hf4_16_len : (instantiate 4 256 promotedF4_16).length = 4041 := by
      have hi := instantiate_length 4 256 (by omega) promotedF4_16 (by decide)
      have hp : promotedF4_16.length = 16 := promotedF4Pow4_length 2
      have hs : sigma 4 promotedF4_16 = 55 := by decide
      rw [hp, hs] at hi; omega
    have hpost0_len : post0_4.length = 4876 := by unfold post0_4 relabelNet; rw [List.length_append, List.length_map, hsp64, hf4_16_len]
    have hb0cl_len : b0cl_4.length = 3961 := by
      have h0 := hcut0.2.1; dsimp only at h0
      generalize b0cl_4 = B at h0 ⊢
      simp only [List.length_append, relabelNet, List.length_map, spBody_length, hlit.2.2.2.2.1, hpost0_len] at h0; omega
    have hpost1_len : post1_4.length = 4882 := by
      unfold post1_4 relabelNet reflectNet
      generalize b0cl_4 = B at hb0cl_len ⊢
      simp only [List.length_append, List.length_map, hsp64, hb0cl_len, hlit.2.2.2.2.2.1]
    have hy8_len : (mapCopies 4 (fun q a => 4 * a + q) y8Gates).length = 884 := by rw [GridSort.mapCopies_length, y8_sorts_young.2]
    have hy16_len : y16Gates.length = 1719 := by unfold y16Gates; rw [List.length_append, hy8_len, hsp64]
    have hcb1 : cut1_4_b.length = 4795 := by
      have hc1 := hcut1.2.1; dsimp only at hc1
      generalize cut1_4_b = B at hc1 ⊢
      rw [hlit.2.2.2.2.2.2.1, hpost1_len] at hc1; omega
    have hcap1_len : cap1_4.length = 86 := hlit.2.2.2.2.2.2.2.1
    generalize cut1_4_b = B at hcb1 ⊢
    simp only [List.length_append, relabelNet, reflectNet, List.length_map, hy8_len, hy16_len, spBody_length, hcb1, hcap1_len]

end TerminalCapsRect
