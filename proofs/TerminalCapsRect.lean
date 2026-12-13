module

/-
  TerminalCapsRect.lean — Shared reflection, commutation, and `rect2` certificate-step
  lemmas for Theorem 3 (`rect2Net`, `rect4Net`).
-/

public import BinaryMerge
public import CornerLiftBand
public import CornerLiftCert
public import CornerLiftYoung
public import GridSort
public import LeafYoung
public import NetAlgebra
public import PeriodicMerge
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsLeavesCert
public import TerminalCapsRectBase
public import TerminalCapsRectPack
public import TerminalCapsYoung
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsRect

open BinaryMerge CornerLift CornerLiftCert GridSort LeafYoung NetAlgebra PeriodicMerge TerminalCapsAlgebra TerminalCapsCert TerminalCapsLeavesCert TerminalCapsYoung YoungCornerSort

/-! ### 1. Disjoint-Net Commutation & Untouched-Wire Preservation -/

theorem applyCEs_untouched (net : List (Nat × Nat)) (w : Nat)
    (h : ∀ g ∈ net, g.1 ≠ w ∧ g.2 ≠ w) :
    ∀ v : Nat → Bool, YoungCornerSort.applyCEs net v w = v w := by
  induction net with
  | nil => intro _; rfl
  | cons g rest ih =>
    intro v; simp only [YoungCornerSort.applyCEs]
    have hg := h g (List.mem_cons.mpr (Or.inl rfl))
    rw [ih (fun e he => h e (List.mem_cons.mpr (Or.inr he)))]
    unfold YoungCornerSort.applyCE; simp [Ne.symm hg.1, Ne.symm hg.2]

theorem applyCEs_relabelNet (n : Nat) (f : Nat → Nat)
    (hinj : ∀ a b, a < n → b < n → f a = f b → a = b)
    (net : List (Nat × Nat)) (hwf : ∀ g ∈ net, g.1 < n ∧ g.2 < n)
    (v : Nat → Bool) (a : Nat) (ha : a < n) :
    YoungCornerSort.applyCEs (relabelNet f net) v (f a) = YoungCornerSort.applyCEs net (fun x => v (f x)) a := by
  have hmc : mapCopies 1 (fun _ x => f x) net = relabelNet f net := by
    unfold mapCopies; simp [List.range_succ]
  rw [← hmc]
  exact (applyCEs_mapCopies 1 n (fun _ x => f x) (fun q1 a1 q2 a2 h1 ha1 h2 ha2 h => ⟨by omega, hinj a1 a2 ha1 ha2 h⟩) net hwf v).1 0 a (by omega) ha

theorem applyCEs_comm_disjoint_nets :
    ∀ net1 net2 : List (Nat × Nat),
      (∀ a ∈ net1, ∀ b ∈ net2, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) →
      ∀ v : Nat → Bool, YoungCornerSort.applyCEs (net1 ++ net2) v = YoungCornerSort.applyCEs (net2 ++ net1) v := by
  have h1 : ∀ g : Nat × Nat, ∀ net : List (Nat × Nat),
      (∀ b ∈ net, g.1 ≠ b.1 ∧ g.1 ≠ b.2 ∧ g.2 ≠ b.1 ∧ g.2 ≠ b.2) →
      ∀ v, YoungCornerSort.applyCEs (g :: net) v = YoungCornerSort.applyCEs (net ++ [g]) v := by
    intro g net; induction net with
    | nil => intro _ _; rfl
    | cons b rest ih =>
      intro hd v; simp only [List.cons_append, YoungCornerSort.applyCEs]
      have hgb := hd b (List.mem_cons.mpr (Or.inl rfl))
      have hcomm : YoungCornerSort.applyCE b.1 b.2 (YoungCornerSort.applyCE g.1 g.2 v) =
          YoungCornerSort.applyCE g.1 g.2 (YoungCornerSort.applyCE b.1 b.2 v) := by
        funext w; unfold YoungCornerSort.applyCE
        by_cases h1 : w = g.1; { subst h1; simp [hgb.1, hgb.2.1, hgb.2.2.1, hgb.2.2.2] }
        by_cases h2 : w = g.2; { subst h2; simp [h1, hgb.1, hgb.2.1, hgb.2.2.1, hgb.2.2.2] }
        by_cases h3 : w = b.1; { subst h3; simp [h1, h2, Ne.symm hgb.2.1, Ne.symm hgb.2.2.2] }
        by_cases h4 : w = b.2; { subst h4; simp [h1, h2, h3, Ne.symm hgb.1, Ne.symm hgb.2.2.1] }
        simp [h1, h2, h3, h4]
      rw [hcomm]; exact ih (fun e he => hd e (List.mem_cons.mpr (Or.inr he))) _
  intro net1; induction net1 with
  | nil => intro net2 _ v; simp
  | cons g rest ih =>
    intro net2 hd v; simp only [List.cons_append, YoungCornerSort.applyCEs_append, YoungCornerSort.applyCEs]
    rw [← YoungCornerSort.applyCEs_append,
        ih net2 (fun a ha b hb => hd a (List.mem_cons.mpr (Or.inr ha)) b hb),
        YoungCornerSort.applyCEs_append]
    have h3 := h1 g net2 (fun b hb => hd g (List.mem_cons.mpr (Or.inl rfl)) b hb) v
    simp only [YoungCornerSort.applyCEs, YoungCornerSort.applyCEs_append] at h3
    rw [← h3]

/-! ### 2. Reflected `y8` / `y16` / `spBody` Young-Merger Lemmas -/

theorem y16_sorts : IsYoungMerger 16 16 (cell 4) y16Gates := tcYoung_sorts 4 (by omega)

theorem reflect_y16_sorts : IsYoungMerger 16 16 (cell 4) (reflectNet 256 y16Gates) := by
  have hrc1 : ∀ i j, rectCell 1 i j = cell 4 i j := fun i j => by unfold rectCell; simp [Nat.mod_one]
  have h1 : IsYoungMerger (16 * 1) 16 (rectCell 1) y16Gates := by
    refine ⟨y16_sorts.1, fun v hv => y16_sorts.2 v ⟨fun i j1 j2 hi h12 h2 h => ?_, fun i1 i2 j h12 h2 hj h => ?_⟩⟩
    · have := hv.1 i j1 j2 (by omega) h12 h2 (by rwa [hrc1]); rwa [hrc1] at this
    · have := hv.2 i1 i2 j h12 (by omega) hj (by rwa [hrc1]); rwa [hrc1] at this
  have h2 := reflectNet_rectYoungMerger 1 (by omega) y16Gates h1
  refine ⟨h2.1, fun v hv => h2.2 v ⟨fun i j1 j2 hi h12 h2' h => ?_, fun i1 i2 j h12 h2' hj h => ?_⟩⟩
  · have := hv.1 i j1 j2 (by omega) h12 h2' (by rwa [← hrc1]); rwa [← hrc1] at this
  · have := hv.2 i1 i2 j h12 (by omega) hj (by rwa [← hrc1]); rwa [← hrc1] at this

theorem y8_reflect_sorts : IsYoungMerger 8 8 (cell 3) (reflectNet 64 y8Gates) := by
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
    have := y8_sorts_young.1.1 e he; dsimp only; omega
  · let v' : Nat → Bool := fun w => !(v (63 - w))
    have hv' : IsYoung 8 8 (cell 3) v' := by
      refine ⟨fun i j1 j2 hi h12 h2 h1 => ?_, fun i1 i2 j h12 h2 hj h1 => ?_⟩
      · dsimp only [v'] at h1 ⊢; cases hf : v (63 - cell 3 i j2); rfl
        have hcr := cell_reflect 3 (by omega) i j2 hi h2
        rw [show 2 ^ 3 - 1 = 7 by decide, show 4 ^ 3 - 1 = 63 by decide] at hcr; rw [← hcr] at hf
        have hrow := hv.1 (7 - i) (7 - j2) (7 - j1) (by omega) (by omega) (by omega) hf
        have hcr1 := cell_reflect 3 (by omega) i j1 hi (by omega)
        rw [show 2 ^ 3 - 1 = 7 by decide, show 4 ^ 3 - 1 = 63 by decide] at hcr1
        rw [hcr1] at hrow; rw [hrow] at h1; cases h1
      · dsimp only [v'] at h1 ⊢; cases hf : v (63 - cell 3 i2 j); rfl
        have hcr := cell_reflect 3 (by omega) i2 j h2 hj
        rw [show 2 ^ 3 - 1 = 7 by decide, show 4 ^ 3 - 1 = 63 by decide] at hcr; rw [← hcr] at hf
        have hcol := hv.2 (7 - i2) (7 - i1) (7 - j) (by omega) (by omega) (by omega) hf
        have hcr1 := cell_reflect 3 (by omega) i1 j (by omega) hj
        rw [show 2 ^ 3 - 1 = 7 by decide, show 4 ^ 3 - 1 = 63 by decide] at hcr1
        rw [hcr1] at hcol; rw [hcol] at h1; cases h1
    have hsort' := y8_sorts_young.1.2 v' hv'
    have href := applyCEs_reflectNet 64 y8Gates y8_sorts_young.1.1 v'
    have hcongr := YoungCornerSort.applyCEs_congr 64 (reflectNet 64 y8Gates) (fun i => !(v' (64 - 1 - i))) v
      (fun g hg => by unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := y8_sorts_young.1.1 e he; dsimp only; omega)
      (fun w hw => by dsimp only [v']; rw [show 63 - (64 - 1 - w) = w by omega, Bool.not_not])
    intro i j hij hj hi
    rw [← hcongr i (by omega), href i (by omega)] at hi; rw [← hcongr j hj, href j hj]
    cases hu : YoungCornerSort.applyCEs y8Gates v' (64 - 1 - j); rfl
    have ht := hsort' (64 - 1 - j) (64 - 1 - i) (by omega) (by omega) hu; rw [ht] at hi; cases hi

theorem reflect_mapCopies4_y8 (v : Nat → Bool) (hv : IsYoung 16 16 (cell 4) v) :
    ∀ w, w < 256 →
      YoungCornerSort.applyCEs (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) v w =
        quadVec (countZeros 64 (fun a => v (4 * a))) (countZeros 64 (fun a => v (4 * a + 1)))
          (countZeros 64 (fun a => v (4 * a + 2))) (countZeros 64 (fun a => v (4 * a + 3))) w := by
  have hq := CornerLiftYoung.young_cell_quarter_inQ 3 (by omega) v hv
  have hperm : reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) =
      mapCopies 4 (fun q a => 4 * a + (3 - q)) (reflectNet 64 y8Gates) := by
    have hqstep : ∀ q, q < 4 → (List.map (fun g => (4 * g.1 + q, 4 * g.2 + q)) y8Gates).map (fun g => (255 - g.2, 255 - g.1)) =
        (y8Gates.map (fun g => (63 - g.2, 63 - g.1))).map (fun g => (4 * g.1 + (3 - q), 4 * g.2 + (3 - q))) := fun q hq => by
      rw [List.map_map, List.map_map]; refine List.map_congr_left fun g hg => ?_
      have hg' := y8_sorts_young.1.1 g hg; simp only [Function.comp_apply]; ext <;> omega
    unfold reflectNet mapCopies relabelNet; rw [List.map_flatMap]
    simp only [show List.range 4 = [0, 1, 2, 3] by decide, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hqstep 0 (by omega), hqstep 1 (by omega), hqstep 2 (by omega), hqstep 3 (by omega)]
  intro w hw; rw [hperm]
  have hmc := (applyCEs_mapCopies 4 64 (fun q a => 4 * a + (3 - q))
    (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
    (reflectNet 64 y8Gates) (fun g hg => ⟨Nat.lt_trans (y8_reflect_sorts.1 g hg).1 (y8_reflect_sorts.1 g hg).2, (y8_reflect_sorts.1 g hg).2⟩) v).1
  have h1 := hmc (3 - w % 4) (w / 4) (by omega) (by omega)
  rw [show 4 * (w / 4) + (3 - (3 - w % 4)) = w by omega, show 3 - (3 - w % 4) = w % 4 by omega] at h1
  rw [h1]
  have hs := y8_reflect_sorts.2 _ (hq.1 (w % 4) (by omega))
  rw [isSorted_iff_decide_countZeros 64 _ hs (w / 4) (by omega),
      countZeros_applyCEs 64 (reflectNet 64 y8Gates)
        (fun g hg => ⟨Nat.lt_trans (y8_reflect_sorts.1 g hg).1 (y8_reflect_sorts.1 g hg).2, (y8_reflect_sorts.1 g hg).2⟩)]
  unfold quadVec ProfileInit
  have hmod : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases hmod with h0 | h0 | h0 | h0 <;> simp [h0]

theorem reflect_spBody_sorts_small (v : Nat → Bool) (hv : IsYoung 16 16 (cell 4) v)
    (hsmall : countZeros 256 v ≤ 8) :
    ∀ w, w < 256 →
      YoungCornerSort.applyCEs (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ reflectNet 256 spBody) v w =
        decide (countZeros 256 v ≤ w) := by
  intro w hw; rw [YoungCornerSort.applyCEs_append]
  have hu := reflect_mapCopies4_y8 v hv
  have hA8 : countZeros 64 (fun a => v (4 * a)) ≤ 8 := by
    have hrec : ∀ n, countZeros (4 * n) v = countZeros n (fun a => v (4 * a)) + countZeros n (fun a => v (4 * a + 1)) +
        countZeros n (fun a => v (4 * a + 2)) + countZeros n (fun a => v (4 * a + 3)) := by
      intro n; induction n with
      | zero => simp [countZeros, countZeros1D, sumRange]
      | succ m ih => unfold countZeros countZeros1D at ih ⊢; rw [Nat.mul_succ]; simp only [sumRange]; dsimp only at ih ⊢; omega
    have h256 := hrec 64; simp only [show 4 * 64 = 256 by decide] at h256; omega
  have hq := (CornerLiftYoung.young_cell_quarter_inQ 3 (by omega) v hv).2
  simp only [show 4 ^ 3 = 64 by decide] at hq
  have hhi32 : ∀ x, 32 ≤ x → x < 256 →
      YoungCornerSort.applyCEs (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) v x = true := fun x hx1 hx2 => by
    rw [hu x hx2]; unfold quadVec ProfileInit
    have hDB := hq.1; have hBA := hq.2.1; have hDC := hq.2.2.1; have hCA := hq.2.2.2.1
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm <;> simp [hm] <;> omega
  let u := YoungCornerSort.applyCEs (reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates)) v
  let u' : Nat → Bool := fun x => if x < 256 then u x else true
  have hu'_hi : ∀ x, 32 ≤ x → u' x = true := fun x hx => by dsimp only [u']; split; exact hhi32 x hx (by omega); rfl
  have hsp_wf : ∀ g ∈ reflectNet 256 spBody, g.1 < g.2 ∧ g.2 < 256 := fun g hg => by
    unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := spBody_valid e he; dsimp only; omega
  have hsp64_wf : ∀ g ∈ reflectNet 256 (splice 64), g.1 < g.2 ∧ g.2 < 256 := fun g hg => by
    unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩; have := splice_valid 64 (Or.inl rfl) e he; dsimp only; omega
  have h1 := YoungCornerSort.applyCEs_congr 256 (reflectNet 256 spBody) u u' (fun g hg => ⟨Nat.lt_trans (hsp_wf g hg).1 (hsp_wf g hg).2, (hsp_wf g hg).2⟩) (fun x hx => by simp [u', hx]) w hw
  have h2 := YoungCornerSort.applyCEs_congr 256 (reflectNet 256 (splice 64)) u u' (fun g hg => ⟨Nat.lt_trans (hsp64_wf g hg).1 (hsp64_wf g hg).2, (hsp64_wf g hg).2⟩) (fun x hx => by simp [u', hx]) w hw
  rw [h1, (applyCEs_dropHigh 32 (reflectNet 256 spBody) (fun g hg => (hsp_wf g hg).1) u' hu'_hi).2,
      spBody_dropHigh32, ← (applyCEs_dropHigh 32 (reflectNet 256 (splice 64)) (fun g hg => (hsp64_wf g hg).1) u' hu'_hi).2, ← h2]
  have href_eq : reflectNet 256 (mapCopies 4 (fun q a => 4 * a + q) y8Gates) ++ reflectNet 256 (splice 64) = reflectNet 256 y16Gates := by
    unfold reflectNet y16Gates; rw [List.map_append]
  rw [← YoungCornerSort.applyCEs_append, href_eq]
  have hs := reflect_y16_sorts.2 v hv
  rw [isSorted_iff_decide_countZeros 256 _ hs w hw,
      countZeros_applyCEs 256 (reflectNet 256 y16Gates)
        (fun g hg => ⟨Nat.lt_trans (reflect_y16_sorts.1 g hg).1 (reflect_y16_sorts.1 g hg).2, (reflect_y16_sorts.1 g hg).2⟩)]

/-! ### 3. `quads2Lit` Completeness & `rect2_cert_step` -/

theorem mem_quads2Lit (A B C D z1 : Nat) (hQ : InQ 8 64 A B C D) (hsum : A + B + C + D + z1 < 17)
    (hz1_le : z1 ≤ A + B + C + D) (hBD : B + D ≤ z1) (hgap : A + B + C + D ≤ z1 + 16) :
    (A, B, C, D) ∈ quads2Lit ∧ A ≤ 8 := by
  have hDB := hQ.1; have hBA := hQ.2.1; have hDC := hQ.2.2.1; have hCA := hQ.2.2.2.1
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp quads2_complete
    A (List.mem_range.mpr (by omega))) B (List.mem_range.mpr (by omega)))
    C (List.mem_range.mpr (by omega))) D (List.mem_range.mpr (by omega))
  have hin : inQ8_64b A B C D = true := by
    unfold inQ8_64b
    exact decide_eq_true ⟨hDB, hBA, hDC, hCA, hQ.2.2.2.2.1,
      by have := hQ.2.2.2.2.2.1; omega, by have := hQ.2.2.2.2.2.2.1; omega,
      by have := hQ.2.2.2.2.2.2.2.1; omega, by have := hQ.2.2.2.2.2.2.2.2.1; omega,
      hQ.2.2.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.2.2⟩
  have hcond : decide (A + B + C + D < 17 ∧ max (B + D) (A + B + C + D - 16) ≤ min (A + B + C + D) (16 - (A + B + C + D))) = true :=
    decide_eq_true ⟨by omega, by omega⟩
  rw [hin, hcond] at h1; simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  have ha8 : quads2Lit.all (fun t => decide (t.1 ≤ 8)) = true := by decide
  exact ⟨h1, of_decide_eq_true (List.all_eq_true.mp ha8 (A, B, C, D) h1)⟩

theorem testBit_rect2InitFn (qs : List (Nat × Nat × Nat × Nat)) (q z1 w : Nat)
    (hq : q < qs.length) (hz1 : z1 < 16) :
    let t := qs[q]'hq
    Nat.testBit (rect2InitFn qs w) (q * 16 + z1) = tuple2Vec t.1 t.2.1 t.2.2.1 t.2.2.2 z1 w := by
  unfold rect2InitFn tuple2Vec
  by_cases hm : w % 2 = 0
  · simp only [hm, beq_self_eq_true, ↓reduceIte]
    rw [testBit_packQuadsMask 16 _ qs q z1 hq hz1]
    simp only [beq_iff_eq]
  · simp only [hm, beq_iff_eq, ↓reduceIte]
    have hlt : (if 15 ≤ w / 2 then (1 <<< 16) - 1 else (1 <<< (w / 2 + 1)) - 1) < 2 ^ 16 := by
      split
      · rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [testBit_repBlk 16 qs.length _ q z1 hlt hq hz1]
    split
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_decide.mpr (by omega)
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_decide.mpr (by omega)

theorem rect2_cert_step (body tail cap : List (Nat × Nat))
    (hbody_wf : ∀ g ∈ body, g.1 < g.2 ∧ g.2 < 512)
    (htail_wf : ∀ g ∈ tail, g.1 < g.2 ∧ g.2 < 17) (hcap_wf : ∀ g ∈ cap, g.1 < g.2 ∧ g.2 < 17)
    (hcert : checkMaskedEq 6 64 17 (rect2InitFn quads2Lit) (packQuadsValid2 quads2Lit)
      (body.filter fun g => decide (g.2 < 64)) tail cap = true)
    (v : Nat → Bool) (hv : IsYoung 32 16 (rectCell 2) v) (hcz : countZeros 512 v < 17)
    (u : Nat → Bool)
    (hu : ∀ w, w < 512 → u w = tuple2Vec
      (countZeros 64 (fun a => v (2 * (4 * a)))) (countZeros 64 (fun a => v (2 * (4 * a + 1))))
      (countZeros 64 (fun a => v (2 * (4 * a + 2)))) (countZeros 64 (fun a => v (2 * (4 * a + 3))))
      (countZeros 256 (fun a => v (2 * a + 1))) w) :
    YoungCornerSort.applyCEs cap (YoungCornerSort.applyCEs body u) =
    YoungCornerSort.applyCEs tail (YoungCornerSort.applyCEs body u) := by
  have hp := young_rect_class_props 2 (by omega) v hv
  let A := countZeros 64 (fun a => v (2 * (4 * a))); let B := countZeros 64 (fun a => v (2 * (4 * a + 1)))
  let C := countZeros 64 (fun a => v (2 * (4 * a + 2))); let D := countZeros 64 (fun a => v (2 * (4 * a + 3)))
  let z1 := countZeros 256 (fun a => v (2 * a + 1))
  have hsum : countZeros 512 v = A + B + C + D + z1 := by
    have h1 := hp.2.2.2.2.2.2; have h0 := hp.2.2.1; dsimp only at h1 h0
    simp only [sumRange, show 256 * 2 = 512 by decide] at h1; omega
  have hz1_le : z1 ≤ A + B + C + D := by have := hp.2.2.2.1 0 1 (by omega) (by omega); have h0 := hp.2.2.1; dsimp only at this h0; omega
  have hBD : B + D ≤ z1 := by simpa [z1, B, D] using hp.2.2.2.2.1
  have hgap : A + B + C + D ≤ z1 + 16 := by
    have h1 := hp.2.2.2.2.2.1; have h0 := hp.2.2.1
    simp only [show 2 - 1 = 1 by decide] at h1; dsimp only at h1 h0; omega
  have hmem := mem_quads2Lit A B C D z1 hp.2.1 (by omega) hz1_le hBD hgap
  rcases List.getElem_of_mem hmem.1 with ⟨q, hq, hget⟩
  have hvalid : Nat.testBit (packQuadsValid2 quads2Lit) (q * 16 + z1) = true := by
    have := testBit_packQuadsValid2 quads2Lit q z1 hq (by omega)
    rw [hget] at this; dsimp only at this; exact this (by omega) (by omega)
  have hsound := checkMaskedEq_sound 6 64 17 (rect2InitFn quads2Lit) (packQuadsValid2 quads2Lit)
    (body.filter fun g => decide (g.2 < 64)) tail cap (by decide) (by decide) hcert
    (fun g hg => ⟨(hbody_wf g (List.mem_filter.mp hg).1).1, of_decide_eq_true (List.mem_filter.mp hg).2⟩)
    (fun g hg => ⟨(htail_wf g hg).1, by have := (htail_wf g hg).2; omega⟩)
    (fun g hg => ⟨(hcap_wf g hg).1, by have := (hcap_wf g hg).2; omega⟩) (q * 16 + z1) hvalid
  have hDB := hp.2.1.1; have hBA := hp.2.1.2.1; have hDC := hp.2.1.2.2.1; have hCA := hp.2.1.2.2.2.1; have hA8 := hmem.2
  have ht_hi : ∀ w, 64 ≤ w → tuple2Vec A B C D z1 w = true := fun w hw => by
    unfold tuple2Vec; split
    · simp only [decide_eq_true_eq]
      have hmod : w / 2 % 4 = 0 ∨ w / 2 % 4 = 1 ∨ w / 2 % 4 = 2 ∨ w / 2 % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm <;> simp [hm] <;> omega
    · exact decide_eq_true (by omega)
  have hfn : (fun x => if x < 64 then Nat.testBit (rect2InitFn quads2Lit x) (q * 16 + z1) else true) = tuple2Vec A B C D z1 := by
    funext x; by_cases hx : x < 64
    · simp only [hx, ↓reduceIte]; have := testBit_rect2InitFn quads2Lit q z1 x hq (by omega); rw [hget] at this; exact this
    · simp [hx, ht_hi x (by omega)]
  funext w
  by_cases hw : w < 17
  · have hbody_eq : ∀ x, x < 512 → YoungCornerSort.applyCEs body u x = YoungCornerSort.applyCEs body (tuple2Vec A B C D z1) x :=
      YoungCornerSort.applyCEs_congr 512 body u _ (fun g hg => ⟨Nat.lt_trans (hbody_wf g hg).1 (hbody_wf g hg).2, (hbody_wf g hg).2⟩) hu
    rw [YoungCornerSort.applyCEs_congr 512 cap _ _ (fun g hg => by have := hcap_wf g hg; omega) hbody_eq w (by omega),
        YoungCornerSort.applyCEs_congr 512 tail _ _ (fun g hg => by have := htail_wf g hg; omega) hbody_eq w (by omega),
        (applyCEs_dropHigh 64 body (fun g hg => (hbody_wf g hg).1) _ ht_hi).2, ← hfn]
    exact hsound w hw
  · rw [applyCEs_untouched cap w (fun g hg => by have := hcap_wf g hg; omega),
        applyCEs_untouched tail w (fun g hg => by have := htail_wf g hg; omega)]

end TerminalCapsRect
