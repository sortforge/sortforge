module

public import M4C4YoungSwar

/-!
# Machine-Checked Symmetric `M4_C4` Young Mergers & Certified `Sort_52/56/60/64`

Pure core Lean 4.35 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`) establishing:
1. Unconditional certification of all four newly discovered mirror-symmetric
   `M4_C4` Young mergers (`r ∈ {13, 14, 15, 16}`): standardness, layer-wise mirror
   symmetry, exact size `(150, 167, 184, 201)`, exact depth `(8, 8, 9, 8)`, and
   correctness on all `r × 4` Young diagrams over `Bool`, `Fin (4 * r)`, and arbitrary
   total preorders / `Nat` via Knuth's 0-1 principle.
2. The Row-Column Commutation Lemma (`r × Sort_4` then `4 × Sort_r` produces an
   `r × 4` Young diagram) and unconditional end-to-end sorting networks:
   - `exists_sort_52_395_21`: `Sorts 52`, size `395`, depth `21`
   - `exists_sort_56_441_20`: `Sorts 56`, size `441`, depth `20`
   - `exists_sort_60_483_22`: `Sorts 60`, size `483`, depth `22`
   - `exists_sort_64_521_21`: `Sorts 64`, size `521`, depth `21`
-/

@[expose] public section

namespace M4C4Mergers

open YoungCornerSort

/-! ### Section 1: Layer-Wise Mirror Symmetry & The Four Certified `M4_C4` Mergers -/

def GatesDisjoint (g1 g2 : Nat × Nat) : Prop :=
  g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2

def IsParallelLayer : List (Nat × Nat) → Prop
  | [] => True
  | g :: rest => (∀ h ∈ rest, GatesDisjoint g h) ∧ IsParallelLayer rest

def IsLayerMirrorSymmetric (N : Nat) (L : List (Nat × Nat)) : Prop :=
  ∀ g ∈ L, mirrorGate N g ∈ L

/-- A comparator network is mirror-symmetric if it partitions into `depth net` pairwise
    wire-disjoint parallel layers, each closed under `(a, b) ↦ (N - 1 - b, N - 1 - a)`. -/
def IsMirrorSymmetric (N : Nat) (net : List (Nat × Nat)) : Prop :=
  ∃ layers : List (List (Nat × Nat)),
    layers.flatten = net ∧ layers.length = depth net ∧
    ∀ L ∈ layers, IsParallelLayer L ∧ IsLayerMirrorSymmetric N L

private theorem isParallelLayer_of_bool : ∀ L, disjointLayerBool L = true → IsParallelLayer L
  | [], _ => trivial
  | g :: rest, h => by
    simp only [disjointLayerBool, Bool.and_eq_true] at h
    refine ⟨fun x hx => ?_, isParallelLayer_of_bool rest h.2⟩
    have hx' := List.all_eq_true.mp h.1 x hx
    unfold gatesDisjointBool at hx'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx'
    exact ⟨Nat.ne_of_beq_eq_false hx'.1.1.1, Nat.ne_of_beq_eq_false hx'.1.1.2,
           Nat.ne_of_beq_eq_false hx'.1.2, Nat.ne_of_beq_eq_false hx'.2⟩

private theorem isMirrorSymmetric_of_cert (N : Nat) (net : List (Nat × Nat))
    (layers : List (List (Nat × Nat)))
    (hflat : layers.flatten = net) (hlen : layers.length = depth net)
    (hval : layersValidBool N layers = true) : IsMirrorSymmetric N net := by
  refine ⟨layers, hflat, hlen, fun L hL => ?_⟩
  have h1 := List.all_eq_true.mp hval L hL
  simp only [Bool.and_eq_true] at h1
  refine ⟨isParallelLayer_of_bool L h1.1, fun g hg => ?_⟩
  obtain ⟨h, hh, hmatch⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1.2 g hg)
  simp only [Bool.and_eq_true] at hmatch
  have : h = mirrorGate N g := Prod.ext (Nat.eq_of_beq_eq_true hmatch.1) (Nat.eq_of_beq_eq_true hmatch.2)
  rw [← this]; exact hh

theorem m4c4_13_certified :
    IsYoung4Merger 13 m4c4_13Gates ∧ IsMirrorSymmetric 52 m4c4_13Gates ∧
    m4c4_13Gates.length = 150 ∧ depth m4c4_13Gates = 8 :=
  ⟨isYoung4Merger_of_cert 13 (by omega) (by omega) _ m4c4_13_std_cert m4c4_13_swar_cert,
   isMirrorSymmetric_of_cert 52 _ m4c4_13Layers m4c4_13_layers_flat_cert
     (m4c4_13_layers_len_cert.trans m4c4_13_depth_cert.symm) m4c4_13_layers_sym_cert,
   m4c4_13_len_cert, m4c4_13_depth_cert⟩

theorem m4c4_14_certified :
    IsYoung4Merger 14 m4c4_14Gates ∧ IsMirrorSymmetric 56 m4c4_14Gates ∧
    m4c4_14Gates.length = 167 ∧ depth m4c4_14Gates = 8 :=
  ⟨isYoung4Merger_of_cert 14 (by omega) (by omega) _ m4c4_14_std_cert m4c4_14_swar_cert,
   isMirrorSymmetric_of_cert 56 _ m4c4_14Layers m4c4_14_layers_flat_cert
     (m4c4_14_layers_len_cert.trans m4c4_14_depth_cert.symm) m4c4_14_layers_sym_cert,
   m4c4_14_len_cert, m4c4_14_depth_cert⟩

theorem m4c4_15_certified :
    IsYoung4Merger 15 m4c4_15Gates ∧ IsMirrorSymmetric 60 m4c4_15Gates ∧
    m4c4_15Gates.length = 184 ∧ depth m4c4_15Gates = 9 :=
  ⟨isYoung4Merger_of_cert 15 (by omega) (by omega) _ m4c4_15_std_cert m4c4_15_swar_cert,
   isMirrorSymmetric_of_cert 60 _ m4c4_15Layers m4c4_15_layers_flat_cert
     (m4c4_15_layers_len_cert.trans m4c4_15_depth_cert.symm) m4c4_15_layers_sym_cert,
   m4c4_15_len_cert, m4c4_15_depth_cert⟩

theorem m4c4_16_certified :
    IsYoung4Merger 16 m4c4_16Gates ∧ IsMirrorSymmetric 64 m4c4_16Gates ∧
    m4c4_16Gates.length = 201 ∧ depth m4c4_16Gates = 8 :=
  ⟨isYoung4Merger_of_cert 16 (by omega) (by omega) _ m4c4_16_std_cert m4c4_16_swar_cert,
   isMirrorSymmetric_of_cert 64 _ m4c4_16Layers m4c4_16_layers_flat_cert
     (m4c4_16_layers_len_cert.trans m4c4_16_depth_cert.symm) m4c4_16_layers_sym_cert,
   m4c4_16_len_cert, m4c4_16_depth_cert⟩

/-! ### Section 2: Row-Column Commutation Lemma & Certified `Sort_52/56/60/64` -/

/-- **Row-Column Commutation Lemma:** Sorting every length-4 row by `sort4` and then every
    length-`r` column by `sortR` yields an `r × 4` Young diagram (simultaneously row- and
    column-sorted). -/
theorem row_col_produces_young (r : Nat) (sort4 sortR : List (Nat × Nat))
    (hs4 : Sorts 4 sort4) (hsR : Sorts r sortR) (v : Nat → Bool) :
    let v1 := applyCEs (mapCopies r (fun i j => 4 * i + j) sort4) v
    let v2 := applyCEs (mapCopies 4 (fun j i => 4 * i + j) sortR) v1
    PeriodicMerge.IsYoungDiagram r 4 (fun i j => v2 (4 * i + j)) := by
  intro v1 v2 r1 r2 c1 c2 h12 hr2 hc12 hc2 htrue
  have hrow := (applyCEs_mapCopies r 4 (fun i j => 4 * i + j)
    (fun a1 b1 a2 b2 _ hb1 _ hb2 h => ⟨by omega, by omega⟩)
    sort4 (fun g hg => ⟨Nat.lt_trans (hs4.1 g hg).1 (hs4.1 g hg).2, (hs4.1 g hg).2⟩) v).1
  have hcol := (applyCEs_mapCopies 4 r (fun j i => 4 * i + j)
    (fun a1 b1 a2 b2 ha1 _ ha2 _ h => ⟨by omega, by omega⟩)
    sortR (fun g hg => ⟨Nat.lt_trans (hsR.1 g hg).1 (hsR.1 g hg).2, (hsR.1 g hg).2⟩) v1).1
  have hstep1 : v2 (4 * r2 + c1) = true := by
    dsimp only [v2] at htrue ⊢
    rw [hcol c1 r2 (by omega) hr2]; rw [hcol c1 r1 (by omega) (by omega)] at htrue
    exact hsR.2 (fun i => v1 (4 * i + c1)) r1 r2 h12 hr2 htrue
  let u1 : Nat → Bool := fun i => if i < r then v1 (4 * i + c1) else false
  let u2 : Nat → Bool := fun i => if i < r then v1 (4 * i + c2) else false
  have hmono : ∀ i, u1 i = true → u2 i = true := by
    intro i hi; dsimp only [u1, u2] at hi ⊢
    split at hi
    · rename_i hir; simp only [hir, ↓reduceIte]; dsimp only [v1] at hi ⊢
      rw [hrow i c2 hir hc2]; rw [hrow i c1 hir (by omega)] at hi
      exact hs4.2 (fun j => v (4 * i + j)) c1 c2 hc12 hc2 hi
    · cases hi
  have hbd : ∀ g ∈ sortR, g.1 < r ∧ g.2 < r :=
    fun g hg => ⟨Nat.lt_trans (hsR.1 g hg).1 (hsR.1 g hg).2, (hsR.1 g hg).2⟩
  dsimp only [v2] at hstep1 ⊢
  rw [hcol c2 r2 hc2 hr2, applyCEs_congr r sortR _ u2 hbd (fun i hi => by simp [u2, hi]) r2 hr2]
  rw [hcol c1 r2 (by omega) hr2, applyCEs_congr r sortR _ u1 hbd (fun i hi => by simp [u1, hi]) r2 hr2] at hstep1
  exact applyCEs_monotone sortR hmono r2 hstep1

theorem assembleNet_sorts (r : Nat) (sortR m4 : List (Nat × Nat))
    (hsR : Sorts r sortR) (hm4 : IsYoung4Merger r m4) :
    Sorts (4 * r) (assembleNet r sortR m4) ∧
    (assembleNet r sortR m4).length = 5 * r + 4 * sortR.length + m4.length := by
  have hs4 : Sorts 4 sort4Gates := sorts_of_cert 4 (by omega) (by omega) _ sort4_std_cert sort4_swar_cert
  refine ⟨⟨fun g hg => ?_, fun v => ?_⟩, ?_⟩
  · unfold assembleNet at hg
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases mapCopies_mem r _ _ g h1 with ⟨i, hi, p, hp, rfl⟩
        have := hs4.1 p hp; omega
      · rcases mapCopies_mem 4 _ _ g h2 with ⟨j, hj, p, hp, rfl⟩
        have := hsR.1 p hp; omega
    · exact hm4.1 g h3
  · unfold assembleNet; rw [applyCEs_append, applyCEs_append]
    let v2 := applyCEs (mapCopies 4 (fun j i => 4 * i + j) sortR)
      (applyCEs (mapCopies r (fun i j => 4 * i + j) sort4Gates) v)
    have hY := row_col_produces_young r sort4Gates sortR hs4 hsR v
    have hcongr := applyCEs_congr (4 * r) m4 v2 (fun w => v2 (4 * (w / 4) + w % 4))
      (fun g hg => ⟨Nat.lt_trans (hm4.1 g hg).1 (hm4.1 g hg).2, (hm4.1 g hg).2⟩)
      fun w _ => congrArg v2 (by omega)
    intro i j hij hj hi
    rw [hcongr j hj]; rw [hcongr i (by omega)] at hi
    exact hm4.2 (fun row col => v2 (4 * row + col)) hY i j hij hj hi
  · unfold assembleNet
    rw [List.length_append, List.length_append, mapCopies_length, mapCopies_length, sort4_len_cert]
    omega

theorem exists_sort_52_395_21 : ∃ net, Sorts 52 net ∧ net.length = 395 ∧ depth net = 21 := by
  have hs13 := sorts_of_cert 13 (by omega) (by omega) _ sort13_std_cert sort13_swar_cert
  have ⟨hs, hl⟩ := assembleNet_sorts 13 sort13Gates m4c4_13Gates hs13 m4c4_13_certified.1
  exact ⟨assembleNet 13 sort13Gates m4c4_13Gates, hs, by rw [hl, sort13_len_cert, m4c4_13_len_cert], sort52_depth_cert⟩

theorem exists_sort_56_441_20 : ∃ net, Sorts 56 net ∧ net.length = 441 ∧ depth net = 20 := by
  have hs14 := sorts_of_cert 14 (by omega) (by omega) _ sort14_std_cert sort14_swar_cert
  have ⟨hs, hl⟩ := assembleNet_sorts 14 sort14Gates m4c4_14Gates hs14 m4c4_14_certified.1
  exact ⟨assembleNet 14 sort14Gates m4c4_14Gates, hs, by rw [hl, sort14_len_cert, m4c4_14_len_cert], sort56_depth_cert⟩

theorem exists_sort_60_483_22 : ∃ net, Sorts 60 net ∧ net.length = 483 ∧ depth net = 22 := by
  have hs15 := sorts_of_cert 15 (by omega) (by omega) _ sort15_std_cert sort15_swar_cert
  have ⟨hs, hl⟩ := assembleNet_sorts 15 sort15Gates m4c4_15Gates hs15 m4c4_15_certified.1
  exact ⟨assembleNet 15 sort15Gates m4c4_15Gates, hs, by rw [hl, sort15_len_cert, m4c4_15_len_cert], sort60_depth_cert⟩

theorem exists_sort_64_521_21 : ∃ net, Sorts 64 net ∧ net.length = 521 ∧ depth net = 21 := by
  have hs16 := sorts_of_cert 16 (by omega) (by omega) _ sort16_std_cert sort16_swar_cert
  have ⟨hs, hl⟩ := assembleNet_sorts 16 sort16Gates m4c4_16Gates hs16 m4c4_16_certified.1
  exact ⟨assembleNet 16 sort16Gates m4c4_16Gates, hs, by rw [hl, sort16_len_cert, m4c4_16_len_cert], sort64_depth_cert⟩

#print axioms m4c4_13_certified
#print axioms m4c4_14_certified
#print axioms m4c4_15_certified
#print axioms m4c4_16_certified
#print axioms young4_zero_one_principle
#print axioms young4_sorts_nat
#print axioms young4_sorts_fin
#print axioms row_col_produces_young
#print axioms exists_sort_52_395_21
#print axioms exists_sort_56_441_20
#print axioms exists_sort_60_483_22
#print axioms exists_sort_64_521_21

end M4C4Mergers
