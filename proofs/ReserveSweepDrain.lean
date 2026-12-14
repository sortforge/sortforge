module

public import ReserveSweepStages

/-!
# `ReserveSweepDrain`: Lemma 5 (`exists_block_drainer`) of `paper/exch_sort.tex`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Composes the opening, peel, right-drain, and two recursive quarter-block calls to prove
Lemma 5: on `2 * M` wires (`M = 2 ^ k`), a standard comparator network of size `≤ 132 * M`
reduces left ones in `[0, M)` by at least a factor of `16` whenever total ones `≤ M / 5`.
-/

@[expose] public section

namespace ReserveSweepDrain

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweepStages

private theorem countOnesRange_shift_eq (off len : Nat) (v : Nat → Bool) :
    countOnesRange off len v = countOnesRange 0 len (fun j => v (off + j)) := by
  unfold countOnesRange
  exact sumFin_congr fun i _ => by rw [Nat.zero_add]

private theorem countOnesRange_shiftNet_eq (off len : Nat) (net : List (Nat × Nat)) (v : Nat → Bool) :
    countOnesRange off len (applyCEs (shiftNet off net) v) =
      countOnesRange 0 len (applyCEs net (fun j => v (off + j))) := by
  unfold countOnesRange
  exact sumFin_congr fun i _ => by rw [Nat.zero_add, applyCEs_shiftNet]

/-- **Lemma 5 (`exch_sort.tex`, Section 4):** On `2 * M` wires (`M = 2 ^ k`), there exists a
    standard comparator network of size `≤ 132 * M` reducing left ones in `[0, M)` by at least
    a factor of `16` whenever total ones in `[0, 2 * M)` is at most `M / 5`. -/
theorem exists_block_drainer : ∀ k : Nat,
    let M := 2 ^ k
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * M) ∧
      net.length ≤ 132 * M ∧
      ∀ v : Nat → Bool, 5 * countOnesRange 0 (2 * M) v ≤ M →
        16 * countOnesRange 0 M (applyCEs net v) ≤ countOnesRange 0 M v
  | 0 => by
      refine ⟨[], fun _ h => (by cases h), by decide, fun v hv => ?_⟩
      have hsp : countOnesRange 0 2 v = countOnesRange 0 1 v + countOnesRange (0 + 1) 1 v := countOnesRange_split 0 1 1 v
      have h0 : 5 * countOnesRange 0 2 v ≤ 1 := hv
      change 16 * countOnesRange 0 1 v ≤ countOnesRange 0 1 v; omega
  | 1 => by
      refine ⟨[], fun _ h => (by cases h), by decide, fun v hv => ?_⟩
      have hsp : countOnesRange 0 4 v = countOnesRange 0 2 v + countOnesRange (0 + 2) 2 v := countOnesRange_split 0 2 2 v
      have h0 : 5 * countOnesRange 0 4 v ≤ 2 := hv
      change 16 * countOnesRange 0 2 v ≤ countOnesRange 0 2 v; omega
  | k + 2 => by
    let Q := 2 ^ k
    have hQ : 1 ≤ Q := Nat.pow_pos (by decide)
    have hMQ : 2 ^ (k + 2) = 4 * Q := by rw [Nat.pow_succ, Nat.pow_succ]; dsimp [Q]; omega
    obtain ⟨net1, hv1, hl1, hs1⟩ := exists_opening (M := 4 * Q) (by omega)
    obtain ⟨net2, hv2, hl2, hs2⟩ := exists_peel hQ
    obtain ⟨net3, hv3, hl3, hs3⟩ := exists_right_drain hQ
    obtain ⟨drQ, hvQ, hlQ, hsQ⟩ := exists_block_drainer k
    let drS := shiftNet (3 * Q) drQ
    let net := net1 ++ net2 ++ net3 ++ drS ++ drS
    refine ⟨net, ?_, ?_, ?_⟩
    · intro g hg; simp only [net, List.mem_append] at hg
      rcases hg with (((h | h) | h) | h) | h
      · have := hv1 g h; omega
      · have := hv2 g h; omega
      · have := hv3 g h; omega
      · dsimp only [drS, shiftNet] at h; rw [List.mem_map] at h; rcases h with ⟨g', hg', rfl⟩; have := hvQ g' hg'; dsimp [Q] at *; omega
      · dsimp only [drS, shiftNet] at h; rw [List.mem_map] at h; rcases h with ⟨g', hg', rfl⟩; have := hvQ g' hg'; dsimp [Q] at *; omega
    · simp only [net, List.length_append, hl1, hl2, hl3, drS, shiftNet_length]
      rw [hMQ]; dsimp [Q] at hlQ ⊢; omega
    · intro v hv
      rw [hMQ] at hv ⊢
      let v1 := applyCEs net1 v
      let v2 := applyCEs net2 v1
      let v3 := applyCEs net3 v2
      let v4 := applyCEs drS v3
      let v5 := applyCEs drS v4
      have hnet : applyCEs net v = v5 := by simp only [net, applyCEs_append]; rfl
      rw [hnet]
      have hx_le : countOnesRange 0 (4 * Q) v1 ≤ countOnesRange 0 (4 * Q) v :=
        countOnesRange_applyCEs_prefix_le (fun g hg => by have := hv1 g hg; omega) v
      have hx_40 : 10 * countOnesRange 0 (4 * Q) v1 ≤ Q := by
        have h := hs1 v hv; change 40 * countOnesRange 0 (4 * Q) v1 ≤ 4 * Q at h; omega
      have hcons1 : countOnesRange 0 (8 * Q) v1 = countOnesRange 0 (8 * Q) v :=
        countOnesRange_applyCEs_conserved (fun g hg => by have := hv1 g hg; omega) v
      have hpeel : 17 * countOnesRange 0 (3 * Q) v2 ≤ countOnesRange 0 (4 * Q) v1 := hs2 v1 hx_40
      have hcons2 : countOnesRange 0 (4 * Q) v2 = countOnesRange 0 (4 * Q) v1 :=
        countOnesRange_applyCEs_conserved (fun g hg => by have := hv2 g hg; omega) v1
      have hv2_R : countOnesRange (4 * Q) (4 * Q) v2 = countOnesRange (4 * Q) (4 * Q) v1 :=
        countOnesRange_congr fun i hi => applyCEs_frame net2 v1 _ fun g hg => by have := hv2 g hg; omega
      have hR_le : 5 * countOnesRange (4 * Q) (4 * Q) v2 ≤ 4 * Q := by
        rw [hv2_R]
        have hsp := countOnesRange_split 0 (4 * Q) (4 * Q) v1
        rw [Nat.zero_add, show 4 * Q + 4 * Q = 8 * Q by omega] at hsp
        have hv' : 5 * countOnesRange 0 (8 * Q) v ≤ 4 * Q := by
          rwa [show 2 * (4 * Q) = 8 * Q by omega] at hv
        omega
      have hdrain : 10 * countOnesRange (4 * Q) Q v3 ≤ Q := hs3 v2 hR_le
      have hv3_L : ∀ i, i < 4 * Q → v3 i = v2 i := fun i hi =>
        applyCEs_frame net3 v2 i fun g hg => by have := hv3 g hg; omega
      have hL3_0 : countOnesRange 0 (3 * Q) v3 = countOnesRange 0 (3 * Q) v2 :=
        countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hv3_L i (by omega)
      have hL3_1 : countOnesRange (3 * Q) Q v3 = countOnesRange (3 * Q) Q v2 :=
        countOnesRange_congr fun i hi => hv3_L (3 * Q + i) (by omega)
      have hsp2 := countOnesRange_split 0 (3 * Q) Q v2
      rw [Nat.zero_add, show 3 * Q + Q = 4 * Q by omega] at hsp2
      have hjoint3 : 5 * countOnesRange (3 * Q) (2 * Q) v3 ≤ Q := by
        have hsp := countOnesRange_split (3 * Q) Q Q v3
        rw [show Q + Q = 2 * Q by omega, show 3 * Q + Q = 4 * Q by omega] at hsp; omega
      have hshift_ok : ∀ u : Nat → Bool, 5 * countOnesRange (3 * Q) (2 * Q) u ≤ Q →
          16 * countOnesRange (3 * Q) Q (applyCEs drS u) ≤ countOnesRange (3 * Q) Q u ∧
          countOnesRange (3 * Q) (2 * Q) (applyCEs drS u) = countOnesRange (3 * Q) (2 * Q) u ∧
          countOnesRange 0 (3 * Q) (applyCEs drS u) = countOnesRange 0 (3 * Q) u := by
        intro u hu
        have hc1 := countOnesRange_shiftNet_eq (3 * Q) Q drQ u
        have hc2 := countOnesRange_shift_eq (3 * Q) Q u
        have hc3 := countOnesRange_shift_eq (3 * Q) (2 * Q) u
        refine ⟨by dsimp only [drS]; rw [hc1, hc2]; exact hsQ (fun j => u (3 * Q + j)) (by rwa [← hc3]),
          countOnesRange_applyCEs_conserved (fun g hg => by
            dsimp only [drS, shiftNet] at hg; rw [List.mem_map] at hg
            rcases hg with ⟨g', hg', rfl⟩; have := hvQ g' hg'; dsimp [Q] at *; omega) u,
          countOnesRange_congr fun i hi => applyCEs_frame drS u (0 + i) fun g hg => by
            dsimp only [drS, shiftNet] at hg; rw [List.mem_map] at hg
            rcases hg with ⟨g', hg', rfl⟩; have := hvQ g' hg'; omega⟩
      obtain ⟨hstep1, hcons4, hfr4⟩ := hshift_ok v3 hjoint3
      change 16 * countOnesRange (3 * Q) Q v4 ≤ countOnesRange (3 * Q) Q v3 at hstep1
      change countOnesRange (3 * Q) (2 * Q) v4 = countOnesRange (3 * Q) (2 * Q) v3 at hcons4
      change countOnesRange 0 (3 * Q) v4 = countOnesRange 0 (3 * Q) v3 at hfr4
      obtain ⟨hstep2, _, hfr5⟩ := hshift_ok v4 (by omega)
      change 16 * countOnesRange (3 * Q) Q v5 ≤ countOnesRange (3 * Q) Q v4 at hstep2
      change countOnesRange 0 (3 * Q) v5 = countOnesRange 0 (3 * Q) v4 at hfr5
      have hsp5 := countOnesRange_split 0 (3 * Q) Q v5
      rw [Nat.zero_add, show 3 * Q + Q = 4 * Q by omega] at hsp5
      omega

end ReserveSweepDrain

end
