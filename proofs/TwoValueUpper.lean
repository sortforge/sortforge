module

public import TwoValueTour

/-!
# `TwoValueUpper`: Stage 2 Bottom-Up Kraft Tournament & `vvTree_implies_p2AtMost`

Combines the Stage-1 maximum tournament (`TwoValueTour`) with a bottom-up Kraft
runner-up tournament to prove `vvTree_implies_p2AtMost`.
-/

@[expose] public section

namespace TwoValue

private theorem pow2_le_iff {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ] at h1
  have := Nat.pow_pos (a := 2) (n := b) (by omega); omega

private theorem kraftSum_perm {n : Nat} {xs ys : List (Fin n × Nat)} (h : xs.Perm ys) :
    kraftSum xs = kraftSum ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [kraftSum, ih]
  | swap _ _ _ => simp [kraftSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem pow2_dvd_kraftSum {n e : Nat} : ∀ (xs : List (Fin n × Nat)),
    (∀ p ∈ xs, e ≤ p.2) → 2 ^ e ∣ kraftSum xs
  | [], _ => Nat.dvd_zero _
  | (_, _) :: rest, h =>
    Nat.dvd_add (Nat.pow_dvd_pow 2 (h _ (List.mem_cons_self ..)))
      (pow2_dvd_kraftSum rest (fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem kraft_combine_le {n e1 e2 L : Nat} {rest : List (Fin n × Nat)}
    (_h12 : e1 ≤ e2) (hrest : ∀ p ∈ rest, e2 ≤ p.2)
    (hsum : 2 ^ e1 + 2 ^ e2 + kraftSum rest ≤ 2 ^ L) :
    2 ^ (e2 + 1) + kraftSum rest ≤ 2 ^ L := by
  have hpos1 : 0 < 2 ^ e1 := Nat.pow_pos (by omega)
  have he2L : e2 ≤ L := pow2_le_iff (by omega)
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 he2L
  obtain ⟨r, hr⟩ := Nat.dvd_add (Nat.dvd_refl (2 ^ e2)) (pow2_dvd_kraftSum rest hrest)
  have hlt : 2 ^ e2 * r < 2 ^ e2 * q := by omega
  have hrq : r + 1 ≤ q := by have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hmul := Nat.mul_le_mul_left (2 ^ e2) hrq
  rw [Nat.mul_add, Nat.mul_one, ← hr, ← hq] at hmul
  rw [Nat.pow_succ]; omega

private def extractMin {n : Nat} : (Fin n × Nat) → List (Fin n × Nat) → (Fin n × Nat) × List (Fin n × Nat)
  | cur, [] => (cur, [])
  | cur, x :: xs =>
    if x.2 < cur.2 then
      let (m, rest) := extractMin x xs
      (m, cur :: rest)
    else
      let (m, rest) := extractMin cur xs
      (m, x :: rest)

private theorem extractMin_perm {n : Nat} (cur : Fin n × Nat) (xs : List (Fin n × Nat)) :
    (cur :: xs).Perm ((extractMin cur xs).1 :: (extractMin cur xs).2) := by
  induction xs generalizing cur with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [extractMin]
    by_cases hlt : x.2 < cur.2
    · simp only [hlt, ↓reduceIte]
      exact (List.Perm.cons cur (ih x)).trans (List.Perm.swap _ _ _)
    · simp only [hlt, ↓reduceIte]
      exact (List.Perm.swap x cur xs).trans ((List.Perm.cons x (ih cur)).trans (List.Perm.swap _ _ _))

private theorem extractMin_min {n : Nat} (cur : Fin n × Nat) (xs : List (Fin n × Nat)) :
    ∀ p ∈ (extractMin cur xs).2, (extractMin cur xs).1.2 ≤ p.2 := by
  induction xs generalizing cur with
  | nil => intro _ hm; simp [extractMin] at hm
  | cons x xs ih =>
    intro p hp; simp only [extractMin] at hp ⊢
    by_cases hlt : x.2 < cur.2
    · simp only [hlt, ↓reduceIte] at hp ⊢
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hle : (extractMin x xs).1.2 ≤ x.2 := by
          rcases List.mem_cons.mp ((extractMin_perm x xs).mem_iff.mp (List.mem_cons_self ..)) with h | h
          · rw [← h]; exact Nat.le_refl _
          · exact ih x x h
        omega
      · exact ih x p hp'
    · simp only [hlt, ↓reduceIte] at hp ⊢
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hle : (extractMin cur xs).1.2 ≤ cur.2 := by
          rcases List.mem_cons.mp ((extractMin_perm cur xs).mem_iff.mp (List.mem_cons_self ..)) with h | h
          · rw [← h]; exact Nat.le_refl _
          · exact ih cur cur h
        omega
      · exact ih cur p hp'

private theorem kraftTour_exists {n L : Nat} (wMax : Fin n) :
    ∀ (k : Nat) (active : List (Fin n × Nat)),
      active.length = k → 1 ≤ k →
      (active.map Prod.fst).Nodup → (∀ p ∈ active, p.1 ≠ wMax) → kraftSum active ≤ 2 ^ L →
      ∃ (net2 : Net n) (o2 : Fin n),
        o2 ≠ wMax ∧
        (∀ c ∈ net2, c.lo ≠ c.hi ∧ c.lo ≠ wMax ∧ c.hi ≠ wMax) ∧
        (∀ w e, (w, e) ∈ active → runOne net2 w = o2 ∧ e + cost2 net2 w ≤ L) := by
  intro k; induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro active hlen _ hnd hneW hks
    cases active with
    | nil => simp at hlen
    | cons a rest0 =>
      cases rest0 with
      | nil =>
        have ha_le : a.2 ≤ L := pow2_le_iff (by simpa [kraftSum] using hks)
        refine ⟨[], a.1, hneW a (List.mem_cons_self ..), (fun _ hm => nomatch hm), ?_⟩
        intro w e hm; simp only [List.mem_singleton] at hm; rcases a with ⟨aw, ae⟩; simp only [Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩; simp [runOne, cost2]; exact ha_le
      | cons b rest1 =>
        have hp1 := extractMin_perm a (b :: rest1); have hmin1 := extractMin_min a (b :: rest1)
        let m1 := (extractMin a (b :: rest1)).1; let r1 := (extractMin a (b :: rest1)).2
        have hl1 : r1.length = (b :: rest1).length := by have := hp1.length_eq; simp at this; exact this.symm
        have ⟨hm1_not, hnd1⟩ := List.nodup_cons.mp ((hp1.map Prod.fst).nodup_iff.mp hnd)
        cases hr1 : r1 with
        | nil => simp [hr1] at hl1
        | cons x1 xs1 =>
          have hp1' : (a :: b :: rest1).Perm (m1 :: x1 :: xs1) := hr1 ▸ hp1
          have hmin1' : ∀ p ∈ x1 :: xs1, m1.2 ≤ p.2 := hr1 ▸ hmin1
          have hm1_not' : m1.1 ∉ (x1 :: xs1).map Prod.fst := hr1 ▸ hm1_not
          have hnd1' : ((x1 :: xs1).map Prod.fst).Nodup := hr1 ▸ hnd1
          have hp2 := extractMin_perm x1 xs1; have hmin2 := extractMin_min x1 xs1
          let m2 := (extractMin x1 xs1).1; let r2 := (extractMin x1 xs1).2
          have hl2 : r2.length = xs1.length := by have := hp2.length_eq; simp at this; exact this.symm
          have ⟨hm2_not, hnd2⟩ := List.nodup_cons.mp ((hp2.map Prod.fst).nodup_iff.mp hnd1')
          have hm1_in : m1 ∈ a :: b :: rest1 := hp1'.mem_iff.mpr (List.mem_cons_self ..)
          have hm2_in_r1 : m2 ∈ x1 :: xs1 := hp2.mem_iff.mpr (List.mem_cons_self ..)
          have hm2_in : m2 ∈ a :: b :: rest1 := hp1'.mem_iff.mpr (List.mem_cons_of_mem _ hm2_in_r1)
          have h12 : m1.2 ≤ m2.2 := hmin1' m2 hm2_in_r1
          have hm1_ne_m2 : m1.1 ≠ m2.1 := fun eq => hm1_not' (eq ▸ List.mem_map_of_mem hm2_in_r1)
          have hks1 : kraftSum (a :: b :: rest1) = 2 ^ m1.2 + kraftSum (x1 :: xs1) := by simpa [kraftSum] using kraftSum_perm hp1'
          have hks2 : kraftSum (x1 :: xs1) = 2 ^ m2.2 + kraftSum r2 := by simpa [kraftSum] using kraftSum_perm hp2
          have hks_new : kraftSum ((m2.1, m2.2 + 1) :: r2) ≤ 2 ^ L := kraft_combine_le h12 hmin2 (by omega)
          have hnd_new : (((m2.1, m2.2 + 1) :: r2).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hm2_not, hnd2⟩
          have hneW_new : ∀ p ∈ (m2.1, m2.2 + 1) :: r2, p.1 ≠ wMax := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hneW m2 hm2_in
            · exact hneW p (hp1'.mem_iff.mpr (List.mem_cons_of_mem _ (hp2.mem_iff.mpr (List.mem_cons_of_mem _ hp'))))
          let gate : CE n := ⟨m1.1, m2.1⟩
          rcases ih ((m2.1, m2.2 + 1) :: r2) (by rw [hr1] at hl1; simp at hlen hl1 hl2 ⊢; omega) (by rw [hr1] at hl1; simp at hlen hl1 hl2 ⊢; omega)
            hnd_new hneW_new hks_new with ⟨net2', o2, ho2, hg2', hrun2'⟩
          refine ⟨gate :: net2', o2, ho2, ?_, ?_⟩
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨hm1_ne_m2, hneW m1 hm1_in, hneW m2 hm2_in⟩
            · exact hg2' c hc'
          · intro w e hm
            rcases List.mem_cons.mp (hp1'.mem_iff.mp hm) with h_m1 | h_r1
            · rw [show w = m1.1 from congrArg Prod.fst h_m1, show e = m1.2 from congrArg Prod.snd h_m1]
              have ⟨hr, hc⟩ := hrun2' m2.1 (m2.2 + 1) (List.mem_cons_self ..); simp [runOne, cost2, stepOne, touched2, gate, hr]; omega
            · rcases List.mem_cons.mp (hp2.mem_iff.mp h_r1) with h_m2 | h_r2
              · rw [show w = m2.1 from congrArg Prod.fst h_m2, show e = m2.2 from congrArg Prod.snd h_m2]
                have ⟨hr, hc⟩ := hrun2' m2.1 (m2.2 + 1) (List.mem_cons_self ..); simp [runOne, cost2, stepOne, touched2, gate, Ne.symm hm1_ne_m2, hr]; omega
              · have hne1 : w ≠ m1.1 := fun eq => hm1_not' (eq ▸ List.mem_map_of_mem (hp2.mem_iff.mpr (List.mem_cons_of_mem _ h_r2)))
                have hne2 : w ≠ m2.1 := fun eq => hm2_not (eq ▸ List.mem_map_of_mem h_r2)
                have ⟨hr, hc⟩ := hrun2' w e (List.mem_cons_of_mem _ h_r2); simp [runOne, cost2, stepOne, touched2, gate, hne1, hne2, hr]; exact hc

/-- **Van Voorhis Kraft Upper Bound:** Any full binary tree `B` with `n ≥ 2` leaves and
    `B.vvSum ≤ 2 ^ L` yields a comparator network certifying `P2AtMost n L`. -/
theorem vvTree_implies_p2AtMost {n L : Nat} (hn : 2 ≤ n) (B : BTree)
    (hBl : B.leaves = n) (hsum : B.vvSum ≤ 2 ^ L) :
    P2AtMost n L := by
  have hvv_pos : 0 < B.vvSum := by
    cases B with
    | leaf => simp [BTree.leaves] at hBl; omega
    | node l r => simp only [BTree.vvSum]; have := Nat.pow_pos (a := 2) (n := l.height + r.height) (by omega); omega
  rcases maxTour_exists B (n := n) (off := 0) (by omega) with ⟨net1, los, hg1, hnd1, hlos1, hks1, hone1, hpair1⟩
  have hlos_pos : 1 ≤ los.length := by
    cases los with | nil => simp [kraftSum] at hks1; omega | cons _ _ => simp
  let wMax : Fin n := ⟨n - 1, by omega⟩
  have hneW : ∀ p ∈ los, p.1 ≠ wMax := fun p hp eq => by
    have := (hlos1 p hp).2; rw [eq] at this; dsimp [wMax] at this; omega
  rcases kraftTour_exists (L := L) wMax los.length los rfl hlos_pos hnd1 hneW (by omega) with ⟨net2, o2, ho2, hg2, hrun2⟩
  have hneq1 : ∀ c ∈ net1, c.lo ≠ c.hi := fun c hc e => by have := hg1 c hc; rw [e] at this; omega
  have hneq12 : ∀ c ∈ net1 ++ net2, c.lo ≠ c.hi := fun c hc => by
    rcases List.mem_append.mp hc with h1 | h2; exact hneq1 c h1; exact (hg2 c h2).1
  have hnotW : ∀ c ∈ net2, wMax ≠ c.lo ∧ wMax ≠ c.hi := fun c hc =>
    ⟨Ne.symm (hg2 c hc).2.1, Ne.symm (hg2 c hc).2.2⟩
  refine ⟨net1 ++ net2, wMax, o2, hneq12, Ne.symm ho2, ?_, ?_⟩
  · intro x y hxy
    have ⟨happly, _, _⟩ := applyNetNat_probe2 (net1 ++ net2) hneq12 hxy
    have h1_1 : runOne net1 x = wMax := Fin.ext (by have := (hone1 x (Nat.zero_le _) (by omega)).1; dsimp [wMax]; omega)
    have ⟨e, he_in, _⟩ := hpair1 x y hxy (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
    have ⟨_, _, hr1_1⟩ := applyNetNat_probe2 net1 hneq1 hxy
    have h2_pair := runPair_untouched_p net2 (q := (runPair net1 x y).2) hnotW
    have h2_w := hrun2 _ e he_in
    have hpair_all : runPair (net1 ++ net2) x y = (wMax, o2) := by
      rw [runPair_append, hr1_1, h1_1, h2_pair.1, h2_w.1]
    rw [happly, hpair_all]; unfold probe2; simp [ho2]
  · intro x y hxy
    rw [touchedCount_probe2_eq (net1 ++ net2) hneq12 hxy, cost2_append, cost1Away_append]
    have h1_1 : runOne net1 x = wMax := Fin.ext (by have := (hone1 x (Nat.zero_le _) (by omega)).1; dsimp [wMax]; omega)
    have ⟨_, _, hr1_1⟩ := applyNetNat_probe2 net1 hneq1 hxy
    have ⟨e, he_in, hcost1⟩ := hpair1 x y hxy (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
    have h2_max := runOne_untouched net2 hnotW
    have h2_pair := runPair_untouched_p net2 (q := (runPair net1 x y).2) hnotW
    have h2_w := hrun2 _ e he_in
    rw [h1_1, h2_max.2, hr1_1, h1_1, h2_pair.2]; omega

end TwoValue
