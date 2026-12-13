module

/-
  LeafSorters.lean — Kernel-verified leaf sorting networks `S8` (19 gates) and
  `S32` (185 gates), plus reusable SWAR encoding helpers (`encodeBits`, `testBit_packList`).
-/

public import BitSim
public import CornerLiftSpliceBits
public import TerminalCapsLeavesCert
public import YoungCornerSort

@[expose] public section

namespace LeafSorters

open BitSim TerminalCapsLeavesCert YoungCornerSort

theorem testBit_runMask (n i : Nat) : Nat.testBit (runMask n) i = decide (i < n) := by
  unfold runMask; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem or_eq_add_of_disjoint (a b : Nat) (h : ∀ k, (a.testBit k && b.testBit k) = false) :
    (a ||| b) = a + b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, CornerLift.testBit_add_of_disjoint a b h k]

/-- Encode the first `n` bits of `v : Nat → Bool` into a `Nat < 2^n`. -/
def encodeBits (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => encodeBits v n ||| (if v n then 1 <<< n else 0)

theorem encodeBits_lt (v : Nat → Bool) : ∀ n, encodeBits v n < 2 ^ n
  | 0 => by simp [encodeBits]
  | n + 1 => by
    have ih := encodeBits_lt v n
    simp only [encodeBits, Nat.pow_succ, Nat.shiftLeft_eq, Nat.one_mul]
    split
    · have hdisj : (encodeBits v n ||| 2 ^ n) = encodeBits v n + 2 ^ n :=
        or_eq_add_of_disjoint _ _ fun k => by
          rw [Nat.testBit_two_pow]; by_cases hk : n = k
          · subst hk; simp [Nat.testBit_lt_two_pow ih]
          · simp [hk]
      omega
    · simp only [Nat.or_zero]; omega

theorem testBit_encodeBits (v : Nat → Bool) : ∀ n w, w < n → Nat.testBit (encodeBits v n) w = v w
  | 0, _, hw => by omega
  | n + 1, w, hw => by
    simp only [encodeBits, Nat.testBit_or]
    by_cases hwn : w = n
    · subst hwn
      rw [Nat.testBit_lt_two_pow (encodeBits_lt v w), Bool.false_or]
      cases hv : v w <;> simp [Nat.testBit_shiftLeft]
    · rw [testBit_encodeBits v n w (by omega)]
      cases v n <;> simp [Nat.testBit_shiftLeft, show ¬ (n ≤ w) by omega]

theorem testBit_initMaskPow2 : ∀ n w m, w < n → m < 2 ^ n →
    Nat.testBit (initMaskPow2 n w) m = Nat.testBit m w := by
  intro n; induction n with
  | zero => intro _ _ hw; omega
  | succ k ih =>
    intro w m hw hm
    simp only [initMaskPow2]
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow]
    by_cases hwk : w = k
    · subst hwk
      simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_shiftLeft, testBit_runMask]
      have h2 : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
      by_cases hmk : 2 ^ w ≤ m
      · have hbit : Nat.testBit m w = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; have : m / 2 ^ w = 1 := by
            have h1 := Nat.div_le_div_right (c := 2 ^ w) hmk
            rw [Nat.div_self (Nat.pow_pos (by omega))] at h1
            have h2' : m / 2 ^ w < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hm)
            omega
          simp [this]
        simp [hmk, show m - 2 ^ w < 2 ^ w by omega, hbit]
      · have hbit : Nat.testBit m w = false := Nat.testBit_lt_two_pow (by omega)
        simp [hmk, hbit]
    · simp only [beq_false_of_ne hwk, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hhi : ∀ j, 2 ^ k ≤ j → Nat.testBit (initMaskPow2 k w) j = false := by
        have hlt : ∀ n' w', initMaskPow2 n' w' < 2 ^ (2 ^ n') := by
          intro n'; induction n' with
          | zero => intro _; simp [initMaskPow2]
          | succ r ihr =>
            intro w'; simp only [initMaskPow2]
            have h2r : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, Nat.one_mul]
            rw [h2r]; split
            · rw [runMask, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
                  show 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]]
              have hpos : 0 < 2 ^ (2 ^ r) := Nat.pow_pos (by omega)
              exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
            · have hm' := ihr w'
              have hdisj : initMaskPow2 r w' ||| (initMaskPow2 r w' <<< 2 ^ r) =
                  initMaskPow2 r w' + initMaskPow2 r w' * 2 ^ (2 ^ r) := by
                rw [Nat.shiftLeft_eq]; exact or_eq_add_of_disjoint _ _ fun b => by
                  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
                  by_cases hb : 2 ^ r ≤ b
                  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm' (Nat.pow_le_pow_right (by omega) hb))]; rfl
                  · simp [hb]
              rw [hdisj, show 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]]
              have h2 := Nat.mul_le_mul_right (2 ^ (2 ^ r)) hm'
              rw [Nat.succ_mul] at h2; omega
        intro j hj; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt k w) (Nat.pow_le_pow_right (by omega) hj))
      by_cases hmk : 2 ^ k ≤ m
      · rw [hhi m hmk, Bool.false_or, decide_eq_true hmk, Bool.true_and, ih w (m - 2 ^ k) (by omega) (by rw [Nat.pow_succ] at hm; omega)]
        have : m = (m - 2 ^ k) + 2 ^ k := by omega
        conv => rhs; rw [this]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (m - 2 ^ k + 2 ^ k) / 2 ^ w = (m - 2 ^ k) / 2 ^ w + 2 ^ (k - w) := by
          have : 2 ^ k = 2 ^ (k - w) * 2 ^ w := by rw [← Nat.pow_add, show k - w + w = k by omega]
          rw [this, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
        rw [hdiv, show 2 ^ (k - w) = 2 * 2 ^ (k - w - 1) by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega]
        rw [Nat.add_mul_mod_self_left]
      · simp [hmk, ih w m (by omega) (by omega)]

theorem testBit_packList (W : Nat) (xs : List Nat) (w i : Nat) (hw : w < W) (hi : i < xs.length) :
    Nat.testBit ((packList W xs).getD w 0) i = Nat.testBit (xs[i]'hi) w := by
  unfold packList; simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw, Option.map_some, Option.getD_some]
  have hfold : ∀ (ys : List Nat) (acc idx : Nat),
      (∀ k, idx ≤ k → Nat.testBit acc k = false) →
      (ys.foldl (fun (p : Nat × Nat) x => (if Nat.testBit x w then p.1 ||| (1 <<< p.2) else p.1, p.2 + 1)) (acc, idx)).2 = idx + ys.length ∧
      (∀ k, k < idx → Nat.testBit (ys.foldl (fun (p : Nat × Nat) x => (if Nat.testBit x w then p.1 ||| (1 <<< p.2) else p.1, p.2 + 1)) (acc, idx)).1 k = Nat.testBit acc k) ∧
      (∀ k, idx + ys.length ≤ k → Nat.testBit (ys.foldl (fun (p : Nat × Nat) x => (if Nat.testBit x w then p.1 ||| (1 <<< p.2) else p.1, p.2 + 1)) (acc, idx)).1 k = false) ∧
      (∀ j (hj : j < ys.length), Nat.testBit (ys.foldl (fun (p : Nat × Nat) x => (if Nat.testBit x w then p.1 ||| (1 <<< p.2) else p.1, p.2 + 1)) (acc, idx)).1 (idx + j) = Nat.testBit (ys[j]'hj) w) := by
    intro ys; induction ys with
    | nil => intro acc idx hhi; exact ⟨by simp, fun _ _ => rfl, fun k hk => hhi k (by simpa using hk), fun _ hj => by simp at hj⟩
    | cons y ys' ih =>
      intro acc idx hhi; simp only [List.foldl_cons, List.length_cons]
      have hhi' : ∀ k, idx + 1 ≤ k → Nat.testBit (if Nat.testBit y w then acc ||| (1 <<< idx) else acc) k = false := fun k hk => by
        split
        · rw [Nat.testBit_or, hhi k (by omega), Nat.testBit_shiftLeft,
              show Nat.testBit 1 (k - idx) = decide (0 = k - idx) from @Nat.testBit_two_pow 0 (k - idx)]
          simp [show 0 ≠ k - idx by omega]
        · exact hhi k (by omega)
      have hrec := ih (if Nat.testBit y w then acc ||| (1 <<< idx) else acc) (idx + 1) hhi'
      refine ⟨by omega, fun k hk => ?_, fun k hk => hrec.2.2.1 k (by omega), fun j hj => ?_⟩
      · rw [hrec.2.1 k (by omega)]; split
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp [show ¬ (idx ≤ k) by omega]
        · rfl
      · cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]; rw [hrec.2.1 idx (by omega)]
          cases hy : Nat.testBit y w
          · simp [hhi idx (Nat.le_refl idx)]
          · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        | succ j' =>
          have h := hrec.2.2.2 j' (by omega)
          rwa [show idx + 1 + j' = idx + (j' + 1) by omega] at h
  simpa using (hfold xs 0 0 (fun _ _ => Nat.zero_testBit _)).2.2.2 i hi

/-! ### 1. `S8` (19 gates) -/

theorem s8_sorts : IsSortingNet 8 s8Gates ∧ s8Gates.length = 19 := by
  have hwf : ∀ g ∈ s8Gates, g.1 < g.2 ∧ g.2 < 8 := fun g hg => of_decide_eq_true (List.all_eq_true.mp s8_valid g hg)
  refine ⟨⟨hwf, fun v => ?_⟩, s8_length⟩
  let m := encodeBits v 8
  have hm : m < 256 := encodeBits_lt v 8
  have hinit : ∀ w, w < 2 ^ 3 → Nat.testBit (Tree.get 3 (buildTree (initMaskPow2 8) 3 0) w) m = v w := fun w hw => by
    rw [buildTree_get _ 3 0 w hw, Nat.zero_add, testBit_initMaskPow2 8 w m hw hm, testBit_encodeBits v 8 w hw]
  have hev := testBit_applyGatesT 3 s8Gates hwf _ (buildTree_full _ 3 0) v m hinit
  have hst := isSorted_of_checkSortedT 3 8 _ m s8_cert
  intro i j hij hj hi; rw [← hev j hj]; rw [← hev i (by omega)] at hi; exact hst i j hij hj hi

/-! ### 2. `S32` (185 gates = 46 + 46 + 93) -/

def s32Net : List (Nat × Nat) :=
  mapCopies 2 (fun c i => 16 * c + i) s32HalfGates ++ s32SufGates

theorem s32_sorts : IsSortingNet 32 s32Net ∧ s32Net.length = 185 := by
  have hwfH : ∀ g ∈ s32HalfGates, g.1 < g.2 ∧ g.2 < 16 := fun g hg => of_decide_eq_true (List.all_eq_true.mp s32_valid.1 g hg)
  have hwfS : ∀ g ∈ s32SufGates, g.1 < g.2 ∧ g.2 < 32 := fun g hg => of_decide_eq_true (List.all_eq_true.mp s32_valid.2.1 g hg)
  have hlen : s32Net.length = 185 := by
    unfold s32Net mapCopies relabelNet; simp [List.range_succ, s32_valid.2.2.1, s32_valid.2.2.2]
  refine ⟨⟨fun g hg => ?_, fun v => ?_⟩, hlen⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · unfold mapCopies relabelNet at h1; rcases List.mem_flatMap.mp h1 with ⟨c, hc, hmem⟩
      rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
      have hc' := List.mem_range.mp hc; have he' := hwfH e he; dsimp only; exact ⟨by omega, by omega⟩
    · exact hwfS g h2
  · unfold s32Net; rw [YoungCornerSort.applyCEs_append]
    have hhalf_img : ∀ u : Nat → Bool, ∃ x ∈ s32Imgs, ∀ w, w < 16 → YoungCornerSort.applyCEs s32HalfGates u w = Nat.testBit x w := by
      intro u; let m := encodeBits u 16
      have hm : m < 2 ^ 16 := encodeBits_lt u 16
      have hinit : ∀ w, w < 2 ^ 4 → Nat.testBit (Tree.get 4 (buildTree (initMaskPow2 16) 4 0) w) m = u w := fun w hw => by
        rw [buildTree_get _ 4 0 w hw, Nat.zero_add, testBit_initMaskPow2 16 w m hw hm, testBit_encodeBits u 16 w hw]
      have hev := testBit_applyGatesT 4 s32HalfGates hwfH _ (buildTree_full _ 4 0) u m hinit
      have hmem := mem_of_checkInSetT 4 16 65536 s32Imgs _ m hm s32_half_cert
      rcases hmem with ⟨x, hx, hxeq⟩; exact ⟨x, hx, fun w hw => by rw [← hev w hw, hxeq w hw]⟩
    rcases hhalf_img (fun i => v i) with ⟨x0, hx0, heq0⟩
    rcases hhalf_img (fun i => v (16 + i)) with ⟨x1, hx1, heq1⟩
    have hmc := (applyCEs_mapCopies 2 16 (fun c i => 16 * c + i)
      (fun c1 i1 c2 i2 h1 hi1 h2 hi2 heq => ⟨by omega, by omega⟩)
      s32HalfGates (fun g hg => ⟨Nat.lt_trans (hwfH g hg).1 (hwfH g hg).2, (hwfH g hg).2⟩) v).1
    let pairs := s32Imgs.flatMap fun u => s32Imgs.map fun w => u ||| (w <<< 16)
    have hpair_mem : (x0 ||| (x1 <<< 16)) ∈ pairs :=
      List.mem_flatMap.mpr ⟨x0, hx0, List.mem_map.mpr ⟨x1, hx1, rfl⟩⟩
    rcases List.getElem_of_mem hpair_mem with ⟨idx, hidx, hidxEq⟩
    have hcert := s32_suf_cert; unfold checkS32Suf at hcert
    have hinit : ∀ w, w < 2 ^ 5 →
        Nat.testBit (Tree.get 5 (buildTree (fun w => (packList 32 pairs).getD w 0) 5 0) w) idx =
        YoungCornerSort.applyCEs (mapCopies 2 (fun c i => 16 * c + i) s32HalfGates) v w := fun w hw => by
      rw [buildTree_get _ 5 0 w hw, Nat.zero_add, testBit_packList 32 pairs w idx hw hidx, hidxEq, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h16 : w < 16
      · have h := hmc 0 w (by omega) h16; simp only [Nat.mul_zero, Nat.zero_add] at h
        rw [h, heq0 w h16]; simp [show ¬ (16 ≤ w) by omega]
      · have h := hmc 1 (w - 16) (by omega) (by omega); simp only [Nat.mul_one, show 16 + (w - 16) = w by omega] at h
        rw [h, heq1 (w - 16) (by omega)]
        have hx0_lt : x0 < 2 ^ 16 := by
          have hall : s32Imgs.all (fun x => decide (x < 65536)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp hall x0 hx0)
        have hhi0 : Nat.testBit x0 w = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx0_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hhi0, show 16 ≤ w by omega]
    have hev := testBit_applyGatesT 5 s32SufGates hwfS _ (buildTree_full _ 5 0) _ idx hinit
    have hst := isSorted_of_checkSortedT 5 32 _ idx hcert
    intro i j hij hj hi; rw [← hev j hj]; rw [← hev i (by omega)] at hi; exact hst i j hij hj hi

end LeafSorters
