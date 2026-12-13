module

/-
  TerminalCapsRectPack.lean — Bitwise soundness for `rect2InitFn`, `rect4InitFn`,
  `packQuadsValid2`, `packQuadsValid4`, `chunkList`, `quads2Lit`, `quads4Lit`,
  and `row0InitWord`.
-/

public import BinaryMerge
public import CornerLiftCore
public import GridSort
public import NetAlgebra
public import PeriodicMerge
public import TerminalCapsCert
public import TerminalCapsRectBase
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsRect

open BinaryMerge CornerLift GridSort NetAlgebra PeriodicMerge TerminalCapsCert YoungCornerSort

/-! ### 1. Tuple Vector Definitions -/

def tuple2Vec (A B C D z1 w : Nat) : Bool :=
  if w % 2 = 0 then
    let a := w / 2; let r := a / 4; let q := a % 4
    decide ((if q = 0 then A else if q = 1 then B else if q = 2 then C else D) ≤ r)
  else decide (z1 ≤ w / 2)

def tuple4Vec (A B C D z1 z2 z3 w : Nat) : Bool :=
  let c := w % 4; let r := w / 4
  if c = 0 then
    let rq := r / 4; let q := r % 4
    decide ((if q = 0 then A else if q = 1 then B else if q = 2 then C else D) ≤ rq)
  else if c = 1 then decide (z1 ≤ r)
  else if c = 2 then decide (z2 ≤ r)
  else decide (z3 ≤ r)

/-! ### 2. Bitwise Soundness of `repBlk`, `z*Mask4096`, `validZ3Mask`, `packQuads*` -/

private theorem testBit_two_pow_sub_one_shl (n k : Nat) :
    Nat.testBit ((1 <<< n) - 1) k = decide (k < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem testBit_lt_of_lt_pow2 (m blk i : Nat) (hm : m < 2 ^ blk) (hi : blk ≤ i) :
    Nat.testBit m i = false := by
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hi))

theorem testBit_repBlk (blk : Nat) :
    ∀ n m q r, m < 2 ^ blk → q < n → r < blk →
      Nat.testBit (repBlk blk n m) (q * blk + r) = Nat.testBit m r := by
  intro n; induction n with
  | zero => intro _ _ _ _ hq; omega
  | succ k ih =>
    intro m q r hm hq hr
    simp only [repBlk, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      have hge : ¬ (blk ≤ r) := by omega
      simp [hge]
    | succ q' =>
      have hge : blk ≤ (q' + 1) * blk + r := by rw [Nat.succ_mul]; omega
      have hsub : (q' + 1) * blk + r - blk = q' * blk + r := by rw [Nat.succ_mul]; omega
      rw [testBit_lt_of_lt_pow2 m blk ((q' + 1) * blk + r) hm hge, Bool.false_or,
          decide_eq_true hge, Bool.true_and, hsub]
      exact ih m q' r hm (by omega) hr

theorem testBit_packQuadsMask (blk : Nat) (pred : Nat × Nat × Nat × Nat → Bool) :
    ∀ qs : List (Nat × Nat × Nat × Nat), ∀ q r (hq : q < qs.length), r < blk →
      Nat.testBit (packQuadsMask blk pred qs) (q * blk + r) = pred (qs[q]'hq) := by
  intro qs; induction qs with
  | nil => intro _ _ h; cases h
  | cons hd rest ih =>
    intro q r hq hr
    simp only [packQuadsMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have hge : ¬ (blk ≤ r) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      cases hp : pred hd
      · simp
      · simp [testBit_two_pow_sub_one_shl, hr]
    | succ q' =>
      have hge : blk ≤ (q' + 1) * blk + r := by rw [Nat.succ_mul]; omega
      have hsub : (q' + 1) * blk + r - blk = q' * blk + r := by rw [Nat.succ_mul]; omega
      have hlt : (if pred hd = true then (1 <<< blk) - 1 else 0) < 2 ^ blk := by
        split
        · rw [Nat.shiftLeft_eq, Nat.one_mul]; have := Nat.pow_pos (a := 2) (n := blk) (by omega); omega
        · exact Nat.pow_pos (by omega)
      rw [testBit_lt_of_lt_pow2 _ blk _ hlt hge, Bool.false_or, decide_eq_true hge, Bool.true_and, hsub]
      simp only [List.getElem_cons_succ]
      exact ih q' r (by simp at hq; omega) hr

private theorem testBit_dup (k x j : Nat) (hx : x < 2 ^ k) (hj : j < 2 * k) :
    Nat.testBit (x ||| (x <<< k)) j = Nat.testBit x (j % k) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : j < k
  · simp [show ¬ (k ≤ j) by omega, Nat.mod_eq_of_lt hlt]
  · have hge : k ≤ j := by omega
    rw [testBit_lt_of_lt_pow2 x k j hx hge, Bool.false_or, decide_eq_true hge, Bool.true_and]
    have hmod : j % k = j - k := by
      calc j % k = ((j - k) + k * 1) % k := by congr 1; omega
        _ = (j - k) % k := Nat.add_mul_mod_self_left _ _ _
        _ = j - k := Nat.mod_eq_of_lt (by omega)
    rw [hmod]

private theorem lt_dup (k x : Nat) (hx : x < 2 ^ k) : (x ||| (x <<< k)) < 2 ^ (2 * k) := by
  have h1 : x <<< k < 2 ^ (2 * k) := by
    rw [Nat.shiftLeft_eq, show 2 ^ (2 * k) = 2 ^ k * 2 ^ k by rw [← Nat.pow_add, show k + k = 2 * k by omega]]
    exact Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by omega))
  exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))) h1

private theorem testBit_rep16_4096 (m i : Nat) (hm : m < 2 ^ 256) (hi : i < 4096) :
    Nat.testBit (rep16_4096 m) i = Nat.testBit m (i % 256) := by
  unfold rep16_4096
  have h1 := lt_dup 256 m hm; have h2 := lt_dup 512 _ h1; have h3 := lt_dup 1024 _ h2
  rw [testBit_dup 2048 _ i h3 hi, testBit_dup 1024 _ _ h2 (Nat.mod_lt i (by omega)),
      testBit_dup 512 _ _ h1 (Nat.mod_lt _ (by omega)), testBit_dup 256 m _ hm (Nat.mod_lt _ (by omega))]
  congr 1; omega

private theorem testBit_rep256 (m i : Nat) (hm : m < 2 ^ 16) (hi : i < 4096) :
    Nat.testBit (rep256 m) i = Nat.testBit m (i % 16) := by
  unfold rep256
  have h1 := lt_dup 16 m hm; have h2 := lt_dup 32 _ h1; have h3 := lt_dup 64 _ h2
  have h4 := lt_dup 128 _ h3; have h5 := lt_dup 256 _ h4; have h6 := lt_dup 512 _ h5; have h7 := lt_dup 1024 _ h6
  rw [testBit_dup 2048 _ i h7 hi, testBit_dup 1024 _ _ h6 (Nat.mod_lt _ (by omega)),
      testBit_dup 512 _ _ h5 (Nat.mod_lt _ (by omega)), testBit_dup 256 _ _ h4 (Nat.mod_lt _ (by omega)),
      testBit_dup 128 _ _ h3 (Nat.mod_lt _ (by omega)), testBit_dup 64 _ _ h2 (Nat.mod_lt _ (by omega)),
      testBit_dup 32 _ _ h1 (Nat.mod_lt _ (by omega)), testBit_dup 16 m _ hm (Nat.mod_lt _ (by omega))]
  congr 1; omega

theorem testBit_z123Mask4096 (r z1 z2 z3 : Nat) (h1 : z1 < 16) (h2 : z2 < 16) (h3 : z3 < 16) :
    let idx := z1 + 16 * z2 + 256 * z3
    Nat.testBit (z1Mask4096 r) idx = decide (z1 ≤ r) ∧
    Nat.testBit (z2Mask4096 r) idx = decide (z2 ≤ r) ∧
    Nat.testBit (z3Mask4096 r) idx = decide (z3 ≤ r) ∧
    z1Mask4096 r < 2 ^ 4096 ∧ z2Mask4096 r < 2 ^ 4096 ∧ z3Mask4096 r < 2 ^ 4096 := by
  have hidx : z1 + 16 * z2 + 256 * z3 < 4096 := by omega
  have hlt_rep256 : ∀ m, m < 2 ^ 16 → rep256 m < 2 ^ 4096 := fun m hm => by
    unfold rep256; exact lt_dup 2048 _ (lt_dup 1024 _ (lt_dup 512 _ (lt_dup 256 _ (lt_dup 128 _ (lt_dup 64 _ (lt_dup 32 _ (lt_dup 16 m hm)))))))
  have hlt_rep16 : ∀ m, m < 2 ^ 256 → rep16_4096 m < 2 ^ 4096 := fun m hm => by
    unfold rep16_4096; exact lt_dup 2048 _ (lt_dup 1024 _ (lt_dup 512 _ (lt_dup 256 m hm)))
  have hpow_sub : ∀ a b, a ≤ b → (1 <<< a) - 1 < 2 ^ b := fun a b hab => by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_le_pow_right (by omega) hab)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold z1Mask4096; by_cases hr : 15 ≤ r
    · simp only [hr, ↓reduceIte, testBit_two_pow_sub_one_shl]; exact decide_eq_decide.mpr (by omega)
    · simp only [hr, ↓reduceIte]; rw [testBit_rep256 _ _ (hpow_sub (r + 1) 16 (by omega)) hidx, testBit_two_pow_sub_one_shl]
      exact decide_eq_decide.mpr (by omega)
  · unfold z2Mask4096; by_cases hr : 15 ≤ r
    · simp only [hr, ↓reduceIte, testBit_two_pow_sub_one_shl]; exact decide_eq_decide.mpr (by omega)
    · simp only [hr, ↓reduceIte]; rw [testBit_rep16_4096 _ _ (hpow_sub (16 * (r + 1)) 256 (by omega)) hidx, testBit_two_pow_sub_one_shl]
      exact decide_eq_decide.mpr (by omega)
  · unfold z3Mask4096; by_cases hr : 15 ≤ r
    · simp only [hr, ↓reduceIte, testBit_two_pow_sub_one_shl]; exact decide_eq_decide.mpr (by omega)
    · simp only [hr, ↓reduceIte, testBit_two_pow_sub_one_shl]; exact decide_eq_decide.mpr (by omega)
  · unfold z1Mask4096; split; exact hpow_sub 4096 4096 (Nat.le_refl _); exact hlt_rep256 _ (hpow_sub (r + 1) 16 (by omega))
  · unfold z2Mask4096; split; exact hpow_sub 4096 4096 (Nat.le_refl _); exact hlt_rep16 _ (hpow_sub (16 * (r + 1)) 256 (by omega))
  · unfold z3Mask4096; split; exact hpow_sub 4096 4096 (Nat.le_refl _); exact hpow_sub (256 * (r + 1)) 4096 (by omega)

private theorem mZ2LeZ1_mZ3LeZ2_cert :
    (List.range 16).all (fun z3 => (List.range 16).all (fun z2 => (List.range 16).all (fun z1 =>
      Nat.testBit mZ2LeZ1 (z1 + 16 * z2 + 256 * z3) == decide (z2 ≤ z1) &&
      Nat.testBit mZ3LeZ2 (z1 + 16 * z2 + 256 * z3) == decide (z3 ≤ z2)))) = true := by
  decide +kernel

theorem testBit_validZ3Mask (z0 lo z1 z2 z3 : Nat) (h1 : z1 < 16) (h2 : z2 < 16) (h3 : z3 < 16)
    (hle1 : z1 ≤ z0) (hle2 : z2 ≤ z1) (hle3 : z3 ≤ z2) (hlo : lo ≤ z3) :
    Nat.testBit (validZ3Mask z0 lo) (z1 + 16 * z2 + 256 * z3) = true ∧ validZ3Mask z0 lo < 2 ^ 4096 := by
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp mZ2LeZ1_mZ3LeZ2_cert
    z3 (List.mem_range.mpr h3)) z2 (List.mem_range.mpr h2)) z1 (List.mem_range.mpr h1)
  have hm21 : Nat.testBit mZ2LeZ1 (z1 + 16 * z2 + 256 * z3) = true := by
    have := (Bool.and_eq_true _ _).mp hcert |>.1; rw [beq_iff_eq] at this; rw [this]; exact decide_eq_true hle2
  have hm32 : Nat.testBit mZ3LeZ2 (z1 + 16 * z2 + 256 * z3) = true := by
    have := (Bool.and_eq_true _ _).mp hcert |>.2; rw [beq_iff_eq] at this; rw [this]; exact decide_eq_true hle3
  have hz1m := testBit_z123Mask4096 z0 z1 z2 z3 h1 h2 h3
  have hbase_lt : (mZ3LeZ2 &&& mZ2LeZ1 &&& z1Mask4096 z0) < 2 ^ 4096 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hz1m.2.2.2.1
  unfold validZ3Mask
  by_cases h0 : lo = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.testBit_and, hm32, hm21, hz1m.1, decide_eq_true hle1]
    exact ⟨rfl, hbase_lt⟩
  · simp only [beq_iff_eq, h0, ↓reduceIte, Nat.testBit_and, Nat.testBit_xor, hm32, hm21, hz1m.1,
      decide_eq_true hle1, testBit_two_pow_sub_one_shl]
    have hz3m := testBit_z123Mask4096 (lo - 1) z1 z2 z3 h1 h2 h3
    rw [decide_eq_true (show z1 + 16 * z2 + 256 * z3 < 4096 by omega), hz3m.2.2.1, decide_eq_false (by omega)]
    exact ⟨rfl, Nat.lt_of_le_of_lt Nat.and_le_left hbase_lt⟩

theorem testBit_packQuadsValid2 :
    ∀ qs : List (Nat × Nat × Nat × Nat), ∀ q z1 (hq : q < qs.length), z1 < 16 →
      max ((qs[q]'hq).2.1 + (qs[q]'hq).2.2.2) ((qs[q]'hq).1 + (qs[q]'hq).2.1 + (qs[q]'hq).2.2.1 + (qs[q]'hq).2.2.2 - 16) ≤ z1 →
      z1 ≤ min ((qs[q]'hq).1 + (qs[q]'hq).2.1 + (qs[q]'hq).2.2.1 + (qs[q]'hq).2.2.2)
               (16 - ((qs[q]'hq).1 + (qs[q]'hq).2.1 + (qs[q]'hq).2.2.1 + (qs[q]'hq).2.2.2)) →
      Nat.testBit (packQuadsValid2 qs) (q * 16 + z1) = true := by
  intro qs; induction qs with
  | nil => intro _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨A, B, C, D⟩; intro q z1 hq hz1 hlo hhi
    simp only [packQuadsValid2, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero =>
      simp only [List.getElem_cons_zero] at hlo hhi
      simp only [Nat.zero_mul, Nat.zero_add, show ¬ (16 ≤ z1) by omega, decide_false, Bool.false_and, Bool.or_false]
      have hle : max (B + D) (A + B + C + D - 16) ≤ min (A + B + C + D) (16 - (A + B + C + D)) := by omega
      simp only [hle, ↓reduceIte]
      have hsub : ∀ a b, a ≤ b → b < 16 → ∀ k, Nat.testBit ((1 <<< (b + 1)) - (1 <<< a)) k = decide (a ≤ k ∧ k ≤ b) := by
        intro a b hab hb k
        have h1 : (1 <<< (b + 1)) - (1 <<< a) = ((1 <<< (b + 1 - a)) - 1) <<< a := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.one_mul,
              Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, show b + 1 - a + a = b + 1 by omega]
        rw [h1, Nat.testBit_shiftLeft, testBit_two_pow_sub_one_shl]
        by_cases hak : a ≤ k <;> simp [hak] <;> omega
      rw [hsub _ _ hle (by omega) z1]; exact decide_eq_true ⟨hlo, hhi⟩
    | succ q' =>
      simp only [List.getElem_cons_succ] at hlo hhi
      have hge : 16 ≤ (q' + 1) * 16 + z1 := by rw [Nat.succ_mul]; omega
      have hsub : (q' + 1) * 16 + z1 - 16 = q' * 16 + z1 := by rw [Nat.succ_mul]; omega
      rw [decide_eq_true hge, Bool.true_and, hsub, ih q' z1 (by simp at hq; omega) hz1 hlo hhi, Bool.or_true]

theorem testBit_packQuadsValid4 :
    ∀ qs : List (Nat × Nat × Nat × Nat), ∀ q z1 z2 z3 (hq : q < qs.length), z1 < 16 → z2 < 16 → z3 < 16 →
      z1 ≤ (qs[q]'hq).1 + (qs[q]'hq).2.1 + (qs[q]'hq).2.2.1 + (qs[q]'hq).2.2.2 → z2 ≤ z1 → z3 ≤ z2 →
      max ((qs[q]'hq).2.1 + (qs[q]'hq).2.2.2) ((qs[q]'hq).1 + (qs[q]'hq).2.1 + (qs[q]'hq).2.2.1 + (qs[q]'hq).2.2.2 - 16) ≤ z3 →
      Nat.testBit (packQuadsValid4 qs) (q * 4096 + (z1 + 16 * z2 + 256 * z3)) = true := by
  intro qs; induction qs with
  | nil => intro _ _ _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨A, B, C, D⟩; intro q z1 z2 z3 hq h1 h2 h3 hl1 hl2 hl3 hlo
    simp only [packQuadsValid4, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero =>
      simp only [List.getElem_cons_zero] at hl1 hl2 hl3 hlo
      simp only [Nat.zero_mul, Nat.zero_add, show ¬ (4096 ≤ z1 + 16 * z2 + 256 * z3) by omega, decide_false, Bool.false_and, Bool.or_false]
      exact (testBit_validZ3Mask _ _ z1 z2 z3 h1 h2 h3 hl1 hl2 hl3 hlo).1
    | succ q' =>
      simp only [List.getElem_cons_succ] at hl1 hl2 hl3 hlo
      have hge : 4096 ≤ (q' + 1) * 4096 + (z1 + 16 * z2 + 256 * z3) := by rw [Nat.succ_mul]; omega
      have hsub : (q' + 1) * 4096 + (z1 + 16 * z2 + 256 * z3) - 4096 = q' * 4096 + (z1 + 16 * z2 + 256 * z3) := by rw [Nat.succ_mul]; omega
      rw [decide_eq_true hge, Bool.true_and, hsub, ih q' z1 z2 z3 (by simp at hq; omega) h1 h2 h3 hl1 hl2 hl3 hlo, Bool.or_true]

theorem chunkList_mem {α : Type} (n : Nat) (hn : 0 < n) (xs : List α) (x : α) (hx : x ∈ xs) :
    ∃ cs ∈ chunkList n xs, x ∈ cs := by
  cases xs with
  | nil => cases hx
  | cons a as =>
    match n, hn with
    | m + 1, _ =>
      unfold chunkList
      have hgo : ∀ fuel ys, ys.length ≤ fuel → x ∈ ys → ∃ cs ∈ chunkList.go m fuel ys, x ∈ cs := by
        intro fuel; induction fuel with
        | zero => intro ys hlen hmem; cases ys; cases hmem; simp at hlen
        | succ f ih =>
          intro ys hlen hmem; cases ys with
          | nil => cases hmem
          | cons y rest =>
            unfold chunkList.go
            have htd := List.take_append_drop (m + 1) (y :: rest)
            rw [← htd] at hmem
            rcases List.mem_append.mp hmem with ht | hd
            · exact ⟨(y :: rest).take (m + 1), List.mem_cons.mpr (Or.inl rfl), ht⟩
            · have hdl : ((y :: rest).drop (m + 1)).length ≤ f := by simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
              rcases ih ((y :: rest).drop (m + 1)) hdl hd with ⟨cs, hcs, hxcs⟩
              exact ⟨cs, List.mem_cons.mpr (Or.inr hcs), hxcs⟩
      exact hgo (a :: as).length (a :: as) (Nat.le_refl _) hx

/-! ### 3. `row0InitWord` Soundness (Single-Row Diagrams `c ∈ [0, 16]`) -/

theorem testBit_row0InitWord (k c w : Nat) (hk : 0 < k) (hc : c ≤ 16) :
    Nat.testBit (row0InitWord k w) c =
      if ∃ j ∈ List.range 16, w = rectCell k 0 j then
        decide (c ≤ (List.range 16).findIdx (fun j => cell 4 0 j == w / k))
      else true := by
  have hall : Nat.testBit ((1 <<< 17) - 1) c = true := by rw [testBit_two_pow_sub_one_shl]; exact decide_eq_true (by omega)
  unfold row0InitWord
  by_cases hmod : w % k = 0
  · simp only [bne_iff_ne, ne_eq, hmod, not_true_eq_false, ↓reduceIte]
    cases hfind : (List.range 16).findIdx? (fun j => cell 4 0 j == w / k) with
    | none =>
      have hno : ¬ ∃ j ∈ List.range 16, w = rectCell k 0 j := by
        rintro ⟨j, hj, rfl⟩
        have hrc : rectCell k 0 j = k * cell 4 0 j := by unfold rectCell; simp
        rw [hrc, Nat.mul_div_cancel_left _ hk] at hfind
        have hne := List.findIdx?_eq_none_iff.mp hfind j hj; simp at hne
      simp only [hno, ↓reduceIte]; exact hall
    | some j =>
      have hlt : j < (List.range 16).length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
      have hfeq : (List.range 16).findIdx (fun x => cell 4 0 x == w / k) = j := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).2
      have hget := List.findIdx_getElem (xs := List.range 16) (p := fun x => cell 4 0 x == w / k) (w := by rw [hfeq]; exact hlt)
      simp only [List.length_range] at hlt; simp only [hfeq, List.getElem_range, beq_iff_eq] at hget
      have hex : ∃ j' ∈ List.range 16, w = rectCell k 0 j' := ⟨j, List.mem_range.mpr hlt, by
        unfold rectCell; simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, hget]; have := Nat.div_add_mod w k; omega⟩
      simp only [hex, hfeq, ↓reduceIte, testBit_two_pow_sub_one_shl]; exact decide_eq_decide.mpr (by omega)
  · simp only [bne_iff_ne, ne_eq, hmod, not_false_eq_true, ↓reduceIte]
    have hno : ¬ ∃ j ∈ List.range 16, w = rectCell k 0 j := by
      rintro ⟨j, _, rfl⟩; unfold rectCell at hmod; simp [Nat.mul_mod_right] at hmod
    simp only [hno, ↓reduceIte]; exact hall

theorem row0_young_eq_row0InitWord (k : Nat) (hk : 0 < k) (v : Nat → Bool)
    (hv : IsYoung (16 * k) 16 (rectCell k) v)
    (hrow0 : ∀ i j, 1 ≤ i → i < 16 * k → j < 16 → v (rectCell k i j) = true) :
    ∃ c, c ≤ 16 ∧ ∀ w, w < 256 * k → v w = Nat.testBit (row0InitWord k w) c := by
  let c := sumRange (fun j => if v (rectCell k 0 j) = false then 1 else 0) 16
  have hcle : c ≤ 16 := by
    have := sumRange_mono (fun j => if v (rectCell k 0 j) = false then 1 else 0) (fun _ => 1) 16 (fun _ _ => by split <;> omega)
    rwa [sumRange_const, Nat.mul_one] at this
  have hrow_sorted : IsSorted 16 (fun j => v (rectCell k 0 j)) := fun j1 j2 h12 h2 h1 => hv.1 0 j1 j2 (by omega) h12 h2 h1
  have hv0 : ∀ j, j < 16 → v (rectCell k 0 j) = decide (c ≤ j) := fun j hj =>
    isSorted_iff_decide_countZeros 16 (fun j => v (rectCell k 0 j)) hrow_sorted j hj
  refine ⟨c, hcle, fun w hw => ?_⟩
  rw [testBit_row0InitWord k c w hk hcle]
  rcases (rectCell_gridBijection k hk).2.2.1 w (by omega) with ⟨i, j, hi, hj, rfl⟩
  cases i with
  | zero =>
    have hex : ∃ j' ∈ List.range 16, rectCell k 0 j = rectCell k 0 j' := ⟨j, List.mem_range.mpr hj, rfl⟩
    simp only [hex, ↓reduceIte]
    have hdiv : rectCell k 0 j / k = cell 4 0 j := by unfold rectCell; simp [Nat.mul_div_cancel_left _ hk]
    rw [hdiv]
    have hfi : (List.range 16).findIdx (fun x => cell 4 0 x == cell 4 0 j) = j := by
      have h1 : (List.range 16).findIdx? (fun x => cell 4 0 x == cell 4 0 j) = some j := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨by simp [hj], by simp, fun i hi => ?_⟩
        simp only [List.getElem_range, beq_iff_eq]; intro heq
        have := ((cell_gridBijection 4 (by omega)).2.1 0 i 0 j (by omega) (by omega) (by omega) hj heq).2; omega
      exact (List.findIdx?_eq_some_iff_findIdx_eq.mp h1).2
    rw [hfi]; exact hv0 j hj
  | succ m =>
    have hno : ¬ ∃ j' ∈ List.range 16, rectCell k (m + 1) j = rectCell k 0 j' := by
      rintro ⟨j', hj', heq⟩; have := ((rectCell_gridBijection k hk).2.1 (m + 1) j 0 j' hi hj (by omega) (List.mem_range.mp hj') heq).1; omega
    simp only [hno, ↓reduceIte]; exact hrow0 (m + 1) j (by omega) hi hj

end TerminalCapsRect
