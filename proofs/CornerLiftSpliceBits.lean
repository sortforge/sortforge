module

public import PeriodicMerge
public import YoungCornerSort
public import BitSim
public import CornerLiftCert

/-!
# Bit-Mask & Splice Structure Lemmas for `CornerLiftCert`

Pure-core Lean 4.35 structural lemmas for `splice L` (`splice_length`, `splice_valid`)
and exact `Nat.testBit` characterizations of `buildSpliceTree` and `validMask`.
-/

@[expose] public section

namespace CornerLift

open PeriodicMerge
open BitSim
open CornerLiftCert

theorem splice_length (L : Nat) (hL : L = 64 ∨ 128 ≤ L) :
    (splice L).length = 14 * L - 61 := by
  rcases hL with rfl | h128
  · simp [splice, seedGates_length]
  · unfold splice
    have hne : (L == 64) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ {α} (f : α → Nat) (xs : List α) (init : Nat),
        xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
      intro α f xs; induction xs with
      | nil => intro init; simp
      | cons x rest ih =>
        intro init; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + f x), ih (f x)]; omega
    have hfl : ∀ (xs : List (List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat))),
        (xs.flatMap (spliceLayer L)).length =
          xs.foldl (fun acc lay => acc + lay.1.length) 0 +
          (L - 36) * xs.foldl (fun acc lay => acc + lay.2.1.length) 0 +
          xs.foldl (fun acc lay => acc + lay.2.2.length) 0 := by
      intro xs; induction xs with
      | nil => simp
      | cons lay rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add]
        rw [ih, hfold (fun x => x.1.length) rest lay.1.length,
            hfold (fun x => x.2.1.length) rest lay.2.1.length,
            hfold (fun x => x.2.2.length) rest lay.2.2.length]
        have hlay : (spliceLayer L lay).length = lay.1.length + (L - 36) * lay.2.1.length + lay.2.2.length := by
          rcases lay with ⟨pref, per, suff⟩
          simp only [spliceLayer, List.length_append, List.length_map, List.length_flatMap]
          have hsum : ∀ n, ((List.range n).map fun _ => per.length).sum = n * per.length := by
            intro n; induction n with
            | zero => simp
            | succ m ih' => rw [List.range_succ, List.map_append, List.sum_append, ih']; simp [Nat.succ_mul]
          rw [hsum]
        rw [hlay, Nat.mul_add]; omega
    rw [hfl seedLayers, seedLayers_counts.1, seedLayers_counts.2.1, seedLayers_counts.2.2]; omega

theorem splice_valid (L : Nat) (hL : L = 64 ∨ 128 ≤ L) :
    ∀ g ∈ splice L, g.1 < g.2 ∧ g.2 < 4 * L := by
  rcases hL with rfl | h128
  · intro g hg; simp only [splice, beq_self_eq_true, ↓reduceIte] at hg
    have h := List.all_eq_true.mp seedGates_valid g hg; simpa using h
  · intro g hg
    unfold splice at hg
    have hne : (L == 64) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hg
    rcases List.mem_flatMap.mp hg with ⟨lay, hlay, hmem⟩
    have hb := List.all_eq_true.mp seedLayers_bounds lay hlay
    simp only [Bool.and_eq_true] at hb
    rcases lay with ⟨pref, per, suff⟩
    unfold spliceLayer at hmem
    rcases List.mem_append.mp hmem with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have := List.all_eq_true.mp hb.1.1 g h1; simp only [decide_eq_true_eq] at this; omega
      · rcases List.mem_flatMap.mp h2 with ⟨j, hj, hmg⟩
        rcases List.mem_map.mp hmg with ⟨p, hp, rfl⟩
        have hjlt := List.mem_range.mp hj
        have := List.all_eq_true.mp hb.1.2 p hp; simp only [decide_eq_true_eq] at this; omega
    · rcases List.mem_map.mp h3 with ⟨p, hp, rfl⟩
      have := List.all_eq_true.mp hb.2 p hp; simp only [decide_eq_true_eq] at this; omega

theorem testBit_runMask (n i : Nat) : Nat.testBit (runMask n) i = decide (i < n) := by
  unfold runMask; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem testBit_add_of_disjoint (a b : Nat) (h : ∀ i, (Nat.testBit a i && Nat.testBit b i) = false) :
    ∀ i, Nat.testBit (a + b) i = (Nat.testBit a i || Nat.testBit b i) := by
  intro i; induction i generalizing a b with
  | zero =>
    have h0 := h 0; simp only [Nat.testBit_zero] at h0 ⊢
    by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all <;> omega
  | succ k ih =>
    have h0 := h 0; simp only [Nat.testBit_zero] at h0
    have hlt : a % 2 + b % 2 < 2 := by
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all <;> omega
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    exact ih (a / 2) (b / 2) fun j => by
      have := h (j + 1); rwa [Nat.testBit_succ, Nat.testBit_succ] at this

private theorem sub_mod_ne_zero {stride b k : Nat} (hs : 0 < stride) (hk : k < stride)
    (hkb : k ≤ b) (hne : b % stride ≠ k) : (b - k) % stride ≠ 0 := by
  intro h0
  have h1 := Nat.div_add_mod (b - k) stride; rw [h0, Nat.add_zero] at h1
  have h2 : b = stride * ((b - k) / stride) + k := by omega
  have h3 := div_mod_mul_add (q := (b - k) / stride) hs hk
  rw [Nat.mul_comm] at h2; rw [h2] at hne; exact hne h3.2

theorem testBit_mul_runMask_sparse (stride pm c : Nat) (hs : 0 < stride) (hc : c ≤ stride)
    (hsp : ∀ m, m % stride ≠ 0 → Nat.testBit pm m = false) :
    ∀ m, Nat.testBit (pm * runMask c) m = (Nat.testBit pm (m - m % stride) && decide (m % stride < c)) := by
  induction c with
  | zero => intro m; simp [runMask]
  | succ k ih =>
    intro m
    have hr : runMask (k + 1) = runMask k + 2 ^ k := by
      unfold runMask; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega
    have hpow : ∀ b, Nat.testBit (pm * 2 ^ k) b = (decide (k ≤ b) && Nat.testBit pm (b - k)) := fun b => by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    have hdisj : ∀ b, (Nat.testBit (pm * runMask k) b && Nat.testBit (pm * 2 ^ k) b) = false := fun b => by
      rw [ih (by omega) b, hpow b]
      by_cases h1 : b % stride < k
      · by_cases hkb : k ≤ b
        · simp [h1, hkb, hsp (b - k) (sub_mod_ne_zero hs (by omega) hkb (by omega))]
        · simp [hkb]
      · simp [h1]
    rw [hr, Nat.mul_add, testBit_add_of_disjoint _ _ hdisj m, ih (by omega) m, hpow m]
    by_cases hlt : m % stride < k
    · by_cases hkm : k ≤ m
      · simp [hlt, hkm, show m % stride < k + 1 by omega, hsp (m - k) (sub_mod_ne_zero hs (by omega) hkm (by omega))]
      · simp [hlt, hkm, show m % stride < k + 1 by omega]
    · by_cases heq : m % stride = k
      · have hkm : k ≤ m := by have := Nat.div_add_mod m stride; omega
        simp [heq, hkm, show k < k + 1 by omega]
      · have hgt : ¬ (m % stride < k + 1) := by omega
        by_cases hkm : k ≤ m
        · simp [hlt, hgt, hkm, hsp (m - k) (sub_mod_ne_zero hs (by omega) hkm heq)]
        · simp [hlt, hgt, hkm]

theorem mem_shapes8 (a b c : Nat) (hb : b ≤ 8) (hc : c ≤ 8) (h1 : max b c ≤ a) (h2 : a ≤ min b c + 8) :
    ∃ (k : Nat) (hk : k < shapes8.length), shapes8[k]'hk = (a, b, c) := by
  have hmem : (a, b, c) ∈ shapes8 := by
    unfold shapes8; rw [List.mem_flatMap]; refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]; refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]; refine ⟨a - max b c, List.mem_range.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
  exact ⟨k, hk, heq⟩

theorem testBit_buildPosMask_full (stride q v : Nat) (hs : 0 < stride) :
    ∀ (xs : List (Nat × Nat × Nat)) (base acc : Nat),
      (∀ m, m % stride ≠ 0 → Nat.testBit acc m = false) →
      (∀ m, base * stride ≤ m → Nat.testBit acc m = false) →
      (∀ m, m % stride ≠ 0 → Nat.testBit (buildPosMask stride q v xs base acc) m = false) ∧
      (∀ (j : Nat) (hj : j < xs.length), Nat.testBit (buildPosMask stride q v xs base acc) ((base + j) * stride) =
        (shapeCoord q (xs[j]'hj) == v)) := by
  intro xs; induction xs with
  | nil => intro base acc hsp _; exact ⟨hsp, fun j hj => by cases hj⟩
  | cons s rest ih =>
    intro base acc hsp hhi
    simp only [buildPosMask]
    let acc1 := if shapeCoord q s == v then acc ||| (1 <<< (base * stride)) else acc
    have hsp1 : ∀ m, m % stride ≠ 0 → Nat.testBit acc1 m = false := fun m hm => by
      dsimp only [acc1]; split
      · rw [Nat.testBit_or, hsp m hm, Bool.false_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        simp [show base * stride ≠ m from fun heq => hm (by rw [← heq, Nat.mul_mod_left])]
      · exact hsp m hm
    have hhi1 : ∀ m, (base + 1) * stride ≤ m → Nat.testBit acc1 m = false := fun m hm => by
      dsimp only [acc1]; split
      · rw [Nat.testBit_or, hhi m (by rw [Nat.add_mul, Nat.one_mul] at hm; omega), Bool.false_or,
            Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        simp [show base * stride ≠ m by rw [Nat.add_mul, Nat.one_mul] at hm; omega]
      · exact hhi m (by rw [Nat.add_mul, Nat.one_mul] at hm; omega)
    have hrec := ih (base + 1) acc1 hsp1 hhi1
    refine ⟨hrec.1, fun j hj => ?_⟩
    cases j with
    | zero =>
      have hpres : ∀ (ys : List (Nat × Nat × Nat)) (b a m : Nat), m < b * stride →
          Nat.testBit (buildPosMask stride q v ys b a) m = Nat.testBit a m := by
        intro ys; induction ys with
        | nil => intro _ _ _ _; rfl
        | cons y ys' ihy =>
          intro b a m hm; simp only [buildPosMask]
          rw [ihy (b + 1) _ m (by rw [Nat.add_mul, Nat.one_mul]; omega)]
          split
          · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [show b * stride ≠ m by omega]
          · rfl
      rw [hpres rest (base + 1) acc1 _ (by rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega)]
      simp only [Nat.add_zero, List.getElem_cons_zero, acc1]
      by_cases hsc : (shapeCoord q s == v) = true
      · simp [hsc, Nat.testBit_or, hhi _ (Nat.le_refl _), Nat.shiftLeft_eq, Nat.one_mul]
      · simp [hsc, hhi _ (Nat.le_refl _)]
    | succ j' =>
      rw [show (base + (j' + 1)) * stride = (base + 1 + j') * stride by congr 1; omega]
      simpa [acc1] using hrec.2 j' (by simpa using hj)

theorem testBit_wireMask_eq (stride r q k d : Nat) (hs : 0 < stride) (hk : k < shapes8.length) (hd : d < stride)
    (hle16 : shapeCoord q (shapes8[k]'hk) ≤ 16) :
    Nat.testBit (wireMaskFromTable stride r (posMaskTable stride q) 0 0) (k * stride + d) =
      decide (shapeCoord q (shapes8[k]'hk) + d ≤ r) := by
  have haux : ∀ (vs : List Nat) (v0 acc : Nat),
      vs = (List.range (17 - v0)).map (fun i => buildPosMask stride q (v0 + i) shapes8 0 0) →
      Nat.testBit (wireMaskFromTable stride r vs v0 acc) (k * stride + d) =
        (Nat.testBit acc (k * stride + d) ||
         decide (v0 ≤ shapeCoord q (shapes8[k]'hk) ∧ shapeCoord q (shapes8[k]'hk) + d ≤ r)) := by
    intro vs; induction vs with
    | nil =>
      intro v0 acc hvs
      have h17 : 17 ≤ v0 := by have := congrArg List.length hvs; simp at this; omega
      simp [wireMaskFromTable, show ¬ (v0 ≤ shapeCoord q (shapes8[k]'hk) ∧ shapeCoord q (shapes8[k]'hk) + d ≤ r) by omega]
    | cons pm rest ih =>
      intro v0 acc hvs
      have hv0 : v0 < 17 := by have := congrArg List.length hvs; simp at this; omega
      have hpm : pm = buildPosMask stride q v0 shapes8 0 0 := by
        have h0 := congrArg (fun l => l.head?) hvs
        rw [show 17 - v0 = (16 - v0) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.head?_cons] at h0
        simpa using Option.some.inj h0
      have hrest : rest = (List.range (17 - (v0 + 1))).map (fun i => buildPosMask stride q (v0 + 1 + i) shapes8 0 0) := by
        have ht := congrArg List.tail hvs
        rw [show 17 - v0 = (16 - v0) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map] at ht
        rw [ht, show 17 - (v0 + 1) = 16 - v0 by omega]
        exact List.map_congr_left fun i _ => by simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]
      simp only [wireMaskFromTable]
      rw [ih (v0 + 1) _ hrest]
      have hbm := testBit_buildPosMask_full stride q v0 hs shapes8 0 0 (fun _ _ => Nat.zero_testBit _) (fun _ _ => Nat.zero_testBit _)
      have hmod : (k * stride + d) % stride = d := (div_mod_mul_add hs hd).2
      have hsub : k * stride + d - (k * stride + d) % stride = k * stride := by rw [hmod]; omega
      have h2 := hbm.2 k hk; rw [Nat.zero_add] at h2
      by_cases hvr : v0 ≤ r
      · simp only [hvr, ↓reduceIte, Nat.testBit_or]
        rw [hpm, testBit_mul_runMask_sparse stride _ (min stride (r + 1 - v0)) hs (Nat.min_le_left _ _) hbm.1,
            hsub, hmod, h2]
        by_cases hsc : shapeCoord q (shapes8[k]'hk) = v0
        · rw [hsc]; simp only [beq_self_eq_true, Bool.true_and, Nat.le_refl, true_and,
            show ¬ (v0 + 1 ≤ v0) by omega, false_and, decide_false, Bool.or_false]
          congr 1; rw [decide_eq_decide]; omega
        · simp only [beq_false_of_ne hsc, Bool.false_and, Bool.or_false]
          congr 1; rw [decide_eq_decide]; omega
      · simp only [hvr, ↓reduceIte]
        congr 1; rw [decide_eq_decide]; omega
  have h0 := haux (posMaskTable stride q) 0 0 (by unfold posMaskTable; simp)
  simpa using h0

theorem testBit_validMask (L k d : Nat) (hk : k < shapes8.length) (hd : d ≤ L) :
    let (a, b, c) := shapes8[k]'hk
    let t := shapeTri a b c
    let lo0 := if a + 2 == b + c then 0 else t
    let hi0 := L - a - (if a == b + c + 2 then 0 else t)
    let lo := if a == 2 && b == 2 && c == 2 then 1 else lo0
    let hi := if a == 2 && b == 0 && c == 0 then L - 3 else hi0
    Nat.testBit (validMask L) (k * (L + 1) + d) = decide (lo ≤ d ∧ d ≤ hi) := by
  have haux : ∀ (xs : List (Nat × Nat × Nat)) (base acc : Nat),
      (∀ m, base * (L + 1) ≤ m → Nat.testBit acc m = false) →
      ∀ (j : Nat) (hj : j < xs.length),
        let (a, b, c) := xs[j]'hj
        let t := shapeTri a b c
        let lo0 := if a + 2 == b + c then 0 else t
        let hi0 := L - a - (if a == b + c + 2 then 0 else t)
        let lo := if a == 2 && b == 2 && c == 2 then 1 else lo0
        let hi := if a == 2 && b == 0 && c == 0 then L - 3 else hi0
        Nat.testBit (validMaskAux L xs base acc) ((base + j) * (L + 1) + d) = decide (lo ≤ d ∧ d ≤ hi) := by
    intro xs; induction xs with
    | nil => intro _ _ _ j hj; cases hj
    | cons s rest ih =>
      intro base acc hhi j hj; rcases s with ⟨a, b, c⟩; simp only [validMaskAux]
      let t := shapeTri a b c
      let lo0 := if a + 2 == b + c then 0 else t
      let hi0 := L - a - (if a == b + c + 2 then 0 else t)
      let lo := if a == 2 && b == 2 && c == 2 then 1 else lo0
      let hi := if a == 2 && b == 0 && c == 0 then L - 3 else hi0
      let blk := if lo ≤ hi then runMask (hi + 1 - lo) <<< (base * (L + 1) + lo) else 0
      have hhiL : hi ≤ L := by dsimp only [hi, hi0]; split <;> omega
      have hblk_hi : ∀ m, (base + 1) * (L + 1) ≤ m → Nat.testBit blk m = false := fun m hm => by
        dsimp only [blk]; split
        · rw [Nat.testBit_shiftLeft]; by_cases h1 : base * (L + 1) + lo ≤ m
          · rw [decide_eq_true h1, Bool.true_and, testBit_runMask, decide_eq_false_iff_not]
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
          · simp [h1]
        · exact Nat.zero_testBit m
      have hhi1 : ∀ m, (base + 1) * (L + 1) ≤ m → Nat.testBit (acc ||| blk) m = false := fun m hm => by
        rw [Nat.testBit_or, hhi m (by rw [Nat.add_mul, Nat.one_mul] at hm; omega), hblk_hi m hm]; rfl
      cases j with
      | zero =>
        have hpres : ∀ (ys : List (Nat × Nat × Nat)) (b' a' m : Nat), m < b' * (L + 1) →
            Nat.testBit (validMaskAux L ys b' a') m = Nat.testBit a' m := by
          intro ys; induction ys with
          | nil => intro _ _ _ _; rfl
          | cons y ys' ihy =>
            intro b' a' m hm; rcases y with ⟨a1, b1, c1⟩; simp only [validMaskAux]
            rw [ihy (b' + 1) _ m (by rw [Nat.add_mul, Nat.one_mul]; omega), Nat.testBit_or]
            have h0 : ∀ (p : Prop) [Decidable p] (n off : Nat), m < off →
                Nat.testBit (if p then runMask n <<< off else 0) m = false := fun p _ n off hmo => by
              split
              · rw [Nat.testBit_shiftLeft]; simp [show ¬ (off ≤ m) by omega]
              · exact Nat.zero_testBit m
            rw [h0 _ _ _ (by omega), Bool.or_false]
        rw [hpres rest (base + 1) _ _ (by rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega),
            show base + 0 = base from Nat.add_zero base, Nat.testBit_or, hhi _ (Nat.le_add_right _ _), Bool.false_or]
        simp only [List.getElem_cons_zero]
        change Nat.testBit blk (base * (L + 1) + d) = decide (lo ≤ d ∧ d ≤ hi)
        dsimp only [blk]; split
        · next hlh =>
          rw [Nat.testBit_shiftLeft]
          by_cases hld : lo ≤ d
          · rw [decide_eq_true (by omega), Bool.true_and, testBit_runMask, decide_eq_decide]; omega
          · simp [show ¬ (base * (L + 1) + lo ≤ base * (L + 1) + d) by omega, hld]
        · next hlh => simp [show ¬ (lo ≤ d ∧ d ≤ hi) by omega]
      | succ j' =>
        rw [show (base + (j' + 1)) * (L + 1) + d = (base + 1 + j') * (L + 1) + d by congr 2; omega]
        simpa [blk, lo, hi, lo0, hi0, t] using ih (base + 1) _ hhi1 j' (by simpa using hj)
  simpa [validMask] using haux shapes8 0 0 (fun _ _ => Nat.zero_testBit _) k hk

end CornerLift
