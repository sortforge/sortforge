module

public import M4C4MergersCert

/-!
# Bit-Parallel SWAR `NTree` Soundness & `2^r` Sorter Bridge

Pure core Lean 4.35 soundness proofs for the `NTree` bit-parallel comparator network
evaluator and `2^r`-bit full-input sorter checker in `M4C4MergersCert`.
-/

@[expose] public section

namespace M4C4Mergers

open YoungCornerSort

abbrev Sorts (N : Nat) (net : List (Nat × Nat)) : Prop := IsSortingNet N net

def NTree.full : Nat → NTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.full d ∧ r.full d
  | _, _ => False

theorem shiftLeft_one (d : Nat) : Nat.shiftLeft 1 d = 2 ^ d := by
  change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem testBit_ones (w idx : Nat) : Nat.testBit (ones w) idx = decide (idx < w) := by
  change Nat.testBit (Nat.shiftLeft 1 w - 1) idx = _; rw [shiftLeft_one]
  exact Nat.testBit_two_pow_sub_one w idx

theorem standard_of_isStandardBool (N : Nat) (net : List (Nat × Nat))
    (h : isStandardBool N net = true) : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N := by
  intro g hg
  have h1 := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1; exact h1

theorem NTree.build_full (f : Nat → Nat) : ∀ d base, (NTree.build f d base).full d
  | 0, _ => trivial
  | d + 1, base => ⟨NTree.build_full f d base, NTree.build_full f d _⟩

theorem NTree.get_build (f : Nat → Nat) :
    ∀ d base i, i < 2 ^ d → (NTree.build f d base).get d i = f (base + i)
  | 0, base, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | d + 1, base, i, hi => by
    unfold NTree.build NTree.get; dsimp only
    by_cases h : Nat.blt i (Nat.shiftLeft 1 d) = true
    · have hlt : i < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      simp only [h, ↓reduceIte]; exact NTree.get_build f d base i hlt
    · have hge : ¬ (i < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      have hsub : i - Nat.shiftLeft 1 d < 2 ^ d := by
        rw [shiftLeft_one]; rw [Nat.pow_succ] at hi; omega
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [NTree.get_build f d _ _ hsub]; congr 1; rw [shiftLeft_one]; omega

theorem NTree.set_full : ∀ d (t : NTree) i v, t.full d → (t.set d i v).full d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node l r, i, v, ⟨hl, hr⟩ => by
    unfold NTree.set; dsimp only; split
    · exact ⟨NTree.set_full d l i v hl, hr⟩
    · exact ⟨hl, NTree.set_full d r _ v hr⟩

theorem NTree.get_set_eq : ∀ d (t : NTree) i v, t.full d → i < 2 ^ d → (t.set d i v).get d i = v
  | 0, .leaf _, _, _, _, _ => rfl
  | d + 1, .node l r, i, v, ⟨hl, hr⟩, hi => by
    unfold NTree.set; dsimp only
    by_cases h : Nat.blt i (Nat.shiftLeft 1 d) = true
    · have hlt : i < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      simp only [h, ↓reduceIte, NTree.get]; exact NTree.get_set_eq d l i v hl hlt
    · have hge : ¬ (i < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      have hsub : i - Nat.shiftLeft 1 d < 2 ^ d := by
        rw [shiftLeft_one]; rw [Nat.pow_succ] at hi; omega
      simp only [h, Bool.false_eq_true, ↓reduceIte, NTree.get]
      exact NTree.get_set_eq d r _ v hr hsub

theorem NTree.get_set_ne : ∀ d (t : NTree) i j v, t.full d → i < 2 ^ d → j < 2 ^ d → j ≠ i →
    (t.set d i v).get d j = t.get d j
  | 0, .leaf _, i, j, _, _, hi, hj, hne => by omega
  | d + 1, .node l r, i, j, v, ⟨hl, hr⟩, hi, hj, hne => by
    unfold NTree.set; dsimp only
    by_cases h1 : Nat.blt i (Nat.shiftLeft 1 d) = true
    · have hi' : i < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h1; exact h1
      simp only [h1, ↓reduceIte, NTree.get]
      by_cases h2 : Nat.blt j (Nat.shiftLeft 1 d) = true
      · have hj' : j < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h2; exact h2
        simp only [h2, ↓reduceIte]; exact NTree.get_set_ne d l i j v hl hi' hj' hne
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · have hge1 : ¬ (i < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h1; exact h1
      have hi' : i - Nat.shiftLeft 1 d < 2 ^ d := by
        rw [shiftLeft_one]; rw [Nat.pow_succ] at hi; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte, NTree.get]
      by_cases h2 : Nat.blt j (Nat.shiftLeft 1 d) = true
      · simp only [h2, ↓reduceIte]
      · have hge2 : ¬ (j < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h2; exact h2
        have hj' : j - Nat.shiftLeft 1 d < 2 ^ d := by
          rw [shiftLeft_one]; rw [Nat.pow_succ] at hj; omega
        have hne' : j - Nat.shiftLeft 1 d ≠ i - Nat.shiftLeft 1 d := by rw [shiftLeft_one]; omega
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact NTree.get_set_ne d r _ _ v hr hi' hj' hne'

theorem testBit_applyGates (d : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ d) :
    ∀ (t : NTree), t.full d → ∀ (v : Nat → Bool) (idx : Nat),
      (∀ w, w < 2 ^ d → Nat.testBit (t.get d w) idx = v w) →
      ∀ w, w < 2 ^ d → Nat.testBit ((NTree.applyGates d net t).get d w) idx = applyCEs net v w := by
  induction net with
  | nil => intro t _ v idx hinit w hw; exact hinit w hw
  | cons g rest ih =>
    intro t ht v idx hinit
    have ⟨h1, h2⟩ := hb g (List.mem_cons_self ..)
    have hg1 : g.1 < 2 ^ d := Nat.lt_trans h1 h2
    have hstep_full : (t.stepGate d g).full d :=
      NTree.set_full d _ g.2 _ (NTree.set_full d t g.1 _ ht)
    refine ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (t.stepGate d g) hstep_full
      (applyCE g.1 g.2 v) idx fun w hw => ?_
    change Nat.testBit (((t.set d g.1 (Nat.land (t.get d g.1) (t.get d g.2))).set d g.2
      (Nat.lor (t.get d g.1) (t.get d g.2))).get d w) idx = _
    unfold applyCE
    by_cases hwb : w = g.2
    · subst hwb
      rw [NTree.get_set_eq d _ g.2 _ (NTree.set_full d t g.1 _ ht) h2]
      have hne : g.2 ≠ g.1 := by omega
      simp only [hne, ↓reduceIte]; change ((t.get d g.1 ||| t.get d g.2).testBit idx) = _
      rw [Nat.testBit_or, hinit g.1 hg1, hinit g.2 h2]
    · rw [NTree.get_set_ne d _ g.2 w _ (NTree.set_full d t g.1 _ ht) h2 hw hwb]
      by_cases hwa : w = g.1
      · subst hwa; rw [NTree.get_set_eq d t g.1 _ ht hg1]
        simp only [↓reduceIte]; change ((t.get d g.1 &&& t.get d g.2).testBit idx) = _
        rw [Nat.testBit_and, hinit g.1 hg1, hinit g.2 h2]
      · rw [NTree.get_set_ne d t g.1 w _ ht hg1 hw hwa, hinit w hw]; simp [hwa, hwb]

theorem isSorted_of_checkSorted (d : Nat) (t : NTree) (idx : Nat) :
    ∀ k, t.checkSorted d k = true → ∀ i j, i ≤ j → j ≤ k →
      Nat.testBit (t.get d i) idx = true → Nat.testBit (t.get d j) idx = true := by
  intro k hk
  have hadj : ∀ m, m < k → Nat.testBit (t.get d m) idx = true → Nat.testBit (t.get d (m + 1)) idx = true := by
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      unfold NTree.checkSorted at hk; dsimp only at hk
      split at hk
      · rename_i heq
        have heq' : Nat.land (t.get d k) (t.get d (k + 1)) = t.get d k := Nat.eq_of_beq_eq_true heq
        intro m hm hbit
        by_cases hmk : m = k
        · subst hmk
          have htb := congrArg (fun x => Nat.testBit x idx) heq'
          change ((t.get d m &&& t.get d (m + 1)).testBit idx) = _ at htb
          rw [Nat.testBit_and, hbit, Bool.true_and] at htb; exact htb
        · exact ih hk m (by omega) hbit
      · cases hk
  intro i j hij hjk hi
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact hi
  | succ j ih =>
    by_cases h : i ≤ j
    · exact hadj j (by omega) (ih h (by omega))
    · have hij' : i = j + 1 := by omega
      subst hij'; exact hi

/-! ### Bit-Parallel `2^r` Sorter Bridge -/

private theorem testBit_repPow2 (len pat : Nat) (hpat : ∀ y, len ≤ y → Nat.testBit pat y = false) :
    ∀ k x, Nat.testBit (repPow2 k len pat) x = if x < len * 2 ^ k then Nat.testBit pat (x % len) else false
  | 0, x => by
    unfold repPow2; rw [Nat.pow_zero, Nat.mul_one]
    by_cases h : x < len
    · simp [h, Nat.mod_eq_of_lt h]
    · simp [h, hpat x (by omega)]
  | k + 1, x => by
    change ((repPow2 k len pat ||| (repPow2 k len pat <<< (len * Nat.shiftLeft 1 k))).testBit x) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, shiftLeft_one,
        testBit_repPow2 len pat hpat k x, testBit_repPow2 len pat hpat k (x - len * 2 ^ k)]
    have hpow : len * 2 ^ (k + 1) = 2 * (len * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    by_cases h1 : x < len * 2 ^ k
    · have h2 : x < len * 2 ^ (k + 1) := by omega
      have hge : ¬ (len * 2 ^ k ≤ x) := by omega
      simp [h1, h2, hge]
    · by_cases h2 : x < len * 2 ^ (k + 1)
      · have hge : len * 2 ^ k ≤ x := by omega
        have hsub : x - len * 2 ^ k < len * 2 ^ k := by omega
        have hmod : (x - len * 2 ^ k) % len = x % len := by
          have hadd : x = (x - len * 2 ^ k) + len * 2 ^ k := by omega
          conv => rhs; rw [hadd]
          rw [Nat.add_mul_mod_self_left]
        simp [h1, h2, hge, hsub, hmod]
      · simp [h1, h2, show ¬ (x - len * 2 ^ k < len * 2 ^ k) by omega]

private theorem testBit_initSortMask (r w x : Nat) (hw : w < r) (hx : x < 2 ^ r) :
    Nat.testBit (initSortMask r w) x = Nat.testBit x w := by
  unfold initSortMask; dsimp only
  have hpat : ∀ y, Nat.testBit (Nat.shiftLeft (ones (2 ^ w)) (2 ^ w)) y = decide (2 ^ w ≤ y ∧ y < 2 * 2 ^ w) := by
    intro y; change ((ones (2 ^ w) <<< 2 ^ w).testBit y) = _; rw [Nat.testBit_shiftLeft, testBit_ones]
    by_cases h1 : 2 ^ w ≤ y
    · by_cases h2 : y < 2 * 2 ^ w
      · simp [h1, h2, show y - 2 ^ w < 2 ^ w by omega]
      · simp [h1, h2, show ¬ (y - 2 ^ w < 2 ^ w) by omega]
    · simp [h1]
  rw [shiftLeft_one]
  rw [testBit_repPow2 (2 * 2 ^ w) _ (fun y hy => by
    change Nat.testBit (Nat.shiftLeft (ones (2 ^ w)) (2 ^ w)) y = false; rw [hpat]; simp; omega)]
  have htot : 2 * 2 ^ w * 2 ^ (r - 1 - w) = 2 ^ r := by
    rw [Nat.mul_comm 2 (2 ^ w), ← Nat.pow_succ, ← Nat.pow_add, show w + 1 + (r - 1 - w) = r by omega]
  rw [htot]; simp only [hx, ↓reduceIte]
  change Nat.testBit (Nat.shiftLeft (ones (2 ^ w)) (2 ^ w)) (x % (2 * 2 ^ w)) = _
  rw [hpat, Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod_lt : x % (2 * 2 ^ w) < 2 * 2 ^ w := Nat.mod_lt x (by omega)
  simp only [hmod_lt, and_true]
  have hdiv : (x / 2 ^ w) % 2 = 1 ↔ 2 ^ w ≤ x % (2 * 2 ^ w) := by
    have h1 : x / 2 ^ w = 2 * (x / (2 * 2 ^ w)) + (x % (2 * 2 ^ w)) / 2 ^ w := by
      have hsp : x = 2 ^ w * (2 * (x / (2 * 2 ^ w))) + x % (2 * 2 ^ w) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ w) 2]; exact (Nat.div_add_mod x (2 * 2 ^ w)).symm
      conv => lhs; rw [hsp]
      rw [Nat.mul_add_div hpos]
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]
    constructor
    · intro heq; have := Nat.div_add_mod (x % (2 * 2 ^ w)) (2 ^ w); rw [heq, Nat.mul_one] at this; omega
    · intro hge
      have hge1 : 1 ≤ (x % (2 * 2 ^ w)) / 2 ^ w := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hlt2 : (x % (2 * 2 ^ w)) / 2 ^ w < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
  by_cases h : (x / 2 ^ w) % 2 = 1
  · simp [h, hdiv.mp h]
  · simp [h, show ¬ (2 ^ w ≤ x % (2 * 2 ^ w)) from fun hp => h (hdiv.mpr hp)]

private def encodeBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, v => encodeBits k v + if v k then 2 ^ k else 0

private theorem encodeBits_spec (v : Nat → Bool) :
    ∀ n, encodeBits n v < 2 ^ n ∧ ∀ w, w < n → Nat.testBit (encodeBits n v) w = v w
  | 0 => ⟨Nat.zero_lt_one, fun _ hw => nomatch hw⟩
  | n + 1 => by
    obtain ⟨hlt, htb⟩ := encodeBits_spec v n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    constructor
    · unfold encodeBits; split <;> omega
    · intro w hw; unfold encodeBits
      cases hvn : v n
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hwn : w < n
        · exact htb w hwn
        · have heq : w = n := by omega
          subst heq; rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt, hvn]; rfl
      · simp only [↓reduceIte]
        by_cases hwn : w < n
        · rw [Nat.testBit_eq_decide_div_mod_eq,
              show 2 ^ n = 2 ^ w * 2 ^ (n - w) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos w)]
          have heven : 2 ^ (n - w) % 2 = 0 := by
            cases hd : n - w with
            | zero => omega
            | succ d => rw [Nat.pow_succ]; omega
          rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq]
          exact htb w hwn
        · have heq : w = n := by omega
          subst heq
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, hvn]; rfl

theorem sorts_of_cert (r : Nat) (hr : 0 < r) (hr16 : r ≤ 16) (net : List (Nat × Nat))
    (hstd : isStandardBool r net = true) (hchk : checkSortNet r net = true) : Sorts r net := by
  have hb := standard_of_isStandardBool r net hstd
  refine ⟨hb, fun v => ?_⟩
  obtain ⟨hlt, htb⟩ := encodeBits_spec v r
  let x := encodeBits r v
  let t0 := NTree.build (fun w => if Nat.blt w r then initSortMask r w else 0) 4 0
  let v' : Nat → Bool := fun w => if w < r then v w else false
  have hinit : ∀ w, w < 2 ^ 4 → Nat.testBit (t0.get 4 w) x = v' w := by
    intro w hw; rw [NTree.get_build _ 4 0 w hw, Nat.zero_add]; dsimp only [v']
    by_cases hwr : w < r
    · simp only [Nat.blt_eq.mpr hwr, hwr, ↓reduceIte]
      rw [testBit_initSortMask r w x hwr hlt, htb w hwr]
    · have hblt : Nat.blt w r = false := by cases hc : Nat.blt w r; rfl; exact absurd (Nat.blt_eq.mp hc) hwr
      simp [hblt, hwr]
  have hev := testBit_applyGates 4 net (fun g hg => ⟨(hb g hg).1, by have := (hb g hg).2; omega⟩)
    t0 (NTree.build_full _ 4 0) v' x hinit
  have hsort := isSorted_of_checkSorted 4 (NTree.applyGates 4 net t0) x (r - 1) hchk
  have hcongr := applyCEs_congr r net v v' (fun g hg => ⟨Nat.lt_trans (hb g hg).1 (hb g hg).2, (hb g hg).2⟩)
    fun w hw => by simp [v', hw]
  intro i j hij hj hi
  rw [hcongr j hj, ← hev j (by omega)]; rw [hcongr i (by omega), ← hev i (by omega)] at hi
  exact hsort i j hij (by omega) hi

end M4C4Mergers
