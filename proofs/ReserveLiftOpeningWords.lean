module

public import ReserveLiftWindow
public import ReserveLiftOpenMean
public import SubtreeBudgetPerm
public import SubtreeBudgetLog

/-!
# `ReserveLiftOpeningWords`: Sorted-Run State Space & Exact Opening Error Identity

Pure core Lean 4.35.0.
Provides:
1. `isSortedRuns`, `runEntropy`, `sortedRunWords` (enumerating all `(2^i + 1)^numRuns` sorted-run words).
2. `groupWeight`, `openingWord`, `openingApply`, `openTarget`, `openDev`.
3. `two_mul_cutError_openingWord`: exact identity `2 * cutError (m * g) (openingWord m g x) = openDev m g K x`.
-/

@[expose] public section

namespace ReserveLiftOpeningWords

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveLiftCore ReserveLiftWindow ReserveLiftOpenMean

/-! ### Section 1: Sorted-Run State Space and Entropy -/

def isSortedRuns (numRuns rLen : Nat) (v : Nat → Bool) : Prop :=
  ∀ b, b < numRuns → IsSorted rLen (fun j => v (b * rLen + j))

def runEntropy (i : Nat) : QReal :=
  (1 / ((2 ^ i : Nat) : Rat)) • ln (((2 ^ i + 1 : Nat) : Rat))

def sortedRunWords : (numRuns rLen : Nat) → List (Fin (numRuns * rLen) → Bool)
  | 0, _ => [fun i => absurd i.isLt (by simp)]
  | k + 1, rLen =>
    (sortedRunWords k rLen).flatMap fun pref =>
      (List.range (rLen + 1)).map fun z =>
        fun i => if h : i.val < k * rLen then pref ⟨i.val, h⟩ else decide (z ≤ i.val - k * rLen)

theorem sortedRunWords_length (numRuns rLen : Nat) :
    (sortedRunWords numRuns rLen).length = (rLen + 1) ^ numRuns := by
  induction numRuns with
  | zero => simp [sortedRunWords]
  | succ k ih =>
    unfold sortedRunWords
    rw [List.length_flatMap]
    have hmap : ((sortedRunWords k rLen).map fun pref =>
        ((List.range (rLen + 1)).map fun z =>
          (fun i : Fin ((k + 1) * rLen) => if h : i.val < k * rLen then pref ⟨i.val, h⟩ else decide (z ≤ i.val - k * rLen))).length) =
        List.replicate (sortedRunWords k rLen).length (rLen + 1) := by
      apply List.ext_getElem <;> simp
    have hsum : ∀ a b : Nat, (List.replicate a b).sum = a * b := fun a b => by
      induction a with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega
    rw [hmap, hsum, ih, Nat.pow_succ]

theorem isSorted_eq_decide {rLen : Nat} {u : Nat → Bool} (hs : IsSorted rLen u) :
    ∀ j, j < rLen → u j = decide (countZerosRange 0 rLen u ≤ j) := by
  have hce : cutError rLen u = 0 := (cutError_zero_iff_sorted rLen u).mpr hs
  let z := countZerosRange 0 rLen u
  have hz : z ≤ rLen := countZerosRange_le 0 rLen u
  intro j hj
  by_cases hjz : j < z
  · have hcp : (List.range z).countP u = 0 := by rw [← countOnesRange_zero_eq_countP]; exact hce
    have hmem := List.countP_eq_zero.mp hcp j (List.mem_range.mpr hjz)
    cases huj : u j
    · exact (decide_eq_false (show ¬(countZerosRange 0 rLen u ≤ j) by omega)).symm
    · simp [huj] at hmem
  · have h0' : countZerosRange z (rLen - z) u = 0 := by rw [← cutError_eq_suffix_zeros]; exact hce
    have hcp : (List.range (rLen - z)).countP (fun idx => !u (z + idx)) = 0 := by
      rw [← countZerosRange_eq_countP]; exact h0'
    have hmem := List.countP_eq_zero.mp hcp (j - z) (List.mem_range.mpr (by omega))
    rw [show z + (j - z) = j by omega] at hmem
    cases huj : u j
    · simp [huj] at hmem
    · exact (decide_eq_true (show countZerosRange 0 rLen u ≤ j by omega)).symm

theorem mem_sortedRunWords_of_isSortedRuns {numRuns rLen : Nat} {v : Nat → Bool}
    (hv : isSortedRuns numRuns rLen v) :
    (fun i : Fin (numRuns * rLen) => v i.val) ∈ sortedRunWords numRuns rLen := by
  induction numRuns with
  | zero =>
    simp only [sortedRunWords, List.mem_singleton]
    funext i; exact absurd i.isLt (by simp)
  | succ k ih =>
    unfold sortedRunWords; rw [List.mem_flatMap]
    refine ⟨fun i => v i.val, ih (fun b hb => hv b (by omega)), ?_⟩
    rw [List.mem_map]
    let z := countZerosRange 0 rLen (fun j => v (k * rLen + j))
    have hz : z ≤ rLen := countZerosRange_le 0 rLen _
    refine ⟨z, List.mem_range.mpr (by omega), ?_⟩
    funext i
    by_cases hi : i.val < k * rLen
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hj : i.val - k * rLen < rLen := by
        have hlt := i.isLt; have hmul : (k + 1) * rLen = k * rLen + rLen := Nat.succ_mul k rLen; omega
      have hdec := isSorted_eq_decide (hv k (Nat.lt_succ_self k)) (i.val - k * rLen) hj
      rw [show k * rLen + (i.val - k * rLen) = i.val by omega] at hdec
      exact hdec.symm

theorem ln_sortedRunWords_length (numRuns i : Nat) :
    ln (((sortedRunWords numRuns (2 ^ i)).length : Rat)) = ((numRuns * 2 ^ i : Nat) : Rat) • runEntropy i := by
  rw [sortedRunWords_length, Rat.natCast_pow, ln_pow (rat_natCast_pos (Nat.succ_pos _)) numRuns]
  unfold runEntropy
  rw [QReal.smul_smul, Rat.natCast_mul]
  congr 1
  have h2ne : ((2 ^ i : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos (Nat.pow_pos (by decide : 0 < 2) (n := i)); grind
  rw [Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ h2ne, Rat.mul_one]

/-! ### Section 2: Opening Word, Target Deviation, and Exact `cutError` Identity -/

def groupWeight (m g : Nat) (x : Fin (m * g) → Bool) (b : Nat) : Nat :=
  (List.range g).countP fun r => if h : b * g + r < m * g then x ⟨b * g + r, h⟩ else false

def openingWord (m g : Nat) (x : Fin (m * g) → Bool) : Nat → Bool :=
  fun idx => if idx < m * g then decide (g - groupWeight m g x (idx % m) ≤ idx / m) else false

def openingApply (m g : Nat) (π : Fin (m * g) → Fin (m * g)) (v : Nat → Bool) : Nat → Bool :=
  openingWord m g (fun i => v (π i).val)

def openTarget (m K b : Nat) : Nat :=
  if b < m - K % m then K / m else K / m + 1

def openDev (m g K : Nat) (x : Fin (m * g) → Bool) : Nat :=
  ((List.range m).map fun b => natAbsDiff (groupWeight m g x b) (openTarget m K b)).sum

theorem groupWeight_le (m g : Nat) (x : Fin (m * g) → Bool) (b : Nat) :
    groupWeight m g x b ≤ g :=
  Nat.le_trans List.countP_le_length (by simp)

private theorem sum_groupWeight_eq_weight (m g : Nat) (x : Fin (m * g) → Bool) :
    ((List.range m).map (groupWeight m g x)).sum = weight x := by
  have hwt : weight x = (List.range (m * g)).countP (fun idx => if h : idx < m * g then x ⟨idx, h⟩ else false) := by
    unfold weight
    rw [show List.finRange (m * g) = (List.range (m * g)).pmap (fun i h => ⟨i, h⟩) (fun _ h => List.mem_range.mp h) by
      apply List.ext_getElem <;> simp]
    suffices ∀ (l : List Nat) (hl : ∀ a ∈ l, a < m * g),
        (l.pmap (fun i h => (⟨i, h⟩ : Fin (m * g))) hl).countP x =
        l.countP (fun i => if h : i < m * g then x ⟨i, h⟩ else false) from this _ _
    intro l; induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hl; have ha := hl a (List.Mem.head _)
      simp only [List.pmap, List.countP_cons, ha, ↓reduceDIte, ih (fun y hy => hl y (List.Mem.tail _ hy))]
  rw [hwt]
  suffices ∀ k, k ≤ m →
      ((List.range k).map (groupWeight m g x)).sum =
      (List.range (k * g)).countP (fun idx => if h : idx < m * g then x ⟨idx, h⟩ else false) from
    this m (Nat.le_refl m)
  intro k; induction k with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by omega)]
    conv => rhs; rw [Nat.succ_mul, range_split_eq (z := t * g) (by omega), List.countP_append, List.countP_map, Nat.add_sub_cancel_left]
    rfl

private theorem sum_openTarget (m K : Nat) (hm : 0 < m) :
    ((List.range m).map (openTarget m K)).sum = K := by
  have hmod : K % m < m := Nat.mod_lt K hm
  have hsplit := range_split_eq (N := m) (z := m - K % m) (by omega)
  rw [hsplit, List.map_append, List.sum_append]
  have hrep : ∀ a b : Nat, (List.replicate a b).sum = a * b := fun a b => by
    induction a with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega
  have hL : ((List.range (m - K % m)).map (openTarget m K)).sum = (m - K % m) * (K / m) := by
    have hcon : (List.range (m - K % m)).map (openTarget m K) = List.replicate (m - K % m) (K / m) := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp only [List.length_map, List.length_range] at hi
        simp [openTarget, hi]
    rw [hcon, hrep]
  have hR : (((List.range (m - (m - K % m))).map fun i => m - K % m + i).map (openTarget m K)).sum =
      (K % m) * (K / m + 1) := by
    have hcon : (((List.range (m - (m - K % m))).map fun i => m - K % m + i).map (openTarget m K)) =
        List.replicate (K % m) (K / m + 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi _; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, openTarget]
        simp [show ¬(m - K % m + i < m - K % m) by omega]
    rw [hcon, hrep]
  rw [hL, hR]
  have hdm := Nat.div_add_mod K m
  have hmul : (m - K % m) * (K / m) + K % m * (K / m + 1) = m * (K / m) + K % m := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

private theorem transpose_grid_nodup_mem {m g : Nat} (hm : 0 < m) :
    ((List.range m).flatMap fun b => (List.range g).map fun r => r * m + b).Nodup ∧
    ∀ idx, idx ∈ List.range (m * g) ↔
      idx ∈ ((List.range m).flatMap fun b => (List.range g).map fun r => r * m + b) := by
  constructor
  · suffices ∀ l : List Nat, l.Nodup → (∀ b ∈ l, b < m) →
        (l.flatMap fun b => (List.range g).map fun r => r * m + b).Nodup from
      this (List.range m) List.nodup_range (fun _ h => List.mem_range.mp h)
    intro l; induction l with
    | nil => intros; exact List.nodup_nil
    | cons a as ih =>
      intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
      have ha : a < m := hall a (List.Mem.head _)
      refine ⟨?_, ih hnd.2 (fun y hy => hall y (List.Mem.tail _ hy)), fun x1 hx1 x2 hx2 heq => ?_⟩
      · suffices ∀ rs : List Nat, rs.Nodup → (rs.map fun r => r * m + a).Nodup from this _ List.nodup_range
        intro rs; induction rs with
        | nil => intros; exact List.nodup_nil
        | cons r0 rs' ihr =>
          intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm' => by
            rcases List.mem_map.mp hm' with ⟨r1, hr1, heq'⟩
            have : r1 = r0 := Nat.eq_of_mul_eq_mul_right hm (by omega)
            subst this; exact h.1 hr1, ihr h.2⟩
      · subst heq; rcases List.mem_map.mp hx1 with ⟨r1, _, h1⟩
        rcases List.mem_flatMap.mp hx2 with ⟨b, hb, h2⟩; rcases List.mem_map.mp h2 with ⟨r2, _, h3⟩
        have hb_lt : b < m := hall b (List.Mem.tail _ hb)
        have hmod1 : (r1 * m + a) % m = a := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        have hmod2 : (r2 * m + b) % m = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
        have hab : a = b := by rw [← hmod1, h1, ← h3, hmod2]
        subst hab; exact hnd.1 hb
  · intro idx; rw [List.mem_range, List.mem_flatMap]; constructor
    · intro hidx
      refine ⟨idx % m, List.mem_range.mpr (Nat.mod_lt idx hm), List.mem_map.mpr ?_⟩
      have hdiv : idx / m < g := Nat.div_lt_of_lt_mul (Nat.mul_comm m g ▸ hidx)
      refine ⟨idx / m, List.mem_range.mpr hdiv, ?_⟩
      have := Nat.div_add_mod idx m; rw [Nat.mul_comm] at this; omega
    · rintro ⟨b, hb, hr⟩; rcases List.mem_map.mp hr with ⟨r, hr', rfl⟩
      rw [List.mem_range] at hb hr'
      have h1 : (r + 1) * m ≤ g * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm g m] at h1; omega

private theorem openTarget_cut_iff {m g K b r : Nat} (hm : 0 < m) (hK : K ≤ m * g) (hb : b < m) :
    r * m + b < m * g - K ↔ r < g - openTarget m K b := by
  have hdm := Nat.div_add_mod K m
  have hZeq : m * g - K = (g - K / m) * m - K % m := by
    rw [Nat.sub_mul, Nat.mul_comm g m, Nat.mul_comm (K / m) m]; omega
  unfold openTarget; split
  · rename_i hblt
    constructor
    · intro hlt; by_cases hge : g - K / m ≤ r
      · have := Nat.mul_le_mul_right m hge; omega
      · omega
    · intro hlt
      have h1 : (r + 1) * m ≤ (g - K / m) * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · rename_i hbge
    have hrm : K % m ≠ 0 := by omega
    have hgt0 : 1 ≤ g - K / m := by
      by_cases h0 : g ≤ K / m
      · have := Nat.mul_le_mul_left m h0; omega
      · omega
    have hmod_lt : K % m < m := Nat.mod_lt K hm
    have h2 : (g - K / m) * m = (g - K / m - 1) * m + m := by
      conv => lhs; rw [show g - K / m = (g - K / m - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    constructor
    · intro hlt; by_cases hge : g - (K / m + 1) ≤ r
      · have h1 : (g - K / m - 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega); omega
      · omega
    · intro hlt
      have h1 : (r + 1) * m ≤ (g - K / m - 1) * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem countOnesRange_openingWord_prefix {m g : Nat} (hm : 0 < m)
    (x : Fin (m * g) → Bool) {K : Nat} (hK : K ≤ m * g) :
    countOnesRange 0 (m * g - K) (openingWord m g x) =
      ((List.range m).map fun b => groupWeight m g x b - openTarget m K b).sum := by
  let Z := m * g - K
  have ⟨hbij, hmem⟩ := transpose_grid_nodup_mem (g := g) hm
  have hpre : countOnesRange 0 Z (openingWord m g x) =
      (List.range (m * g)).countP (fun idx => decide (idx < Z) && openingWord m g x idx) := by
    rw [countOnesRange_zero_eq_countP, range_split_eq (Nat.sub_le (m * g) K), List.countP_append, List.countP_map]
    have hL : (List.range Z).countP (fun idx => decide (idx < Z) && openingWord m g x idx) =
        (List.range Z).countP (openingWord m g x) :=
      List.countP_congr fun i hi => by rw [List.mem_range] at hi; simp [hi]
    have hR : (List.range (m * g - Z)).countP ((fun idx => decide (idx < Z) && openingWord m g x idx) ∘ fun i => Z + i) = 0 := by
      rw [List.countP_eq_zero]; intro i _; simp [Function.comp, show ¬(Z + i < Z) by omega]
    rw [hL, hR, Nat.add_zero]
  rw [hpre, countP_eq_of_nodup_mem List.nodup_range hbij hmem, List.countP_flatMap]
  congr 1; apply List.map_congr_left; intro b hb; rw [List.mem_range] at hb
  simp only [Function.comp]; rw [List.countP_map]
  have hcon : (List.range g).countP ((fun idx => decide (idx < Z) && openingWord m g x idx) ∘ fun r => r * m + b) =
      (List.range g).countP (fun r => decide (g - groupWeight m g x b ≤ r ∧ r < g - openTarget m K b)) := by
    apply List.countP_congr; intro r hr; rw [List.mem_range] at hr
    have hidx_lt : r * m + b < m * g := by
      have h1 : (r + 1) * m ≤ g * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm g m] at h1; omega
    have hmod : (r * m + b) % m = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hdiv : (r * m + b) / m = r := by rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]
    simp only [Function.comp, openingWord, hidx_lt, ↓reduceIte, hmod, hdiv]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, iff_true]
    dsimp only [Z]; rw [openTarget_cut_iff hm hK hb]; exact And.comm
  rw [hcon]
  have hcnt : ∀ n lo hi : Nat, hi ≤ n →
      (List.range n).countP (fun r => decide (lo ≤ r ∧ r < hi)) = hi - lo := fun n => by
    induction n with
    | zero => intro lo hi hhi; simp [show hi = 0 by omega]
    | succ s ih =>
      intro lo hi hhi
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hs : hi ≤ s
      · rw [ih lo hi hs]; simp [show ¬(s < hi) by omega]
      · have heq : hi = s + 1 := by omega
        subst heq
        have hprev : (List.range s).countP (fun r => decide (lo ≤ r ∧ r < s + 1)) =
            (List.range s).countP (fun r => decide (lo ≤ r ∧ r < s)) :=
          List.countP_congr fun r hr => by rw [List.mem_range] at hr; simp [hr, show r < s + 1 by omega]
        rw [hprev, ih lo s (Nat.le_refl s)]; by_cases hlo : lo ≤ s <;> simp [hlo] <;> omega
  have htb_le : openTarget m K b ≤ g := by
    unfold openTarget; have hdm := Nat.div_add_mod K m; split
    · by_cases h0 : g < K / m
      · have := Nat.mul_le_mul_left m (show g + 1 ≤ K / m by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
      · omega
    · have : K % m ≠ 0 := by omega
      by_cases h0 : g ≤ K / m
      · have := Nat.mul_le_mul_left m h0; omega
      · omega
  have hkw := groupWeight_le m g x b
  rw [hcnt g (g - groupWeight m g x b) (g - openTarget m K b) (Nat.sub_le _ _)]; omega

theorem two_mul_cutError_openingWord {m g K : Nat} (hm : 0 < m)
    {x : Fin (m * g) → Bool} (hwt : weight x = K) :
    2 * cutError (m * g) (openingWord m g x) = openDev m g K x := by
  have hK : K ≤ m * g := hwt ▸ weight_le (m * g) x
  have hones : countOnesRange 0 (m * g) (openingWord m g x) = K := by
    have h0 := countOnesRange_openingWord_prefix hm x (K := 0) (Nat.zero_le _)
    simp only [Nat.sub_zero, openTarget, Nat.zero_mod, Nat.zero_div, Nat.sub_zero] at h0
    have hmap : ((List.range m).map fun b => groupWeight m g x b - if b < m then 0 else 1) =
        (List.range m).map (groupWeight m g x) :=
      List.map_congr_left fun b hb => by rw [List.mem_range] at hb; simp [hb]
    rw [hmap, sum_groupWeight_eq_weight, hwt] at h0; exact h0
  have hzeros : countZerosRange 0 (m * g) (openingWord m g x) = m * g - K := by
    have := countOnesRange_add_zeros 0 (m * g) (openingWord m g x); omega
  have hce : cutError (m * g) (openingWord m g x) =
      ((List.range m).map fun b => groupWeight m g x b - openTarget m K b).sum := by
    unfold cutError; rw [hzeros]; exact countOnesRange_openingWord_prefix hm x hK
  have hsum_k : ((List.range m).map (groupWeight m g x)).sum = K := by rw [sum_groupWeight_eq_weight, hwt]
  have hsum_t : ((List.range m).map (openTarget m K)).sum = K := sum_openTarget m K hm
  have hbal : ∀ (l : List Nat) (a b : Nat → Nat),
      (l.map fun i => a i - b i).sum + (l.map b).sum = (l.map fun i => b i - a i).sum + (l.map a).sum ∧
      (l.map fun i => natAbsDiff (a i) (b i)).sum = (l.map fun i => a i - b i).sum + (l.map fun i => b i - a i).sum := by
    intro l a b; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hnd : natAbsDiff (a x) (b x) = if a x ≤ b x then b x - a x else a x - b x := rfl
      rw [hnd]; by_cases h : a x ≤ b x <;> simp [h] <;> omega
  have ⟨h1, h2⟩ := hbal (List.range m) (groupWeight m g x) (openTarget m K)
  unfold openDev; omega

end ReserveLiftOpeningWords

end
