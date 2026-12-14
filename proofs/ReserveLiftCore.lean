module

public import SubtreeBudget
public import ReserveSweep

/-!
# `ReserveLiftCore`: `cutError` and `Δ`-Metric Foundations

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides `cutError`, its equivalence with suffix zeros / `IsSorted` / `Δ(v, s_z)`,
monotonicity and `Δ`-nonexpansion under arbitrary in-range comparator networks,
triangle inequality, and `|e(u) - e(w)| ≤ Δ(u, w)`.
-/

@[expose] public section

namespace ReserveLiftCore

open SubtreeBudget SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep

def cutError (N : Nat) (v : Nat → Bool) : Nat :=
  countOnesRange 0 (countZerosRange 0 N v) v

theorem countOnesRange_eq_countP (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = (List.range len).countP (fun i => v (start + i)) := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ← ih]
    unfold countOnesRange; simp only [sumFin]; cases v (start + k) <;> simp

theorem countOnesRange_zero_eq_countP (len : Nat) (v : Nat → Bool) :
    countOnesRange 0 len v = (List.range len).countP v := by
  rw [countOnesRange_eq_countP]; exact List.countP_congr fun i _ => by rw [Nat.zero_add]

theorem countZerosRange_eq_countP (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v = (List.range len).countP (fun i => !v (start + i)) := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ← ih]
    unfold countZerosRange; simp only [sumFin]; cases v (start + k) <;> simp

theorem cutError_eq_suffix_zeros (N : Nat) (v : Nat → Bool) :
    cutError N v = countZerosRange (countZerosRange 0 N v) (N - countZerosRange 0 N v) v := by
  let z := countZerosRange 0 N v
  have hz : z ≤ N := countZerosRange_le 0 N v
  have hsp := countZerosRange_split 0 z (N - z) v
  rw [Nat.zero_add, Nat.add_sub_of_le hz] at hsp
  have hadd := countOnesRange_add_zeros 0 z v
  unfold cutError; dsimp only [z] at hsp hadd ⊢; omega

theorem cutError_le_ones (N : Nat) (v : Nat → Bool) : cutError N v ≤ countOnesRange 0 N v := by
  let z := countZerosRange 0 N v
  have hz : z ≤ N := countZerosRange_le 0 N v
  have hsp := countOnesRange_split 0 z (N - z) v
  rw [Nat.add_sub_of_le hz] at hsp; unfold cutError; dsimp only [z] at hsp; omega

theorem cutError_le_zeros (N : Nat) (v : Nat → Bool) : cutError N v ≤ countZerosRange 0 N v :=
  countOnesRange_le 0 _ v

theorem cutError_le (N : Nat) (v : Nat → Bool) : cutError N v ≤ N :=
  Nat.le_trans (cutError_le_zeros N v) (countZerosRange_le 0 N v)

theorem min_prefix_suffix_le_cutError {N c : Nat} (hc : c ≤ N) (v : Nat → Bool) :
    min (countOnesRange 0 c v) (countZerosRange c (N - c) v) ≤ cutError N v := by
  let z := countZerosRange 0 N v
  have hz : z ≤ N := countZerosRange_le 0 N v
  by_cases hcz : c ≤ z
  · have hsp := countOnesRange_split 0 c (z - c) v
    rw [Nat.add_sub_of_le hcz] at hsp
    have h1 : countOnesRange 0 c v ≤ cutError N v := by unfold cutError; dsimp only [z] at hsp; omega
    exact Nat.le_trans (Nat.min_le_left _ _) h1
  · have hsp := countZerosRange_split z (c - z) (N - c) v
    rw [show c - z + (N - c) = N - z by omega, show z + (c - z) = c by omega] at hsp
    rw [cutError_eq_suffix_zeros]
    have h2 : countZerosRange c (N - c) v ≤ countZerosRange z (N - z) v := by omega
    exact Nat.le_trans (Nat.min_le_right _ _) h2

theorem cutError_zero_iff_sorted (N : Nat) (v : Nat → Bool) :
    cutError N v = 0 ↔ IsSorted N v := by
  let z := countZerosRange 0 N v
  have hz : z ≤ N := countZerosRange_le 0 N v
  constructor
  · intro h0 i j hij hj hi
    have hpre : ∀ k, k < z → v k = false := fun k hk => by
      have hcp : (List.range z).countP v = 0 := by rw [← countOnesRange_zero_eq_countP]; exact h0
      have := List.countP_eq_zero.mp hcp k (List.mem_range.mpr hk)
      cases hv : v k
      · rfl
      · simp [hv] at this
    have hsuf : ∀ k, z ≤ k → k < N → v k = true := fun k hk1 hk2 => by
      have h0' : countZerosRange z (N - z) v = 0 := by rw [← cutError_eq_suffix_zeros]; exact h0
      have hcp : (List.range (N - z)).countP (fun idx => !v (z + idx)) = 0 := by
        rw [← countZerosRange_eq_countP]; exact h0'
      have := List.countP_eq_zero.mp hcp (k - z) (List.mem_range.mpr (by omega))
      rw [show z + (k - z) = k by omega] at this
      cases hv : v k
      · simp [hv] at this
      · rfl
    have hiz : z ≤ i := by
      by_cases hlt : i < z
      · have := hpre i hlt; rw [hi] at this; cases this
      · omega
    exact hsuf j (by omega) hj
  · intro hs
    by_cases h0 : cutError N v = 0
    · exact h0
    · exfalso
      have hcp1 : 0 < (List.range z).countP v := by
        rw [← countOnesRange_zero_eq_countP]; unfold cutError at h0; dsimp only [z]; omega
      have hcp2 : 0 < (List.range (N - z)).countP (fun idx => !v (z + idx)) := by
        rw [← countZerosRange_eq_countP, ← cutError_eq_suffix_zeros]; omega
      rcases List.countP_pos_iff.mp hcp1 with ⟨i, hi, hvi⟩
      rcases List.countP_pos_iff.mp hcp2 with ⟨j, hj, hvj⟩
      rw [List.mem_range] at hi hj
      have h1 := hs i (z + j) (by omega) (by omega) hvi
      simp [h1] at hvj

theorem applyCEs_isSorted_fix {N : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) {v : Nat → Bool} (hs : IsSorted N v) :
    ∀ i, i < N → applyCEs net v i = v i := by
  induction net generalizing v with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hstd (a, b) (List.Mem.head _)
    have hfix : ∀ i, i < N → applyCE a b v i = v i := fun i hi => by
      unfold applyCE
      by_cases hia : i = a
      · subst hia; simp only [↓reduceIte]
        cases hva : v i
        · rfl
        · simp [hs i b (by omega) hg.2 hva]
      · by_cases hib : i = b
        · subst hib; simp only [hia, ↓reduceIte]
          cases hva : v a
          · simp
          · simp [hs a i (by omega) hg.2 hva]
        · simp [hia, hib]
    have hs1 : IsSorted N (applyCE a b v) := fun i j hij hj hi => by
      rw [hfix j hj]; exact hs i j hij hj (by rwa [hfix i (by omega)] at hi)
    intro i hi
    rw [applyCEs, ih (fun g' hg' => hstd g' (List.Mem.tail _ hg')) hs1 i hi, hfix i hi]

theorem cutError_applyCEs_le {N : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    cutError N (applyCEs net v) ≤ cutError N v := by
  have hcons := countOnesRange_applyCEs_conserved (start := 0) (len := N)
    (fun g hg => by have := hstd g hg; omega) v
  have hz : countZerosRange 0 N (applyCEs net v) = countZerosRange 0 N v := by
    have h1 := countOnesRange_add_zeros 0 N (applyCEs net v)
    have h2 := countOnesRange_add_zeros 0 N v; omega
  unfold cutError; rw [hz]
  exact countOnesRange_applyCEs_prefix_le (fun g hg => (hstd g hg).1) v

theorem applyCE_monotone {N a b : Nat} (ha : a < N) (hb : b < N) {u w : Nat → Bool}
    (hle : ∀ i, i < N → u i = true → w i = true) :
    ∀ i, i < N → applyCE a b u i = true → applyCE a b w i = true := by
  intro i hi h; unfold applyCE at h ⊢
  by_cases hia : i = a
  · simp only [hia, ↓reduceIte, Bool.and_eq_true] at h ⊢; exact ⟨hle a ha h.1, hle b hb h.2⟩
  · by_cases hib : i = b
    · subst hib; simp only [hia, ↓reduceIte, Bool.or_eq_true] at h ⊢
      exact h.elim (fun h1 => Or.inl (hle a ha h1)) (fun h2 => Or.inr (hle i hi h2))
    · simp only [hia, hib, ↓reduceIte] at h ⊢; exact hle i hi h

theorem applyCEs_monotone {N : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < N ∧ g.2 < N) {u w : Nat → Bool}
    (hle : ∀ i, i < N → u i = true → w i = true) :
    ∀ i, i < N → applyCEs net u i = true → applyCEs net w i = true := by
  induction net generalizing u w with
  | nil => exact hle
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hin (a, b) (List.Mem.head _)
    exact ih (fun g' hg' => hin g' (List.Mem.tail _ hg')) (applyCE_monotone hg.1 hg.2 hle)

theorem countP_mono {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.countP_cons]; have h1 := ih (fun x hx => h x (List.Mem.tail _ hx))
    cases hpa : p a
    · simp; omega
    · simp [h a (List.Mem.head _) hpa]; omega

private theorem countP_and_not_eq_sub {N : Nat} {u m : Nat → Bool}
    (hle : ∀ i, i < N → m i = true → u i = true) :
    (List.range N).countP (fun i => u i && !m i) + countOnesRange 0 N m = countOnesRange 0 N u := by
  rw [countOnesRange_zero_eq_countP, countOnesRange_zero_eq_countP]
  suffices ∀ l : List Nat, (∀ i ∈ l, m i = true → u i = true) →
      l.countP (fun i => u i && !m i) + l.countP m = l.countP u from
    this (List.range N) (fun i hi => hle i (List.mem_range.mp hi))
  intro l hl; induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons]
    have hrest := ih (fun i hi => hl i (List.Mem.tail _ hi))
    have ha := hl a (List.Mem.head _)
    cases hu : u a <;> cases hm : m a <;> simp_all <;> omega

theorem deltaDisagree_symm (N : Nat) (u w : Nat → Bool) :
    deltaDisagree N u w = deltaDisagree N w u := by
  unfold deltaDisagree
  have h1 : (fun i => u i && !w i) = (fun i => !w i && u i) := by funext i; exact Bool.and_comm _ _
  have h2 : (fun i => !u i && w i) = (fun i => w i && !u i) := by funext i; exact Bool.and_comm _ _
  rw [h1, h2, Nat.max_comm]

theorem deltaDisagree_applyCEs_le {N : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < N ∧ g.2 < N) (u w : Nat → Bool) :
    deltaDisagree N (applyCEs net u) (applyCEs net w) ≤ deltaDisagree N u w := by
  let m : Nat → Bool := fun i => u i && w i
  have hmu : ∀ i, i < N → m i = true → u i = true := fun i _ h => (Bool.and_eq_true _ _ |>.mp h).1
  have hmw : ∀ i, i < N → m i = true → w i = true := fun i _ h => (Bool.and_eq_true _ _ |>.mp h).2
  have hcons := fun x => countOnesRange_applyCEs_conserved (start := 0) (len := N)
    (fun g hg => by have := hin g hg; omega) x
  have hdir : ∀ (a b : Nat → Bool), (∀ i, i < N → m i = true → a i = true) →
      (∀ i, i < N → m i = true → b i = true) →
      (∀ i, i < N → (a i && !b i) = (a i && !m i)) →
      (List.range N).countP (fun i => applyCEs net a i && !applyCEs net b i) ≤
        (List.range N).countP (fun i => a i && !b i) := by
    intro a b hma hmb hiff
    have hFma := applyCEs_monotone hin hma; have hFmb := applyCEs_monotone hin hmb
    have h1 := countP_mono (List.range N) (p := fun i => applyCEs net a i && !applyCEs net b i)
      (q := fun i => applyCEs net a i && !applyCEs net m i) fun i hi h => by
        rw [List.mem_range] at hi; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        refine ⟨h.1, ?_⟩
        cases hFm : applyCEs net m i
        · rfl
        · have := hFmb i hi hFm; rw [h.2] at this; cases this
    have h2 := countP_and_not_eq_sub hFma; have h3 := countP_and_not_eq_sub hma
    have h4 : (List.range N).countP (fun i => a i && !m i) = (List.range N).countP (fun i => a i && !b i) :=
      List.countP_congr fun i hi => by rw [hiff i (List.mem_range.mp hi)]
    have hca := hcons a; have hcm := hcons m; omega
  have hd1 := hdir u w hmu hmw fun i _ => by dsimp only [m]; cases u i <;> cases w i <;> rfl
  have hd2 := hdir w u hmw hmu fun i _ => by dsimp only [m]; cases u i <;> cases w i <;> rfl
  have hcomm1 : (fun i => !applyCEs net u i && applyCEs net w i) = (fun i => applyCEs net w i && !applyCEs net u i) := by
    funext i; exact Bool.and_comm _ _
  have hcomm2 : (fun i => !u i && w i) = (fun i => w i && !u i) := by funext i; exact Bool.and_comm _ _
  unfold deltaDisagree; rw [hcomm1, hcomm2]
  exact Nat.max_le.mpr ⟨Nat.le_trans hd1 (Nat.le_max_left _ _), Nat.le_trans hd2 (Nat.le_max_right _ _)⟩

theorem deltaDisagree_triangle (N : Nat) (u v w : Nat → Bool) :
    deltaDisagree N u w ≤ deltaDisagree N u v + deltaDisagree N v w := by
  have hadd : ∀ (p q r : Nat → Bool), (∀ i, p i = true → q i = true ∨ r i = true) →
      (List.range N).countP p ≤ (List.range N).countP q + (List.range N).countP r := by
    intro p q r h; suffices ∀ l : List Nat, l.countP p ≤ l.countP q + l.countP r from this (List.range N)
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      simp only [List.countP_cons]; cases hp : p a
      · simp; omega
      · rcases h a hp with hq | hr
        · simp [hq]; omega
        · simp [hr]; omega
  have h1 := hadd (fun i => u i && !w i) (fun i => u i && !v i) (fun i => v i && !w i)
    fun i h => by cases hu : u i <;> cases hv : v i <;> cases hw : w i <;> simp_all
  have h2 := hadd (fun i => !u i && w i) (fun i => !u i && v i) (fun i => !v i && w i)
    fun i h => by cases hu : u i <;> cases hv : v i <;> cases hw : w i <;> simp_all
  unfold deltaDisagree
  have := Nat.le_max_left ((List.range N).countP fun i => u i && !v i) ((List.range N).countP fun i => !u i && v i)
  have := Nat.le_max_right ((List.range N).countP fun i => u i && !v i) ((List.range N).countP fun i => !u i && v i)
  have := Nat.le_max_left ((List.range N).countP fun i => v i && !w i) ((List.range N).countP fun i => !v i && w i)
  have := Nat.le_max_right ((List.range N).countP fun i => v i && !w i) ((List.range N).countP fun i => !v i && w i)
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem range_split_eq {N z : Nat} (hz : z ≤ N) :
    List.range N = List.range z ++ (List.range (N - z)).map (fun i => z + i) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp only [List.getElem_range]
    by_cases hi : i < z
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp; omega

theorem cutError_diff_le_deltaDisagree (N : Nat) (u w : Nat → Bool) :
    cutError N u ≤ cutError N w + deltaDisagree N u w := by
  let z := countZerosRange 0 N u
  have hz : z ≤ N := countZerosRange_le 0 N u
  have hpre : countOnesRange 0 z u ≤ countOnesRange 0 z w + (List.range N).countP (fun i => u i && !w i) := by
    rw [countOnesRange_zero_eq_countP, countOnesRange_zero_eq_countP, range_split_eq hz, List.countP_append]
    suffices ∀ l : List Nat, l.countP u ≤ l.countP w + l.countP (fun i => u i && !w i) by
      have := this (List.range z); omega
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih => simp only [List.countP_cons]; cases u a <;> cases w a <;> simp <;> omega
  have hsuf : countZerosRange z (N - z) u ≤ countZerosRange z (N - z) w + (List.range N).countP (fun i => !u i && w i) := by
    rw [countZerosRange_eq_countP, countZerosRange_eq_countP, range_split_eq hz, List.countP_append, List.countP_map]
    have hcomp : ((fun i => !u i && w i) ∘ fun i => z + i) = fun i => !u (z + i) && w (z + i) := rfl
    rw [hcomp]
    suffices ∀ l : List Nat, l.countP (fun i => !u (z + i)) ≤ l.countP (fun i => !w (z + i)) + l.countP (fun i => !u (z + i) && w (z + i)) by
      have := this (List.range (N - z)); omega
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih => simp only [List.countP_cons]; cases u (z + a) <;> cases w (z + a) <;> simp <;> omega
  have hmin := min_prefix_suffix_le_cutError hz w
  have hd1 : (List.range N).countP (fun i => u i && !w i) ≤ deltaDisagree N u w := Nat.le_max_left _ _
  have hd2 : (List.range N).countP (fun i => !u i && w i) ≤ deltaDisagree N u w := Nat.le_max_right _ _
  have heq : cutError N u = countZerosRange z (N - z) u := cutError_eq_suffix_zeros N u
  have hce : cutError N u = countOnesRange 0 z u := rfl
  have hm : min (countOnesRange 0 z w) (countZerosRange z (N - z) w) = countOnesRange 0 z w ∨
      min (countOnesRange 0 z w) (countZerosRange z (N - z) w) = countZerosRange z (N - z) w := by
    by_cases h : countOnesRange 0 z w ≤ countZerosRange z (N - z) w
    · left; exact Nat.min_eq_left h
    · right; exact Nat.min_eq_right (by omega)
  rcases hm with hm | hm <;> omega

theorem cutError_eq_deltaDisagree_sorted (N : Nat) (v : Nat → Bool) :
    deltaDisagree N v (fun i => decide (countZerosRange 0 N v ≤ i)) = cutError N v := by
  let z := countZerosRange 0 N v
  have hz : z ≤ N := countZerosRange_le 0 N v
  have h1 : (List.range N).countP (fun i => v i && !decide (z ≤ i)) = cutError N v := by
    rw [range_split_eq hz, List.countP_append, List.countP_map]
    have hL : (List.range z).countP (fun i => v i && !decide (z ≤ i)) = countOnesRange 0 z v := by
      rw [countOnesRange_zero_eq_countP]; apply List.countP_congr; intro i hi
      rw [List.mem_range] at hi; simp [show ¬(z ≤ i) by omega]
    have hR : (List.range (N - z)).countP ((fun i => v i && !decide (z ≤ i)) ∘ fun i => z + i) = 0 := by
      rw [List.countP_eq_zero]; intro i _; simp [Function.comp]
    rw [hL, hR, Nat.add_zero]; rfl
  have h2 : (List.range N).countP (fun i => !v i && decide (z ≤ i)) = cutError N v := by
    rw [range_split_eq hz, List.countP_append, List.countP_map, cutError_eq_suffix_zeros]
    have hL : (List.range z).countP (fun i => !v i && decide (z ≤ i)) = 0 := by
      rw [List.countP_eq_zero]; intro i hi; rw [List.mem_range] at hi; simp [show ¬(z ≤ i) by omega]
    have hR : (List.range (N - z)).countP ((fun i => !v i && decide (z ≤ i)) ∘ fun i => z + i) =
        countZerosRange z (N - z) v := by
      rw [countZerosRange_eq_countP]; apply List.countP_congr; intro i _; simp [Function.comp]
    rw [hL, hR, Nat.zero_add]
  unfold deltaDisagree; rw [h1, h2, Nat.max_self]

end ReserveLiftCore

end
