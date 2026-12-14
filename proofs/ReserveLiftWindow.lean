module

public import ReserveLiftCore

/-!
# `ReserveLiftWindow`: Window Error, High-Sentinel Pruning, and Index-Label Routing

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides:
1. `global_cutError_of_window`: bounds global `cutError` by exterior loads plus local window error.
2. `pruneNet`, `cutError_pad_high`, and `cutError_pruneNet_eq`: high-sentinel padding/erasure.
3. `routeIndexLabels` and `routeIndexLabels_cutError_le_two_mul`: converts any arbitrary-port
   comparator circuit into an increasing-index standard network at most doubling local `cutError`
   (`paper/reserve_lift.tex`, Section 1 "Window junctions").
-/

@[expose] public section

namespace ReserveLiftWindow

open SubtreeBudget SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveLiftCore

/-! ### Section 1: Window-to-Global Error Bound -/

theorem global_cutError_of_window {M L U : Nat} (hLU : L ≤ U) (hUM : U ≤ M) (u : Nat → Bool) :
    cutError M u ≤ max (countOnesRange 0 L u) (countZerosRange U (M - U) u) +
      cutError (U - L) (fun i => u (L + i)) := by
  let p := countOnesRange 0 L u; let s := countZerosRange U (M - U) u
  let zm := countZerosRange L (U - L) u; let z := countZerosRange 0 M u
  have hz_le : z ≤ M := countZerosRange_le 0 M u
  have hzm_le : zm ≤ U - L := countZerosRange_le L (U - L) u
  have hzm_eq : countZerosRange 0 (U - L) (fun i => u (L + i)) = zm := sumFin_congr fun _ _ => by rw [Nat.zero_add]
  have hem_pre : cutError (U - L) (fun i => u (L + i)) = countOnesRange L zm u := by
    unfold cutError; rw [hzm_eq]; exact sumFin_congr fun _ _ => by rw [Nat.zero_add]
  have hem_suf : cutError (U - L) (fun i => u (L + i)) = countZerosRange (L + zm) (U - (L + zm)) u := by
    rw [cutError_eq_suffix_zeros, hzm_eq, show U - L - zm = U - (L + zm) by omega]
    exact sumFin_congr fun _ _ => by rw [Nat.add_assoc]
  have hz_split : z = countZerosRange 0 L u + zm + s := by
    have h1 := countZerosRange_split 0 U (M - U) u; have h2 := countZerosRange_split 0 L (U - L) u
    rw [Nat.zero_add, Nat.add_sub_of_le hUM] at h1; rw [Nat.zero_add, Nat.add_sub_of_le hLU] at h2; omega
  have hLp := countOnesRange_add_zeros 0 L u
  by_cases hps : p ≤ s
  · have hLz : L + zm ≤ z := by omega
    have hce : cutError M u = countZerosRange z (M - z) u := cutError_eq_suffix_zeros M u
    have h1 := countZerosRange_split (L + zm) (z - (L + zm)) (M - z) u
    have h2 := countZerosRange_split (L + zm) (U - (L + zm)) (M - U) u
    rw [show z - (L + zm) + (M - z) = M - (L + zm) by omega, show L + zm + (z - (L + zm)) = z by omega] at h1
    rw [show U - (L + zm) + (M - U) = M - (L + zm) by omega, show L + zm + (U - (L + zm)) = U by omega] at h2
    have := Nat.le_max_right p s; omega
  · have hzL : z ≤ L + zm := by omega
    have hce : cutError M u = countOnesRange 0 z u := rfl
    have h1 := countOnesRange_split 0 z (L + zm - z) u; have h2 := countOnesRange_split 0 L zm u
    rw [Nat.add_sub_of_le hzL] at h1; rw [Nat.zero_add] at h2; have := Nat.le_max_left p s; omega

/-! ### Section 2: High-Sentinel Pruning -/

def pruneNet (n : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter fun g => decide (g.2 < n)

theorem pruneNet_length_le (n : Nat) (net : List (Nat × Nat)) : (pruneNet n net).length ≤ net.length :=
  List.length_filter_le _ _

theorem pruneNet_valid {n : Nat} {net : List (Nat × Nat)} (hstd : ∀ g ∈ net, g.1 < g.2) :
    ∀ g ∈ pruneNet n net, g.1 < g.2 ∧ g.2 < n := by
  intro g hg; rw [pruneNet, List.mem_filter] at hg
  exact ⟨hstd g hg.1, decide_eq_true_eq.mp hg.2⟩

theorem applyCEs_pruneNet_eq {n : Nat} {net : List (Nat × Nat)} (hstd : ∀ g ∈ net, g.1 < g.2)
    (v : Nat → Bool) :
    let vPad : Nat → Bool := fun w => if w < n then v w else true
    ∀ w, w < n → applyCEs (pruneNet n net) v w = applyCEs net vPad w := by
  suffices ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
      (∀ g ∈ gs, g.1 < g.2) → (∀ w, w < n → u1 w = u2 w) → (∀ w, n ≤ w → u2 w = true) →
      ∀ w, w < n → applyCEs (pruneNet n gs) u1 w = applyCEs gs u2 w from
    this net v (fun w => if w < n then v w else true) hstd
      (fun w hw => by simp [hw]) (fun w hw => by simp [show ¬(w < n) by omega])
  intro gs; induction gs with
  | nil => intro _ _ _ h1 _ w hw; exact h1 w hw
  | cons g rest ih =>
    intro u1 u2 hst h1 h2 w hw
    have hg := hst g (List.Mem.head _); have hr := fun x hx => hst x (List.Mem.tail _ hx)
    simp only [pruneNet, List.filter_cons]
    by_cases hgn : g.2 < n
    · simp only [decide_eq_true hgn, applyCEs]
      exact ih _ _ hr (fun x hx => by
        unfold applyCE; have hga := h1 g.1 (by omega); have hgb := h1 g.2 hgn
        by_cases hx1 : x = g.1
        · simp [hx1, hga, hgb]
        · by_cases hx2 : x = g.2 <;> simp [hx1, hx2, hga, hgb, h1 x hx])
        (fun x hx => by unfold applyCE; simp [show x ≠ g.1 by omega, show x ≠ g.2 by omega, h2 x hx]) w hw
    · simp only [decide_eq_false hgn]
      exact ih _ _ hr (fun x hx => by
        unfold applyCE; have hgb := h2 g.2 (by omega)
        by_cases hx1 : x = g.1
        · rw [hx1]; simp [hgb, h1 g.1 (by omega)]
        · simp [hx1, show x ≠ g.2 by omega, h1 x hx])
        (fun x hx => by
          unfold applyCE; have hgb := h2 g.2 (by omega)
          by_cases hx1 : x = g.1
          · rw [hx1]; simp [hgb, h2 g.1 (by omega)]
          · by_cases hx2 : x = g.2
            · rw [hx2]; simp [Ne.symm (by omega : g.1 ≠ g.2), hgb]
            · simp [hx1, hx2, h2 x hx]) w hw

theorem cutError_pad_high {N M : Nat} (hNM : N ≤ M) (v : Nat → Bool) :
    cutError M (fun w => if w < N then v w else true) = cutError N v := by
  let vPad : Nat → Bool := fun w => if w < N then v w else true
  have hz : countZerosRange 0 M vPad = countZerosRange 0 N v := by
    have hsp := countZerosRange_split 0 N (M - N) vPad; rw [Nat.zero_add, Nat.add_sub_of_le hNM] at hsp
    have hL : countZerosRange 0 N vPad = countZerosRange 0 N v := countZerosRange_congr fun i hi => by simp [vPad, hi]
    have hR : countZerosRange N (M - N) vPad = 0 := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 0) fun i _ => by simp [vPad, show ¬(N + i < N) by omega], sumFin_const, Nat.mul_zero]
    omega
  unfold cutError; rw [hz]; have hzle := countZerosRange_le 0 N v
  exact countOnesRange_congr fun i hi => by simp only [Nat.zero_add, show i < N by omega, ↓reduceIte]

theorem cutError_pruneNet_eq {N M : Nat} (hNM : N ≤ M) {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < M) (v : Nat → Bool) :
    cutError N (applyCEs (pruneNet N net) v) = cutError M (applyCEs net (fun w => if w < N then v w else true)) := by
  let vPad : Nat → Bool := fun w => if w < N then v w else true
  have hhigh : ∀ w, N ≤ w → applyCEs net vPad w = true := by
    suffices ∀ (gs : List (Nat × Nat)) (u : Nat → Bool), (∀ g ∈ gs, g.1 < g.2) →
        (∀ w, N ≤ w → u w = true) → ∀ w, N ≤ w → applyCEs gs u w = true from
      this net vPad (fun g hg => (hstd g hg).1) (fun w hw => by simp [vPad, show ¬(w < N) by omega])
    intro gs; induction gs with
    | nil => intro _ _ h; exact h
    | cons g rest ih =>
      intro u hst hu; have hg := hst g (List.Mem.head _)
      apply ih _ (fun x hx => hst x (List.Mem.tail _ hx)); intro w hw; unfold applyCE
      by_cases h1 : w = g.1
      · rw [h1]; simp [hu g.1 (by omega), hu g.2 (by omega)]
      · by_cases h2 : w = g.2
        · rw [h2]; simp [Ne.symm (by omega : g.1 ≠ g.2), hu g.2 (by omega)]
        · simp [h1, h2, hu w hw]
  have hagree := applyCEs_pruneNet_eq (n := N) (fun g hg => (hstd g hg).1) v
  have heq : ∀ w, w < M → applyCEs net vPad w = (if w < N then applyCEs (pruneNet N net) v w else true) := fun w _ => by
    by_cases hw : w < N; · simp only [hw, ↓reduceIte]; exact (hagree w hw).symm
    · simp only [hw, ↓reduceIte]; exact hhigh w (by omega)
  have hce : cutError M (applyCEs net vPad) = cutError M (fun w => if w < N then applyCEs (pruneNet N net) v w else true) := by
    have hz := countZerosRange_congr (start := 0) (len := M) (u := applyCEs net vPad)
      (v := fun w => if w < N then applyCEs (pruneNet N net) v w else true) fun i hi => by rw [Nat.zero_add]; exact heq i hi
    unfold cutError; rw [hz]
    have hzle := countZerosRange_le 0 M (fun w => if w < N then applyCEs (pruneNet N net) v w else true)
    exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact heq i (by omega)
  rw [hce, cutError_pad_high hNM]

/-! ### Section 3: Window Junction Index-Label Routing -/

def swapAt (a b : Nat) (i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

private theorem swapAt_invol (a b i : Nat) : swapAt a b (swapAt a b i) = i := by
  unfold swapAt; by_cases h1 : i = a
  · rw [h1]; by_cases h2 : b = a <;> simp [h2]
  · by_cases h2 : i = b
    · rw [h2]; simp [show b ≠ a by omega]
    · simp [h1, h2]

private theorem isPerm_comp_swap {n a b : Nat} (ha : a < n) (hb : b < n)
    {lbl : Nat → Nat} (hlbl : IsPerm n lbl) : IsPerm n (fun i => lbl (swapAt a b i)) := by
  have hsw : ∀ i, i < n → swapAt a b i < n := fun i hi => by
    unfold swapAt; by_cases h1 : i = a
    · simp [h1, hb]
    · by_cases h2 : i = b
      · simp [h2, show b ≠ a by omega]; exact ha
      · simp [h1, h2, hi]
  refine ⟨fun i hi => hlbl.1 _ (hsw i hi), fun i j hi hj hij => ?_, fun y hy => ?_⟩
  · have h1 := hlbl.2.1 _ _ (hsw i hi) (hsw j hj) hij
    have h2 := congrArg (swapAt a b) h1; rwa [swapAt_invol, swapAt_invol] at h2
  · obtain ⟨k, hk, hky⟩ := hlbl.2.2 y hy
    exact ⟨swapAt a b k, hsw k hk, by dsimp only; rw [swapAt_invol]; exact hky⟩

def routeAux (lbl : Nat → Nat) : List (Nat × Nat) → List (Nat × Nat) × (Nat → Nat)
  | [] => ([], lbl)
  | (a, b) :: rest =>
    let u := lbl a; let w := lbl b
    let lbl' := if u ≤ w then lbl else fun i => lbl (swapAt a b i)
    let res := routeAux lbl' rest
    ((min u w, max u w) :: res.1, res.2)

def routeIndexLabels (net : List (Nat × Nat)) : List (Nat × Nat) × (Nat → Nat) :=
  routeAux id net

private theorem routeAux_spec {n : Nat} (net : List (Nat × Nat))
    (hnet : ∀ g ∈ net, g.1 < n ∧ g.2 < n ∧ g.1 ≠ g.2)
    (lbl : Nat → Nat) (hlbl : IsPerm n lbl) :
    (routeAux lbl net).1.length = net.length ∧
    (∀ g ∈ (routeAux lbl net).1, g.1 < g.2 ∧ g.2 < n) ∧
    IsPerm n (routeAux lbl net).2 ∧
    ∀ v : Nat → Bool, ∀ i, i < n →
      applyCEs (routeAux lbl net).1 v ((routeAux lbl net).2 i) = applyCEs net (fun j => v (lbl j)) i := by
  induction net generalizing lbl with
  | nil => exact ⟨rfl, fun _ h => (by cases h), hlbl, fun _ _ _ => rfl⟩
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hg := hnet (a, b) (List.Mem.head _); have hrest := fun g' hg' => hnet g' (List.Mem.tail _ hg')
    let u := lbl a; let w := lbl b
    have hu : u < n := hlbl.1 a hg.1; have hw : w < n := hlbl.1 b hg.2.1
    have huw : u ≠ w := fun h => hg.2.2 (hlbl.2.1 a b hg.1 hg.2.1 h)
    let lbl' : Nat → Nat := if u ≤ w then lbl else fun i => lbl (swapAt a b i)
    have hperm' : IsPerm n lbl' := by
      dsimp only [lbl']; split
      · exact hlbl
      · exact isPerm_comp_swap hg.1 hg.2.1 hlbl
    have hrec := ih hrest lbl' hperm'
    have hcons1 : (routeAux lbl ((a, b) :: rest)).1 = (min u w, max u w) :: (routeAux lbl' rest).1 := rfl
    have hcons2 : (routeAux lbl ((a, b) :: rest)).2 = (routeAux lbl' rest).2 := rfl
    rw [hcons1, hcons2]
    refine ⟨by simp [hrec.1], ?_, hrec.2.2.1, ?_⟩
    · intro g' hg'; cases hg' with
      | head => exact ⟨by omega, by omega⟩
      | tail _ hm => exact hrec.2.1 g' hm
    · intro v i hi
      simp only [applyCEs]
      rw [hrec.2.2.2 (applyCE (min u w) (max u w) v) i hi]
      have hcon : ∀ j, j < n → applyCE (min u w) (max u w) v (lbl' j) = applyCE a b (fun k => v (lbl k)) j := by
        intro j hj; dsimp only [lbl']; unfold applyCE
        by_cases hle : u ≤ w
        · simp only [hle, ↓reduceIte, Nat.min_eq_left hle, Nat.max_eq_right hle]
          by_cases hja : j = a
          · subst hja; simp [u, w]
          · by_cases hjb : j = b
            · subst hjb; simp [hja, u, w, huw.symm]
            · simp [hja, hjb, show lbl j ≠ u from fun h => hja (hlbl.2.1 j a hj hg.1 h),
                    show lbl j ≠ w from fun h => hjb (hlbl.2.1 j b hj hg.2.1 h)]
        · simp only [hle, ↓reduceIte, Nat.min_eq_right (by omega : w ≤ u), Nat.max_eq_left (by omega : w ≤ u)]
          unfold swapAt
          by_cases hja : j = a
          · subst hja; simp [u, w, Bool.and_comm]
          · by_cases hjb : j = b
            · subst hjb; simp [hja, u, w, huw, Bool.or_comm]
            · simp [hja, hjb, show lbl j ≠ u from fun h => hja (hlbl.2.1 j a hj hg.1 h),
                    show lbl j ≠ w from fun h => hjb (hlbl.2.1 j b hj hg.2.1 h)]
      have hcongr : ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
          (∀ g ∈ gs, g.1 < n ∧ g.2 < n) → (∀ j, j < n → u1 j = u2 j) →
          ∀ j, j < n → applyCEs gs u1 j = applyCEs gs u2 j := by
        intro gs; induction gs with
        | nil => intro _ _ _ h; exact h
        | cons g' rs ihr =>
          intro u1 u2 hin h; have hg' := hin g' (List.Mem.head _)
          exact ihr _ _ (fun x hx => hin x (List.Mem.tail _ hx)) fun j hj => by
            unfold applyCE; rw [h g'.1 hg'.1, h g'.2 hg'.2, h j hj]
      exact hcongr rest _ _ (fun g' hg' => by have := hrest g' hg'; omega) hcon i hi

private theorem countP_filter_ne {l : List Nat} {a : Nat} (hnd : l.Nodup) (ha : a ∈ l) (p : Nat → Bool) :
    l.countP p = (if p a then 1 else 0) + (l.filter (fun x => x != a)).countP p := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.countP_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hflt : xs.filter (fun y => y != x) = xs := by
        rw [List.filter_eq_self]; intro y hy; simp only [bne_iff_ne, ne_eq]
        intro heq; subst heq; exact hnd.1 hy
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hflt]; omega
    · have ha_xs : a ∈ xs := by cases ha with | head => exact absurd rfl hxa | tail _ h => exact h
      simp only [bne_iff_ne.mpr hxa, ↓reduceIte, List.countP_cons, ih hnd.2 ha_xs]; omega

theorem countP_eq_of_nodup_mem {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (p : Nat → Bool) : l1.countP p = l2.countP p := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons b _ => exact absurd ((heq b).mpr (List.Mem.head _)) (by simp)
  | cons a as ih =>
    rw [List.nodup_cons] at h1; have ha2 : a ∈ l2 := (heq a).mp (List.Mem.head _)
    rw [List.countP_cons, countP_filter_ne h2 ha2 p]
    have hmem : ∀ x, x ∈ as ↔ x ∈ l2.filter (fun y => y != a) := fun x => by
      rw [List.mem_filter, bne_iff_ne, ne_eq]; constructor
      · intro hx; exact ⟨(heq x).mp (List.Mem.tail _ hx), fun hxa => h1.1 (by rwa [← hxa])⟩
      · intro ⟨hx2, hne⟩; cases (heq x).mpr hx2 with | head => exact absurd rfl hne | tail _ h => exact h
    rw [ih h1.2 (h2.filter _) hmem]; omega

theorem countP_perm {n : Nat} {π : Nat → Nat} (hπ : IsPerm n π) (p : Nat → Bool) :
    (List.range n).countP (fun i => p (π i)) = (List.range n).countP p := by
  have hnd : ((List.range n).map π).Nodup := by
    suffices ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < n) → (l.map π).Nodup from
      this (List.range n) List.nodup_range (fun _ hx => List.mem_range.mp hx)
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
      intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2 (fun x hx => hall x (List.Mem.tail _ hx))⟩
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have := hπ.2.1 b a (hall b (List.Mem.tail _ hb)) (hall a (List.Mem.head _)) hba
      subst this; exact hnd.1 hb
  have hmem : ∀ y, y ∈ (List.range n).map π ↔ y ∈ List.range n := fun y => by
    rw [List.mem_map, List.mem_range]; constructor
    · rintro ⟨i, hi, rfl⟩; exact hπ.1 i (List.mem_range.mp hi)
    · intro hy; obtain ⟨i, hi, hiy⟩ := hπ.2.2 y hy; exact ⟨i, List.mem_range.mpr hi, hiy⟩
  have hmap := List.countP_map (f := π) (p := p) (l := List.range n)
  change (List.range n).countP (p ∘ π) = (List.range n).countP p
  rw [← hmap]; exact countP_eq_of_nodup_mem hnd List.nodup_range hmem p

theorem deltaDisagree_perm {n : Nat} {π : Nat → Nat} (hπ : IsPerm n π) (u w : Nat → Bool) :
    deltaDisagree n (fun i => u (π i)) (fun i => w (π i)) = deltaDisagree n u w := by
  unfold deltaDisagree; rw [countP_perm hπ (fun i => u i && !w i), countP_perm hπ (fun i => !u i && w i)]

theorem routeIndexLabels_cutError_le_two_mul {n eps : Nat} {net : List (Nat × Nat)}
    (hnet : ∀ g ∈ net, g.1 < n ∧ g.2 < n ∧ g.1 ≠ g.2)
    (herr : ∀ x : Nat → Bool, cutError n (applyCEs net x) ≤ eps) :
    let stdNet := (routeIndexLabels net).1
    stdNet.length = net.length ∧ (∀ g ∈ stdNet, g.1 < g.2 ∧ g.2 < n) ∧
    ∀ v : Nat → Bool, cutError n (applyCEs stdNet v) ≤ 2 * eps := by
  have hid : IsPerm n id := ⟨fun _ hi => hi, fun _ _ _ _ h => h, fun y hy => ⟨y, hy, rfl⟩⟩
  have ⟨hlen, hval, hπ, heval⟩ := routeAux_spec net hnet id hid
  let stdNet := (routeIndexLabels net).1; let π := (routeIndexLabels net).2
  change stdNet.length = net.length at hlen
  change ∀ g ∈ stdNet, g.1 < g.2 ∧ g.2 < n at hval
  change IsPerm n π at hπ
  have heval' : ∀ v : Nat → Bool, ∀ i, i < n → applyCEs stdNet v (π i) = applyCEs net v i := heval
  refine ⟨hlen, hval, fun v => ?_⟩
  let z := countZerosRange 0 n v; let sz : Nat → Bool := fun i => decide (z ≤ i)
  have hsz_sorted : IsSorted n sz := fun i j hij _ hi => by simp only [sz, decide_eq_true_eq] at hi ⊢; omega
  have hsz_z : countZerosRange 0 n sz = z := by
    have hz_le : z ≤ n := countZerosRange_le 0 n v
    rw [countZerosRange_eq_countP, range_split_eq hz_le, List.countP_append, List.countP_map]
    have hL : (List.range z).countP (fun i => !sz (0 + i)) = z := by
      rw [List.countP_congr (q := fun _ => true) (fun i hi => by rw [List.mem_range] at hi; simp [sz, show ¬(z ≤ i) by omega]),
          List.countP_true, List.length_range]
    have hR : (List.range (n - z)).countP ((fun i => !sz (0 + i)) ∘ fun i => z + i) = 0 := by
      rw [List.countP_eq_zero]; intro i _; simp [Function.comp, sz]
    rw [hL, hR, Nat.add_zero]
  have hcz : ∀ (gs : List (Nat × Nat)) (u : Nat → Bool), (∀ g ∈ gs, g.1 < n ∧ g.2 < n) →
      countZerosRange 0 n (applyCEs gs u) = countZerosRange 0 n u := fun gs u hin => by
    have h1 := countOnesRange_applyCEs_conserved (start := 0) (len := n) (fun g hg => by have := hin g hg; omega) u
    have h2 := countOnesRange_add_zeros 0 n (applyCEs gs u); have h3 := countOnesRange_add_zeros 0 n u; omega
  have hcons_std : countZerosRange 0 n (applyCEs stdNet v) = z := hcz stdNet v (fun g hg => by have := hval g hg; omega)
  have hcons_net : countZerosRange 0 n (applyCEs net v) = z := hcz net v (fun g hg => by have := hnet g hg; omega)
  have hcons_sz : countZerosRange 0 n (applyCEs net sz) = z := (hcz net sz (fun g hg => by have := hnet g hg; omega)).trans hsz_z
  have hfix : ∀ i, i < n → applyCEs net sz i = sz (π i) := fun i hi => by
    rw [← heval' sz i hi, applyCEs_isSorted_fix hval hsz_sorted (π i) (hπ.1 i hi)]
  have hd_eq : deltaDisagree n (applyCEs stdNet v) sz = deltaDisagree n (applyCEs net v) (applyCEs net sz) := by
    rw [← deltaDisagree_perm hπ (applyCEs stdNet v) sz]; unfold deltaDisagree; congr 1
    · exact List.countP_congr fun i hi => by rw [List.mem_range] at hi; dsimp only; rw [heval' v i hi, hfix i hi]
    · exact List.countP_congr fun i hi => by rw [List.mem_range] at hi; dsimp only; rw [heval' v i hi, hfix i hi]
  have htri := deltaDisagree_triangle n (applyCEs net v) sz (applyCEs net sz)
  have he1 : deltaDisagree n (applyCEs net v) sz = cutError n (applyCEs net v) := by
    have := cutError_eq_deltaDisagree_sorted n (applyCEs net v); rwa [hcons_net] at this
  have he2 : deltaDisagree n sz (applyCEs net sz) = cutError n (applyCEs net sz) := by
    rw [deltaDisagree_symm]; have := cutError_eq_deltaDisagree_sorted n (applyCEs net sz); rwa [hcons_sz] at this
  have he0 : deltaDisagree n (applyCEs stdNet v) sz = cutError n (applyCEs stdNet v) := by
    have := cutError_eq_deltaDisagree_sorted n (applyCEs stdNet v); rwa [hcons_std] at this
  have hle1 := herr v; have hle2 := herr sz; change cutError n (applyCEs stdNet v) ≤ 2 * eps; omega

end ReserveLiftWindow

end
