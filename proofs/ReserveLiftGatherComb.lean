module

public import ReserveLiftWindow
public import SubtreeBudgetPerm

/-! # `ReserveLiftGatherComb`: Group Repeat Counting & Max+Min Extraction Gadget -/

@[expose] public section

namespace ReserveLiftGatherComb

open SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm SubQuadraticSort
open ReserveSweepBase ReserveLiftCore ReserveLiftWindow

/-! ### Section 1: Contiguous Group Partition of `Fin m` -/

def numGroups (m g : Nat) : Nat := m / g
def groupOf (m g : Nat) (j : Fin m) : Nat := min (j.val / g) (m / g - 1)

theorem groupOf_lt {m g : Nat} (hgm : g ≤ m) (hg : 0 < g) (j : Fin m) : groupOf m g j < numGroups m g := by
  have := Nat.div_pos hgm hg; unfold groupOf numGroups; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)

private theorem countP_range_interval {n lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ n) :
    (List.range n).countP (fun i => decide (lo ≤ i ∧ i < hi)) = hi - lo := by
  rw [range_split_eq h2, range_split_eq h1, List.countP_append, List.countP_append, List.countP_map, List.countP_map]
  have hL : (List.range lo).countP (fun i => decide (lo ≤ i ∧ i < hi)) = 0 := List.countP_eq_zero.mpr fun i h => by have := List.mem_range.mp h; simp; omega
  have hM : (List.range (hi - lo)).countP ((fun i => decide (lo ≤ i ∧ i < hi)) ∘ fun i => lo + i) = hi - lo := by
    rw [List.countP_congr (q := fun _ => true) fun i h => by have := List.mem_range.mp h; simp; omega, List.countP_true, List.length_range]
  have hR : (List.range (n - hi)).countP ((fun i => decide (lo ≤ i ∧ i < hi)) ∘ fun i => hi + i) = 0 := List.countP_eq_zero.mpr fun _ _ => by simp
  omega

theorem groupSize_bounds {m g c : Nat} (hg : 0 < g) (hc : c < numGroups m g) :
    g ≤ (List.finRange m).countP (fun j => groupOf m g j == c) ∧
    (List.finRange m).countP (fun j => groupOf m g j == c) < 2 * g := by
  unfold numGroups at hc
  have hdiv_le : (m / g) * g ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le m g
  have hdiv_lt : m < (m / g + 1) * g := by have := Nat.div_add_mod m g; have := Nat.mod_lt m hg; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / g) g]; omega
  have heq : (List.finRange m).countP (fun j => groupOf m g j == c) = (List.range m).countP (fun i => decide (min (i / g) (m / g - 1) = c)) := by
    rw [← show (List.finRange m).map Fin.val = List.range m by apply List.ext_getElem <;> simp, List.countP_map]; rfl
  rw [heq]; by_cases hl : c < m / g - 1
  · have hcon := List.countP_congr (l := List.range m) (p := fun i => decide (min (i / g) (m / g - 1) = c))
      (q := fun i => decide (c * g ≤ i ∧ i < (c + 1) * g)) fun i _ => by
        have := Nat.le_div_iff_mul_le hg (x := c) (y := i); have := Nat.div_lt_iff_lt_mul hg (x := i) (y := c + 1)
        simp [show min (i / g) (m / g - 1) = c ↔ c * g ≤ i ∧ i < (c + 1) * g by omega]
    rw [hcon, countP_range_interval (by rw [Nat.add_mul, Nat.one_mul]; omega) (Nat.le_trans (Nat.mul_le_mul_right g (by omega)) hdiv_le), Nat.add_mul, Nat.one_mul]; omega
  · have hcon := List.countP_congr (l := List.range m) (p := fun i => decide (min (i / g) (m / g - 1) = c))
      (q := fun i => decide (c * g ≤ i ∧ i < m)) fun i hi' => by
        have := List.mem_range.mp hi'; have := Nat.le_div_iff_mul_le hg (x := c) (y := i)
        simp [show min (i / g) (m / g - 1) = c ↔ c * g ≤ i ∧ i < m by omega]
    rw [hcon, countP_range_interval (Nat.le_trans (Nat.mul_le_mul_right g (by omega)) hdiv_le) (Nat.le_refl m)]
    have h1 : (c + 1) * g = (m / g) * g := congrArg (· * g) (by omega)
    have h2 : (c + 2) * g = (m / g + 1) * g := congrArg (· * g) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.add_mul] at h2; omega

def groupRepeats (m g : Nat) (y : Fin m → Bool) : Nat :=
  weight y - (List.range (numGroups m g)).countP (fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c)))

/-! ### Section 2: Combinatorial Repeat-Count & Permutation Bounds -/

def countRepeatBad (m g k l : Nat) : Nat :=
  (wordsOfWeight m k).countP (fun y => decide (l ≤ groupRepeats m g y))

private theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with | nil => exact Nat.zero_le _ | cons a as ih =>
    rw [List.nodup_cons] at hnd; have ha := hsub a (List.Mem.head _)
    have := ih hnd.2 (l2 := l2.erase a) fun x hx => (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr (hsub x (List.Mem.tail _ hx))
    have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; simp only [List.length_cons]; omega
private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with | nil => exact List.nodup_nil | cons a as ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 fun x hx y hy h => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) h⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; have := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hba; subst this; exact hnd.1 hb
private theorem nodup_allWords (n : Nat) : (allWords n).Nodup := by
  induction n with | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩ | succ m ih =>
    unfold allWords; rw [List.nodup_append]
    have hsnoc : ∀ b (x y : Fin m → Bool), snocWord x b = snocWord y b → x = y := fun b x y h => funext fun i => by simpa [snocWord, i.isLt] using congrFun h ⟨i.val, by omega⟩
    refine ⟨nodup_map_of_inj ih fun x _ y _ h => hsnoc false x y h, nodup_map_of_inj ih fun x _ y _ h => hsnoc true x y h, fun u hu v hv heq => ?_⟩
    subst heq; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩; rcases List.mem_map.mp hv with ⟨y, _, hxy⟩
    have := congrFun hxy (Fin.last m); simp [snocWord, Fin.last] at this
private theorem choose_mono_left {a b r : Nat} (h : a ≤ b) : choose a r ≤ choose b r := by
  induction b with | zero => rw [show a = 0 by omega]; exact Nat.le_refl _ | succ m ih =>
    by_cases ham : a = m + 1; · rw [ham]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by cases r with | zero => simp [choose] | succ j => change choose m (j + 1) ≤ choose m j + choose m (j + 1); omega)
private def sublistsOfLen {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]] | [], _ + 1 => [] | x :: xs, r + 1 => (sublistsOfLen xs r).map (x :: ·) ++ sublistsOfLen xs (r + 1)
private theorem sublistsOfLen_length {α : Type} (xs : List α) (r : Nat) : (sublistsOfLen xs r).length = choose xs.length r := by
  induction xs generalizing r with | nil => cases r <;> rfl | cons x xs ih => cases r with | zero => rfl | succ j => simp [sublistsOfLen, choose, ih]
private theorem filter_mem_sublistsOfLen {α : Type} (xs : List α) (p : α → Bool) : xs.filter p ∈ sublistsOfLen xs (xs.countP p) := by
  induction xs with | nil => simp [sublistsOfLen] | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]; cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; cases hcnt : xs.countP p with
      | zero => simp [List.length_eq_zero_iff.mp (by rw [← List.countP_eq_length_filter]; exact hcnt), sublistsOfLen]
      | succ r => rw [hcnt] at ih; exact List.mem_append_right _ ih
    · simp only [↓reduceIte, sublistsOfLen, List.mem_append, List.mem_map]; exact Or.inl ⟨xs.filter p, ih, rfl⟩
private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat) (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with | nil => simp | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; have := h a (List.Mem.head _); have := ih fun x hx => h x (List.Mem.tail _ hx); omega
private theorem countP_split_sub {α : Type} (xs : List α) {p q : α → Bool} (hpq : ∀ x, p x = true → q x = true) :
    xs.countP p + xs.countP (fun x => q x && !p x) = xs.countP q := by
  induction xs with | nil => rfl | cons a as ih =>
    simp only [List.countP_cons]; cases hpa : p a
    · cases q a <;> simp <;> omega
    · simp [hpq a hpa]; omega
private theorem weight_of_nodup {m : Nat} {L : List (Fin m)} (hnd : L.Nodup) : weight (fun j => L.any (· == j)) = L.length := by
  unfold weight; rw [List.countP_eq_length_filter]
  exact Nat.le_antisymm
    (length_le_of_nodup_subset ((List.nodup_finRange m).filter _) fun j hj => by rcases List.any_eq_true.mp (List.mem_filter.mp hj).2 with ⟨x, hx, hxj⟩; rwa [beq_iff_eq.mp hxj] at hx)
    (length_le_of_nodup_subset hnd fun j hj => List.mem_filter.mpr ⟨List.mem_finRange j, List.any_eq_true.mpr ⟨j, hj, by simp⟩⟩)

private theorem exists_support_of_repeats {m g k l : Nat} (hg : 0 < g) (hgm : g ≤ m) (hlk : l ≤ k)
    {y : Fin m → Bool} (hyw : weight y = k) (hyrep : l ≤ groupRepeats m g y) :
    ∃ A : Fin m → Bool, weight A = k - l ∧ (∀ j, A j = true → y j = true) ∧
      (∀ j, y j = true → ∃ i, A i = true ∧ groupOf m g i = groupOf m g j) := by
  let isFirst : Fin m → Bool := fun j => y j && !((List.finRange m).any (fun i => decide (i.val < j.val) && y i && (groupOf m g i == groupOf m g j)))
  have hfy : ∀ j, isFirst j = true → y j = true := fun j h => (Bool.and_eq_true _ _ |>.mp h).1
  have hf_hit : ∀ j, y j = true → ∃ i, isFirst i = true ∧ groupOf m g i = groupOf m g j := by
    suffices ∀ n (j : Fin m), j.val < n → y j = true → ∃ i, isFirst i = true ∧ groupOf m g i = groupOf m g j from fun j hj => this m j j.isLt hj
    intro n; induction n with | zero => intro j hj; omega | succ t ih =>
      intro j hjt hj; by_cases hf : isFirst j = true; · exact ⟨j, hf, rfl⟩
      · have hne : (List.finRange m).any (fun i => decide (i.val < j.val) && y i && (groupOf m g i == groupOf m g j)) = true := by
          simp only [isFirst, hj, Bool.true_and, Bool.not_eq_true'] at hf; cases h : (List.finRange m).any _ <;> simp_all
        rcases List.any_eq_true.mp hne with ⟨i, _, hi⟩; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
        obtain ⟨i0, hi0, hgi0⟩ := ih i (by omega) hi.1.2; exact ⟨i0, hi0, hgi0.trans hi.2⟩
  let F := (List.finRange m).filter isFirst
  have hf_le_hit : weight isFirst ≤ (List.range (numGroups m g)).countP (fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c))) := by
    have hlt_no : ∀ a ∈ F, ∀ b ∈ F, groupOf m g a = groupOf m g b → ¬(a.val < b.val) := fun a ha b hb hgab hlt => by
      have hb' := (List.mem_filter.mp hb).2; simp only [isFirst, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hb'
      have := hb'.2 a (List.mem_finRange a); simp [hlt, hfy a (List.mem_filter.mp ha).2, hgab] at this
    have hinj : ∀ a ∈ F, ∀ b ∈ F, groupOf m g a = groupOf m g b → a = b := fun a ha b hb hgab => Fin.ext (by have := hlt_no a ha b hb hgab; have := hlt_no b hb a ha hgab.symm; omega)
    have := length_le_of_nodup_subset (nodup_map_of_inj ((List.nodup_finRange m).filter _) hinj) (l2 := (List.range (numGroups m g)).filter (fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c)))) fun c hc => by
      rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (groupOf_lt hgm hg j), List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [hfy j (List.mem_filter.mp hj).2]⟩⟩
    rw [List.length_map] at this; simpa only [F, weight, List.countP_eq_length_filter] using this
  have hf_le_kl : weight isFirst ≤ k - l := by
    by_cases hl0 : l = 0; · subst hl0; rw [Nat.sub_zero, ← hyw]; exact countP_mono _ fun j _ h => hfy j h
    · unfold groupRepeats at hyrep; omega
  let extra := (List.finRange m).filter (fun j => y j && !isFirst j)
  have hsp : weight isFirst + extra.length = k := by rw [← hyw, ← List.countP_eq_length_filter]; exact countP_split_sub (List.finRange m) hfy
  let L := F ++ extra.take ((k - l) - weight isFirst)
  have hL_nd : L.Nodup := List.nodup_append.mpr ⟨(List.nodup_finRange m).filter _, ((List.nodup_finRange m).filter _).take, fun a ha b hb hab => by
    subst hab; have h1 := (List.mem_filter.mp ha).2; have h2 := (List.mem_filter.mp (List.mem_of_mem_take hb)).2; simp [h1] at h2⟩
  have hL_len : L.length = k - l := by have hF : F.length = weight isFirst := List.countP_eq_length_filter.symm; simp only [L, List.length_append, List.length_take, hF]; omega
  refine ⟨fun j => L.any (· == j), (weight_of_nodup hL_nd).trans hL_len, fun j h => ?_, fun j hj => ?_⟩
  · rcases List.any_eq_true.mp h with ⟨x, hx, hxj⟩; rw [beq_iff_eq.mp hxj] at hx
    rcases List.mem_append.mp hx with h1 | h2; · exact hfy j (List.mem_filter.mp h1).2
    · exact (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_of_mem_take h2)).2).1
  · obtain ⟨i, hi, hgi⟩ := hf_hit j hj; exact ⟨i, List.any_eq_true.mpr ⟨i, List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩), by simp⟩, hgi⟩

theorem countRepeatBad_le_choose_mul {m g k l : Nat} (hg : 0 < g) (hgm : g ≤ m) (hlk : l ≤ k) (_hkm : k ≤ m) :
    countRepeatBad m g k l ≤ choose m (k - l) * choose (2 * g * k) l := by
  classical
  let H : (Fin m → Bool) → List (Fin m) := fun A => (List.finRange m).filter (fun j => !A j && (List.finRange m).any (fun i => A i && (groupOf m g i == groupOf m g j)))
  let cover : (Fin m → Bool) → List (Fin m → Bool) := fun A => (sublistsOfLen (H A) l).map (fun S j => A j || S.any (· == j))
  have hcov_len : ∀ A ∈ wordsOfWeight m (k - l), (cover A).length ≤ choose (2 * g * k) l := fun A hA => by
    have hAw : weight A = k - l := beq_iff_eq.mp (List.mem_filter.mp hA).2
    let dom := ((List.finRange m).filter A).flatMap fun i => (List.finRange m).filter (fun j => groupOf m g j == groupOf m g i)
    have hH1 : (H A).length ≤ dom.length := length_le_of_nodup_subset ((List.nodup_finRange m).filter _) fun j hj => by
      simp only [H, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hj
      rcases hj.2 with ⟨i, hAi, hgi⟩; exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hAi⟩, List.mem_filter.mpr ⟨List.mem_finRange j, beq_iff_eq.mpr hgi.symm⟩⟩
    have hH2 : dom.length ≤ (k - l) * (2 * g) := by
      rw [← hAw]; unfold weight; rw [List.countP_eq_length_filter]
      exact length_flatMap_le _ _ (2 * g) fun i _ => by rw [← List.countP_eq_length_filter]; exact Nat.le_of_lt (groupSize_bounds hg (groupOf_lt hgm hg i)).2
    have hkl : (k - l) * (2 * g) ≤ k * (2 * g) := Nat.mul_le_mul_right _ (Nat.sub_le k l)
    simp only [cover, List.length_map, sublistsOfLen_length]; exact choose_mono_left (by rw [Nat.mul_comm (2 * g) k]; omega)
  have hmem_cov : ∀ y ∈ (wordsOfWeight m k).filter (fun y => decide (l ≤ groupRepeats m g y)), y ∈ (wordsOfWeight m (k - l)).flatMap cover := fun y hy => by
    rw [List.mem_filter] at hy; have hyw : weight y = k := beq_iff_eq.mp (List.mem_filter.mp hy.1).2
    obtain ⟨A, hAw, hAy, hAhit⟩ := exists_support_of_repeats hg hgm hlk hyw (decide_eq_true_eq.mp hy.2)
    rw [List.mem_flatMap]; refine ⟨A, mem_wordsOfWeight hAw, ?_⟩; simp only [cover, List.mem_map]; let S := (H A).filter y
    have hS_iff : ∀ j : Fin m, j ∈ S ↔ y j = true ∧ A j = false := fun j => by
      simp only [S, H, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq]
      exact ⟨fun ⟨⟨hAj, _⟩, hyj⟩ => ⟨hyj, hAj⟩, fun ⟨hyj, hAj⟩ => by obtain ⟨i, hi, hgi⟩ := hAhit j hyj; exact ⟨⟨hAj, ⟨i, hi, hgi⟩⟩, hyj⟩⟩
    have hS_cnt : (H A).countP y = l := by
      have h1 : S.length = ((List.finRange m).filter (fun j => y j && !A j)).length := Nat.le_antisymm
        (length_le_of_nodup_subset (((List.nodup_finRange m).filter _).filter _) fun j hj => by have ⟨hyj, hAj⟩ := (hS_iff j).mp hj; exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hyj, hAj]⟩)
        (length_le_of_nodup_subset ((List.nodup_finRange m).filter _) fun j hj => by have h := (List.mem_filter.mp hj).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact (hS_iff j).mpr h)
      have h2 := countP_split_sub (List.finRange m) hAy
      rw [List.countP_eq_length_filter]; change S.length = l; rw [h1, ← List.countP_eq_length_filter]; unfold weight at hAw hyw; omega
    refine ⟨S, hS_cnt ▸ filter_mem_sublistsOfLen (H A) y, funext fun j => ?_⟩
    cases hAj : A j
    · cases hyj : y j
      · simp only [Bool.false_or]; exact List.any_eq_false.mpr fun x hx => by simp only [beq_iff_eq]; intro hxj; subst hxj; have := ((hS_iff x).mp hx).1; rw [hyj] at this; cases this
      · exact List.any_eq_true.mpr ⟨j, (hS_iff j).mpr ⟨hyj, hAj⟩, by simp⟩
    · simp [hAy j hAj]
  have h1 := length_le_of_nodup_subset (((nodup_allWords m).filter _).filter _) hmem_cov
  have h2 := length_flatMap_le (wordsOfWeight m (k - l)) cover (choose (2 * g * k) l) hcov_len
  rw [wordsOfWeight_length] at h2; unfold countRepeatBad; rw [List.countP_eq_length_filter]; exact Nat.le_trans h1 h2

theorem two_pow_mul_choose_le {m g k l : Nat} (hg : 0 < g) (hl : 0 < l) (hlk : l ≤ k) (hkm : k ≤ m)
    (hcond : 12 * g * k * k ≤ (m - k) * l) : 2 ^ l * (choose m (k - l) * choose (2 * g * k) l) ≤ choose m k := by
  have hshift : ∀ d j, j + d ≤ k → choose m j * (m - k) ^ d ≤ choose m (j + d) * k ^ d := by
    intro d; induction d with | zero => intro j _; simp | succ d ih =>
      intro j hjd
      have hstep : choose m (j + d) * (m - k) ≤ choose m (j + d + 1) * k :=
        calc choose m (j + d) * (m - k) ≤ choose m (j + d) * (m - (j + d)) := Nat.mul_le_mul_left _ (by omega)
          _ = choose m (j + d + 1) * (j + d + 1) := choose_step (by omega)
          _ ≤ choose m (j + d + 1) * k := Nat.mul_le_mul_left _ (by omega)
      calc choose m j * (m - k) ^ (d + 1) = (choose m j * (m - k) ^ d) * (m - k) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ (choose m (j + d) * k ^ d) * (m - k) := Nat.mul_le_mul_right _ (ih j (by omega))
        _ = (choose m (j + d) * (m - k)) * k ^ d := by simp only [Nat.mul_assoc, Nat.mul_comm (k ^ d)]
        _ ≤ (choose m (j + d + 1) * k) * k ^ d := Nat.mul_le_mul_right _ hstep
        _ = choose m (j + (d + 1)) * k ^ (d + 1) := by rw [Nat.pow_succ, show j + d + 1 = j + (d + 1) by omega]; simp only [Nat.mul_assoc, Nat.mul_comm k]
  have h1 : choose m (k - l) * (m - k) ^ l ≤ choose m k * k ^ l := by simpa [Nat.sub_add_cancel hlk] using hshift l (k - l) (by omega)
  have hgk : 0 < 12 * g * k * k := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hg) (by omega)) (by omega)
  have hmk : 0 < m - k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hcond; omega
  have hmul : (2 ^ l * (choose m (k - l) * choose (2 * g * k) l)) * ((m - k) ^ l * l ^ l) ≤ choose m k * ((m - k) ^ l * l ^ l) :=
    calc _ = (choose m (k - l) * (m - k) ^ l) * (2 ^ l * (choose (2 * g * k) l * l ^ l)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (choose m k * k ^ l) * (2 ^ l * (3 * (2 * g * k)) ^ l) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (choose_mul_pow_le (2 * g * k) l))
      _ = choose m k * (12 * g * k * k) ^ l := by rw [Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow]; congr 2; grind
      _ ≤ choose m k * ((m - k) * l) ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcond l)
      _ = choose m k * ((m - k) ^ l * l ^ l) := by rw [Nat.mul_pow]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.pow_pos hmk) (Nat.pow_pos hl))

theorem perms_repeat_bad_le {m g k l : Nat} (hg : 0 < g) (hgm : g ≤ m) (hl : 0 < l) (hlk : l ≤ k)
    (hkm : k ≤ m) (hcond : 12 * g * k * k ≤ (m - k) * l) (x : Fin m → Bool) (hx : weight x = k) :
    2 ^ l * (perms m).countP (fun π => decide (l ≤ groupRepeats m g (x ∘ π))) ≤ fact m := by
  have hsum := perms_sum_eq_words x (fun y => if decide (l ≤ groupRepeats m g y) then (1 : Rat) else 0)
  rw [sumListRat_ind_eq_countP, sumListRat_ind_eq_countP, hx] at hsum
  have hnat : (perms m).countP (fun π => decide (l ≤ groupRepeats m g (x ∘ π))) = fact k * fact (m - k) * countRepeatBad m g k l :=
    Rat.natCast_inj.mp (by rw [Rat.natCast_mul]; exact hsum)
  calc 2 ^ l * (perms m).countP (fun π => decide (l ≤ groupRepeats m g (x ∘ π)))
      = (2 ^ l * countRepeatBad m g k l) * (fact k * fact (m - k)) := by rw [hnat]; simp only [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ (2 ^ l * (choose m (k - l) * choose (2 * g * k) l)) * (fact k * fact (m - k)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (countRepeatBad_le_choose_mul hg hgm hlk hkm))
    _ ≤ choose m k * (fact k * fact (m - k)) := Nat.mul_le_mul_right _ (two_pow_mul_choose_le hg hl hlk hkm hcond)
    _ = fact m := by rw [← Nat.mul_assoc]; exact choose_mul_fact hkm

/-! ### Section 3: Increasing-Index Group Max+Min Extraction Gadget -/

def extractGroupNet (ws : List Nat) : List (Nat × Nat) :=
  match ws with | [] => [] | w0 :: rest => match rest.reverse with
    | [] => [] | wLast :: midRev => (w0 :: midRev.reverse).map (·, wLast) ++ midRev.reverse.map (w0, ·)

theorem extractGroupNet_length (ws : List Nat) : (extractGroupNet ws).length ≤ 2 * ws.length := by
  cases ws with | nil => decide | cons w0 rest =>
    dsimp only [extractGroupNet]; cases hr : rest.reverse with | nil => exact Nat.zero_le _ | cons wLast midRev =>
      have : rest.length = midRev.length + 1 := by simpa using congrArg List.length hr
      simp [this]; omega

theorem extractGroupNet_valid {ws : List Nat} (hsort : ws.Pairwise (· < ·)) :
    ∀ g ∈ extractGroupNet ws, g.1 < g.2 ∧ g.1 ∈ ws ∧ g.2 ∈ ws := by
  cases ws with | nil => intro _ h; cases h | cons w0 rest =>
    dsimp only [extractGroupNet]; cases hr : rest.reverse with | nil => intro _ h; cases h | cons wLast midRev =>
      have hrest : rest = midRev.reverse ++ [wLast] := by simpa using congrArg List.reverse hr
      rw [hrest] at hsort ⊢; have hpw1 := List.pairwise_cons.mp hsort; have hpw2 := List.pairwise_append.mp hpw1.2
      intro g hg; rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨w, hw, rfl⟩; cases hw with
        | head => exact ⟨hpw1.1 wLast (List.mem_append_right _ (List.Mem.head _)), List.Mem.head _, List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))⟩
        | tail _ hwm => exact ⟨hpw2.2.2 w hwm wLast (List.Mem.head _), List.Mem.tail _ (List.mem_append_left _ hwm), List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))⟩
      · rcases List.mem_map.mp h2 with ⟨w, hwm, rfl⟩; exact ⟨hpw1.1 w (List.mem_append_left _ hwm), List.Mem.head _, List.Mem.tail _ (List.mem_append_left _ hwm)⟩

private theorem countP_applyCEs_eq {ws : List Nat} (hnd : ws.Nodup) {net : List (Nat × Nat)}
    (hval : ∀ g ∈ net, g.1 < g.2 ∧ g.1 ∈ ws ∧ g.2 ∈ ws) (v : Nat → Bool) : ws.countP (applyCEs net v) = ws.countP v := by
  have hrm : ∀ (l : List Nat) (x : Nat), l.Nodup → x ∈ l → ∀ p : Nat → Bool, l.countP p = (if p x then 1 else 0) + (l.erase x).countP p := by
    intro l x hnd' hx p; induction l with | nil => cases hx | cons y ys ih =>
      rw [List.nodup_cons] at hnd'; simp only [List.countP_cons, List.erase_cons]; by_cases hyx : y = x
      · subst hyx; simp; omega
      · have hx' : x ∈ ys := by cases hx with | head => exact absurd rfl hyx | tail _ h => exact h
        simp only [beq_eq_false_iff_ne.mpr hyx, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih hnd'.2 hx']; omega
  induction net generalizing v with | nil => rfl | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hval (a, b) (List.Mem.head _); have hab : a ≠ b := by omega
    rw [applyCEs, ih (fun x hx => hval x (List.Mem.tail _ hx)), hrm ws a hnd hg.2.1 (applyCE a b v), hrm ws a hnd hg.2.1 v]
    have hb' : b ∈ ws.erase a := (List.mem_erase_of_ne hab.symm).mpr hg.2.2
    rw [hrm (ws.erase a) b (hnd.erase _) hb' (applyCE a b v), hrm (ws.erase a) b (hnd.erase _) hb' v]
    rw [List.countP_congr (l := (ws.erase a).erase b) (p := applyCE a b v) (q := v) fun w hw => by
      simp [applyCE, show w ≠ a from fun h => absurd (h ▸ List.mem_of_mem_erase hw) hnd.not_mem_erase,
                     show w ≠ b from fun h => absurd (h ▸ hw) (hnd.erase a).not_mem_erase]]
    simp only [applyCE, ↓reduceIte, hab.symm]; cases v a <;> cases v b <;> simp <;> omega
private theorem applyCEs_maxToLast (xs : List Nat) (wLast : Nat) (v : Nat → Bool)
    (h : v wLast = true ∨ ∃ w ∈ xs, v w = true) : applyCEs (xs.map (·, wLast)) v wLast = true := by
  have hce : ∀ x u, u x = true ∨ u wLast = true → applyCE x wLast u wLast = true := fun x u ho => by
    unfold applyCE; split
    · rename_i hx; subst hx; rcases ho with h1 | h1 <;> simp [h1]
    · rcases ho with h1 | h1 <;> simp [h1]
  induction xs generalizing v with | nil => exact h.elim id fun ⟨_, h2, _⟩ => nomatch h2 | cons x xs ih =>
    rw [List.map_cons, applyCEs]; apply ih; rcases h with h1 | ⟨w, hw, hvw⟩
    · exact Or.inl (hce x v (Or.inr h1))
    · cases hw with | head => exact Or.inl (hce x v (Or.inl hvw)) | tail _ hwm =>
        by_cases h1 : w = x; · exact Or.inl (hce x v (Or.inl (h1 ▸ hvw)))
        · by_cases h2 : w = wLast; · exact Or.inl (hce x v (Or.inr (h2 ▸ hvw)))
          · exact Or.inr ⟨w, hwm, by simp [applyCE, h1, h2, hvw]⟩
private theorem applyCEs_minToFirst (xs : List Nat) (w0 : Nat) (v : Nat → Bool)
    (h : v w0 = false ∨ ∃ w ∈ xs, v w = false) : applyCEs (xs.map (w0, ·)) v w0 = false := by
  induction xs generalizing v with | nil => exact h.elim id fun ⟨_, h2, _⟩ => nomatch h2 | cons x xs ih =>
    rw [List.map_cons, applyCEs]; apply ih; rcases h with h1 | ⟨w, hw, hvw⟩
    · exact Or.inl (by simp [applyCE, h1])
    · cases hw with | head => exact Or.inl (by simp [applyCE, hvw]) | tail _ hwm =>
        by_cases h1 : w = w0; · exact Or.inl (by simp [applyCE, h1 ▸ hvw])
        · by_cases h2 : w = x; · exact Or.inl (by simp [applyCE, h2 ▸ hvw])
          · exact Or.inr ⟨w, hwm, by simp [applyCE, h1, h2, hvw]⟩

theorem extractGroupNet_reduces_both {ws : List Nat} (hsort : ws.Pairwise (· < ·)) (v : Nat → Bool) :
    let mid := (ws.drop 1).dropLast
    mid.countP (applyCEs (extractGroupNet ws) v) ≤ ws.countP v - 1 ∧
    mid.countP (fun i => !applyCEs (extractGroupNet ws) v i) ≤ ws.countP (fun i => !v i) - 1 := by
  cases ws with | nil => simp | cons w0 rest =>
    cases hr : rest.reverse with
    | nil => have hnil : rest = [] := by simpa using congrArg List.reverse hr
             rw [hnil]; simp
    | cons wLast midRev =>
      have hrest : rest = midRev.reverse ++ [wLast] := by simpa using congrArg List.reverse hr
      generalize hmid_def : midRev.reverse = mid at hrest; dsimp only; rw [show ((w0 :: rest).drop 1).dropLast = mid by simp [hrest]]
      have hnet_eq : extractGroupNet (w0 :: rest) = (w0 :: mid).map (·, wLast) ++ mid.map (w0, ·) := by simp [extractGroupNet, hr, hmid_def]
      have hnd : (w0 :: rest).Nodup := hsort.imp fun h => Nat.ne_of_lt h; have hval := extractGroupNet_valid hsort
      let u := applyCEs ((w0 :: mid).map (·, wLast)) v; let u' := applyCEs (extractGroupNet (w0 :: rest)) v
      change mid.countP u' ≤ (w0 :: rest).countP v - 1 ∧ mid.countP (fun i => !u' i) ≤ (w0 :: rest).countP (fun i => !v i) - 1
      have hcons1 : (w0 :: rest).countP u' = (w0 :: rest).countP v := countP_applyCEs_eq hnd hval v
      have hcomp : ∀ f : Nat → Bool, (w0 :: rest).countP f + (w0 :: rest).countP (fun i => !f i) = (w0 :: rest).length :=
        fun f => by simpa using countP_split_sub (w0 :: rest) (p := f) (q := fun _ => true) fun _ _ => rfl
      have happ : ∀ (n1 n2 : List (Nat × Nat)) w, applyCEs (n1 ++ n2) w = applyCEs n2 (applyCEs n1 w) := by
        intro n1; induction n1 with | nil => intros; rfl | cons g rs ih => rcases g with ⟨a, b⟩; intros; exact ih _ _
      have hu'_eq : u' = applyCEs (mid.map (w0, ·)) u := by dsimp only [u', u]; rw [hnet_eq, happ]
      have hnd1 := List.nodup_cons.mp (show (w0 :: (mid ++ [wLast])).Nodup by rwa [← hrest])
      have hlast_not : wLast ≠ w0 ∧ wLast ∉ mid := ⟨fun h => hnd1.1 (h ▸ List.mem_append_right _ (List.Mem.head _)), fun h => (List.nodup_append.mp hnd1.2).2.2 wLast h wLast (List.Mem.head _) rfl⟩
      have hu'_last : u' wLast = u wLast := by
        rw [hu'_eq]; suffices ∀ xs : List Nat, wLast ∉ xs → ∀ w, applyCEs (xs.map (w0, ·)) w wLast = w wLast from this mid hlast_not.2 u
        intro xs; induction xs with | nil => intros; rfl | cons x xs ih =>
          intro hnot w; rw [List.map_cons, applyCEs, ih (fun h => hnot (List.Mem.tail _ h))]; simp [applyCE, hlast_not.1, show wLast ≠ x from fun h => hnot (h ▸ List.Mem.head _)]
      have hsp : ∀ f : Nat → Bool, (w0 :: rest).countP f = (if f w0 then 1 else 0) + mid.countP f + (if f wLast then 1 else 0) :=
        fun f => by rw [hrest]; simp only [List.countP_cons, List.countP_append, List.countP_nil]; omega
      have hlast_pos : 0 < (w0 :: rest).countP v → u wLast = true := fun hp => by
        rcases List.countP_pos_iff.mp hp with ⟨w, hw, hvw⟩; apply applyCEs_maxToLast; rw [hrest] at hw
        rcases List.mem_cons.mp hw with rfl | hm; · exact Or.inr ⟨w, List.Mem.head _, hvw⟩
        · rcases List.mem_append.mp hm with h1 | h2; · exact Or.inr ⟨w, List.Mem.tail _ h1, hvw⟩
          · exact Or.inl (by rcases List.mem_singleton.mp h2 with rfl; exact hvw)
      constructor
      · by_cases hv0 : (w0 :: rest).countP v = 0; · have := hsp u'; omega
        · have hlt := hu'_last.trans (hlast_pos (by omega)); have := hsp u'; simp only [hlt, ↓reduceIte] at this; omega
      · by_cases hv0 : (w0 :: rest).countP (fun i => !v i) = 0; · have := hcomp u'; have := hcomp v; have := hsp (fun i => !u' i); omega
        · have h0_f : u' w0 = false := by
            rw [hu'_eq]; apply applyCEs_minToFirst; cases h0 : u w0; · exact Or.inl rfl
            · right; have hu_cons : (w0 :: rest).countP u = (w0 :: rest).countP v := countP_applyCEs_eq hnd (fun g hg => hval g (by rw [hnet_eq]; exact List.mem_append_left _ hg)) v
              have hlt := hlast_pos (by have := hsp u; simp only [h0, ↓reduceIte] at this; omega)
              have hm0 : 0 < mid.countP (fun i => !u i) := by have := hcomp u; have := hcomp v; have := hsp (fun i => !u i); simp only [h0, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at this; omega
              rcases List.countP_pos_iff.mp hm0 with ⟨w, hw, huw⟩; exact ⟨w, hw, by cases h : u w <;> simp_all⟩
          have := hcomp u'; have := hcomp v; have := hsp (fun i => !u' i); simp only [h0_f, Bool.not_false, ↓reduceIte] at this; omega

end ReserveLiftGatherComb

end
