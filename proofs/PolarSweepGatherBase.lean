module

public import ReserveLiftGatherComb
public import PolarSweepWordsConc

/-! # `PolarSweepGatherBase`: `groupRepeats` Stability, Mean Bound & Per-Block Extraction -/

@[expose] public section

namespace PolarSweepGather

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveSweepProb
open ReserveLiftCore ReserveLiftWindow ReserveLiftGatherComb
open PolarSweepConc PolarSweepProdConc PolarSweepChoices PolarSweepWordsConc

/-! ### Section 1: Swap Stability & Pairwise-Collision Mean Bound for `groupRepeats` -/

private def swapFin {m : Nat} (u v x : Fin m) : Fin m := if x = u then v else if x = v then u else x
private theorem swapFin_invol {m : Nat} (u v x : Fin m) : swapFin u v (swapFin u v x) = x := by
  unfold swapFin; by_cases h1 : x = u; · subst h1; by_cases h2 : v = x <;> simp [h2]
  · by_cases h2 : x = v <;> simp [h1, h2]
theorem rat_mul_le_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b]; exact rat_mul_le_mul_of_nonneg_right h hc
theorem countP_imp_or {α : Type} (l : List α) {p q1 q2 : α → Bool} (h : ∀ x, p x = true → q1 x = true ∨ q2 x = true) :
    l.countP p ≤ l.countP q1 + l.countP q2 := by
  induction l with | nil => exact Nat.le_refl 0 | cons a as ih =>
    simp only [List.countP_cons]; cases hp : p a; · simp; omega
    · exact (h a hp).elim (fun h1 => by simp [h1]; omega) (fun h2 => by simp [h2]; omega)
theorem countP_compl {α : Type} (l : List α) (p : α → Bool) : l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with | nil => rfl | cons a as ih => simp only [List.countP_cons, List.length_cons]; cases p a <;> simp <;> omega
theorem map_sum_le {α : Type} (cs : List α) {f1 f2 : α → Nat} (h : ∀ c ∈ cs, f1 c ≤ f2 c) : (cs.map f1).sum ≤ (cs.map f2).sum := by
  induction cs with | nil => exact Nat.le_refl 0 | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]; have := h a (List.Mem.head _); have := ih fun c hc => h c (List.Mem.tail _ hc); omega
private theorem countP_beq_le_one {α : Type} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup) (a : α) : l.countP (· == a) ≤ 1 := by
  induction l with | nil => exact Nat.zero_le _ | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.countP_cons]; by_cases hxa : x = a
    · subst hxa; have hz : xs.countP (· == x) = 0 := List.countP_eq_zero.mpr fun z hz => by simp only [beq_iff_eq]; intro e; exact hnd.1 (by rwa [← e])
      simp [hz]
    · simp [beq_eq_false_iff_ne.mpr hxa, ih hnd.2]
private theorem countP_beq_eq_one {α : Type} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) : l.countP (· == a) = 1 := by
  have := countP_beq_le_one hnd a; have : 0 < l.countP (· == a) := List.countP_pos_iff.mpr ⟨a, ha, by simp⟩; omega
private theorem countP_split_self {m : Nat} (i : Fin m) (p : Fin m → Bool) (hp : p i = true) :
    (List.finRange m).countP (fun j => i != j && p j) + 1 = (List.finRange m).countP p := by
  have hsp : ∀ l : List (Fin m), l.countP (fun j => i != j && p j) + l.countP (fun j => (j == i) && p j) = l.countP p := fun l => by
    induction l with | nil => rfl | cons a as ih =>
      simp only [List.countP_cons]; by_cases h : i = a; · subst h; cases p i <;> simp <;> omega
      · cases p a <;> simp [h, Ne.symm h] <;> omega
  have h1 := hsp (List.finRange m)
  rw [List.countP_congr (p := fun j => (j == i) && p j) (q := (· == i)) (fun j _ => by
        by_cases h : j = i
        · subst h; simp [hp]
        · simp [h]), countP_beq_eq_one (List.nodup_finRange m) (List.mem_finRange i)] at h1
  exact h1
private theorem countP_fin_perm {m : Nat} {π : Fin m → Fin m} (hinj : ∀ i j, π i = π j → i = j) (hsurj : ∀ y, ∃ i, π i = y) (p : Fin m → Bool) :
    (List.finRange m).countP (p ∘ π) = (List.finRange m).countP p := by
  let πN : Nat → Nat := fun i => if h : i < m then (π ⟨i, h⟩).val else i; let pN : Nat → Bool := fun i => if h : i < m then p ⟨i, h⟩ else false
  have hfm : (List.finRange m).map Fin.val = List.range m := by apply List.ext_getElem <;> simp
  have hperm : IsPerm m πN := ⟨fun i hi => by simp [πN, hi, (π ⟨i, hi⟩).isLt],
    fun i j hi hj hij => by simp only [πN, hi, hj, ↓reduceDIte] at hij; exact congrArg Fin.val (hinj ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hij)),
    fun y hy => by obtain ⟨i, hi⟩ := hsurj ⟨y, hy⟩; exact ⟨i.val, i.isLt, by simp [πN, i.isLt, hi]⟩⟩
  have hL : (List.finRange m).countP (p ∘ π) = (List.range m).countP (fun i => pN (πN i)) := by rw [← hfm, List.countP_map]; exact List.countP_congr fun j _ => by simp [Function.comp, pN, πN, j.isLt, (π j).isLt]
  have hR : (List.finRange m).countP p = (List.range m).countP pN := by rw [← hfm, List.countP_map]; exact List.countP_congr fun j _ => by simp [Function.comp, pN, j.isLt]
  rw [hL, hR, countP_perm hperm pN]
private theorem weight_comp_swapFin {m : Nat} (y : Fin m → Bool) (u v : Fin m) : weight (y ∘ swapFin u v) = weight y :=
  countP_fin_perm (fun i j h => by have := congrArg (swapFin u v) h; rwa [swapFin_invol, swapFin_invol] at this) (fun z => ⟨swapFin u v z, swapFin_invol u v z⟩) y

theorem groupRepeats_swap_le {m g : Nat} (y : Fin m → Bool) (u v : Fin m) (hu : y u = true) (hv : y v = false) :
    (groupRepeats m g y : Rat) - (groupRepeats m g (swapBit y u v) : Rat) ≤ 1 := by
  have heq : swapBit y u v = y ∘ swapFin u v := funext fun i => by
    unfold swapBit swapFin Function.comp; by_cases h1 : i = u
    · subst h1; simp
    · by_cases h2 : i = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hw : weight (swapBit y u v) = weight y := heq ▸ weight_comp_swapFin y u v
  have hhit : (List.range (numGroups m g)).countP (fun c => (List.finRange m).any (fun j => swapBit y u v j && (groupOf m g j == c))) ≤
      (List.range (numGroups m g)).countP (fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c))) + 1 := by
    have hor := countP_imp_or (List.range (numGroups m g)) (q2 := (· == groupOf m g v))
      (p := fun c => (List.finRange m).any (fun j => swapBit y u v j && (groupOf m g j == c))) (q1 := fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c))) fun c hc => by
        rcases List.any_eq_true.mp hc with ⟨j, _, hj⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hj
        by_cases hjv : j = v; · exact Or.inr (beq_iff_eq.mpr (hjv ▸ hj.2).symm)
        · have hju : j ≠ u := fun e => by subst e; simp [swapBit, hv] at hj
          exact Or.inl (List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [show y j = true by simpa [swapBit, hju, hjv] using hj.1, hj.2]⟩)
    have := countP_beq_le_one (List.nodup_range (n := numGroups m g)) (groupOf m g v); omega
  have hrat := Rat.natCast_le_natCast.mpr (show groupRepeats m g y ≤ groupRepeats m g (swapBit y u v) + 1 by unfold groupRepeats; omega)
  rw [Rat.natCast_add] at hrat; grind

private theorem nodup_allWords (n : Nat) : (allWords n).Nodup := by
  induction n with | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩ | succ t ih =>
    unfold allWords; rw [List.nodup_append]
    have hsn : ∀ b (x y : Fin t → Bool), snocWord x b = snocWord y b → x = y := fun b x y h => funext fun i => by simpa [snocWord, i.isLt] using congrFun h ⟨i.val, by omega⟩
    have hm : ∀ b, ((allWords t).map (fun x => snocWord x b)).Nodup := fun b => by
      suffices ∀ l : List (Fin t → Bool), l.Nodup → (l.map (fun x => snocWord x b)).Nodup from this _ ih
      intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ihl =>
        intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩; rw [hsn b y a hyx] at hy; exact h.1 hy, ihl h.2⟩
    exact ⟨hm false, hm true, fun a ha b hb heq => by subst heq; rcases List.mem_map.mp ha with ⟨x, _, rfl⟩; rcases List.mem_map.mp hb with ⟨y, _, hxy⟩; have := congrFun hxy (Fin.last t); simp [snocWord, Fin.last] at this⟩

private theorem sumListRat_part {m g : Nat} (hg : 0 < g) (hgm : g ≤ m) (f : Fin m → Rat) :
    sumListRat f (List.finRange m) = sumListRat (fun c => sumListRat (fun i => if groupOf m g i == c then f i else 0) (List.finRange m)) (List.range (numGroups m g)) := by
  rw [sumListRat_swap]; refine sumListRat_congr fun i _ => ?_
  have h1 : sumListRat (fun c => if groupOf m g i == c then f i else 0) (List.range (numGroups m g)) = f i * sumListRat (fun c => if c == groupOf m g i then (1 : Rat) else 0) (List.range (numGroups m g)) := by
    rw [← sumListRat_smul]; refine sumListRat_congr fun c _ => ?_
    by_cases h : groupOf m g i = c
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h1, sumListRat_ind_eq_countP, countP_beq_eq_one List.nodup_range (List.mem_range.mpr (groupOf_lt hgm hg i)), show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one]

theorem groupRepeats_mean_le {m g k : Nat} (hg : 0 < g) (hgm : g ≤ m) (hm2 : 2 ≤ m) (hkm : k ≤ m) :
    sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) / ((wordsOfWeight m k).length : Rat) ≤ (2 * (g : Rat) * (k : Rat) * (k : Rat)) / (m : Rat) := by
  classical
  let q := numGroups m g
  have hswap_sum : ∀ (p r : Fin m) (f : (Fin m → Bool) → Rat), sumListRat (fun y => f (y ∘ swapFin p r)) (wordsOfWeight m k) = sumListRat f (wordsOfWeight m k) := fun p r f => by
    let φ : (Fin m → Bool) → (Fin m → Bool) := fun y => y ∘ swapFin p r; have hinv : ∀ y, φ (φ y) = y := fun y => funext fun i => by simp [φ, Function.comp, swapFin_invol]
    rw [← sumListRat_map φ f]; refine sumListRat_nodup_eq ?_ ((nodup_allWords m).filter _) (fun y => ?_) f
    · suffices ∀ l : List (Fin m → Bool), l.Nodup → (l.map φ).Nodup from this _ ((nodup_allWords m).filter _)
      intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ih =>
        intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]; exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; have := congrArg φ hba; rw [hinv, hinv] at this; subst this; exact h.1 hb, ih h.2⟩
    · rw [List.mem_map]; exact ⟨fun ⟨w, hw, hwy⟩ => hwy ▸ mem_wordsOfWeight (by rw [weight_comp_swapFin]; exact beq_iff_eq.mp (List.mem_filter.mp hw).2), fun hy => ⟨φ y, mem_wordsOfWeight (by rw [weight_comp_swapFin]; exact beq_iff_eq.mp (List.mem_filter.mp hy).2), hinv y⟩⟩
  let C : Fin m → Fin m → Rat := fun i j => sumListRat (fun y => if y i && y j then (1 : Rat) else 0) (wordsOfWeight m k)
  let i0 : Fin m := ⟨0, by omega⟩; let j0 : Fin m := ⟨1, by omega⟩; have hij0 : i0 ≠ j0 := fun h => by have := congrArg Fin.val h; simp [i0, j0] at this
  have hCsym : ∀ i j : Fin m, i ≠ j → C i j = C i0 j0 := fun i j hij => by
    let j1 := swapFin i i0 j; have hsi : swapFin i i0 i0 = i := by unfold swapFin; by_cases h : i0 = i <;> simp [h]
    have hj1 : j1 ≠ i0 := fun h => hij (by have := congrArg (swapFin i i0) h; rw [swapFin_invol, hsi] at this; exact this.symm)
    have h1 : C i j = C i0 j1 := by dsimp only [C]; rw [← hswap_sum i i0]; exact sumListRat_congr fun y _ => by simp [Function.comp, show swapFin i i0 i = i0 by unfold swapFin; simp, j1]
    have h2 : C i0 j1 = C i0 j0 := by dsimp only [C]; rw [← hswap_sum j1 j0]; exact sumListRat_congr fun y _ => by simp [Function.comp, show swapFin j1 j0 i0 = i0 by unfold swapFin; simp [Ne.symm hj1, hij0], show swapFin j1 j0 j1 = j0 by unfold swapFin; simp]
    exact h1.trans h2
  have hpair_ge : ∀ y : Fin m → Bool, 2 * (groupRepeats m g y : Rat) ≤ sumListRat (fun i => sumListRat (fun j => if i != j && (groupOf m g i == groupOf m g j) && y i && y j then (1 : Rat) else 0) (List.finRange m)) (List.finRange m) := fun y => by
    let u : Nat → Nat := fun c => (List.finRange m).countP (fun j => y j && (groupOf m g j == c))
    have hwt : (weight y : Rat) = sumListRat (fun c => (u c : Rat)) (List.range q) := by
      unfold weight; rw [← sumListRat_ind_eq_countP, sumListRat_part hg hgm]
      exact sumListRat_congr fun c _ => by rw [← sumListRat_ind_eq_countP]; exact sumListRat_congr fun i _ => by cases y i <;> by_cases h : groupOf m g i = c <;> simp [h]
    have hhit_le : (List.range q).countP (fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c))) ≤ weight y :=
      Rat.natCast_le_natCast.mp (by rw [hwt, ← sumListRat_ind_eq_countP]; refine sumListRat_mono fun c _ => ?_; cases h : (List.finRange m).any (fun j => y j && (groupOf m g j == c)); · exact rat_natCast_nonneg _
                                    · exact Rat.natCast_le_natCast.mpr (List.countP_pos_iff.mpr (by simpa [List.any_eq_true] using h)))
    have hrep_rat : (groupRepeats m g y : Rat) = sumListRat (fun c => ((u c - 1 : Nat) : Rat)) (List.range q) := by
      have hsub : sumListRat (fun c => ((u c - 1 : Nat) : Rat) + (if (List.finRange m).any (fun j => y j && (groupOf m g j == c)) then (1 : Rat) else 0)) (List.range q) = sumListRat (fun c => (u c : Rat)) (List.range q) :=
        sumListRat_congr fun c _ => by
          cases h : (List.finRange m).any (fun j => y j && (groupOf m g j == c))
          · have hz : u c = 0 := List.countP_eq_zero.mpr fun j hj => by have := List.any_eq_false.mp h j hj; simp [this]
            simp only [hz, Nat.zero_sub, show ((0 : Nat) : Rat) = 0 from rfl]; grind
          · have hp : 0 < u c := List.countP_pos_iff.mpr (by simpa [List.any_eq_true] using h)
            have := congrArg (fun n : Nat => (n : Rat)) (show (u c - 1) + 1 = u c by omega); rw [Rat.natCast_add] at this; simpa using this
      rw [sumListRat_add, sumListRat_ind_eq_countP, ← hwt] at hsub
      have := congrArg (fun n : Nat => (n : Rat)) (show groupRepeats m g y + (List.range q).countP (fun c => (List.finRange m).any (fun j => y j && (groupOf m g j == c))) = weight y by unfold groupRepeats; dsimp only [q] at hhit_le ⊢; omega)
      rw [Rat.natCast_add] at this; grind
    have hrow : ∀ i : Fin m, sumListRat (fun j => if i != j && (groupOf m g i == groupOf m g j) && y i && y j then (1 : Rat) else 0) (List.finRange m) = if y i then ((u (groupOf m g i) - 1 : Nat) : Rat) else 0 := fun i => by
      rw [sumListRat_ind_eq_countP]; cases hyi : y i; · simp
      · simp only [↓reduceIte, Bool.and_true]; congr 1
        have h1 := countP_split_self i (fun j => y j && (groupOf m g j == groupOf m g i)) (by simp [hyi])
        rw [List.countP_congr (q := fun j => i != j && (y j && (groupOf m g j == groupOf m g i))) fun j _ => by by_cases h1' : i = j <;> cases y j <;> by_cases h2' : groupOf m g i = groupOf m g j <;> simp [h1', h2', Ne.symm]]
        dsimp only [u]; omega
    rw [sumListRat_congr fun i _ => hrow i, sumListRat_part hg hgm, hrep_rat, ← sumListRat_smul]; refine sumListRat_mono fun c _ => ?_
    have hc : sumListRat (fun i => if groupOf m g i == c then (if y i then ((u (groupOf m g i) - 1 : Nat) : Rat) else 0) else 0) (List.finRange m) = (u c : Rat) * ((u c - 1 : Nat) : Rat) := by
      have h1 : sumListRat (fun i => if groupOf m g i == c then (if y i then ((u (groupOf m g i) - 1 : Nat) : Rat) else 0) else 0) (List.finRange m) = ((u c - 1 : Nat) : Rat) * sumListRat (fun i => if y i && (groupOf m g i == c) then (1 : Rat) else 0) (List.finRange m) := by
        rw [← sumListRat_smul]; exact sumListRat_congr fun i _ => by by_cases h : groupOf m g i = c <;> cases y i <;> simp [h]
      rw [h1, sumListRat_ind_eq_countP, Rat.mul_comm]
    rw [hc]; have := Rat.natCast_le_natCast.mpr (show 2 * (u c - 1) ≤ u c * (u c - 1) by cases hu : u c with | zero => simp | succ t => cases t with | zero => simp | succ s => exact Nat.mul_le_mul_right _ (by omega)); rwa [Rat.natCast_mul, Rat.natCast_mul] at this
  have hLpos : 0 < (wordsOfWeight m k).length := by rw [wordsOfWeight_length]; exact choose_pos hkm
  have hC_eq : (m : Rat) * ((m - 1 : Nat) : Rat) * C i0 j0 = ((wordsOfWeight m k).length : Rat) * (k : Rat) * ((k - 1 : Nat) : Rat) := by
    have hL : sumListRat (fun i => sumListRat (fun j => if i != j then C i j else 0) (List.finRange m)) (List.finRange m) = (m : Rat) * ((m - 1 : Nat) : Rat) * C i0 j0 := by
      have hi : ∀ i : Fin m, sumListRat (fun j => if i != j then C i j else 0) (List.finRange m) = ((m - 1 : Nat) : Rat) * C i0 j0 := fun i => by
        have h1 : sumListRat (fun j => if i != j then C i j else 0) (List.finRange m) = C i0 j0 * sumListRat (fun j => if !(j == i) then (1 : Rat) else 0) (List.finRange m) := by
          rw [← sumListRat_smul]; refine sumListRat_congr fun j _ => ?_
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h, hCsym i j h]
        rw [h1, sumListRat_ind_eq_countP, Rat.mul_comm]
        have h2 := countP_compl (List.finRange m) (· == i); rw [List.length_finRange, countP_beq_eq_one (List.nodup_finRange m) (List.mem_finRange i)] at h2
        rw [show (List.finRange m).countP (fun j => !(j == i)) = m - 1 by omega]
      rw [sumListRat_congr fun i _ => hi i, sumListRat_const, List.length_finRange, Rat.mul_assoc]
    have hR : sumListRat (fun i => sumListRat (fun j => if i != j then C i j else 0) (List.finRange m)) (List.finRange m) = ((wordsOfWeight m k).length : Rat) * (k : Rat) * ((k - 1 : Nat) : Rat) := by
      have hpull : ∀ i : Fin m, sumListRat (fun j => if i != j then C i j else 0) (List.finRange m) = sumListRat (fun y => sumListRat (fun j => if i != j && y i && y j then (1 : Rat) else 0) (List.finRange m)) (wordsOfWeight m k) := fun i => by
        rw [sumListRat_swap]; refine sumListRat_congr fun j _ => ?_
        by_cases h : i = j
        · subst h; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rw [sumListRat_const]; grind
        · simp [bne_iff_ne.mpr h, C]
      rw [sumListRat_congr fun i _ => hpull i, sumListRat_swap]
      have hy : ∀ y ∈ wordsOfWeight m k, sumListRat (fun i => sumListRat (fun j => if i != j && y i && y j then (1 : Rat) else 0) (List.finRange m)) (List.finRange m) = (k : Rat) * ((k - 1 : Nat) : Rat) := fun y hy => by
        have hwk : weight y = k := beq_iff_eq.mp (List.mem_filter.mp hy).2
        have hr : ∀ i : Fin m, sumListRat (fun j => if i != j && y i && y j then (1 : Rat) else 0) (List.finRange m) = if y i then ((k - 1 : Nat) : Rat) else 0 := fun i => by
          rw [sumListRat_ind_eq_countP]; cases hyi : y i; · simp
          · simp only [↓reduceIte, Bool.and_true]; congr 1; have := countP_split_self i y hyi; change _ + 1 = weight y at this; omega
        rw [sumListRat_congr fun i _ => hr i, show sumListRat (fun i => if y i then ((k - 1 : Nat) : Rat) else 0) (List.finRange m) = ((k - 1 : Nat) : Rat) * sumListRat (fun i => if y i then (1 : Rat) else 0) (List.finRange m) by rw [← sumListRat_smul]; exact sumListRat_congr fun i _ => by cases y i <;> simp, sumListRat_ind_eq_countP]
        change ((k - 1 : Nat) : Rat) * (weight y : Rat) = _; rw [hwk, Rat.mul_comm]
      rw [sumListRat_congr hy, sumListRat_const, Rat.mul_assoc]
    exact hL.symm.trans hR
  have hsum_le : 2 * sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) ≤ (m : Rat) * (2 * (g : Rat)) * C i0 j0 := by
    rw [← sumListRat_smul]; refine Rat.le_trans (sumListRat_mono fun y _ => hpair_ge y) ?_; rw [sumListRat_swap]
    have hsw : sumListRat (fun i => sumListRat (fun y => sumListRat (fun j => if i != j && (groupOf m g i == groupOf m g j) && y i && y j then (1 : Rat) else 0) (List.finRange m)) (wordsOfWeight m k)) (List.finRange m) = sumListRat (fun i => sumListRat (fun j => if i != j && (groupOf m g i == groupOf m g j) then C i j else 0) (List.finRange m)) (List.finRange m) :=
      sumListRat_congr fun i _ => by
        rw [sumListRat_swap]; refine sumListRat_congr fun j _ => ?_
        by_cases h : (i != j && (groupOf m g i == groupOf m g j)) = true
        · simp only [h, ↓reduceIte, Bool.true_and, C]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rw [sumListRat_const]; grind
    rw [hsw]; have hCnn : 0 ≤ C i0 j0 := by dsimp only [C]; rw [sumListRat_ind_eq_countP]; exact rat_natCast_nonneg _
    have hrow : ∀ i : Fin m, sumListRat (fun j => if i != j && (groupOf m g i == groupOf m g j) then C i j else 0) (List.finRange m) ≤ (2 * (g : Rat)) * C i0 j0 := fun i => by
      have h1 : sumListRat (fun j => if i != j && (groupOf m g i == groupOf m g j) then C i j else 0) (List.finRange m) = C i0 j0 * ((List.finRange m).countP (fun j => i != j && (groupOf m g i == groupOf m g j)) : Rat) := by
        rw [← sumListRat_ind_eq_countP, ← sumListRat_smul]; refine sumListRat_congr fun j _ => ?_
        by_cases h : (i != j && (groupOf m g i == groupOf m g j)) = true
        · simp [h, hCsym i j (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).1)]
        · simp [h]
      rw [h1, Rat.mul_comm]
      have hbd_nat : (List.finRange m).countP (fun j => i != j && (groupOf m g i == groupOf m g j)) ≤ 2 * g :=
        Nat.le_trans (countP_mono _ fun j _ h => beq_iff_eq.mpr (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2).symm) (Nat.le_of_lt (groupSize_bounds hg (groupOf_lt hgm hg i)).2)
      have hbd := Rat.natCast_le_natCast.mpr hbd_nat
      rw [Rat.natCast_mul] at hbd; exact rat_mul_le_mul_of_nonneg_right hbd hCnn
    calc _ ≤ sumListRat (fun _ => (2 * (g : Rat)) * C i0 j0) (List.finRange m) := sumListRat_mono fun i _ => hrow i
      _ = (m : Rat) * (2 * (g : Rat)) * C i0 j0 := by rw [sumListRat_const, List.length_finRange]; grind
  have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos (by omega); have hm1_pos : (0 : Rat) < ((m - 1 : Nat) : Rat) := rat_natCast_pos (by omega); have hL_pos : (0 : Rat) < ((wordsOfWeight m k).length : Rat) := rat_natCast_pos hLpos
  have hmul : 2 * sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) * ((m - 1 : Nat) : Rat) ≤ (2 * (g : Rat)) * ((wordsOfWeight m k).length : Rat) * (k : Rat) * (k : Rat) := by
    have h1 := rat_mul_le_mul_of_nonneg_right hsum_le (by grind : 0 ≤ ((m - 1 : Nat) : Rat))
    rw [show (m : Rat) * (2 * (g : Rat)) * C i0 j0 * ((m - 1 : Nat) : Rat) = (2 * (g : Rat)) * ((m : Rat) * ((m - 1 : Nat) : Rat) * C i0 j0) by grind, hC_eq] at h1
    have hnn1 : 0 ≤ (2 * (g : Rat)) * ((wordsOfWeight m k).length : Rat) * (k : Rat) :=
      rat_mul_nonneg (rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_natCast_nonneg g)) (rat_natCast_nonneg _)) (rat_natCast_nonneg k)
    have h2 := rat_mul_le_l (Rat.natCast_le_natCast.mpr (show k - 1 ≤ k by omega)) hnn1; grind
  have hnn : 0 ≤ sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) := by rw [← show sumListRat (fun _ => (0 : Rat)) (wordsOfWeight m k) = 0 by rw [sumListRat_const]; grind]; exact sumListRat_mono fun y _ => rat_natCast_nonneg _
  have hmul2 : sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) * (m : Rat) ≤ (2 * (g : Rat) * (k : Rat) * (k : Rat)) * ((wordsOfWeight m k).length : Rat) := by
    have hm_le : (m : Rat) ≤ 2 * ((m - 1 : Nat) : Rat) := by have := Rat.natCast_le_natCast.mpr (show m ≤ 2 * (m - 1) by omega); rwa [Rat.natCast_mul] at this
    have := rat_mul_le_l hm_le hnn; grind
  have hdiv := rat_div_le_div_of_pos_right hmul2 (rat_mul_pos hL_pos hm_pos)
  rw [show sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) * (m : Rat) / (((wordsOfWeight m k).length : Rat) * (m : Rat)) = sumListRat (fun y => (groupRepeats m g y : Rat)) (wordsOfWeight m k) / ((wordsOfWeight m k).length : Rat) by rw [Rat.mul_comm _ (m : Rat), Rat.mul_comm _ (m : Rat), rat_mul_div_mul_left (by grind) (by grind)],
      show (2 * (g : Rat) * (k : Rat) * (k : Rat)) * ((wordsOfWeight m k).length : Rat) / (((wordsOfWeight m k).length : Rat) * (m : Rat)) = (2 * (g : Rat) * (k : Rat) * (k : Rat)) / (m : Rat) by rw [Rat.mul_comm _ ((wordsOfWeight m k).length : Rat), rat_mul_div_mul_left (by grind) (by grind)]] at hdiv
  exact hdiv

/-! ### Section 2: Deterministic Per-Block Extraction & Disjoint Block Composition -/

private theorem applyCEs_flatMap_disjoint {grp : Nat → List Nat} {cs : List Nat} (hnd : cs.Nodup) (hsort : ∀ c ∈ cs, (grp c).Pairwise (· < ·)) (hdisj : ∀ c1 ∈ cs, ∀ c2 ∈ cs, c1 ≠ c2 → ∀ w, w ∈ grp c1 → w ∉ grp c2)
    {c : Nat} (hc : c ∈ cs) (v : Nat → Bool) {w : Nat} (hw : w ∈ grp c) : applyCEs (cs.flatMap (fun i => extractGroupNet (grp i))) v w = applyCEs (extractGroupNet (grp c)) v w := by
  have hcongr : ∀ (S : List Nat) (net : List (Nat × Nat)) (u1 u2 : Nat → Bool), (∀ g ∈ net, g.1 ∈ S ∧ g.2 ∈ S) → (∀ x ∈ S, u1 x = u2 x) → ∀ x ∈ S, applyCEs net u1 x = applyCEs net u2 x := fun S net => by
    induction net with | nil => exact fun _ _ _ h => h | cons g rs ih => intro u1 u2 hin h; have hg := hin g (List.Mem.head _); exact ih _ _ (fun x hx => hin x (List.Mem.tail _ hx)) fun x hx => by unfold applyCE; rw [h g.1 hg.1, h g.2 hg.2, h x hx]
  induction cs generalizing v with | nil => cases hc | cons a as ih =>
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, applyCEs_append]; by_cases hac : a = c
    · subst hac; apply applyCEs_frame; intro g hg; rcases List.mem_flatMap.mp hg with ⟨b, hb, hgb⟩; have hvb := extractGroupNet_valid (hsort b (List.Mem.tail _ hb)) g hgb
      exact ⟨fun h => hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) (fun e => hnd.1 (e ▸ hb)) w hw (h ▸ hvb.2.1), fun h => hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) (fun e => hnd.1 (e ▸ hb)) w hw (h ▸ hvb.2.2)⟩
    · have hcas : c ∈ as := by cases hc with | head => exact absurd rfl hac | tail _ h => exact h
      rw [ih hnd.2 (fun i hi => hsort i (List.Mem.tail _ hi)) (fun c1 h1 c2 h2 => hdisj c1 (List.Mem.tail _ h1) c2 (List.Mem.tail _ h2)) hcas _]
      refine hcongr (grp c) _ _ _ (fun g hg => (extractGroupNet_valid (hsort c hc) g hg).2) (fun x hx => applyCEs_frame _ v x fun g hg => ?_) w hw
      have hva := extractGroupNet_valid (hsort a (List.Mem.head _)) g hg; exact ⟨fun h => hdisj c hc a (List.Mem.head _) (Ne.symm hac) x hx (h ▸ hva.2.1), fun h => hdisj c hc a (List.Mem.head _) (Ne.symm hac) x hx (h ▸ hva.2.2)⟩

theorem block_gather_of_perm {W g : Nat} (hg2 : 2 ≤ g) {act : List Nat} (hsort : act.Pairwise (· < ·)) (hbd : ∀ w ∈ act, w < W) (hgm : g ≤ act.length) {π : Fin act.length → Fin act.length} (hπ : π ∈ perms act.length) :
    ∃ (rnet : List (Nat × Nat)) (act' : List Nat), (∀ gate ∈ rnet, gate.1 < gate.2 ∧ gate.2 < W) ∧ rnet.length ≤ 2 * W ∧ act'.Pairwise (· < ·) ∧ (∀ w ∈ act', w < W) ∧ act.length - 2 * (W / g) ≤ act'.length ∧
      (∀ v : Nat → Bool, act'.countP (applyCEs rnet v) ≤ groupRepeats act.length g (fun j => v (act[(π j).val])) ∧ act'.countP (fun i => !applyCEs rnet v i) ≤ groupRepeats act.length g (fun j => !v (act[(π j).val]))) := by
  let m := act.length; let q := numGroups m g
  have hact_inj : ∀ i j : Fin m, act[i.val] = act[j.val] → i = j := fun i j hij => Fin.ext ((Nat.lt_trichotomy i.val j.val).elim (fun h => absurd hij (Nat.ne_of_lt (List.pairwise_iff_getElem.mp hsort _ _ i.isLt j.isLt h))) (fun h => h.elim id fun h => absurd hij.symm (Nat.ne_of_lt (List.pairwise_iff_getElem.mp hsort _ _ j.isLt i.isLt h))))
  have ⟨hπ_inj, hπ_surj⟩ := perms_bijective hπ; let invπ : Fin m → Fin m := fun k => Classical.choose (hπ_surj k)
  have hinv_r : ∀ k : Fin m, π (invπ k) = k := fun k => Classical.choose_spec (hπ_surj k); have hinv_l : ∀ j : Fin m, invπ (π j) = j := fun j => hπ_inj _ _ (hinv_r (π j))
  let grp : Nat → List Nat := fun c => ((List.finRange m).filter (fun k => groupOf m g (invπ k) == c)).map (fun k => act[k.val]); let midOf : Nat → List Nat := fun c => ((grp c).drop 1).dropLast
  have hgrp_mem : ∀ c w, w ∈ grp c ↔ ∃ k : Fin m, act[k.val] = w ∧ groupOf m g (invπ k) = c := fun c w => by simp only [grp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]; exact ⟨fun ⟨k, a, b⟩ => ⟨k, b, a⟩, fun ⟨k, b, a⟩ => ⟨k, a, b⟩⟩
  have hgrp_sort : ∀ c, (grp c).Pairwise (· < ·) := fun c => List.pairwise_map.mpr (((List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h).filter _).imp fun h => List.pairwise_iff_getElem.mp hsort _ _ _ _ h)
  have hgrp_disj : ∀ c1 c2, c1 ≠ c2 → ∀ w, w ∈ grp c1 → w ∉ grp c2 := fun c1 c2 hne w h1 h2 => by rcases (hgrp_mem c1 w).mp h1 with ⟨k1, e1, g1⟩; rcases (hgrp_mem c2 w).mp h2 with ⟨k2, e2, g2⟩; rw [hact_inj k1 k2 (e1.trans e2.symm)] at g1; exact hne (g1.symm.trans g2)
  have hgrp_len : ∀ c, c < q → g ≤ (grp c).length := fun c hc => by
    have hcnt : (grp c).length = (List.finRange m).countP (fun j => groupOf m g j == c) := by simp only [grp, List.length_map, ← List.countP_eq_length_filter]; rw [← countP_fin_perm hπ_inj hπ_surj (fun k => groupOf m g (invπ k) == c)]; exact List.countP_congr fun j _ => by simp [Function.comp, hinv_l]
    rw [hcnt]; exact (groupSize_bounds (by omega) hc).1
  let rnet := (List.range q).flatMap (fun c => extractGroupNet (grp c)); let act' := act.filter (fun w => (List.range q).any (fun c => (midOf c).any (· == w)))
  have hflat_nd : ∀ (f : Nat → List Nat), (∀ c < q, (f c).Nodup) → (∀ c < q, ∀ w ∈ f c, w ∈ grp c) → ((List.range q).flatMap f).Nodup := fun f hndf hsub => by
    suffices ∀ cs : List Nat, cs.Nodup → (∀ c ∈ cs, c < q) → (cs.flatMap f).Nodup from this _ List.nodup_range fun _ h => List.mem_range.mp h
    intro cs; induction cs with | nil => intros; exact List.nodup_nil | cons a as ih =>
      intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]; refine ⟨hndf a (hall a (List.Mem.head _)), ih hnd.2 fun c hc => hall c (List.Mem.tail _ hc), fun x hx y hy hxy => ?_⟩
      subst hxy; rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩; exact hgrp_disj a b (fun h => hnd.1 (h ▸ hb)) x (hsub a (hall a (List.Mem.head _)) x hx) (hsub b (hall b (List.Mem.tail _ hb)) x hxb)
  have hflat_grp_mem : ∀ w, w ∈ (List.range q).flatMap grp ↔ w ∈ act := fun w => by
    rw [List.mem_flatMap]; exact ⟨fun ⟨c, _, hw⟩ => by rcases (hgrp_mem c w).mp hw with ⟨k, rfl, _⟩; exact List.getElem_mem k.isLt, fun hw => by rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩; exact ⟨groupOf m g (invπ ⟨i, hi⟩), List.mem_range.mpr (groupOf_lt hgm (by omega) _), (hgrp_mem _ _).mpr ⟨⟨i, hi⟩, rfl, rfl⟩⟩⟩
  have hflat_grp_cnt : ∀ p : Nat → Bool, ((List.range q).map (fun c => (grp c).countP p)).sum = act.countP p := fun p => by
    have h1 := countP_eq_of_nodup_mem (hflat_nd grp (fun c _ => (hgrp_sort c).imp fun h => Nat.ne_of_lt h) (fun _ _ _ h => h)) (hsort.imp fun h => Nat.ne_of_lt h) hflat_grp_mem p; rwa [List.countP_flatMap] at h1
  have hmid_sublist : ∀ c, List.Sublist (midOf c) (grp c) := fun c => List.Sublist.trans (List.dropLast_sublist _) (List.drop_sublist 1 (grp c))
  have hmid_sub : ∀ c w, w ∈ midOf c → w ∈ grp c := fun c _ hw => (hmid_sublist c).mem hw
  have hact'_cnt : ∀ p : Nat → Bool, act'.countP p = ((List.range q).map (fun c => (midOf c).countP p)).sum := fun p => by
    have hnd1 : act'.Nodup := (hsort.filter _).imp fun h => Nat.ne_of_lt h
    have hnd2 := hflat_nd midOf (fun c _ => ((hgrp_sort c).imp fun h => Nat.ne_of_lt h).sublist (hmid_sublist c)) (fun c _ => hmid_sub c)
    have hmem : ∀ w, w ∈ act' ↔ w ∈ (List.range q).flatMap midOf := fun w => by
      simp only [act', List.mem_filter, List.any_eq_true, beq_iff_eq, List.mem_flatMap]
      exact ⟨fun ⟨_, c, hc, x, hx, hxw⟩ => ⟨c, hc, hxw ▸ hx⟩, fun ⟨c, hc, hx⟩ => ⟨(hflat_grp_mem w).mp (List.mem_flatMap.mpr ⟨c, hc, hmid_sub c w hx⟩), c, hc, w, hx, rfl⟩⟩
    have h1 := countP_eq_of_nodup_mem hnd1 hnd2 hmem p; rwa [List.countP_flatMap] at h1
  have hrep_bound : ∀ f : Nat → Bool, ((List.range q).map (fun c => (grp c).countP f - 1)).sum = groupRepeats m g (fun j => f (act[(π j).val])) := fun f => by
    have hss : ∀ (cs : List Nat) (h : Nat → Nat), (cs.map (fun c => h c - 1)).sum + cs.countP (fun c => decide (0 < h c)) = (cs.map h).sum := fun cs h => by
      induction cs with | nil => rfl | cons a as ih => simp only [List.map_cons, List.sum_cons, List.countP_cons]; by_cases ha : 0 < h a <;> simp [ha] <;> omega
    have htot := hss (List.range q) (fun c => (grp c).countP f); rw [hflat_grp_cnt f] at htot
    have hwt : weight (fun j : Fin m => f (act[(π j).val])) = act.countP f := by
      have hmap : (List.finRange m).map (fun j : Fin m => act[j.val]) = act := by apply List.ext_getElem <;> simp [m]
      have h1 : weight (fun j : Fin m => f (act[j.val])) = act.countP f := by have := congrArg (List.countP f) hmap; rwa [List.countP_map] at this
      rw [← h1]; exact countP_fin_perm hπ_inj hπ_surj (fun j => f (act[j.val]))
    have hhit : (List.range q).countP (fun c => decide (0 < (grp c).countP f)) = (List.range q).countP (fun c => (List.finRange m).any (fun j => f (act[(π j).val]) && (groupOf m g j == c))) :=
      List.countP_congr fun c _ => by simp only [decide_eq_true_eq, List.countP_pos_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact ⟨fun ⟨w, hw, hfw⟩ => by rcases (hgrp_mem c w).mp hw with ⟨k, rfl, hgk⟩; exact ⟨invπ k, List.mem_finRange _, by simp [hinv_r, hfw], hgk⟩, fun ⟨j, _, hfj, hgj⟩ => ⟨act[(π j).val], (hgrp_mem c _).mpr ⟨π j, rfl, by rwa [hinv_l]⟩, hfj⟩⟩
    unfold groupRepeats; rw [hwt, ← hhit]; omega
  have hact_le_W : m ≤ W := by
    have heq : act.length = ((List.range W).filter (fun w => act.any (· == w))).length := by simpa only [← List.countP_eq_length_filter, List.countP_true] using countP_eq_of_nodup_mem (hsort.imp fun h => Nat.ne_of_lt h) (List.nodup_range.filter _) (fun x => by simp only [List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]; exact ⟨fun hx => ⟨hbd x hx, x, hx, rfl⟩, fun ⟨_, y, hy, hyx⟩ => hyx ▸ hy⟩) (fun _ => true)
    change act.length ≤ W; rw [heq]; exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl W)
  have htot_len : ((List.range q).map (fun c => (grp c).length)).sum = m := by simpa [List.countP_true] using hflat_grp_cnt (fun _ => true)
  refine ⟨rnet, act', fun gate hg => by rcases List.mem_flatMap.mp hg with ⟨c, hc, hgc⟩; have hv := extractGroupNet_valid (hgrp_sort c) gate hgc; exact ⟨hv.1, hbd gate.2 ((hflat_grp_mem gate.2).mp (List.mem_flatMap.mpr ⟨c, hc, hv.2.2⟩))⟩,
    ?_, hsort.filter _, fun w hw => hbd w (List.mem_filter.mp hw).1, ?_, fun v => by
      rw [hact'_cnt, hact'_cnt, ← hrep_bound v, ← hrep_bound (fun i => !v i)]
      exact ⟨map_sum_le _ fun c hc => by rw [List.countP_congr fun x hx => by rw [applyCEs_flatMap_disjoint List.nodup_range (fun i _ => hgrp_sort i) (fun c1 _ c2 _ => hgrp_disj c1 c2) hc v (hmid_sub c x hx)]]; exact (extractGroupNet_reduces_both (hgrp_sort c) v).1,
             map_sum_le _ fun c hc => by rw [List.countP_congr fun x hx => by rw [applyCEs_flatMap_disjoint List.nodup_range (fun i _ => hgrp_sort i) (fun c1 _ c2 _ => hgrp_disj c1 c2) hc v (hmid_sub c x hx)]]; exact (extractGroupNet_reduces_both (hgrp_sort c) v).2⟩⟩
  · have hmul : ∀ cs : List Nat, (cs.map (fun c => 2 * (grp c).length)).sum = 2 * (cs.map (fun c => (grp c).length)).sum := fun cs => by induction cs with | nil => simp | cons a as ih => simp [ih, Nat.mul_add]
    have := map_sum_le (List.range q) (f1 := fun c => (extractGroupNet (grp c)).length) (f2 := fun c => 2 * (grp c).length) fun c _ => extractGroupNet_length (grp c)
    rw [show rnet.length = ((List.range q).map (fun c => (extractGroupNet (grp c)).length)).sum from List.length_flatMap, hmul, htot_len] at *; omega
  · have h2 : ∀ cs : List Nat, (∀ c ∈ cs, 2 ≤ (grp c).length) → (cs.map (fun c => (midOf c).length)).sum + 2 * cs.length = (cs.map (fun c => (grp c).length)).sum := fun cs => by
      induction cs with
      | nil => intro _; simp
      | cons a as ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; have ha := h a (List.Mem.head _)
        have : (midOf a).length = (grp a).length - 2 := by simp only [midOf, List.length_dropLast, List.length_drop]; omega
        have := ih fun c hc => h c (List.Mem.tail _ hc); omega
    have hm_eq := h2 (List.range q) fun c hc => Nat.le_trans hg2 (hgrp_len c (List.mem_range.mp hc))
    have h1 : act'.length = ((List.range q).map (fun c => (midOf c).length)).sum := by simpa [List.countP_true] using hact'_cnt (fun _ => true)
    have hq_le : q ≤ W / g := Nat.div_le_div_right hact_le_W; rw [List.length_range, htot_len] at hm_eq; omega

theorem applyCEs_blocks_disjoint {W : Nat} {nets : Nat → List (Nat × Nat)} {cs : List Nat} (hnd : cs.Nodup) (hval : ∀ c ∈ cs, ∀ gate ∈ nets c, gate.1 < gate.2 ∧ gate.2 < W) {c : Nat} (hc : c ∈ cs) (v : Nat → Bool) {w : Nat} (hw : w < W) :
    applyCEs (cs.flatMap fun i => shiftNet (i * W) (nets i)) v (c * W + w) = applyCEs (nets c) (fun j => v (c * W + j)) w := by
  have hcongr : ∀ (net : List (Nat × Nat)) (u1 u2 : Nat → Bool), (∀ g ∈ net, g.1 < W ∧ g.2 < W) → (∀ x < W, u1 x = u2 x) → ∀ x < W, applyCEs net u1 x = applyCEs net u2 x := fun net => by
    induction net with | nil => exact fun _ _ _ h => h | cons g rs ih => intro u1 u2 hin h; have hg := hin g (List.Mem.head _); exact ih _ _ (fun x hx => hin x (List.Mem.tail _ hx)) fun x hx => by unfold applyCE; rw [h g.1 hg.1, h g.2 hg.2, h x hx]
  have hdisj : ∀ a b, a ≠ b → ∀ g ∈ shiftNet (b * W) (nets b), (∀ g' ∈ nets b, g'.1 < g'.2 ∧ g'.2 < W) → ∀ x < W, g.1 ≠ a * W + x ∧ g.2 ≠ a * W + x := fun a b hab g hg hvb x hx => by
    rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩; have hv := hvb g' hg'
    have hsep : ∀ y < W, y + b * W ≠ a * W + x := fun y hy h => by
      rcases (show a < b ∨ b < a by omega) with hlt | hgt
      · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right W hlt; rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right W hgt; rw [Nat.add_mul, Nat.one_mul] at this; omega
    exact ⟨hsep g'.1 (by omega), hsep g'.2 hv.2⟩
  induction cs generalizing v with | nil => cases hc | cons a as ih =>
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, applyCEs_append]; by_cases hac : a = c
    · subst hac; rw [applyCEs_frame _ _ (a * W + w) fun g hg => by rcases List.mem_flatMap.mp hg with ⟨b, hb, hgb⟩; exact hdisj a b (fun e => hnd.1 (e ▸ hb)) g hgb (hval b (List.Mem.tail _ hb)) w hw]; exact applyCEs_shiftNet (a * W) (nets a) v w
    · have hcas : c ∈ as := by cases hc with | head => exact absurd rfl hac | tail _ h => exact h
      rw [ih hnd.2 (fun i hi => hval i (List.Mem.tail _ hi)) hcas _]; refine hcongr (nets c) _ _ (fun g hg => by have := hval c hc g hg; omega) (fun x hx => applyCEs_frame _ v (c * W + x) fun g hg => hdisj c a (Ne.symm hac) g hg (hval a (List.Mem.head _)) x hx) w hw

end PolarSweepGather

end
