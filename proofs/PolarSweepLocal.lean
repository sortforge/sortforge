module

public import PolarSweepCouple

/-!
# `PolarSweepLocal`: Local Window Network (`paper/polar_sweep.tex` Lemma 2)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Combines `PolarSweepBaseNet` (`exists_sorted_baseNet`), `PolarSweepCouple` (`wordsOfWeight_mean_cutError_le`,
`cutError_swapBit_le`), `PolarSweepWordsConc` (`wordsOfWeight_mgf_bound`), `PolarSweepConc` (`qreal_markov_upper`),
`SubtreeBudgetPerm` (`perms_sum_eq_words`), and `ReserveLiftWindow` (`routeAux`) to prove
`exists_local_window_net`.
-/

@[expose] public section

namespace PolarSweepLocal

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubtreeBudget SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepWordsConc PolarSweepTreeNet PolarSweepBaseNet PolarSweepCouple

/-! ### Section 1: Public Specification for `ReserveLiftWindow.routeAux` -/

private theorem isPerm_comp_swap' {n a b : Nat} (ha : a < n) (hb : b < n)
    {lbl : Nat → Nat} (hlbl : IsPerm n lbl) : IsPerm n (fun i => lbl (swapAt a b i)) := by
  have hinv : ∀ i, swapAt a b (swapAt a b i) = i := fun i => by
    unfold swapAt; by_cases h1 : i = a
    · subst h1; by_cases h2 : b = i <;> simp [h2]
    · by_cases h2 : i = b
      · subst h2; simp [show i ≠ a by omega]
      · simp [h1, h2]
  have hsw : ∀ i, i < n → swapAt a b i < n := fun i hi => by
    unfold swapAt; by_cases h1 : i = a
    · simp only [h1, ↓reduceIte]; exact hb
    · by_cases h2 : i = b
      · simp only [h2, show b ≠ a by omega, ↓reduceIte]; exact ha
      · simp only [h1, h2, ↓reduceIte]; exact hi
  refine ⟨fun i hi => hlbl.1 _ (hsw i hi), fun i j hi hj hij => ?_, fun y hy => ?_⟩
  · have h1 := hlbl.2.1 _ _ (hsw i hi) (hsw j hj) hij
    have h2 := congrArg (swapAt a b) h1; rwa [hinv, hinv] at h2
  · obtain ⟨k, hk, hky⟩ := hlbl.2.2 y hy
    exact ⟨swapAt a b k, hsw k hk, by dsimp only; rw [hinv]; exact hky⟩

theorem routeAux_spec_pub {n : Nat} (net : List (Nat × Nat))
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
      · exact isPerm_comp_swap' hg.1 hg.2.1 hlbl
    have hrec := ih hrest lbl' hperm'
    have hc1 : (routeAux lbl ((a, b) :: rest)).1 = (min u w, max u w) :: (routeAux lbl' rest).1 := rfl
    have hc2 : (routeAux lbl ((a, b) :: rest)).2 = (routeAux lbl' rest).2 := rfl
    rw [hc1, hc2]
    refine ⟨by simp [hrec.1], ?_, hrec.2.2.1, ?_⟩
    · intro g' hg'; cases hg' with
      | head => exact ⟨by omega, by omega⟩
      | tail _ hm => exact hrec.2.1 g' hm
    · intro v i hi; simp only [applyCEs]
      rw [hrec.2.2.2 (applyCE (min u w) (max u w) v) i hi]
      refine applyCEs_congr_on (fun g' hg' => by have := hrest g' hg'; omega) (fun j hj => ?_) i hi
      dsimp only [lbl']; unfold applyCE
      by_cases hle : u ≤ w
      · simp only [hle, ↓reduceIte, Nat.min_eq_left hle, Nat.max_eq_right hle]
        by_cases hja : j = a
        · subst hja; simp [u, w]
        · have hnu : lbl j ≠ u := fun h => hja (hlbl.2.1 j a hj hg.1 h)
          by_cases hjb : j = b
          · subst hjb; simp [hja, u, w, huw.symm]
          · have hnw : lbl j ≠ w := fun h => hjb (hlbl.2.1 j b hj hg.2.1 h)
            simp [hja, hjb, hnu, hnw]
      · simp only [hle, ↓reduceIte, Nat.min_eq_right (by omega : w ≤ u), Nat.max_eq_left (by omega : w ≤ u)]
        unfold swapAt
        by_cases hja : j = a
        · subst hja; simp [u, w, Bool.and_comm]
        · have hnu : lbl j ≠ u := fun h => hja (hlbl.2.1 j a hj hg.1 h)
          by_cases hjb : j = b
          · subst hjb; simp [hja, u, w, huw, Bool.or_comm]
          · have hnw : lbl j ≠ w := fun h => hjb (hlbl.2.1 j b hj hg.2.1 h)
            simp [hja, hjb, hnu, hnw]

/-! ### Section 2: Probabilistic Existence & Lemma 2 (`exists_local_window_net`) -/

private theorem exists_lt_one_in_list {α : Type} {f : α → Rat} :
    ∀ L : List α, 0 < L.length → sumListRat f L < (L.length : Rat) → ∃ x ∈ L, f x < 1
  | [], h, _ => by simp at h
  | [x], _, h => ⟨x, List.Mem.head _, by
      simp only [sumListRat, List.length_cons, List.length_nil, Nat.zero_add, show ((1 : Nat) : Rat) = 1 from rfl] at h; grind⟩
  | x :: y :: xs, _, h => by
    by_cases hx : f x < 1
    · exact ⟨x, List.Mem.head _, hx⟩
    · simp only [sumListRat, List.length_cons, Rat.natCast_add] at h
      have hrest : sumListRat f (y :: xs) < ((y :: xs).length : Rat) := by
        simp only [sumListRat, List.length_cons, Rat.natCast_add] at h ⊢; grind
      obtain ⟨z, hz, hzf⟩ := exists_lt_one_in_list (y :: xs) (by simp) hrest
      exact ⟨z, List.Mem.tail _ hz, hzf⟩

private theorem cutError_congr_on {n : Nat} {u w : Nat → Bool} (h : ∀ i, i < n → u i = w i) :
    cutError n u = cutError n w := by
  have hz : countZerosRange 0 n u = countZerosRange 0 n w := countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact h i hi
  unfold cutError; rw [hz]
  have hle := countZerosRange_le 0 n w
  exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact h i (by omega)

theorem exists_local_window_net
    {m h K d n : Nat} (hm : 64 ≤ m) (hb : h = 2 ^ m + 2 * m) (hK : K = 2 ^ h)
    (hd : d = 8 * 2 ^ m * (h + 1)) (hn_pos : 0 < n) (hdvd : 2 ^ d ∣ n)
    {ln2Lo : Rat} (hln2_gt : 1 / 2 < ln2Lo) (hln2_le : QReal.ofRat ln2Lo ≤ ln 2)
    (hp_lt : ((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288) < 4 * ((2 ^ m : Nat) : Rat))
    {r s : Rat} (hr0 : 0 ≤ r) (hr2 : (n : Rat) ≤ r * r) (hs0 : 0 < s)
    {t : Nat} (ht : 4 * (n : Rat) / (K : Rat) + r + s ≤ (t : Rat))
    {δ : Rat} (hδ : 0 < δ)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hbad : ln (2 * (F.length : Rat)) + QReal.ofRat (-s * (δ - δ ^ 2 / 2) + (n : Rat) * mgfConst δ) ≤ QReal.ofRat (-1)) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) ∧
      (net.length : Rat) ≤ ((((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288)) / 2) * (n : Rat) ∧
      ∀ x ∈ F, cutError n (applyCEs net x) < 2 * t := by
  obtain ⟨baseNet, hbase_val, hbase_len, hbase_bern⟩ := exists_sorted_baseNet hm hb hK hd hdvd hln2_gt hln2_le hp_lt
  have hbase_in : ∀ g ∈ baseNet, g.1 < n ∧ g.2 < n := fun g hg => ⟨(hbase_val g hg).1, (hbase_val g hg).2.1⟩
  let f : (Fin n → Bool) → Nat := fun y => cutError n (applyCEs baseNet (extWord y))
  have hPpos : 0 < (perms n).length := by rw [perms_length]; exact fact_pos n
  have hPrat : (0 : Rat) < ((perms n).length : Rat) := rat_natCast_pos hPpos
  have hFrat : (0 : Rat) < (F.length : Rat) := rat_natCast_pos hFpos
  have hmgf_nn : 0 ≤ mgfConst δ := by
    unfold mgfConst; have := rat_pow_nonneg (show 0 ≤ δ by grind) 2; have := rat_pow_nonneg (show 0 ≤ δ by grind) 3; grind
  have hbad_word : ∀ u : Nat → Bool,
      sumListRat (fun π => if decide (t ≤ f ((fun i : Fin n => u i.val) ∘ π)) then (1 : Rat) else 0) (perms n) / ((perms n).length : Rat) ≤
        1 / (4 * (F.length : Rat)) := fun u => by
    let x : Fin n → Bool := fun i => u i.val; let k := weight x
    have hk : k ≤ n := weight_le n x
    have hWpos : 0 < (wordsOfWeight n k).length := by rw [wordsOfWeight_length]; exact choose_pos hk
    have hWrat : (0 : Rat) < ((wordsOfWeight n k).length : Rat) := rat_natCast_pos hWpos
    have hprob_eq : sumListRat (fun π => if decide (t ≤ f (x ∘ π)) then (1 : Rat) else 0) (perms n) / ((perms n).length : Rat) =
        ((wordsOfWeight n k).countP (fun y => decide (t ≤ f y)) : Rat) / ((wordsOfWeight n k).length : Rat) := by
      rw [perms_sum_eq_words x (fun y => if decide (t ≤ f y) then (1 : Rat) else 0), sumListRat_ind_eq_countP,
          perms_length, ← choose_mul_fact hk, show choose n k * fact k * fact (n - k) = (fact k * fact (n - k)) * choose n k by
            simp only [Nat.mul_assoc, Nat.mul_comm],
          ← wordsOfWeight_length n k, Rat.natCast_mul (fact k * fact (n - k))]
      have hfac_ne : ((fact k * fact (n - k) : Nat) : Rat) ≠ 0 := by
        have := rat_natCast_pos (Nat.mul_pos (fact_pos k) (fact_pos (n - k))); grind
      exact rat_mul_div_mul_left hfac_ne (by grind)
    rw [hprob_eq]
    by_cases hcnt : (wordsOfWeight n k).countP (fun y => decide (t ≤ f y)) = 0
    · rw [hcnt, show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / ((wordsOfWeight n k).length : Rat) = 0 by rw [Rat.div_def, Rat.zero_mul]]
      exact rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 4 * (F.length : Rat))
    · have hcnt_pos : 0 < (wordsOfWeight n k).countP (fun y => decide (t ≤ f y)) := by omega
      have hmean := wordsOfWeight_mean_cutError_le hn_pos hbase_in hr0 hr2 hbase_bern hk
      have hmgf0 := wordsOfWeight_mgf_bound hk hδ f (cutError_swapBit_le hbase_in)
      have hkn : (k : Rat) * mgfConst δ ≤ (n : Rat) * mgfConst δ :=
        rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) hmgf_nn
      have hmgf := QReal.le_trans hmgf0 (QReal.add_le_add (QReal.le_refl _) (QReal.ofRat_le_ofRat.mpr hkn))
      have hmk := qreal_markov_upper hWpos hδ (by grind : 0 ≤ s) (by grind) hmgf hcnt_pos
      rw [← QReal.ofRat_add] at hmk
      have hqpos : 0 < ((wordsOfWeight n k).countP (fun y => decide (t ≤ f y)) : Rat) / ((wordsOfWeight n k).length : Rat) :=
        rat_div_pos (rat_natCast_pos hcnt_pos) hWrat
      have hln_prod := QReal.le_trans (QReal.add_le_add (QReal.le_refl (ln (2 * (F.length : Rat)))) hmk) hbad
      rw [← ln_mul (by grind) hqpos] at hln_prod
      have hln_half : QReal.ofRat (-1) ≤ ln (1 / 2) := by
        rw [ln_div (by grind) (by grind), ln_one, QReal.sub_eq_add_neg, QReal.zero_add, QReal.ofRat_neg]
        exact qreal_neg_le_neg ln_two_le_one
      have hprod_le := le_of_ln_le (rat_mul_pos (by grind) hqpos) (by grind : (0 : Rat) < 1 / 2) (QReal.le_trans hln_prod hln_half)
      have h4F : (0 : Rat) < 4 * (F.length : Rat) := by grind
      exact (rat_le_div_iff h4F).mpr (by grind)
  let szOf : (Nat → Bool) → Nat → Bool := fun v i => decide (countZerosRange 0 n v ≤ i)
  let badScore : (Fin n → Fin n) → Rat := fun π =>
    sumListRat (fun v =>
      (if decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) then (1 : Rat) else 0) +
      (if decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) then (1 : Rat) else 0)) F
  have havg_lt : sumListRat badScore (perms n) < ((perms n).length : Rat) := by
    have hsw : sumListRat badScore (perms n) / ((perms n).length : Rat) =
        sumListRat (fun v =>
          sumListRat (fun π => if decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) then (1 : Rat) else 0) (perms n) / ((perms n).length : Rat) +
          sumListRat (fun π => if decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) then (1 : Rat) else 0) (perms n) / ((perms n).length : Rat)) F := by
      dsimp only [badScore]; rw [sumListRat_swap, Rat.div_def, Rat.mul_comm, ← sumListRat_smul]
      refine sumListRat_congr fun v _ => ?_
      rw [sumListRat_add, Rat.mul_comm, ← Rat.div_def, ← rat_div_add_div]
    have hle_half : sumListRat badScore (perms n) / ((perms n).length : Rat) ≤ 1 / 2 := by
      rw [hsw]
      have h1 := sumListRat_mono (l := F)
        (f := fun v => sumListRat (fun π => if decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) then (1 : Rat) else 0) (perms n) / ((perms n).length : Rat) +
          sumListRat (fun π => if decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) then (1 : Rat) else 0) (perms n) / ((perms n).length : Rat))
        (g := fun _ => 1 / (4 * (F.length : Rat)) + 1 / (4 * (F.length : Rat)))
        fun v _ => by have := hbad_word v; have := hbad_word (szOf v); grind
      rw [sumListRat_const] at h1
      have h2 : (F.length : Rat) * (1 / (4 * (F.length : Rat)) + 1 / (4 * (F.length : Rat))) = 1 / 2 := by
        rw [rat_div_add_div, show (1 + 1 : Rat) = 2 by grind, Rat.div_def, Rat.div_def]
        have h3 : (F.length : Rat) * (2 * (4 * (F.length : Rat))⁻¹) = ((F.length : Rat) * 2) / ((F.length : Rat) * 4) := by
          rw [Rat.div_def]; grind
        rw [h3, rat_mul_div_mul_left (by grind) (by grind), Rat.div_def]; grind
      rw [h2] at h1; exact h1
    have hmul := Rat.mul_le_mul_of_nonneg_right hle_half (by grind : (0 : Rat) ≤ ((perms n).length : Rat))
    rw [rat_div_mul_cancel (by grind)] at hmul; grind
  obtain ⟨π, hπmem, hπlt⟩ := exists_lt_one_in_list (perms n) hPpos havg_lt
  have hπgood : ∀ v ∈ F, f ((fun i : Fin n => v i.val) ∘ π) < t ∧ f ((fun i : Fin n => szOf v i.val) ∘ π) < t := by
    intro v hv
    have hterm_le : (if decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) then (1 : Rat) else 0) +
        (if decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) then (1 : Rat) else 0) ≤ badScore π := by
      dsimp only [badScore]
      suffices ∀ (L : List (Nat → Bool)) (g : (Nat → Bool) → Rat), (∀ w ∈ L, 0 ≤ g w) → v ∈ L → g v ≤ sumListRat g L from
        this F _ (fun w _ => by cases decide (t ≤ f ((fun i : Fin n => w i.val) ∘ π)) <;> cases decide (t ≤ f ((fun i : Fin n => szOf w i.val) ∘ π)) <;> simp <;> grind) hv
      intro L g hnn hmem; induction L with
      | nil => cases hmem
      | cons a as ih =>
        simp only [sumListRat]; cases hmem with
        | head =>
          have : 0 ≤ sumListRat g as := by
            rw [← show sumListRat (fun _ => (0 : Rat)) as = 0 by rw [sumListRat_const]; grind]
            exact sumListRat_mono fun y hy => hnn y (List.Mem.tail _ hy)
          grind
        | tail _ htl => have := hnn a (List.Mem.head _); have := ih (fun y hy => hnn y (List.Mem.tail _ hy)) htl; grind
    have hlt1 : (if decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) then (1 : Rat) else 0) +
        (if decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) then (1 : Rat) else 0) < 1 := by grind
    constructor
    · exact Classical.byContradiction fun hge => by
        have h1 : decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) = true := decide_eq_true (by omega)
        rw [h1] at hlt1; cases decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) <;> simp at hlt1 <;> grind
    · exact Classical.byContradiction fun hge => by
        have h2 : decide (t ≤ f ((fun i : Fin n => szOf v i.val) ∘ π)) = true := decide_eq_true (by omega)
        rw [h2] at hlt1; cases decide (t ≤ f ((fun i : Fin n => v i.val) ∘ π)) <;> simp at hlt1 <;> grind
  let lbl : Nat → Nat := fun i => if h : i < n then (π ⟨i, h⟩).val else i
  have ⟨hπinj, hπsurj⟩ := perms_bijective hπmem
  have hlbl : IsPerm n lbl :=
    ⟨fun i hi => by dsimp only [lbl]; simp only [hi, ↓reduceDIte]; exact (π ⟨i, hi⟩).isLt,
     fun i j hi hj hij => by
       dsimp only [lbl] at hij; simp only [hi, hj, ↓reduceDIte] at hij
       exact congrArg Fin.val (hπinj ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hij)),
     fun y hy => by
       obtain ⟨k, hk⟩ := hπsurj ⟨y, hy⟩
       exact ⟨k.val, k.isLt, by dsimp only [lbl]; simp only [k.isLt, ↓reduceDIte]; exact congrArg Fin.val hk⟩⟩
  have ⟨hstd_len, hstd_val, hρ, heval⟩ := routeAux_spec_pub baseNet hbase_val lbl hlbl
  let stdNet := (routeAux lbl baseNet).1; let ρ := (routeAux lbl baseNet).2
  refine ⟨stdNet, hstd_val, by rwa [show (stdNet.length : Rat) = (baseNet.length : Rat) by exact congrArg (fun k : Nat => (k : Rat)) hstd_len], ?_⟩
  intro v hv
  let z := countZerosRange 0 n v; let sz := szOf v
  have hsz_sorted : IsSorted n sz := fun i j hij _ hi => by dsimp only [sz, szOf] at hi ⊢; rw [decide_eq_true_eq] at hi ⊢; omega
  have hsz_z : countZerosRange 0 n sz = z := by
    have hz_le : z ≤ n := countZerosRange_le 0 n v
    rw [countZerosRange_eq_countP, range_split_eq hz_le, List.countP_append, List.countP_map]
    have hL : (List.range z).countP (fun i => !sz (0 + i)) = z := by
      rw [List.countP_congr (q := fun _ => true) (fun i hi => by rw [List.mem_range] at hi; simp [sz, szOf]; exact hi),
          List.countP_true, List.length_range]
    have hR : (List.range (n - z)).countP ((fun i => !sz (0 + i)) ∘ fun i => z + i) = 0 := by
      rw [List.countP_eq_zero]; intro i _; simp [Function.comp, sz, szOf]; exact Nat.le_add_right z i
    rw [hL, hR, Nat.add_zero]
  have hcz : ∀ (gs : List (Nat × Nat)) (u : Nat → Bool), (∀ g ∈ gs, g.1 < n ∧ g.2 < n) →
      countZerosRange 0 n (applyCEs gs u) = countZerosRange 0 n u := fun gs u hin => by
    have h1 := countOnesRange_applyCEs_conserved (start := 0) (len := n) (fun g hg => by have := hin g hg; omega) u
    have h2 := countOnesRange_add_zeros 0 n (applyCEs gs u); have h3 := countOnesRange_add_zeros 0 n u; omega
  have hcz_lbl : ∀ u : Nat → Bool, countZerosRange 0 n (fun j => u (lbl j)) = countZerosRange 0 n u := fun u => by
    rw [countZerosRange_eq_countP, countZerosRange_eq_countP]
    have h1 : (List.range n).countP (fun i => !u (lbl (0 + i))) = (List.range n).countP (fun i => !u (lbl i)) :=
      List.countP_congr fun i _ => by rw [Nat.zero_add]
    have h2 : (List.range n).countP (fun i => !u (0 + i)) = (List.range n).countP (fun i => !u i) :=
      List.countP_congr fun i _ => by rw [Nat.zero_add]
    rw [h1, h2]; exact countP_perm hlbl (fun i => !u i)
  have hcons_std : countZerosRange 0 n (applyCEs stdNet v) = z := hcz stdNet v (fun g hg => by have := hstd_val g hg; omega)
  have hcons_v : countZerosRange 0 n (applyCEs baseNet (fun j => v (lbl j))) = z := (hcz baseNet _ hbase_in).trans (hcz_lbl v)
  have hcons_sz : countZerosRange 0 n (applyCEs baseNet (fun j => sz (lbl j))) = z := (hcz baseNet _ hbase_in).trans ((hcz_lbl sz).trans hsz_z)
  have hfix : ∀ i, i < n → applyCEs baseNet (fun j => sz (lbl j)) i = sz (ρ i) := fun i hi => by
    rw [← heval sz i hi, applyCEs_isSorted_fix hstd_val hsz_sorted (ρ i) (hρ.1 i hi)]
  have hd_eq : deltaDisagree n (applyCEs stdNet v) sz =
      deltaDisagree n (applyCEs baseNet (fun j => v (lbl j))) (applyCEs baseNet (fun j => sz (lbl j))) := by
    rw [← deltaDisagree_perm hρ (applyCEs stdNet v) sz]; unfold deltaDisagree; congr 1
    · exact List.countP_congr fun i hi => by rw [List.mem_range] at hi; dsimp only; rw [heval v i hi, hfix i hi]
    · exact List.countP_congr fun i hi => by rw [List.mem_range] at hi; dsimp only; rw [heval v i hi, hfix i hi]
  have htri := deltaDisagree_triangle n (applyCEs baseNet (fun j => v (lbl j))) sz (applyCEs baseNet (fun j => sz (lbl j)))
  have he0 : deltaDisagree n (applyCEs stdNet v) sz = cutError n (applyCEs stdNet v) := by
    have := cutError_eq_deltaDisagree_sorted n (applyCEs stdNet v); rwa [hcons_std] at this
  have he1 : deltaDisagree n (applyCEs baseNet (fun j => v (lbl j))) sz = cutError n (applyCEs baseNet (fun j => v (lbl j))) := by
    have := cutError_eq_deltaDisagree_sorted n (applyCEs baseNet (fun j => v (lbl j))); rwa [hcons_v] at this
  have he2 : deltaDisagree n sz (applyCEs baseNet (fun j => sz (lbl j))) = cutError n (applyCEs baseNet (fun j => sz (lbl j))) := by
    rw [deltaDisagree_symm]; have := cutError_eq_deltaDisagree_sorted n (applyCEs baseNet (fun j => sz (lbl j))); rwa [hcons_sz] at this
  have ⟨hg1, hg2⟩ := hπgood v hv
  have hce1 : cutError n (applyCEs baseNet (fun j => v (lbl j))) = f ((fun i : Fin n => v i.val) ∘ π) :=
    cutError_congr_on (applyCEs_congr_on hbase_in fun i hi => by unfold extWord; dsimp only [lbl, Function.comp]; simp only [hi, ↓reduceDIte])
  have hce2 : cutError n (applyCEs baseNet (fun j => sz (lbl j))) = f ((fun i : Fin n => szOf v i.val) ∘ π) :=
    cutError_congr_on (applyCEs_congr_on hbase_in fun i hi => by unfold extWord; dsimp only [lbl, Function.comp, sz]; simp only [hi, ↓reduceDIte])
  omega

end PolarSweepLocal

end
