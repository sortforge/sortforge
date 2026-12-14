module

public import PolarSweepChoices

/-!
# `PolarSweepWordsConc`: `k`-Step Bounded-Differences Concentration on `wordsOfWeight n k`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Relates `allChoices (List.finRange n) k` to `wordsOfWeight n k` (`allChoices_sum_eq_words`)
and derives `wordsOfWeight_mgf_bound`.
-/

@[expose] public section

namespace PolarSweepWordsConc

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords PolarSweepConc PolarSweepProdConc PolarSweepChoices

private theorem allChoices_erase_eq_ind {n : Nat} : ∀ (k : Nat) (rem pre : List (Fin n)) (u : Fin n),
    rem.Nodup → u ∈ rem → ∀ g : (Fin n → Bool) → Rat,
      sumListRat (fun s => g (wordOfList (pre ++ u :: s))) (allChoices (rem.erase u) k) =
      sumListRat (fun s => if s.any (· == u) then 0 else g (wordOfList (pre ++ u :: s))) (allChoices rem k)
  | 0, _, _, _, _, _, _ => by simp [allChoices, sumListRat]
  | k + 1, rem, pre, u, hnd, hu, g => by
    simp only [allChoices, sumListRat_flatMap]
    rw [sumListRat_erase hnd hu]
    have hzero : sumListRat (fun s => if s.any (· == u) then 0 else g (wordOfList (pre ++ u :: s)))
        ((allChoices (rem.erase u) k).map (u :: ·)) = 0 := by
      rw [sumListRat_map, sumListRat_congr (g := fun _ => (0 : Rat)) (fun _ _ => by simp), sumListRat_const]; grind
    rw [hzero, Rat.zero_add]; refine sumListRat_congr fun v hv => ?_
    have hvu : v ≠ u := fun e => hnd.not_mem_erase (e ▸ hv)
    rw [sumListRat_map, sumListRat_map]
    have hcomm : ∀ s : List (Fin n), wordOfList (pre ++ u :: v :: s) = wordOfList ((pre ++ [v]) ++ u :: s) := fun s => by
      funext i; unfold wordOfList; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, beq_iff_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨by rintro ⟨x, (h | rfl | rfl | h), rfl⟩; exact ⟨x, Or.inl (Or.inl h), rfl⟩; exact ⟨x, Or.inr (Or.inl rfl), rfl⟩
                exact ⟨x, Or.inl (Or.inr rfl), rfl⟩; exact ⟨x, Or.inr (Or.inr h), rfl⟩,
             by rintro ⟨x, ((h | rfl) | rfl | h), rfl⟩; exact ⟨x, Or.inl h, rfl⟩; exact ⟨x, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
                exact ⟨x, Or.inr (Or.inl rfl), rfl⟩; exact ⟨x, Or.inr (Or.inr (Or.inr h)), rfl⟩⟩
    have h1 := allChoices_erase_eq_ind k (rem.erase v) (pre ++ [v]) u (hnd.erase v) ((List.mem_erase_of_ne (Ne.symm hvu)).mpr hu) g
    have h2 := allChoices_sum_nodup_congr k ((rem.erase u).erase v) ((rem.erase v).erase u) ((hnd.erase u).erase v) ((hnd.erase v).erase u)
      (fun x => by
        by_cases hxu : x = u
        · subst hxu; exact ⟨fun h => absurd (List.mem_of_mem_erase h) hnd.not_mem_erase, fun h => absurd h (hnd.erase v).not_mem_erase⟩
        · by_cases hxv : x = v
          · subst hxv; exact ⟨fun h => absurd h (hnd.erase u).not_mem_erase, fun h => absurd (List.mem_of_mem_erase h) hnd.not_mem_erase⟩
          · simp [List.mem_erase_of_ne, hxu, hxv]) (pre ++ [v, u]) g
    have hl1 : sumListRat (fun s => g (wordOfList (pre ++ u :: v :: s))) (allChoices ((rem.erase u).erase v) k) =
        sumListRat (fun s => g (wordOfList ((pre ++ [v, u]) ++ s))) (allChoices ((rem.erase u).erase v) k) :=
      sumListRat_congr fun s _ => by rw [hcomm s]; simp [List.append_assoc]
    have hl2 : sumListRat (fun s => g (wordOfList ((pre ++ [v, u]) ++ s))) (allChoices ((rem.erase v).erase u) k) =
        sumListRat (fun s => g (wordOfList ((pre ++ [v]) ++ u :: s))) (allChoices ((rem.erase v).erase u) k) :=
      sumListRat_congr fun s _ => by simp [List.append_assoc]
    rw [hl1, h2, hl2, h1]
    exact sumListRat_congr fun s _ => by simp [beq_eq_false_iff_ne.mpr hvu, hcomm s]

private theorem sum_setBit_eq {n k : Nat} (u : Fin n) (g : (Fin n → Bool) → Rat) :
    sumListRat (fun w => if w u then 0 else g (fun i => if i = u then true else w i)) (wordsOfWeight n k) =
    sumListRat (fun w => if w u then g w else 0) (wordsOfWeight n (k + 1)) := by
  have hndA : ∀ m, (allWords m).Nodup := fun m => by
    induction m with | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩ | succ t ih =>
      unfold allWords; rw [List.nodup_append]
      have hsn : ∀ b (x y : Fin t → Bool), snocWord x b = snocWord y b → x = y := fun b x y h =>
        funext fun i => by simpa [snocWord, i.isLt] using congrFun h ⟨i.val, by omega⟩
      have hmap_nd : ∀ b, ((allWords t).map (fun x => snocWord x b)).Nodup := fun b => by
        suffices ∀ l : List (Fin t → Bool), l.Nodup → (l.map (fun x => snocWord x b)).Nodup from this _ ih
        intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ihl =>
          intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩; rw [hsn b y a hyx] at hy; exact h.1 hy, ihl h.2⟩
      exact ⟨hmap_nd false, hmap_nd true, fun a ha b hb heq => by
        subst heq; rcases List.mem_map.mp ha with ⟨x, _, rfl⟩; rcases List.mem_map.mp hb with ⟨y, _, hxy⟩
        have := congrFun hxy (Fin.last t); simp [snocWord, Fin.last] at this⟩
  let fSet : (Fin n → Bool) → (Fin n → Bool) := fun w i => if i = u then true else w i
  let fClr : (Fin n → Bool) → (Fin n → Bool) := fun w i => if i = u then false else w i
  have hwt_set : ∀ w : Fin n → Bool, w u = false → weight (fSet w) = weight w + 1 := fun w hw => by
    unfold weight
    have hrm : ∀ (l : List (Fin n)) (p : Fin n → Bool), l.Nodup → u ∈ l → l.countP p = (if p u then 1 else 0) + (l.erase u).countP p := by
      intro l p hnd hu; induction l with | nil => cases hu | cons a as ih =>
        rw [List.nodup_cons] at hnd; simp only [List.countP_cons, List.erase_cons]
        by_cases hau : a = u; · subst hau; simp; omega
        · have hu' : u ∈ as := by cases hu with | head => exact absurd rfl hau | tail _ h => exact h
          simp only [beq_eq_false_iff_ne.mpr hau, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih hnd.2 hu']; omega
    rw [hrm _ (fSet w) (List.nodup_finRange n) (List.mem_finRange u), hrm _ w (List.nodup_finRange n) (List.mem_finRange u)]
    rw [List.countP_congr (l := (List.finRange n).erase u) (p := fSet w) (q := w) fun i hi => by
      have hiu : i ≠ u := fun e => (List.nodup_finRange n).not_mem_erase (e ▸ hi); simp [fSet, hiu]]
    simp [fSet, hw]; omega
  have hlhs : sumListRat (fun w => if w u then 0 else g (fSet w)) (wordsOfWeight n k) =
      sumListRat (fun w => g (fSet w)) ((wordsOfWeight n k).filter (fun w => !w u)) := by
    rw [sumListRat_filter_ind]; exact sumListRat_congr fun w _ => by cases w u <;> simp
  have hrhs : sumListRat (fun w => if w u then g w else 0) (wordsOfWeight n (k + 1)) =
      sumListRat g ((wordsOfWeight n (k + 1)).filter (fun w => w u)) :=
    (sumListRat_filter_ind (fun w => w u) g (wordsOfWeight n (k + 1))).symm
  rw [hlhs, hrhs, ← sumListRat_map fSet g]
  have hnd1 : (((wordsOfWeight n k).filter (fun w => !w u)).map fSet).Nodup := by
    have hinj : ∀ x ∈ (wordsOfWeight n k).filter (fun w => !w u), ∀ y ∈ (wordsOfWeight n k).filter (fun w => !w u), fSet x = fSet y → x = y := fun x hx y hy hxy => by
      have hx0 : x u = false := by simpa using (List.mem_filter.mp hx).2
      have hy0 : y u = false := by simpa using (List.mem_filter.mp hy).2
      funext i; by_cases hiu : i = u; · subst hiu; exact hx0.trans hy0.symm
      · simpa [fSet, hiu] using congrFun hxy i
    suffices ∀ l : List (Fin n → Bool), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, fSet x = fSet y → x = y) → (l.map fSet).Nodup from
      this _ (((hndA n).filter _).filter _) hinj
    intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ihl =>
      intro hnd hi; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; rw [hi b (List.Mem.tail _ hb) a (List.Mem.head _) hba] at hb; exact hnd.1 hb,
             ihl hnd.2 fun x hx y hy => hi x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)⟩
  have hmem : ∀ y, y ∈ ((wordsOfWeight n k).filter (fun w => !w u)).map fSet ↔ y ∈ (wordsOfWeight n (k + 1)).filter (fun w => w u) := fun y => by
    rw [List.mem_map]; constructor
    · rintro ⟨w, hw, rfl⟩; rcases List.mem_filter.mp hw with ⟨hwk, hw0⟩
      have hwu : w u = false := by simpa using hw0
      have hwk' : weight w = k := beq_iff_eq.mp (List.mem_filter.mp hwk).2
      exact List.mem_filter.mpr ⟨mem_wordsOfWeight (by rw [hwt_set w hwu, hwk']), by simp [fSet]⟩
    · intro hy; rcases List.mem_filter.mp hy with ⟨hyk, hy1⟩
      have hyk' : weight y = k + 1 := beq_iff_eq.mp (List.mem_filter.mp hyk).2
      have hfs : fSet (fClr y) = y := funext fun i => by by_cases hiu : i = u <;> simp [fSet, fClr, hiu, hy1]
      have hcw : weight (fClr y) = k := by have := hwt_set (fClr y) (by simp [fClr]); rw [hfs, hyk'] at this; omega
      exact ⟨fClr y, List.mem_filter.mpr ⟨mem_wordsOfWeight hcw, by simp [fClr]⟩, hfs⟩
  classical
  exact sumListRat_nodup_eq hnd1 (((hndA n).filter _).filter _) hmem g

theorem allChoices_sum_eq_words {n : Nat} : ∀ (k : Nat), k ≤ n →
    ∀ g : (Fin n → Bool) → Rat,
      sumListRat (fun s => g (wordOfList s)) (allChoices (List.finRange n) k) =
      (fact k : Rat) * sumListRat g (wordsOfWeight n k)
  | 0, _, g => by
    have hch0 : choose n 0 = 1 := by cases n <;> rfl
    have hlen : (wordsOfWeight n 0).length = 1 := by rw [wordsOfWeight_length, hch0]
    have hmem : (fun _ : Fin n => false) ∈ wordsOfWeight n 0 := mem_wordsOfWeight (by unfold weight; simp)
    cases hw : wordsOfWeight n 0 with
    | nil => rw [hw] at hlen; simp at hlen
    | cons a as =>
      cases as with
      | cons b bs => rw [hw] at hlen; simp at hlen
      | nil =>
        rw [hw] at hmem; rcases List.mem_singleton.mp hmem with rfl
        have hwl : wordOfList ([] : List (Fin n)) = fun _ => false := funext fun _ => rfl
        simp [allChoices, hwl, sumListRat, fact]
  | k + 1, hk, g => by
    simp only [allChoices, sumListRat_flatMap]
    have hstep1 : sumListRat (fun u => sumListRat (fun s => g (wordOfList s)) ((allChoices ((List.finRange n).erase u) k).map (u :: ·))) (List.finRange n) =
        sumListRat (fun u => sumListRat (fun s => if wordOfList s u then 0 else g (fun i => if i = u then true else wordOfList s i)) (allChoices (List.finRange n) k)) (List.finRange n) :=
      sumListRat_congr fun u _ => by
        rw [sumListRat_map]
        have h1 := allChoices_erase_eq_ind k (List.finRange n) [] u (List.nodup_finRange n) (List.mem_finRange u) g
        simp only [List.nil_append] at h1; rw [h1]
        exact sumListRat_congr fun s _ => by
          have hset : wordOfList (u :: s) = fun i => if i = u then true else wordOfList s i := funext fun i => by
            unfold wordOfList; simp only [List.any_cons]
            by_cases hiu : i = u
            · subst hiu; simp
            · simp [hiu, beq_eq_false_iff_ne.mpr (Ne.symm hiu)]
          by_cases hu : s.any (· == u) <;> simp [wordOfList, hu, hset]
    rw [hstep1]
    have hih : sumListRat (fun u => sumListRat (fun s => if wordOfList s u then 0 else g (fun i => if i = u then true else wordOfList s i)) (allChoices (List.finRange n) k)) (List.finRange n) =
        (fact k : Rat) * sumListRat (fun u => sumListRat (fun w => if w u then 0 else g (fun i => if i = u then true else w i)) (wordsOfWeight n k)) (List.finRange n) := by
      rw [← sumListRat_smul]
      exact sumListRat_congr fun u _ => allChoices_sum_eq_words k (by omega) (fun w => if w u then 0 else g (fun i => if i = u then true else w i))
    rw [hih, sumListRat_congr fun u _ => sum_setBit_eq u g, sumListRat_swap]
    have hcnt : sumListRat (fun w => sumListRat (fun u => if w u then g w else 0) (List.finRange n)) (wordsOfWeight n (k + 1)) =
        ((k + 1 : Nat) : Rat) * sumListRat g (wordsOfWeight n (k + 1)) := by
      rw [← sumListRat_smul]; refine sumListRat_congr fun w hw => ?_
      have hwk : weight w = k + 1 := beq_iff_eq.mp (List.mem_filter.mp hw).2
      have h1 : sumListRat (fun u => if w u then g w else 0) (List.finRange n) =
          g w * sumListRat (fun u => if w u then (1 : Rat) else 0) (List.finRange n) := by
        rw [← sumListRat_smul]; exact sumListRat_congr fun u _ => by cases w u <;> simp
      rw [h1, sumListRat_ind_eq_countP]; change g w * (weight w : Rat) = _; rw [hwk, Rat.mul_comm]
    rw [hcnt, ← Rat.mul_assoc]; congr 1
    change ((fact k : Rat) * ((k + 1 : Nat) : Rat)) = ((fact (k + 1) : Nat) : Rat)
    rw [← Rat.natCast_mul, show fact (k + 1) = (k + 1) * fact k from rfl, Nat.mul_comm]

theorem wordsOfWeight_mgf_bound {n k : Nat} (hk : k ≤ n) {δ : Rat} (hδ : 0 < δ)
    (f : (Fin n → Bool) → Nat)
    (hswap : ∀ (y : Fin n → Bool) (u v : Fin n), y u = true → y v = false →
      (f y : Rat) - (f (swapBit y u v) : Rat) ≤ 1) :
    ln (sumListRat (fun y => (1 + δ) ^ f y) (wordsOfWeight n k) / ((wordsOfWeight n k).length : Rat)) ≤
      (sumListRat (fun y => (f y : Rat)) (wordsOfWeight n k) / ((wordsOfWeight n k).length : Rat)) • ln (1 + δ) +
      QReal.ofRat ((k : Rat) * mgfConst δ) := by
  have hbase := allChoices_mgf_bound hδ f hswap k (List.finRange n) [] (List.nodup_finRange n) (by simp [hk]) (by simp)
  simp only [List.nil_append] at hbase
  have hfact_pos : ∀ m, 0 < fact m := fun m => by induction m with | zero => decide | succ t ih => exact Nat.mul_pos (Nat.succ_pos t) ih
  have hfp : (fact k : Rat) ≠ 0 := by have := rat_natCast_pos (hfact_pos k); grind
  have hlen_w : 0 < (wordsOfWeight n k).length := by
    rw [wordsOfWeight_length]; have hcf := choose_mul_fact hk; have hfn := hfact_pos n
    by_cases hc0 : choose n k = 0
    · rw [hc0, Nat.zero_mul, Nat.zero_mul] at hcf; omega
    · omega
  have hlp : ((wordsOfWeight n k).length : Rat) ≠ 0 := by have := rat_natCast_pos hlen_w; grind
  have hlen_c : ((allChoices (List.finRange n) k).length : Rat) = (fact k : Rat) * ((wordsOfWeight n k).length : Rat) := by
    have h1 := allChoices_sum_eq_words k hk (fun _ => (1 : Rat))
    rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one] at h1; exact h1
  have hM := allChoices_sum_eq_words k hk (fun y => (1 + δ) ^ f y)
  have hμ := allChoices_sum_eq_words k hk (fun y => (f y : Rat))
  rw [hM, hμ, hlen_c, rat_mul_div_mul_left hfp hlp, rat_mul_div_mul_left hfp hlp] at hbase
  exact hbase

end PolarSweepWordsConc

end
