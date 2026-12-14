module

public import PolarSweepGatherBase

/-! # `PolarSweepGatherRound`: Single Multi-Block Gathering Round (`paper/polar_sweep.tex`, Lemma 3) -/

@[expose] public section

namespace PolarSweepGather

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveSweepProb
open ReserveLiftCore ReserveLiftWindow ReserveLiftGatherComb
open PolarSweepConc PolarSweepProdConc PolarSweepChoices PolarSweepWordsConc

/-! ### Section 3: Product-Space Concentration & Multi-Block Gathering Round -/

private def permToNat {m : Nat} (π : Fin m → Fin m) : Nat → Nat := fun i => if h : i < m then (π ⟨i, h⟩).val else i
private def natToFin {m : Nat} (hm : 0 < m) (p : Nat → Nat) : Fin m → Fin m := fun j => ⟨p j.val % m, Nat.mod_lt _ hm⟩

private theorem prodSpace_evalSum_avg {α : Type} :
    ∀ (Ls : List (List α)) (fs : List (α → Nat)) (μs : List Rat), Ls.length = fs.length → Ls.length = μs.length → (∀ i (hi : i < Ls.length), 0 < Ls[i].length) →
      (∀ i (h1 : i < Ls.length) (h2 : i < fs.length) (h3 : i < μs.length), sumListRat (fun x => (fs[i] x : Rat)) Ls[i] / (Ls[i].length : Rat) ≤ μs[i]) →
      sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) / ((prodSpace Ls).length : Rat) ≤ sumListRat id μs
  | [], [], [], _, _, _, _ => by simp only [prodSpace, evalSum, sumListRat, List.length_cons, List.length_nil, show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | L :: Ls, f :: fs, μ :: μs, h1, h2, hpos, hle => by
    have hLpos := hpos 0 (by simp); have hLs_pos : ∀ i (hi : i < Ls.length), 0 < Ls[i].length := fun i hi => hpos (i + 1) (by simp; omega)
    have hPpos := prodSpace_pos Ls fun L' hL' => by rcases List.mem_iff_getElem.mp hL' with ⟨i, hi, rfl⟩; exact hLs_pos i hi
    have hrec := prodSpace_evalSum_avg Ls fs μs (by simp at h1; omega) (by simp at h2; omega) hLs_pos fun i a b c => hle (i + 1) (by simp; omega) (by simp; omega) (by simp; omega)
    have hhead := hle 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at hhead
    have hP_len : (prodSpace (L :: Ls)).length = L.length * (prodSpace Ls).length := by rw [prodSpace_length, prodSpace_length, List.map_cons, List.prod_cons]
    have hLp : (L.length : Rat) ≠ 0 := by have := rat_natCast_pos hLpos; grind
    have hPp : ((prodSpace Ls).length : Rat) ≠ 0 := by have := rat_natCast_pos hPpos; grind
    have hsum : sumListRat (fun xs => (evalSum (f :: fs) xs : Rat)) (prodSpace (L :: Ls)) = ((prodSpace Ls).length : Rat) * sumListRat (fun x => (f x : Rat)) L + (L.length : Rat) * sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls) := by
      change sumListRat (fun xs => (evalSum (f :: fs) xs : Rat)) (L.flatMap fun x => (prodSpace Ls).map (x :: ·)) = _
      rw [sumListRat_flatMap, sumListRat_congr (g := fun x => ((prodSpace Ls).length : Rat) * (f x : Rat) + sumListRat (fun xs => (evalSum fs xs : Rat)) (prodSpace Ls)) (fun x _ => by rw [sumListRat_map]; simp only [evalSum, Rat.natCast_add]; rw [sumListRat_add, sumListRat_const]), sumListRat_add, sumListRat_smul, sumListRat_const]
    rw [hsum, hP_len, Rat.natCast_mul, ← rat_div_add_div, show ((prodSpace Ls).length : Rat) * sumListRat (fun x => (f x : Rat)) L / ((L.length : Rat) * ((prodSpace Ls).length : Rat)) = sumListRat (fun x => (f x : Rat)) L / (L.length : Rat) by rw [Rat.mul_comm (L.length : Rat), rat_mul_div_mul_left hPp hLp], rat_mul_div_mul_left hLp hPp, sumListRat]; grind
  | [], _ :: _, _, h, _, _, _ => by simp at h | _ :: _, [], _, h, _, _, _ => by simp at h | _ :: _, _ :: _, [], _, h, _, _ => by simp at h | [], [], _ :: _, _, h, _, _ => by simp at h

private theorem mem_prodSpace_get {α : Type} : ∀ (Ls : List (List α)) (ys : List α), ys ∈ prodSpace Ls → ys.length = Ls.length ∧ ∀ i (h1 : i < ys.length) (h2 : i < Ls.length), ys[i] ∈ Ls[i]
  | [], ys, h => by simp [prodSpace] at h; subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | L :: Lr, ys, h => by
    rcases List.mem_flatMap.mp h with ⟨a, ha, hm⟩; rcases List.mem_map.mp hm with ⟨yr, hyr, rfl⟩
    have ⟨hl, hget⟩ := mem_prodSpace_get Lr yr hyr; exact ⟨by simp [hl], fun i h1 h2 => by cases i with | zero => exact ha | succ j => exact hget j (by simp at h1; omega) (by simp at h2; omega)⟩

private theorem evalSum_le_of_le {α : Type} : ∀ (fs : List (α → Nat)) (ys : List α) (us : List Nat), fs.length = ys.length → fs.length = us.length →
    (∀ i (a : i < fs.length) (b : i < ys.length) (c : i < us.length), us[i] ≤ fs[i] ys[i]) → us.sum ≤ evalSum fs ys
  | [], [], [], _, _, _ => Nat.le_refl 0
  | f :: fs, y :: ys, u :: us, h1, h2, hle => by
    simp only [List.sum_cons, evalSum]; have h0 := hle 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
    have hr := evalSum_le_of_le fs ys us (by simp at h1; omega) (by simp at h2; omega) fun i a b c => hle (i + 1) (by simp; omega) (by simp; omega) (by simp; omega); omega
  | [], _ :: _, _, h, _, _ => by simp at h | _ :: _, [], _, h, _, _ => by simp at h | _ :: _, _ :: _, [], _, h, _ => by simp at h | [], [], _ :: _, _, h, _ => by simp at h

private theorem exists_good_of_countP_le {α : Type} {xs : List α} {ps : List (α → Bool)} {K : Nat} (hK : ps.length < K) (hxs : 0 < xs.length) (h : ∀ p ∈ ps, K * xs.countP p ≤ xs.length) : ∃ x ∈ xs, ∀ p ∈ ps, p x = false := by
  have hun : ∀ qs : List (α → Bool), xs.countP (fun x => qs.any (· x)) ≤ (qs.map (fun p => xs.countP p)).sum := fun qs => by
    induction qs with | nil => simp | cons q qs ih => simp only [List.any_cons, List.map_cons, List.sum_cons]; have := countP_imp_or xs (p := fun x => q x || qs.any (· x)) (q1 := q) (q2 := fun x => qs.any (· x)) fun x hx => (Bool.or_eq_true _ _).mp hx; omega
  have hmul : ∀ qs : List (α → Bool), (∀ p ∈ qs, K * xs.countP p ≤ xs.length) → K * (qs.map (fun p => xs.countP p)).sum ≤ qs.length * xs.length := fun qs => by
    induction qs with | nil => intro _; simp | cons q qs ih => intro hq; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]; have := hq q (List.Mem.head _); have := ih fun p hp => hq p (List.Mem.tail _ hp); omega
  have hcnt : xs.countP (fun x => ps.any (· x)) < xs.length := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left K (hun ps)) (hmul ps h)) (Nat.mul_lt_mul_of_pos_right hK hxs))
  rcases List.countP_pos_iff.mp (show 0 < xs.countP (fun x => !ps.any (· x)) by have := countP_compl xs (fun x => ps.any (· x)); omega) with ⟨x, hx, hfx⟩
  exact ⟨x, hx, fun p hp => by simp only [Bool.not_eq_true', List.any_eq_false] at hfx; cases hpv : p x with | false => rfl | true => exact absurd hpv (hfx p hp)⟩

theorem exists_polar_gather_round {B W g aCur aNext : Nat} (hg2 : 2 ≤ g) (hWpos : 0 < W) (_haNext : 1 ≤ aNext)
    (acts : Nat → List Nat) (hsort : ∀ c < B, (acts c).Pairwise (· < ·)) (hbd : ∀ c < B, ∀ w ∈ acts c, w < W)
    (hhalf : ∀ c < B, W ≤ 2 * (acts c).length) (hgm : ∀ c < B, g ≤ (acts c).length) (hmean : 8 * g * aCur * aCur ≤ W * aNext)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hF1 : ∀ x ∈ F, ((List.range B).map fun c => if (c + 1) * W ≤ countZerosRange 0 (B * W) x then (acts c).countP (fun w => x (c * W + w)) else 0).sum ≤ aCur)
    (hF0 : ∀ x ∈ F, ((List.range B).map fun c => if countZerosRange 0 (B * W) x ≤ c * W then (acts c).countP (fun w => !x (c * W + w)) else 0).sum ≤ aCur)
    {δ : Rat} (hδ : 0 < δ) (hmargin : ln (4 * (F.length : Rat)) + QReal.ofRat (-(aNext : Rat) / 2 * (δ - δ ^ 2 / 2) + (aCur : Rat) * mgfConst δ) ≤ QReal.ofRat (-1)) :
    ∃ (roundNet : List (Nat × Nat)) (acts' : Nat → List Nat),
      (∀ gate ∈ roundNet, gate.1 < gate.2 ∧ gate.2 < B * W) ∧ roundNet.length ≤ 2 * (B * W) ∧
      (∀ c < B, (acts' c).Pairwise (· < ·) ∧ (∀ w ∈ acts' c, w < W) ∧ (acts c).length - 2 * (W / g) ≤ (acts' c).length) ∧
      (∀ x ∈ F, ((List.range B).map fun c => if (c + 1) * W ≤ countZerosRange 0 (B * W) x then (acts' c).countP (fun w => applyCEs roundNet x (c * W + w)) else 0).sum < aNext) ∧
      (∀ x ∈ F, ((List.range B).map fun c => if countZerosRange 0 (B * W) x ≤ c * W then (acts' c).countP (fun w => !applyCEs roundNet x (c * W + w)) else 0).sum < aNext) := by
  let Ls : List (List (Nat → Nat)) := (List.range B).map fun c => (perms (acts c).length).map permToNat; let P := prodSpace Ls
  have hLs_pos : ∀ i (hi : i < Ls.length), 0 < Ls[i].length := fun i hi => by simp only [Ls, List.getElem_map, List.length_map, perms_length]; exact fact_pos _
  have hPpos : 0 < P.length := prodSpace_pos Ls fun L hL => by rcases List.mem_iff_getElem.mp hL with ⟨i, hi, rfl⟩; exact hLs_pos i hi
  let blkF : (Nat → Bool) → (Nat → Bool) → Nat → (Nat → Nat) → Nat := fun actC v c p => if h : actC c ∧ 0 < (acts c).length then groupRepeats (acts c).length g (fun j => v (c * W + (acts c)[(natToFin h.2 p j).val])) else 0
  let evBad : (Nat → Bool) → (Nat → Bool) → List (Nat → Nat) → Bool := fun actC v xs => decide (aNext ≤ evalSum ((List.range B).map (blkF actC v)) xs)
  have hbad_le : ∀ (actC v : Nat → Bool), ((List.range B).map fun c => if actC c then (acts c).countP (fun w => v (c * W + w)) else 0).sum ≤ aCur → 4 * F.length * P.countP (evBad actC v) ≤ P.length := fun actC v hv => by
    by_cases hcnt0 : P.countP (evBad actC v) = 0; · rw [hcnt0, Nat.mul_zero]; exact Nat.zero_le _
    let fs := (List.range B).map (blkF actC v); let kc : Nat → Nat := fun c => if actC c then (acts c).countP (fun w => v (c * W + w)) else 0
    let Bs := (List.range B).map fun c => QReal.ofRat ((kc c : Rat) * mgfConst δ); let μs := (List.range B).map fun c => 4 * (g : Rat) * (kc c : Rat) * (kc c : Rat) / (W : Rat)
    have hblk_one : ∀ i (h1 : i < Ls.length) (h2 : i < fs.length) (h3 : i < Bs.length) (h4 : i < μs.length),
        ln (sumListRat (fun p => (1 + δ) ^ fs[i] p) Ls[i] / (Ls[i].length : Rat)) ≤ (sumListRat (fun p => (fs[i] p : Rat)) Ls[i] / (Ls[i].length : Rat)) • ln (1 + δ) + Bs[i] ∧
        sumListRat (fun p => (fs[i] p : Rat)) Ls[i] / (Ls[i].length : Rat) ≤ μs[i] := fun i h1 _ _ _ => by
      have hiB : i < B := by simpa [Ls] using h1
      have hmi : g ≤ (acts i).length := hgm i hiB
      have hmi_pos : 0 < (acts i).length := by omega
      simp only [Ls, fs, Bs, μs, List.getElem_map, List.getElem_range]
      rw [show List.map permToNat (perms (acts ((List.range B)[i]'(by simp; exact hiB))).length) = List.map permToNat (perms (acts i).length) from congrArg (fun k => (perms (acts k).length).map permToNat) (List.getElem_range _)]
      by_cases ha : actC i = true
      · let x : Fin (acts i).length → Bool := fun j => v (i * W + (acts i)[j.val])
        have hmap : (List.finRange (acts i).length).map (fun j : Fin (acts i).length => (acts i)[j.val]) = acts i := by apply List.ext_getElem <;> simp
        have hwx : weight x = kc i := by simp only [kc, ha, ↓reduceIte]; have := congrArg (List.countP (fun w => v (i * W + w))) hmap; rwa [List.countP_map] at this
        have havg_eq : ∀ h : (Fin (acts i).length → Bool) → Rat, sumListRat (fun p => h (x ∘ natToFin hmi_pos p)) ((perms (acts i).length).map permToNat) / (((perms (acts i).length).map permToNat).length : Rat) = sumListRat h (wordsOfWeight (acts i).length (weight x)) / ((wordsOfWeight (acts i).length (weight x)).length : Rat) := fun h => by
          rw [sumListRat_map, List.length_map, perms_length]
          have hcon : sumListRat (fun π => h (x ∘ natToFin hmi_pos (permToNat π))) (perms (acts i).length) = sumListRat (fun π => h (x ∘ π)) (perms (acts i).length) := sumListRat_congr fun π _ => by congr 1; funext j; simp [Function.comp, natToFin, permToNat, j.isLt, Nat.mod_eq_of_lt (π j).isLt]
          rw [hcon, perms_sum_eq_words x h, show fact (acts i).length = (fact (weight x) * fact ((acts i).length - weight x)) * (wordsOfWeight (acts i).length (weight x)).length by rw [wordsOfWeight_length, ← choose_mul_fact (weight_le _ x)]; simp only [Nat.mul_assoc, Nat.mul_comm]]
          rw [show ((fact (weight x) * fact ((acts i).length - weight x) * (wordsOfWeight (acts i).length (weight x)).length : Nat) : Rat) = ((fact (weight x) * fact ((acts i).length - weight x) : Nat) : Rat) * ((wordsOfWeight (acts i).length (weight x)).length : Rat) from Rat.natCast_mul _ _]
          have hfp := rat_natCast_pos (Nat.mul_pos (fact_pos (weight x)) (fact_pos ((acts i).length - weight x)))
          have hwp : (0 : Rat) < ((wordsOfWeight (acts i).length (weight x)).length : Rat) := by rw [wordsOfWeight_length]; exact rat_natCast_pos (choose_pos (weight_le _ x))
          have hfp_ne : ((fact (weight x) * fact ((acts i).length - weight x) : Nat) : Rat) ≠ 0 := fun e => by rw [e] at hfp; exact Rat.lt_irrefl hfp
          have hwp_ne : ((wordsOfWeight (acts i).length (weight x)).length : Rat) ≠ 0 := fun e => by rw [e] at hwp; exact Rat.lt_irrefl hwp
          exact rat_mul_div_mul_left hfp_ne hwp_ne
        have hconF : ∀ p, blkF actC v i p = groupRepeats (acts i).length g (x ∘ natToFin hmi_pos p) := fun p => by simp [blkF, ha, hmi_pos, x]; rfl
        rw [sumListRat_congr (f := fun p => (1 + δ) ^ blkF actC v i p) (g := fun p => (1 + δ) ^ groupRepeats (acts i).length g (x ∘ natToFin hmi_pos p)) (fun p _ => by rw [hconF]),
            sumListRat_congr (f := fun p => (blkF actC v i p : Rat)) (g := fun p => (groupRepeats (acts i).length g (x ∘ natToFin hmi_pos p) : Rat)) (fun p _ => by rw [hconF]),
            havg_eq (fun y => (1 + δ) ^ groupRepeats (acts i).length g y), havg_eq (fun y => (groupRepeats (acts i).length g y : Rat)), ← hwx]
        refine ⟨wordsOfWeight_mgf_bound (weight_le _ x) hδ (groupRepeats _ g) groupRepeats_swap_le, Rat.le_trans (groupRepeats_mean_le (by omega) hmi (by omega) (weight_le _ x)) ?_⟩
        have hW2 : (W : Rat) ≤ 2 * ((acts i).length : Rat) := by have := Rat.natCast_le_natCast.mpr (hhalf i hiB); rwa [Rat.natCast_mul] at this
        have hWp : (0 : Rat) < (W : Rat) := rat_natCast_pos hWpos; have hmp : (0 : Rat) < ((acts i).length : Rat) := rat_natCast_pos hmi_pos
        have hnn_k : 0 ≤ 2 * (g : Rat) * (weight x : Rat) * (weight x : Rat) := rat_mul_nonneg (rat_mul_nonneg (rat_mul_nonneg (rat_natCast_nonneg 2) (rat_natCast_nonneg g)) (rat_natCast_nonneg (weight x))) (rat_natCast_nonneg (weight x))
        have hdiv := rat_div_le_div_of_pos_right (rat_mul_le_l hW2 hnn_k) (rat_mul_pos hmp hWp)
        rw [show (2 * (g : Rat) * (weight x : Rat) * (weight x : Rat)) * (W : Rat) / (((acts i).length : Rat) * (W : Rat)) = 2 * (g : Rat) * (weight x : Rat) * (weight x : Rat) / ((acts i).length : Rat) by rw [Rat.mul_comm _ (W : Rat), Rat.mul_comm _ (W : Rat), rat_mul_div_mul_left (by grind) (by grind)],
            show (2 * (g : Rat) * (weight x : Rat) * (weight x : Rat)) * (2 * ((acts i).length : Rat)) / (((acts i).length : Rat) * (W : Rat)) = 4 * (g : Rat) * (weight x : Rat) * (weight x : Rat) / (W : Rat) by rw [show (2 * (g : Rat) * (weight x : Rat) * (weight x : Rat)) * (2 * ((acts i).length : Rat)) = ((acts i).length : Rat) * (4 * (g : Rat) * (weight x : Rat) * (weight x : Rat)) by grind, rat_mul_div_mul_left (by grind) (by grind)]] at hdiv
        exact hdiv
      · have h0 : ∀ p, blkF actC v i p = 0 := fun p => by simp [blkF, ha]
        have hk0 : kc i = 0 := by simp [kc, ha]
        have hLp : (0 : Rat) < (((perms (acts i).length).map permToNat).length : Rat) := by simp only [List.length_map, perms_length]; exact rat_natCast_pos (fact_pos _)
        have h1 : sumListRat (fun p => (1 + δ) ^ blkF actC v i p) ((perms (acts i).length).map permToNat) / (((perms (acts i).length).map permToNat).length : Rat) = 1 := by rw [sumListRat_congr (g := fun _ => (1 : Rat)) fun p _ => by simp [h0 p, Rat.pow_zero], sumListRat_const, Rat.mul_one, Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
        have h2 : sumListRat (fun p => (blkF actC v i p : Rat)) ((perms (acts i).length).map permToNat) / (((perms (acts i).length).map permToNat).length : Rat) = 0 := by rw [sumListRat_congr (g := fun _ => (0 : Rat)) fun p _ => by simp [h0 p], sumListRat_const]; grind
        rw [h1, h2, hk0, ln_one, QReal.zero_smul, show ((0 : Nat) : Rat) = 0 from rfl]; simp only [Rat.zero_mul, Rat.mul_zero]; exact ⟨by rw [show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]; exact QReal.le_refl _, by grind⟩
    have hmgf := prodSpace_mgf_bound hδ Ls fs Bs (by simp [Ls, fs]) (by simp [Ls, Bs]) hLs_pos fun i a b c => (hblk_one i a b c (by simp [Ls, μs] at a ⊢; exact a)).1
    have hμ_le : sumListRat (fun xs => (evalSum fs xs : Rat)) P / (P.length : Rat) ≤ (aNext : Rat) / 2 := by
      have h1 := prodSpace_evalSum_avg Ls fs μs (by simp [Ls, fs]) (by simp [Ls, μs]) hLs_pos fun i a b c => (hblk_one i a b (by simp [Ls, Bs] at a ⊢; exact a) c).2
      have hsum_sq : ∀ cs : List Nat, (cs.map fun c => kc c * kc c).sum ≤ (cs.map kc).sum * (cs.map kc).sum := fun cs => by
        induction cs with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]; omega
      have hμ_eq : sumListRat id μs = 4 * (g : Rat) * (((List.range B).map fun c => kc c * kc c).sum : Rat) / (W : Rat) := by
        dsimp only [μs]; rw [sumListRat_map]; suffices ∀ cs : List Nat, sumListRat (fun c => 4 * (g : Rat) * (kc c : Rat) * (kc c : Rat) / (W : Rat)) cs = 4 * (g : Rat) * ((cs.map fun c => kc c * kc c).sum : Rat) / (W : Rat) from this _
        intro cs; induction cs with
        | nil => simp only [sumListRat, List.map_nil, List.sum_nil, show ((0 : Nat) : Rat) = 0 from rfl]; grind
        | cons a as ih => simp only [sumListRat, List.map_cons, List.sum_cons, ih, Rat.natCast_add, Rat.natCast_mul]; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
      have hrat := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.mul_le_mul_left (8 * g) (Nat.le_trans (hsum_sq _) (Nat.mul_le_mul hv hv))) (by rw [← Nat.mul_assoc]; exact hmean))
      simp only [Rat.natCast_mul] at hrat; exact Rat.le_trans h1 (by rw [hμ_eq]; exact (rat_div_le_iff (rat_natCast_pos hWpos)).mpr (by grind))
    have hBs_le : QReal.sumListQ id Bs ≤ QReal.ofRat ((aCur : Rat) * mgfConst δ) := by
      have heq : ∀ cs : List Nat, QReal.sumListQ id (cs.map fun c => QReal.ofRat ((kc c : Rat) * mgfConst δ)) = QReal.ofRat (((cs.map kc).sum : Rat) * mgfConst δ) := fun cs => by
        induction cs with
        | nil => simp only [List.map_nil, List.sum_nil, QReal.sumListQ, show ((0 : Nat) : Rat) = 0 from rfl]; rw [Rat.zero_mul]; rfl
        | cons a as ih => simp only [List.map_cons, List.sum_cons, QReal.sumListQ, ih, id, Rat.natCast_add]; rw [← QReal.ofRat_add]; congr 1; grind
      rw [heq]; refine QReal.ofRat_le_ofRat.mpr (rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hv) ?_); unfold mgfConst; have := rat_pow_nonneg (by grind : 0 ≤ δ) 2; have := rat_pow_nonneg (by grind : 0 ≤ δ) 3; grind
    have hcnt_pos : 0 < P.countP (fun xs => decide (aNext ≤ evalSum fs xs)) := by change 0 < P.countP (evBad actC v); omega
    have hmk := qreal_markov_upper hPpos hδ (s := (aNext : Rat) / 2) (t := aNext) (by have := rat_natCast_nonneg aNext; grind) (by grind) (QReal.le_trans hmgf (QReal.add_le_add (QReal.le_refl _) hBs_le)) hcnt_pos
    have hln_tot := QReal.add_le_add (QReal.le_refl (ln (4 * (F.length : Rat)))) hmk
    rw [← ln_mul (by have := rat_natCast_pos hFpos; grind) (rat_div_pos (rat_natCast_pos hcnt_pos) (rat_natCast_pos hPpos)), ← QReal.ofRat_add, show -((aNext : Rat) / 2) = -(aNext : Rat) / 2 by grind] at hln_tot
    have hlt1 : 4 * (F.length : Rat) * ((P.countP (evBad actC v) : Rat) / (P.length : Rat)) < 1 := by
      by_cases hge : 1 ≤ 4 * (F.length : Rat) * ((P.countP (evBad actC v) : Rat) / (P.length : Rat))
      · have h0 := QReal.ofRat_le_ofRat.mp (QReal.le_trans (ln_nonneg hge) (QReal.le_trans hln_tot hmargin)); grind
      · grind
    have hmul_r := (rat_div_le_iff (rat_natCast_pos hPpos)).mp (show ((4 * F.length * P.countP (evBad actC v) : Nat) : Rat) / (P.length : Rat) ≤ 1 by simp only [Rat.natCast_mul]; rw [Rat.div_def] at hlt1 ⊢; grind)
    exact Rat.natCast_le_natCast.mp (by grind)
  let ps := F.map (fun x => evBad (fun c => decide ((c + 1) * W ≤ countZerosRange 0 (B * W) x)) x) ++ F.map (fun x => evBad (fun c => decide (countZerosRange 0 (B * W) x ≤ c * W)) (fun i => !x i))
  obtain ⟨xs, hxs_mem, hxs_good⟩ := exists_good_of_countP_le (ps := ps) (K := 4 * F.length) (by simp only [ps, List.length_append, List.length_map]; omega) hPpos fun p hp => by
    simp only [ps, List.mem_append, List.mem_map] at hp; exact hp.elim (fun ⟨x, hx, e⟩ => e ▸ hbad_le _ x (by simpa [decide_eq_true_eq] using hF1 x hx)) (fun ⟨x, hx, e⟩ => e ▸ hbad_le _ (fun i => !x i) (by simpa [decide_eq_true_eq] using hF0 x hx))
  have ⟨hxs_len, hxs_get⟩ := mem_prodSpace_get Ls xs hxs_mem; have hxs_B : xs.length = B := by simpa [Ls] using hxs_len
  have hblk_ex : ∀ c (hc : c < B), ∃ (rnet : List (Nat × Nat)) (act' : List Nat),
      (∀ gate ∈ rnet, gate.1 < gate.2 ∧ gate.2 < W) ∧ rnet.length ≤ 2 * W ∧ act'.Pairwise (· < ·) ∧ (∀ w ∈ act', w < W) ∧ (acts c).length - 2 * (W / g) ≤ act'.length ∧
      (∀ v : Nat → Bool, act'.countP (applyCEs rnet v) ≤ groupRepeats (acts c).length g (fun j => v ((acts c)[(natToFin (by have := hgm c hc; omega) xs[c] j).val])) ∧
        act'.countP (fun i => !applyCEs rnet v i) ≤ groupRepeats (acts c).length g (fun j => !v ((acts c)[(natToFin (by have := hgm c hc; omega) xs[c] j).val]))) := fun c hc => by
    have hxc : xs[c] ∈ (perms (acts c).length).map permToNat := by
      have h1 := hxs_get c (by omega) (by simp [Ls]; exact hc)
      rwa [show Ls[c]'(by simp [Ls]; exact hc) = (perms (acts c).length).map permToNat by
        simp only [Ls, List.getElem_map]; exact congrArg (fun k => (perms (acts k).length).map permToNat) (List.getElem_range _)] at h1
    rcases List.mem_map.mp hxc with ⟨π, hπ, hπ_eq⟩; obtain ⟨rn, a', h1, h2, h3, h4, h5, h6⟩ := block_gather_of_perm hg2 (hsort c hc) (hbd c hc) (hgm c hc) hπ
    have hnf : natToFin (by have := hgm c hc; omega) xs[c] = π := by rw [← hπ_eq]; funext j; apply Fin.ext; simp [natToFin, permToNat, j.isLt, Nat.mod_eq_of_lt (π j).isLt]
    exact ⟨rn, a', h1, h2, h3, h4, h5, fun v => hnf ▸ h6 v⟩
  let rnets : Nat → List (Nat × Nat) := fun c => if h : c < B then Classical.choose (hblk_ex c h) else []; let acts' : Nat → List Nat := fun c => if h : c < B then Classical.choose (Classical.choose_spec (hblk_ex c h)) else []
  have hspec : ∀ c (hc : c < B), (∀ gate ∈ rnets c, gate.1 < gate.2 ∧ gate.2 < W) ∧ (rnets c).length ≤ 2 * W ∧ (acts' c).Pairwise (· < ·) ∧ (∀ w ∈ acts' c, w < W) ∧ (acts c).length - 2 * (W / g) ≤ (acts' c).length ∧
      (∀ v : Nat → Bool, (acts' c).countP (applyCEs (rnets c) v) ≤ groupRepeats (acts c).length g (fun j => v ((acts c)[(natToFin (by have := hgm c hc; omega) xs[c] j).val])) ∧ (acts' c).countP (fun i => !applyCEs (rnets c) v i) ≤ groupRepeats (acts c).length g (fun j => !v ((acts c)[(natToFin (by have := hgm c hc; omega) xs[c] j).val]))) := fun c hc => by
    simp only [rnets, acts', hc, ↓reduceDIte]; exact Classical.choose_spec (Classical.choose_spec (hblk_ex c hc))
  let roundNet := (List.range B).flatMap fun c => shiftNet (c * W) (rnets c)
  refine ⟨roundNet, acts', fun gate hg => by rcases List.mem_flatMap.mp hg with ⟨c, hc, hgc⟩; rcases List.mem_map.mp hgc with ⟨g', hg', rfl⟩; have hcB := List.mem_range.mp hc; have hv := (hspec c hcB).1 g' hg'; have : (c + 1) * W ≤ B * W := Nat.mul_le_mul_right W hcB; rw [Nat.add_mul, Nat.one_mul] at this; exact ⟨by omega, by omega⟩,
    ?_, fun c hc => ⟨(hspec c hc).2.2.1, (hspec c hc).2.2.2.1, (hspec c hc).2.2.2.2.1⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [List.length_flatMap]; calc ((List.range B).map fun c => (shiftNet (c * W) (rnets c)).length).sum ≤ ((List.range B).map fun _ => 2 * W).sum := map_sum_le _ fun c hc => by rw [shiftNet_length]; exact (hspec c (List.mem_range.mp hc)).2.1
      _ = B * (2 * W) := by suffices ∀ n, ((List.range n).map fun _ => 2 * W).sum = n * (2 * W) from this B; intro n; induction n with | zero => simp | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]
      _ = 2 * (B * W) := by rw [Nat.mul_left_comm]
  · have hg := hxs_good _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)); simp only [evBad, decide_eq_false_iff_not, Nat.not_le] at hg
    refine Nat.lt_of_le_of_lt (evalSum_le_of_le _ xs _ (by simp [hxs_B]) (by simp) fun c h1 h2 _ => ?_) hg
    have hcB : c < B := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hact : (c + 1) * W ≤ countZerosRange 0 (B * W) x
    · simp only [hact, ↓reduceIte, blkF, decide_true, show 0 < (acts c).length by have := hgm c hcB; omega, and_self, ↓reduceDIte]
      rw [List.countP_congr fun w hw => by rw [applyCEs_blocks_disjoint List.nodup_range (fun i hi => (hspec i (List.mem_range.mp hi)).1) (List.mem_range.mpr hcB) x ((hspec c hcB).2.2.2.1 w hw)]]
      exact ((hspec c hcB).2.2.2.2.2 (fun j => x (c * W + j))).1
    · simp [hact]
  · have hg := hxs_good _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)); simp only [evBad, decide_eq_false_iff_not, Nat.not_le] at hg
    refine Nat.lt_of_le_of_lt (evalSum_le_of_le _ xs _ (by simp [hxs_B]) (by simp) fun c h1 h2 _ => ?_) hg
    have hcB : c < B := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hact : countZerosRange 0 (B * W) x ≤ c * W
    · simp only [hact, ↓reduceIte, blkF, decide_true, show 0 < (acts c).length by have := hgm c hcB; omega, and_self, ↓reduceDIte]
      rw [List.countP_congr fun w hw => by rw [applyCEs_blocks_disjoint List.nodup_range (fun i hi => (hspec i (List.mem_range.mp hi)).1) (List.mem_range.mpr hcB) x ((hspec c hcB).2.2.2.1 w hw)]]
      exact ((hspec c hcB).2.2.2.2.2 (fun j => x (c * W + j))).2
    · simp [hact]

end PolarSweepGather

end
