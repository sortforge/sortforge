module

public import SplitPriceSpline1D

/-! # `SplitPriceSplinePool`: Pool-Pool Eq. (1) Inequality (zero Mathlib, zero `sorry`, zero `native_decide`) -/

@[expose] public section

namespace SplitPriceSpline2D

open SplitPriceCert SplitPriceSplineCore SplitPriceSpline1D
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private def ChainSuffix (segs : List Seg) : Prop :=
  segs ≠ [] ∧ checkSegsChain segs = true ∧ ∀ s ∈ segs, s ∈ hTree.toSegs

private theorem advanceSeg_spec : ∀ (segs : List Seg) (t : Nat),
    ChainSuffix segs → (∀ s r, segs = s :: r → s.1 * D ≤ t) → t ≤ D * D →
    ∃ s' rest', advanceSeg t segs = s' :: rest' ∧ ChainSuffix (s' :: rest') ∧
      s'.1 * D ≤ t ∧ t ≤ s'.2.1 * D ∧
      ((evalAtSegD2 t (s' :: rest') : Nat) : Rat) =
        h ((t : Rat) / ((D : Rat) * (D : Rat))) * ((Sh : Rat) * (D : Rat) * (D : Rat)) := by
  intro segs; induction segs with
  | nil => intro t hc _ _; exact False.elim (hc.1 rfl)
  | cons s rest ih =>
    intro t ⟨_, hch, hmem⟩ hlo hhi
    have hs_mem : s ∈ hTree.toSegs := hmem s (List.mem_cons_self ..)
    have hs_lo : s.1 * D ≤ t := hlo s rest rfl
    have eval_eq : t ≤ s.2.1 * D →
        ((evalAtSegD2 t (s :: rest) : Nat) : Rat) =
          h ((t : Rat) / ((D : Rat) * (D : Rat))) * ((Sh : Rat) * (D : Rat) * (D : Rat)) := fun hs_hi => by
      have hD_rat : (D : Rat) = 131072 := by unfold D; decide
      have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
      have hp1 : (s.1 : Rat) ≤ ((t : Rat) / ((D : Rat) * (D : Rat))) * (D : Rat) := by
        have h1 : ((s.1 * D : Nat) : Rat) ≤ (t : Rat) := Rat.natCast_le_natCast.mpr hs_lo
        rw [Rat.natCast_mul] at h1; rw [hD_rat] at h1 ⊢; grind
      have hp2 : ((t : Rat) / ((D : Rat) * (D : Rat))) * (D : Rat) ≤ (s.2.1 : Rat) := by
        have h1 : (t : Rat) ≤ ((s.2.1 * D : Nat) : Rat) := Rat.natCast_le_natCast.mpr hs_hi
        rw [Rat.natCast_mul] at h1; rw [hD_rat] at h1 ⊢; grind
      rw [h_eq_segLine hs_mem hp1 hp2]
      clear ih hch hmem hlo hs_mem hp1 hp2
      rcases s with ⟨a, b, y0, y1, m⟩; simp only [evalAtSegD2, segLine] at hs_lo hs_hi ⊢
      rw [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
          rat_natCast_sub hs_hi, rat_natCast_sub hs_lo, Rat.natCast_mul, Rat.natCast_mul, hD_rat, hSh_rat]
      grind
    cases rest with
    | nil =>
      simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hch
      have hs_hi : t ≤ s.2.1 * D := by rw [hch.1]; exact hhi
      exact ⟨s, [], rfl, ⟨List.cons_ne_nil _ _, by simp [checkSegsChain, hch.1, hch.2], hmem⟩, hs_lo, hs_hi, eval_eq hs_hi⟩
    | cons s2 rest2 =>
      simp only [advanceSeg]
      by_cases hlt : t < s.2.1 * D
      · simp only [hlt, ↓reduceIte]
        exact ⟨s, s2 :: rest2, rfl, ⟨List.cons_ne_nil _ _, hch, hmem⟩, hs_lo, Nat.le_of_lt hlt, eval_eq (Nat.le_of_lt hlt)⟩
      · simp only [hlt, ↓reduceIte]
        simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hch
        exact ih t ⟨List.cons_ne_nil _ _, hch.2, fun u hu => hmem u (List.mem_cons_of_mem _ hu)⟩
          (fun s' r' heq => by cases heq; have hb : s.2.1 = s2.1 := hch.1.1.1; rw [← hb]; omega) hhi

private theorem checkPoolRow_spec (p yp : Nat) (hp : p ≤ D)
    (hyp : (yp : Rat) = h ((p : Rat) / (D : Rat)) * (Sh : Rat)) :
    ∀ (rest : List (Nat × Nat)) (s1 s2 : List Seg),
      checkPoolRow p yp s1 s2 rest = true → ChainSuffix s1 → ChainSuffix s2 →
      (∀ s r, s1 = s :: r → ∀ q yq rest', rest = (q, yq) :: rest' → s.1 * D ≤ p * q) →
      (∀ s r, s2 = s :: r → ∀ q yq rest', rest = (q, yq) :: rest' → s.1 * D ≤ D * (p + q) - p * q) →
      (∀ a b, (a, b) ∈ rest → a ≤ D ∧ (b : Rat) = h ((a : Rat) / (D : Rat)) * (Sh : Rat)) →
      rest.Pairwise (fun x y => x.1 ≤ y.1) →
      ∀ q yq, (q, yq) ∈ rest →
        let pq := (p : Rat) / (D : Rat); let qq := (q : Rat) / (D : Rat)
        h pq + h qq ≤ h (pq * qq) + h (pq + qq - pq * qq) + (pq + qq - 2 * pq * qq) := by
  intro rest; induction rest with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    intro s1 s2 hck hc1 hc2 hlo1 hlo2 hval hpw q yq hm
    rcases hd with ⟨q0, yq0⟩
    simp only [checkPoolRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    have hq0_le : q0 ≤ D := (hval q0 yq0 (List.mem_cons_self ..)).1
    have hyq0 : (yq0 : Rat) = h ((q0 : Rat) / (D : Rat)) * (Sh : Rat) := (hval q0 yq0 (List.mem_cons_self ..)).2
    have hpq_le : p * q0 ≤ D * D := Nat.mul_le_mul hp hq0_le
    have hor_le : D * (p + q0) - p * q0 ≤ D * D := by
      have h1 : p * q0 ≤ D * q0 := Nat.mul_le_mul_right q0 hp
      have h2 : D * (p + q0) - p * q0 = D * p + (D - p) * q0 := by rw [Nat.mul_add, Nat.sub_mul]; omega
      have h3 : (D - p) * q0 ≤ (D - p) * D := Nat.mul_le_mul_left _ hq0_le
      have h4 : D * p + (D - p) * D = D * D := by rw [Nat.sub_mul, Nat.mul_comm D p]; have : p * D ≤ D * D := Nat.mul_le_mul_right D hp; omega
      omega
    obtain ⟨s1', r1', hs1_eq, hcs1', hs1_lo, _, he1⟩ := advanceSeg_spec s1 (p * q0) hc1 (fun s r h => hlo1 s r h q0 yq0 tl rfl) hpq_le
    obtain ⟨s2', r2', hs2_eq, hcs2', hs2_lo, _, he2⟩ := advanceSeg_spec s2 (D * (p + q0) - p * q0) hc2 (fun s r h => hlo2 s r h q0 yq0 tl rfl) hor_le
    rcases List.mem_cons.mp hm with h_eq | htl
    · cases h_eq
      have hle_nat := hck.1; rw [hs1_eq, hs2_eq] at hle_nat
      have hr := Rat.natCast_le_natCast.mpr hle_nat
      have hD_rat : (D : Rat) = 131072 := by unfold D; decide
      have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
      have hsub1 : p * q ≤ D * (p + q) := by have : p * q ≤ D * q := Nat.mul_le_mul_right q hp; rw [Nat.mul_add]; omega
      have hsub2 : 2 * (p * q) ≤ D * (p + q) := by
        have h1 : p * q ≤ D * q := Nat.mul_le_mul_right q hp
        have h2 : p * q ≤ D * p := by rw [Nat.mul_comm D p]; exact Nat.mul_le_mul_left p hq0_le
        rw [Nat.mul_add]; omega
      have ha1 : ((p * q : Nat) : Rat) / ((D : Rat) * (D : Rat)) = ((p : Rat) / (D : Rat)) * ((q : Rat) / (D : Rat)) := by
        rw [Rat.natCast_mul, hD_rat]; grind
      have ha2 : ((D * (p + q) - p * q : Nat) : Rat) / ((D : Rat) * (D : Rat)) =
          (p : Rat) / (D : Rat) + (q : Rat) / (D : Rat) - ((p : Rat) / (D : Rat)) * ((q : Rat) / (D : Rat)) := by
        rw [rat_natCast_sub hsub1, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul, hD_rat]; grind
      rw [ha1] at he1; rw [ha2] at he2
      simp only [Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hsub2] at hr
      rw [he1, he2, hyp, hyq0, hSh_rat, hD_rat] at hr
      exact unscale_pos (S := 1000000000 * 131072 * 131072) (by grind) (by rw [hD_rat]; grind)
    · rw [hs1_eq, hs2_eq] at hck
      have hpw_cons := List.pairwise_cons.mp hpw
      have hlo1' : ∀ s r, s1' :: r1' = s :: r → ∀ q1 yq1 rest', tl = (q1, yq1) :: rest' → s.1 * D ≤ p * q1 := fun s r h1 q1 yq1 rest' h2 => by
        cases h1; exact Nat.le_trans hs1_lo (Nat.mul_le_mul_left p (hpw_cons.1 (q1, yq1) (by rw [h2]; exact List.mem_cons_self ..)))
      have hlo2' : ∀ s r, s2' :: r2' = s :: r → ∀ q1 yq1 rest', tl = (q1, yq1) :: rest' → s.1 * D ≤ D * (p + q1) - p * q1 := fun s r h1 q1 yq1 rest' h2 => by
        cases h1; have hq01 : q0 ≤ q1 := hpw_cons.1 (q1, yq1) (by rw [h2]; exact List.mem_cons_self ..)
        have hstep : D * (p + q0) - p * q0 ≤ D * (p + q1) - p * q1 := by
          have h1' : p * q0 ≤ D * q0 := Nat.mul_le_mul_right q0 hp
          have h2' : p * q1 ≤ D * q1 := Nat.mul_le_mul_right q1 hp
          have hm : (D - p) * q0 ≤ (D - p) * q1 := Nat.mul_le_mul_left _ hq01
          rw [Nat.mul_add, Nat.mul_add]; rw [Nat.sub_mul, Nat.sub_mul] at hm; omega
        exact Nat.le_trans hs2_lo hstep
      exact ih (s1' :: r1') (s2' :: r2') hck.2 hcs1' hcs2' hlo1' hlo2'
        (fun a b hab => hval a b (List.mem_cons_of_mem _ hab)) hpw_cons.2 q yq htl

private def chkSorted : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (a, _) :: (b, y) :: r => (a ≤ b) && chkSorted ((b, y) :: r)

private theorem knotList_len_cert : knotList.length = 515 := by decide +kernel
private theorem knotList_chk_cert : chkSorted knotList = true := by decide +kernel

private theorem knotList_symm_cert :
    (List.range 515).all (fun i =>
      let a := knotList[i]?.getD (0, 0)
      let b := knotList[514 - i]?.getD (0, 0)
      (a.1 + b.1 == D) && (a.2 == b.2)) = true := by decide +kernel

private theorem checkPoolSlice_mem {lo hi i j : Nat} (hck : checkPoolSlice lo hi = true)
    (hlo : lo ≤ i) (hhi : i < hi) (hij : i ≤ j) (hsum : i + j ≤ 514) :
    let pq := ((knotList[i]?.getD (0, 0)).1 : Rat) / (D : Rat)
    let qq := ((knotList[j]?.getD (0, 0)).1 : Rat) / (D : Rat)
    h pq + h qq ≤ h (pq * qq) + h (pq + qq - pq * qq) + (pq + qq - 2 * pq * qq) := by
  have hlen : knotList.length = 515 := knotList_len_cert
  have hval_all : ∀ k ∈ knotList, k.1 ≤ D ∧ (k.2 : Rat) = h ((k.1 : Rat) / (D : Rat)) * (Sh : Rat) := by
    have hk := knot_list_cert; unfold checkKnotList at hk; simp only [beq_iff_eq] at hk
    intro k hm; rw [hk] at hm; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
    rcases hm with ⟨s, hs, rfl⟩ | rfl
    · have hv := toSegs_valid hTree 0 D tree_wf s hs
      have hSh_ne : (Sh : Rat) ≠ 0 := by unfold Sh; decide
      have hD_ne : (D : Rat) ≠ 0 := by unfold D; decide
      have heq : h ((s.1 : Rat) / (D : Rat)) = (s.2.2.1 : Rat) / (Sh : Rat) := by
        rw [h_eq_segLine hs (by rw [Rat.div_mul_cancel hD_ne]; exact Rat.le_refl)
              (by rw [Rat.div_mul_cancel hD_ne]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hv.1)),
            segLine_at_left hv.2.1 hv.1]
      exact ⟨Nat.le_trans (Nat.le_of_lt hv.1) hv.2.2, by rw [heq, Rat.div_mul_cancel hSh_ne]⟩
    · have hD_ne : (D : Rat) ≠ 0 := by unfold D; decide
      have hDD : (D : Rat) / (D : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ hD_ne]
      exact ⟨Nat.le_refl _, by simp [hDD, h_one]⟩
  have hpw_all : knotList.Pairwise (fun x y => x.1 ≤ y.1) := by
    have h2 : chkSorted knotList = true := knotList_chk_cert
    revert h2; generalize knotList = L; intro h2
    induction L with
    | nil => exact List.Pairwise.nil
    | cons a r ih =>
      cases r with
      | nil => exact List.pairwise_singleton _ _
      | cons b r2 =>
        simp only [chkSorted, Bool.and_eq_true, decide_eq_true_eq] at h2
        have ihr := ih h2.2
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ihr⟩
        rcases List.mem_cons.mp hx with rfl | hx2
        · exact h2.1
        · exact Nat.le_trans h2.1 ((List.pairwise_cons.mp ihr).1 x hx2)
  have hts_props : hTree.toSegs ≠ [] ∧ checkSegsChain hTree.toSegs = true ∧ ∀ s r, hTree.toSegs = s :: r → s.1 = 0 := by
    have htp := tree_props_cert; unfold checkTreeProps at htp
    revert htp; generalize hTree.toSegs = segs; intro htp
    cases segs with | nil => simp at htp | cons s0 r =>
      simp only [Bool.and_eq_true, beq_iff_eq] at htp
      exact ⟨List.cons_ne_nil s0 r, htp.2.1.2, fun s r' heq => by cases heq; exact htp.2.1.1.1.1⟩
  have hcs0 : ChainSuffix hTree.toSegs := ⟨hts_props.1, hts_props.2.1, fun _ h => h⟩
  have hgo : ∀ (idx : Nat) (rem : List (Nat × Nat)),
      rem = knotList.drop idx → checkPoolSlice.go lo hi knotList hTree.toSegs idx rem = true →
      idx ≤ i → i < hi → i < 515 →
      checkPoolRow (knotList[i]?.getD (0, 0)).1 (knotList[i]?.getD (0, 0)).2 hTree.toSegs hTree.toSegs ((knotList.drop i).take (515 - 2 * i)) = true := by
    intro idx rem; induction rem generalizing idx with
    | nil => intro hrem _ h1 _ h3; have := congrArg List.length hrem; simp [hlen] at this; omega
    | cons a rs ih =>
      intro hrem hgo_t h1 h2 h3; unfold checkPoolSlice.go at hgo_t
      by_cases hge : idx ≥ hi; · omega
      simp only [hge, ↓reduceIte] at hgo_t
      by_cases heq : idx = i
      · subst heq; have hlt : ¬(idx < lo) := by omega
        simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hgo_t
        have ha : knotList[idx]?.getD (0, 0) = a := by
          have h1' : (knotList.drop idx)[0]? = some a := by rw [← hrem]; rfl
          rw [List.getElem?_drop, Nat.add_zero] at h1'; simp [h1']
        rw [ha]; exact hgo_t.1
      · have hnext : rs = knotList.drop (idx + 1) := by have := congrArg List.tail hrem; simpa [List.tail_drop] using this
        by_cases hlt : idx < lo
        · simp only [hlt, ↓reduceIte] at hgo_t; exact ih (idx + 1) hnext hgo_t (by omega) h2 h3
        · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hgo_t; exact ih (idx + 1) hnext hgo_t.2 (by omega) h2 h3
  have hrow := hgo 0 knotList rfl hck (Nat.zero_le i) hhi (by omega)
  have hi_mem : knotList[i]?.getD (0, 0) ∈ knotList := by
    rw [List.getElem?_eq_getElem (by omega)]; simp [List.getElem_mem]
  have hpi := hval_all _ hi_mem
  have hj_mem : knotList[j]?.getD (0, 0) ∈ (knotList.drop i).take (515 - 2 * i) := by
    rw [List.getElem?_eq_getElem (by omega)]; simp only [Option.getD_some]
    have hidx : j - i < ((knotList.drop i).take (515 - 2 * i)).length := by simp [hlen]; omega
    have hget : ((knotList.drop i).take (515 - 2 * i))[j - i] = knotList[j] := by
      rw [List.getElem_take, List.getElem_drop]; simp [Nat.add_sub_cancel' hij]
    rw [← hget]; exact List.getElem_mem hidx
  exact checkPoolRow_spec _ _ hpi.1 hpi.2 _ hTree.toSegs hTree.toSegs hrow hcs0 hcs0
    (fun s r h _ _ _ _ => by rw [hts_props.2.2 s r h]; exact Nat.zero_le _)
    (fun s r h _ _ _ _ => by rw [hts_props.2.2 s r h]; exact Nat.zero_le _)
    (fun a b hab => hval_all (a, b) (List.mem_of_mem_drop (List.mem_of_mem_take hab)))
    (hpw_all.drop.take) _ _ hj_mem

private theorem pool_pool_knots {p q yp yq : Nat} (hp : (p, yp) ∈ knotList) (hq : (q, yq) ∈ knotList) :
    let pq := (p : Rat) / (D : Rat); let qq := (q : Rat) / (D : Rat)
    h pq + h qq ≤ h (pq * qq) + h (pq + qq - pq * qq) + (pq + qq - 2 * pq * qq) := by
  have hlen : knotList.length = 515 := knotList_len_cert
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hsymm : ∀ idx, idx < 515 → (knotList[idx]?.getD (0, 0)).1 + (knotList[514 - idx]?.getD (0, 0)).1 = D := fun idx hidx => by
    have h := List.all_eq_true.mp knotList_symm_cert idx (List.mem_range.mpr hidx); simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  have hcore : ∀ i j : Nat, i ≤ j → i + j ≤ 514 →
      let pq := ((knotList[i]?.getD (0, 0)).1 : Rat) / (D : Rat); let qq := ((knotList[j]?.getD (0, 0)).1 : Rat) / (D : Rat)
      h pq + h qq ≤ h (pq * qq) + h (pq + qq - pq * qq) + (pq + qq - 2 * pq * qq) := fun i j hij hsum => by
    by_cases h1 : i < 64
    · exact checkPoolSlice_mem pool_pool_cert_0 (Nat.zero_le _) h1 hij hsum
    · by_cases h2 : i < 128
      · exact checkPoolSlice_mem pool_pool_cert_1 (by omega) h2 hij hsum
      · by_cases h3 : i < 192
        · exact checkPoolSlice_mem pool_pool_cert_2 (by omega) h3 hij hsum
        · exact checkPoolSlice_mem pool_pool_cert_3 (by omega) (by omega) hij hsum
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp; obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
  have hi5 : i < 515 := by omega
  have hj5 : j < 515 := by omega
  have hgi : (knotList[i]?.getD (0, 0)).1 = p := by rw [List.getElem?_eq_getElem hi]; simp [hpi]
  have hgj : (knotList[j]?.getD (0, 0)).1 = q := by rw [List.getElem?_eq_getElem hj]; simp [hqj]
  have hflip : ∀ k, k < 515 → ((knotList[514 - k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) / (D : Rat) = 1 - ((knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) / (D : Rat) := fun k hk => by
    have hc : ((knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) + ((knotList[514 - k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) = (D : Rat) := by exact_mod_cast hsymm k hk
    rw [hD_rat] at hc ⊢; grind
  have h01 : ∀ k, k < 515 → 0 ≤ ((knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) / (D : Rat) ∧ ((knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) / (D : Rat) ≤ 1 := fun k hk => by
    have hle : (knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 ≤ D := by have := hsymm k hk; omega
    have h1 : (0 : Rat) ≤ ((knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h2 : ((knotList[k]?.getD ((0 : Nat), (0 : Nat))).1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hle
    rw [hD_rat] at *; exact ⟨by grind, by grind⟩
  have hsymm_tr : ∀ a b : Rat, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      (h (1 - b) + h (1 - a) ≤ h ((1 - b) * (1 - a)) + h ((1 - b) + (1 - a) - (1 - b) * (1 - a)) + ((1 - b) + (1 - a) - 2 * (1 - b) * (1 - a))) →
      h a + h b ≤ h (a * b) + h (a + b - a * b) + (a + b - 2 * a * b) := fun a b ha0 ha1 hb0 hb1 hle => by
    rw [h_symm ha0 ha1, h_symm hb0 hb1] at hle
    have hab0 : 0 ≤ a * b := rat_mul_nonneg ha0 hb0; have hab1 : a * b ≤ 1 := by have := rat_mul_nonneg ha0 (show 0 ≤ 1 - b by grind); grind
    have hor0 : 0 ≤ a + b - a * b := by have := rat_mul_nonneg (show 0 ≤ 1 - a by grind) hb0; grind
    have hor1 : a + b - a * b ≤ 1 := by have := rat_mul_nonneg (show 0 ≤ 1 - a by grind) (show 0 ≤ 1 - b by grind); grind
    rw [show (1 - b) + (1 - a) - (1 - b) * (1 - a) = 1 - a * b by grind,
        show (1 - b) * (1 - a) = 1 - (a + b - a * b) by grind, h_symm hor0 hor1, h_symm hab0 hab1] at hle; grind
  have hbi := h01 i hi5; have hbj := h01 j hj5; rw [hgi] at hbi; rw [hgj] at hbj
  by_cases hij : i ≤ j
  · by_cases hsum : i + j ≤ 514
    · have := hcore i j hij hsum; rw [hgi, hgj] at this; exact this
    · have h1 := hcore (514 - j) (514 - i) (by omega) (by omega); rw [hflip j hj5, hflip i hi5, hgi, hgj] at h1
      exact hsymm_tr _ _ hbi.1 hbi.2 hbj.1 hbj.2 h1
  · by_cases hsum : j + i ≤ 514
    · have := hcore j i (by omega) hsum; rw [hgi, hgj] at this; grind
    · have h1 := hcore (514 - i) (514 - j) (by omega) (by omega); rw [hflip j hj5, hflip i hi5, hgi, hgj] at h1
      exact hsymm_tr _ _ hbi.1 hbi.2 hbj.1 hbj.2 (by grind)

private def poolGap (a b : Rat) : Rat :=
  h (a * b) + h (a + b - a * b) + (a + b - 2 * a * b) - (h a + h b)

private theorem pool_gap_conc_x {s : Seg} (hs : s ∈ hTree.toSegs) {y u v lam : Rat}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu1 : (s.1 : Rat) / (D : Rat) ≤ u) (hu2 : u ≤ (s.2.1 : Rat) / (D : Rat))
    (hv1 : (s.1 : Rat) / (D : Rat) ≤ v) (hv2 : v ≤ (s.2.1 : Rat) / (D : Rat)) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * poolGap u y + lam * poolGap v y ≤ poolGap ((1 - lam) * u + lam * v) y := by
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hv := toSegs_valid hTree 0 D tree_wf s hs
  have hdom : ∀ t, (s.1 : Rat) / (D : Rat) ≤ t → t ≤ (s.2.1 : Rat) / (D : Rat) →
      0 ≤ t ∧ t ≤ 1 ∧ (s.1 : Rat) ≤ t * (D : Rat) ∧ t * (D : Rat) ≤ (s.2.1 : Rat) := fun t h1 h2 => by
    have h0 : (0 : Rat) ≤ (s.1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have hhi : (s.2.1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hv.2.2
    rw [hD_rat] at *; exact ⟨by grind, by grind, by grind, by grind⟩
  let c := (1 - lam) * u + lam * v
  have hc1 : (s.1 : Rat) / (D : Rat) ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ u - (s.1 : Rat) / (D : Rat) by grind); have := rat_mul_nonneg hl0 (show 0 ≤ v - (s.1 : Rat) / (D : Rat) by grind); grind
  have hc2 : c ≤ (s.2.1 : Rat) / (D : Rat) := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ (s.2.1 : Rat) / (D : Rat) - u by grind); have := rat_mul_nonneg hl0 (show 0 ≤ (s.2.1 : Rat) / (D : Rat) - v by grind); grind
  have bu := hdom u hu1 hu2; have bv := hdom v hv1 hv2; have bc := hdom c hc1 hc2
  have haff : h c = (1 - lam) * h u + lam * h v := by
    rw [h_eq_segLine hs bc.2.2.1 bc.2.2.2, h_eq_segLine hs bu.2.2.1 bu.2.2.2, h_eq_segLine hs bv.2.2.1 bv.2.2.2, segLine_affine]
  have h1 := h_comp_affine_concave (α := y) (β := 0)
    (fun t a b => by have bt := hdom t a b; have := rat_mul_nonneg bt.1 hy0; grind)
    (fun t a b => by have bt := hdom t a b; have := rat_mul_nonneg bt.1 (show 0 ≤ 1 - y by grind); grind) hu1 hu2 hv1 hv2 hl0 hl1
  have h2 := h_comp_affine_concave (α := 1 - y) (β := y)
    (fun t a b => by have bt := hdom t a b; have := rat_mul_nonneg bt.1 (show 0 ≤ 1 - y by grind); grind)
    (fun t a b => by have bt := hdom t a b; have := rat_mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 1 - y by grind); grind) hu1 hu2 hv1 hv2 hl0 hl1
  have e1 : ∀ t, t * y = y * t + 0 := fun t => by grind
  have e2 : ∀ t, t + y - t * y = (1 - y) * t + y := fun t => by grind
  unfold poolGap; rw [e2 u, e2 v, e2 c, e1 u, e1 v, e1 c]; change _ ≤ h (y * c + 0) + h ((1 - y) * c + y) + _ - (h c + _); rw [haff]; grind

private theorem pool_pool_at_pq {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ poolGap p q := by
  have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have ⟨sp, hsp, hplo, hphi, _⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf
    (by have := rat_mul_nonneg hp0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hDnn; grind)
  have ⟨sq, hsq, hqlo, hqhi, _⟩ := evalTreeRat_mem_seg hTree 0 D q tree_wf
    (by have := rat_mul_nonneg hq0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - q by grind) hDnn; grind)
  have ⟨hkp1, hkp2⟩ := seg_endpoints_in_knotList hsp
  have ⟨hkq1, hkq2⟩ := seg_endpoints_in_knotList hsq
  have h00 : 0 ≤ poolGap ((sp.1 : Rat) / (D : Rat)) ((sq.1 : Rat) / (D : Rat)) := by have := pool_pool_knots hkp1 hkq1; unfold poolGap; grind
  have h01 : 0 ≤ poolGap ((sp.1 : Rat) / (D : Rat)) ((sq.2.1 : Rat) / (D : Rat)) := by have := pool_pool_knots hkp1 hkq2; unfold poolGap; grind
  have h10 : 0 ≤ poolGap ((sp.2.1 : Rat) / (D : Rat)) ((sq.1 : Rat) / (D : Rat)) := by have := pool_pool_knots hkp2 hkq1; unfold poolGap; grind
  have h11 : 0 ≤ poolGap ((sp.2.1 : Rat) / (D : Rat)) ((sq.2.1 : Rat) / (D : Rat)) := by have := pool_pool_knots hkp2 hkq2; unfold poolGap; grind
  have hseg01 : ∀ s ∈ hTree.toSegs, ∀ t, (s.1 : Rat) / (D : Rat) ≤ t → t ≤ (s.2.1 : Rat) / (D : Rat) → 0 ≤ t ∧ t ≤ 1 := fun s hs t h1 h2 => by
    have hv := toSegs_valid hTree 0 D tree_wf s hs; have h0 : (0 : Rat) ≤ (s.1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have hhi : (s.2.1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hv.2.2; rw [hD_rat] at *; exact ⟨by grind, by grind⟩
  exact concave_rect_min (f := poolGap)
    (fun y hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => pool_gap_conc_x hsp (hseg01 sq hsq y hy1 hy2).1 (hseg01 sq hsq y hy1 hy2).2 hu1 hu2 hv1 hv2 hl0 hl1)
    (fun x hx1 hx2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have hs : ∀ a b, poolGap a b = poolGap b a := fun a b => by unfold poolGap; grind
      rw [hs x u, hs x v, hs x ((1 - lam) * u + lam * v)]
      exact pool_gap_conc_x hsq (hseg01 sp hsp x hx1 hx2).1 (hseg01 sp hsp x hx1 hx2).2 hu1 hu2 hv1 hv2 hl0 hl1)
    h00 h01 h10 h11 (by rw [hD_rat] at hplo ⊢; grind) (by rw [hD_rat] at hphi ⊢; grind) (by rw [hD_rat] at hqlo ⊢; grind) (by rw [hD_rat] at hqhi ⊢; grind)

theorem ineq_pool_pool {p q r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr1 : p * q ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ q) :
    h p + h q ≤ h r + h (p + q - r) + (p + q - 2 * r) := by
  let gR : Rat → Rat := fun t => h t + h (p + q - t) + (p + q - 2 * t) - (h p + h q)
  have hconc_r : ∀ u v lam, p * q ≤ u → u ≤ min p q → p * q ≤ v → v ≤ min p q → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * gR u + lam * gR v ≤ gR ((1 - lam) * u + lam * v) := fun u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
    have hdom : ∀ t, p * q ≤ t → t ≤ min p q → 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ p + q - t ∧ p + q - t ≤ 1 := fun t h1 h2 => by
      have hpq0 : 0 ≤ p * q := rat_mul_nonneg hp0 hq0
      have htp : t ≤ p := by rw [Rat.min_def] at h2; split at h2 <;> grind
      have htq : t ≤ q := by rw [Rat.min_def] at h2; split at h2 <;> grind
      have hor1 : p + q - p * q ≤ 1 := by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) (show 0 ≤ 1 - q by grind); grind
      exact ⟨by grind, by grind, by grind, by grind⟩
    have h1 := h_concave (hdom u hu1 hu2).1 (hdom u hu1 hu2).2.1 (hdom v hv1 hv2).1 (hdom v hv1 hv2).2.1 hl0 hl1
    have h2 := h_comp_affine_concave (α := -1) (β := p + q) (fun t a b => by have := hdom t a b; grind) (fun t a b => by have := hdom t a b; grind) hu1 hu2 hv1 hv2 hl0 hl1
    have eq1 : ∀ t, p + q - t = (-1) * t + (p + q) := fun t => by grind
    simp only [gR, eq1]; grind
  have hfin := concave_interval_min hconc_r
    (by have := pool_pool_at_pq hp0 hp1 hq0 hq1; unfold poolGap at this; simp only [gR]; grind)
    (by simp only [gR]; rw [Rat.min_def]; split <;> grind) hr1 (by rw [Rat.min_def]; split <;> grind)
  simp only [gR] at hfin; grind

end SplitPriceSpline2D
