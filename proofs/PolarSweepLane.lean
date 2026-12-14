module

public import ReserveLiftCore

/-!
# `PolarSweepLane`: Forward+Backward Lane Sweep Gadget (`polar_sweep.tex` Lemma 4)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides `laneSweepNet` (forward + backward adjacent bubble pass on a sorted lane of wires)
and proves `laneSweepNet_reduces`: any lane containing both a prefix `1` (`< z`) and a suffix `0`
(`≥ z`) drops the lane's prefix-`1` count by at least `1`.
-/

@[expose] public section

namespace PolarSweepLane

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveLiftCore

def fwdPairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: fwdPairs (b :: rest)
  | _ => []

def laneSweepNet (ws : List Nat) : List (Nat × Nat) :=
  fwdPairs ws ++ (fwdPairs ws).reverse

theorem fwdPairs_length (ws : List Nat) : (fwdPairs ws).length ≤ ws.length := by
  match ws with
  | [] => simp [fwdPairs]
  | [_] => simp [fwdPairs]
  | a :: b :: rest => simp only [fwdPairs, List.length_cons]; have := fwdPairs_length (b :: rest); simp only [List.length_cons] at this; omega

theorem laneSweepNet_length (ws : List Nat) : (laneSweepNet ws).length ≤ 2 * ws.length := by
  unfold laneSweepNet; rw [List.length_append, List.length_reverse]; have := fwdPairs_length ws; omega

theorem fwdPairs_valid {ws : List Nat} (hsort : ws.Pairwise (· < ·)) :
    ∀ g ∈ fwdPairs ws, g.1 < g.2 ∧ g.1 ∈ ws ∧ g.2 ∈ ws := by
  match ws with
  | [] => intro _ h; cases h
  | [_] => intro _ h; cases h
  | a :: b :: rest =>
    rw [List.pairwise_cons] at hsort; intro g hg; cases hg with
    | head => exact ⟨hsort.1 b (List.Mem.head _), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ h =>
      have := fwdPairs_valid hsort.2 g h
      exact ⟨this.1, List.Mem.tail _ this.2.1, List.Mem.tail _ this.2.2⟩

theorem laneSweepNet_valid {ws : List Nat} (hsort : ws.Pairwise (· < ·)) :
    ∀ g ∈ laneSweepNet ws, g.1 < g.2 ∧ g.1 ∈ ws ∧ g.2 ∈ ws := fun g hg => by
  unfold laneSweepNet at hg; rcases List.mem_append.mp hg with h | h
  · exact fwdPairs_valid hsort g h
  · exact fwdPairs_valid hsort g (List.mem_reverse.mp h)

private theorem fwdPairs_mem (ws : List Nat) : ∀ g ∈ fwdPairs ws, g.1 ∈ ws ∧ g.2 ∈ ws := by
  match ws with
  | [] => intro _ h; cases h
  | [_] => intro _ h; cases h
  | a :: b :: rest =>
    intro g hg; cases hg with
    | head => exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ h => have := fwdPairs_mem (b :: rest) g h; exact ⟨List.Mem.tail _ this.1, List.Mem.tail _ this.2⟩

private theorem fwdPairs_append (L R : List Nat) (a b : Nat) :
    fwdPairs (L ++ a :: b :: R) = fwdPairs (L ++ [a]) ++ (a, b) :: fwdPairs (b :: R) := by
  induction L with
  | nil => simp [fwdPairs]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fwdPairs]
    | cons y ys =>
      change (x, y) :: fwdPairs (y :: (ys ++ a :: b :: R)) = (x, y) :: fwdPairs (y :: (ys ++ [a])) ++ (a, b) :: fwdPairs (b :: R)
      rw [List.cons_append]; congr 1

private theorem fwdPairs_last_true (xs : List Nat) (a : Nat) (v : Nat → Bool)
    (hnd : (xs ++ [a]).Nodup) (h1 : (xs ++ [a]).any v = true) :
    applyCEs (fwdPairs (xs ++ [a])) v a = true := by
  induction xs generalizing v with
  | nil => simp at h1 ⊢; exact h1
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, fwdPairs, applyCEs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h1 ⊢
      have hxa : x ≠ a := by simp only [List.cons_append, List.nil_append, List.nodup_cons] at hnd; exact fun e => hnd.1 (by simp [e])
      unfold applyCE; simp only [Ne.symm hxa, ↓reduceIte]; rcases h1 with h | h <;> simp [h]
    | cons y ys =>
      have hnd1 := List.nodup_cons.mp hnd
      have hxy : x ≠ y := fun e => hnd1.1 (by simp [e])
      change applyCEs (fwdPairs (y :: (ys ++ [a]))) (applyCE x y v) a = true
      apply ih (applyCE x y v) hnd1.2
      simp only [List.cons_append, List.any_cons, Bool.or_eq_true] at h1 ⊢
      rcases h1 with hx | hy | hrest
      · left; unfold applyCE; simp [Ne.symm hxy, hx]
      · left; unfold applyCE; simp [Ne.symm hxy, hy]
      · right; rcases List.any_eq_true.mp hrest with ⟨w, hw, hvw⟩
        refine List.any_eq_true.mpr ⟨w, hw, ?_⟩
        have hwx : w ≠ x := fun e => hnd1.1 (List.Mem.tail _ (e ▸ hw))
        by_cases hwy : w = y
        · subst hwy; unfold applyCE; simp [Ne.symm hxy, hvw]
        · unfold applyCE; simp [hwx, hwy, hvw]

private theorem bwdPairs_first_false (b : Nat) (ys : List Nat) (v : Nat → Bool)
    (hnd : (b :: ys).Nodup) (h0 : (b :: ys).any (fun w => !v w) = true) :
    applyCEs (fwdPairs (b :: ys)).reverse v b = false := by
  induction ys generalizing b v with
  | nil => simp at h0 ⊢; exact h0
  | cons y ys ih =>
    have hnd1 := List.nodup_cons.mp hnd
    have hrev : (fwdPairs (b :: y :: ys)).reverse = (fwdPairs (y :: ys)).reverse ++ [(b, y)] := by
      simp [fwdPairs]
    rw [hrev, applyCEs_append, applyCEs, applyCEs]; unfold applyCE; simp only [↓reduceIte]
    by_cases hvb : v b = false
    · have hfb : applyCEs (fwdPairs (y :: ys)).reverse v b = v b := applyCEs_frame _ v b fun g hg => by
        have hv := fwdPairs_mem (y :: ys) g (List.mem_reverse.mp hg)
        exact ⟨fun e => hnd1.1 (e ▸ hv.1), fun e => hnd1.1 (e ▸ hv.2)⟩
      rw [hfb, hvb]; rfl
    · have h0y : (y :: ys).any (fun w => !v w) = true := by
        rw [List.any_cons, Bool.or_eq_true] at h0; rcases h0 with hb | hr
        · exfalso; cases h : v b <;> simp_all
        · exact hr
      rw [ih y v hnd1.2 h0y]; simp

private theorem countP_list_applyCEs_eq {ws : List Nat} (hnd : ws.Nodup) {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 ∈ ws ∧ g.2 ∈ ws ∧ g.1 ≠ g.2) (v : Nat → Bool) :
    ws.countP (applyCEs net v) = ws.countP v := by
  have hrm : ∀ (l : List Nat) (x : Nat), l.Nodup → x ∈ l → ∀ p : Nat → Bool,
      l.countP p = (if p x then 1 else 0) + (l.erase x).countP p := by
    intro l x hnd' hx p; induction l with | nil => cases hx | cons y ys ih =>
      rw [List.nodup_cons] at hnd'; simp only [List.countP_cons, List.erase_cons]
      by_cases hyx : y = x; · subst hyx; simp; omega
      · have hx' : x ∈ ys := by cases hx with | head => exact absurd rfl hyx | tail _ h => exact h
        simp only [beq_eq_false_iff_ne.mpr hyx, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih hnd'.2 hx']; omega
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hin (a, b) (List.Mem.head _)
    rw [applyCEs, ih (fun x hx => hin x (List.Mem.tail _ hx)), hrm ws a hnd hg.1 (applyCE a b v), hrm ws a hnd hg.1 v]
    have hb' : b ∈ ws.erase a := (List.mem_erase_of_ne hg.2.2.symm).mpr hg.2.1
    rw [hrm (ws.erase a) b (hnd.erase _) hb' (applyCE a b v), hrm (ws.erase a) b (hnd.erase _) hb' v]
    rw [List.countP_congr (l := (ws.erase a).erase b) (p := applyCE a b v) (q := v) fun w hw => by
      simp [applyCE, show w ≠ a from fun e => hnd.not_mem_erase (e ▸ List.mem_of_mem_erase hw),
                     show w ≠ b from fun e => (hnd.erase a).not_mem_erase (e ▸ hw)]]
    simp only [applyCE, ↓reduceIte, hg.2.2.symm]; cases v a <;> cases v b <;> simp <;> omega

theorem countP_filter_lt_applyCEs_le {ws : List Nat} (hnd : ws.Nodup) (z : Nat)
    {net : List (Nat × Nat)} (hval : ∀ g ∈ net, g.1 < g.2 ∧ g.1 ∈ ws ∧ g.2 ∈ ws) (v : Nat → Bool) :
    (ws.filter (· < z)).countP (applyCEs net v) ≤ (ws.filter (· < z)).countP v := by
  induction net generalizing v with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hval (a, b) (List.Mem.head _)
    refine Nat.le_trans (ih (fun x hx => hval x (List.Mem.tail _ hx)) (applyCE a b v)) ?_
    let L := ws.filter (· < z); have hLnd : L.Nodup := hnd.filter _
    by_cases ha : a < z
    · by_cases hb : b < z
      · exact Nat.le_of_eq (countP_list_applyCEs_eq hLnd (net := [(a, b)])
          (fun g' hg' => by rcases List.mem_singleton.mp hg' with rfl; exact ⟨List.mem_filter.mpr ⟨hg.2.1, decide_eq_true ha⟩, List.mem_filter.mpr ⟨hg.2.2, decide_eq_true hb⟩, by omega⟩) v)
      · exact countP_mono L fun w hw h => by
          have hwlt : w < z := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
          have hwb : w ≠ b := by omega
          unfold applyCE at h; by_cases hwa : w = a
          · subst hwa; simp only [↓reduceIte, Bool.and_eq_true] at h; exact h.1
          · simp [hwa, hwb] at h; exact h
    · exact Nat.le_of_eq (List.countP_congr (p := applyCE a b v) (q := v) fun w hw => by
        have hwlt : w < z := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
        simp [applyCE, show w ≠ a by omega, show w ≠ b by omega])

theorem laneSweepNet_reduces {ws : List Nat} (hsort : ws.Pairwise (· < ·)) (z : Nat) (v : Nat → Bool)
    (h1 : (ws.filter (· < z)).any v = true) (h0 : (ws.filter (fun w => decide (z ≤ w))).any (fun w => !v w) = true) :
    (ws.filter (· < z)).countP (applyCEs (laneSweepNet ws) v) + 1 ≤ (ws.filter (· < z)).countP v := by
  let L := ws.filter (· < z); let R := ws.filter (fun w => decide (z ≤ w))
  have hws_eq : ws = L ++ R := by
    clear h1 h0; induction ws with
    | nil => rfl
    | cons x xs ih =>
      rw [List.pairwise_cons] at hsort; simp only [L, R, List.filter_cons]
      by_cases hx : x < z
      · simp only [decide_eq_true hx, decide_eq_false (show ¬(z ≤ x) by omega), ↓reduceIte, Bool.false_eq_true, List.cons_append]
        congr 1; exact ih hsort.2
      · have hall : ∀ y ∈ xs, z ≤ y := fun y hy => by have := hsort.1 y hy; omega
        have hfl : xs.filter (· < z) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [show ¬(y < z) by have := hall y hy; omega]
        have hfr : xs.filter (fun w => decide (z ≤ w)) = xs := List.filter_eq_self.mpr fun y hy => decide_eq_true (hall y hy)
        simp [decide_eq_false hx, decide_eq_true (show z ≤ x by omega), hfl, hfr]
  have hLne : L ≠ [] := fun h => by change L.any v = true at h1; rw [h] at h1; simp at h1
  have hRne : R ≠ [] := fun h => by change R.any (fun w => !v w) = true at h0; rw [h] at h0; simp at h0
  obtain ⟨L', a, hL_eq⟩ : ∃ L' a, L = L' ++ [a] := by
    cases hr : L.reverse with
    | nil => exact absurd (by simpa using congrArg List.reverse hr) hLne
    | cons a rev => exact ⟨rev.reverse, a, by simpa using congrArg List.reverse hr⟩
  obtain ⟨b, R', hR_eq⟩ : ∃ b R', R = b :: R' := by
    cases hR : R with | nil => exact absurd hR hRne | cons b R' => exact ⟨b, R', rfl⟩
  have hnd : ws.Nodup := hsort.imp fun h => Nat.ne_of_lt h
  have hLnd : L.Nodup := hnd.filter _; have hRnd : R.Nodup := hnd.filter _
  have hdisj : ∀ x ∈ L, ∀ y ∈ R, x ≠ y := fun x hx y hy e => by
    have h1' := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    have h2' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2; omega
  have haL : a ∈ L := by rw [hL_eq]; simp
  have hbR : b ∈ R := by rw [hR_eq]; simp
  have hfwd : fwdPairs ws = fwdPairs L ++ (a, b) :: fwdPairs R := by
    rw [hws_eq, hL_eq, hR_eq, List.append_assoc, List.singleton_append, fwdPairs_append]
  have hnet : laneSweepNet ws =
      fwdPairs L ++ [(a, b)] ++ fwdPairs R ++ (fwdPairs R).reverse ++ [(a, b)] ++ (fwdPairs L).reverse := by
    unfold laneSweepNet; rw [hfwd]; simp [List.reverse_append, List.append_assoc]
  have hLval : ∀ g ∈ fwdPairs L, g.1 < g.2 ∧ g.1 ∈ L ∧ g.2 ∈ L := fwdPairs_valid (hsort.filter _)
  have hRval : ∀ g ∈ fwdPairs R, g.1 < g.2 ∧ g.1 ∈ R ∧ g.2 ∈ R := fwdPairs_valid (hsort.filter _)
  let v1 := applyCEs (fwdPairs L) v; let v2 := applyCE a b v1; let v3 := applyCEs (fwdPairs R) v2
  let v4 := applyCEs (fwdPairs R).reverse v3; let v5 := applyCE a b v4; let v6 := applyCEs (fwdPairs L).reverse v5
  have hv6 : applyCEs (laneSweepNet ws) v = v6 := by rw [hnet]; simp [v6, v5, v4, v3, v2, v1, applyCEs_append, applyCEs]
  have hc1 : L.countP v1 = L.countP v := countP_list_applyCEs_eq hLnd (fun g hg => by have := hLval g hg; exact ⟨this.2.1, this.2.2, by omega⟩) v
  have hc6 : L.countP v6 = L.countP v5 := countP_list_applyCEs_eq hLnd (fun g hg => by have := hLval g (List.mem_reverse.mp hg); exact ⟨this.2.1, this.2.2, by omega⟩) v5
  have hLframe : ∀ (gs : List (Nat × Nat)) (u : Nat → Bool), (∀ g ∈ gs, g.1 ∈ R ∧ g.2 ∈ R) → ∀ x ∈ L, applyCEs gs u x = u x := fun gs u hR x hx =>
    applyCEs_frame gs u x fun g hg => ⟨fun e => hdisj x hx g.1 (hR g hg).1 e.symm, fun e => hdisj x hx g.2 (hR g hg).2 e.symm⟩
  have hRframe : ∀ (gs : List (Nat × Nat)) (u : Nat → Bool), (∀ g ∈ gs, g.1 ∈ L ∧ g.2 ∈ L) → ∀ y ∈ R, applyCEs gs u y = u y := fun gs u hL y hy =>
    applyCEs_frame gs u y fun g hg => ⟨fun e => hdisj g.1 (hL g hg).1 y hy e, fun e => hdisj g.2 (hL g hg).2 y hy e⟩
  have hdrop : ∀ u : Nat → Bool, u a = true → u b = false → L.countP (applyCE a b u) + 1 = L.countP u := fun u hua hub => by
    have hrm : ∀ (l : List Nat) (p : Nat → Bool), l.Nodup → a ∈ l → l.countP p = (if p a then 1 else 0) + (l.erase a).countP p := by
      intro l p hnd' ha; induction l with | nil => cases ha | cons x xs ih =>
        rw [List.nodup_cons] at hnd'; simp only [List.countP_cons, List.erase_cons]
        by_cases hxa : x = a; · subst hxa; simp; omega
        · have ha' : a ∈ xs := by cases ha with | head => exact absurd rfl hxa | tail _ h => exact h
          simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih hnd'.2 ha']; omega
    rw [hrm L (applyCE a b u) hLnd haL, hrm L u hLnd haL]
    rw [List.countP_congr (l := L.erase a) (p := applyCE a b u) (q := u) fun x hx => by
      have hxa : x ≠ a := fun e => hLnd.not_mem_erase (e ▸ hx)
      have hxb : x ≠ b := hdisj x (List.mem_of_mem_erase hx) b hbR
      simp [applyCE, hxa, hxb]]
    simp [applyCE, hua, hub]; omega
  have hv1a : v1 a = true := by
    have := fwdPairs_last_true L' a v (by rwa [← hL_eq]) (by rwa [← hL_eq]); rwa [← hL_eq] at this
  have hR_zero_v1 : R.any (fun w => !v1 w) = true := by
    rcases List.any_eq_true.mp h0 with ⟨y, hy, hvy⟩
    refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
    dsimp only [v1]; rw [hRframe (fwdPairs L) v (fun g hg => ⟨(hLval g hg).2.1, (hLval g hg).2.2⟩) y hy]; exact hvy
  change L.countP (applyCEs (laneSweepNet ws) v) + 1 ≤ L.countP v
  rw [hv6]
  by_cases hv1b : v1 b = false
  · have hd := hdrop v1 hv1a hv1b
    have hrest : L.countP v6 ≤ L.countP v2 := by
      have hsub : ∀ g ∈ fwdPairs R ++ (fwdPairs R).reverse ++ [(a, b)] ++ (fwdPairs L).reverse, g.1 < g.2 ∧ g.1 ∈ ws ∧ g.2 ∈ ws := fun g hg => by
        apply laneSweepNet_valid hsort g; rw [hnet]
        simp only [List.mem_append] at hg ⊢
        rcases hg with (((h | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have h2 := countP_filter_lt_applyCEs_le hnd z hsub v2
      simpa only [v6, v5, v4, v3, applyCEs_append, applyCEs] using h2
    have hd' : L.countP v2 + 1 = L.countP v1 := hd
    omega
  · have hv1b_t : v1 b = true := by cases h : v1 b <;> simp_all
    have hv2_eq_L : ∀ x ∈ L, v2 x = v1 x := fun x hx => by
      have hxb : x ≠ b := hdisj x hx b hbR
      unfold v2 applyCE; by_cases hxa : x = a; · subst hxa; simp [hv1a, hv1b_t]
      · simp [hxa, hxb]
    have hv2_eq_R : ∀ y ∈ R, v2 y = v1 y := fun y hy => by
      have hya : y ≠ a := fun e => hdisj a haL y hy e.symm
      unfold v2 applyCE; by_cases hyb : y = b; · subst hyb; simp [hya, hv1a, hv1b_t]
      · simp [hya, hyb]
    have hv4_eq_L : ∀ x ∈ L, v4 x = v1 x := fun x hx => by
      dsimp only [v4, v3]
      rw [hLframe (fwdPairs R).reverse _ (fun g hg => ⟨(hRval g (List.mem_reverse.mp hg)).2.1, (hRval g (List.mem_reverse.mp hg)).2.2⟩) x hx,
          hLframe (fwdPairs R) _ (fun g hg => ⟨(hRval g hg).2.1, (hRval g hg).2.2⟩) x hx, hv2_eq_L x hx]
    have hcomp : ∀ l : List Nat, ∀ p : Nat → Bool, l.countP p + l.countP (fun i => !p i) = l.length := fun l p => by
      induction l with | nil => rfl | cons u us ihl => simp only [List.countP_cons, List.length_cons]; cases p u <;> simp <;> omega
    have hR0_v3 : R.any (fun w => !v3 w) = true := by
      have hcons : R.countP v3 = R.countP v2 := countP_list_applyCEs_eq hRnd (fun g hg => by have := hRval g hg; exact ⟨this.2.1, this.2.2, by omega⟩) v2
      rcases List.any_eq_true.mp hR_zero_v1 with ⟨y, hy, hvy⟩
      have hpos2 : 0 < R.countP (fun w => !v2 w) := List.countP_pos_iff.mpr ⟨y, hy, by rw [hv2_eq_R y hy]; exact hvy⟩
      have h1' := hcomp R v2; have h2' := hcomp R v3
      rcases List.countP_pos_iff.mp (show 0 < R.countP (fun w => !v3 w) by omega) with ⟨y', hy', hvy'⟩
      exact List.any_eq_true.mpr ⟨y', hy', hvy'⟩
    have hv4b : v4 b = false := by
      have := bwdPairs_first_false b R' v3 (by rwa [← hR_eq]) (by rwa [← hR_eq]); rwa [← hR_eq] at this
    have hv4a : v4 a = true := by rw [hv4_eq_L a haL]; exact hv1a
    have hd := hdrop v4 hv4a hv4b
    have hc4 : L.countP v4 = L.countP v1 := List.countP_congr fun x hx => by rw [hv4_eq_L x hx]
    have hd' : L.countP v5 + 1 = L.countP v4 := hd
    omega

end PolarSweepLane

end
