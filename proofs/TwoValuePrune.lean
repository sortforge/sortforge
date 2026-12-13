module

public import TwoValueCore

/-!
# `TwoValuePrune`: Weight-1/2 Sorters and 2-Value Sorting-Network Pruning (`S(n) ≥ S(n-2) + P(2,n)`)

Pure core Lean 4.35 (zero Mathlib, zero custom axioms).
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Weight-1/2 Boolean Sorters Are `Top2Correct` -/

def countTrue {n : Nat} (v : Fin n → Bool) : Nat := sumFin (fun w => if v w then 1 else 0)

/-- A comparator network that sorts all 0-1 inputs of Hamming weight 1 and weight 2. -/
def SortsWeight12 {n : Nat} (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, (countTrue v = 1 ∨ countTrue v = 2) → IsSorted (applyNet net v)

theorem sorts_implies_sortsWeight12 {n : Nat} {net : Net n} (hs : Sorts n net) :
    SortsWeight12 net := fun v _ => hs v

theorem countTrue_applyNet {n : Nat} (net : Net n) (v : Fin n → Bool) :
    countTrue (applyNet net v) = countTrue v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [applyNet, ih]; unfold countTrue
    by_cases hdeg : c.lo = c.hi
    · congr 1; funext w; unfold CE.applyBool; grind
    · rw [sumFin_split_two c.lo c.hi hdeg (fun w => if c.applyBool v w then 1 else 0),
          sumFin_split_two c.lo c.hi hdeg (fun w => if v w then 1 else 0)]
      have hrest : sumFin (fun i => if i = c.lo ∨ i = c.hi then 0 else if c.applyBool v i then 1 else 0) =
          sumFin (fun i => if i = c.lo ∨ i = c.hi then 0 else if v i then 1 else 0) := by
        congr 1; funext i; unfold CE.applyBool; grind
      rw [hrest]; simp only [CE.applyBool, ↓reduceIte, Ne.symm hdeg]
      cases v c.lo <;> cases v c.hi <;> simp <;> omega

theorem sumFin_ge : ∀ (n t : Nat), t ≤ n →
    sumFin (fun w : Fin n => if t ≤ w.val then 1 else 0) = n - t
  | 0, t, ht => by
    have : t = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by
    unfold sumFin; rw [List.finRange_succ]; simp only [sumList, Nat.zero_le, ↓reduceIte, sumList_map]
    have ih := sumFin_ge n 0 (Nat.zero_le n); unfold sumFin at ih; simp at ih; omega
  | n + 1, t + 1, ht => by
    unfold sumFin; rw [List.finRange_succ]
    simp only [sumList, Fin.val_zero, show ¬ (t + 1 ≤ 0) by omega, ↓reduceIte, Nat.zero_add,
               sumList_map, Fin.val_succ]
    have ih := sumFin_ge n t (by omega); unfold sumFin at ih
    rw [show (fun x : Fin n => if t + 1 ≤ x.val + 1 then 1 else 0) =
             (fun x : Fin n => if t ≤ x.val then 1 else 0) from funext fun x => by simp]
    omega

theorem sorted_bool_iff {n : Nat} {v : Fin n → Bool} (hs : IsSorted v) (w : Fin n) :
    v w = true ↔ n - countTrue v ≤ w.val := by
  constructor
  · intro hw
    have hle : n - w.val ≤ countTrue v := by
      rw [← sumFin_ge n w.val (by omega)]
      exact sumFin_mono _ _ fun j => by
        split
        · rename_i hge; simp [hs w j hge hw]
        · exact Nat.zero_le _
    omega
  · intro hw
    apply Classical.byContradiction; intro hne
    have hle : countTrue v ≤ n - (w.val + 1) := by
      rw [← sumFin_ge n (w.val + 1) (by omega)]
      exact sumFin_mono _ _ fun j => by
        split
        · rename_i hj
          have hjw : w.val + 1 ≤ j.val := by
            apply Classical.byContradiction; intro hle'; exact hne (hs j w (by omega) hj)
          simp [hjw]
        · exact Nat.zero_le _
    omega

private theorem applyNetNat_le_const {n : Nat} (B : Nat) (net : Net n) (u : Fin n → Nat)
    (hu : ∀ w, u w ≤ B) : ∀ w, applyNetNat net u w ≤ B := by
  induction net generalizing u with
  | nil => exact hu
  | cons c cs ih =>
    exact ih (c.applyNat u) fun w => by
      have := hu c.lo; have := hu c.hi; have := hu w; unfold CE.applyNat; grind

/-- Any network sorting weight-1 and weight-2 Boolean inputs is `Top2Correct` on `(n-1, n-2)`,
    and sends `0` to all wires `< n - 2`. -/
theorem sortsWeight12_probe2_vals {n : Nat} (hn : 2 ≤ n) (net : Net n) (hs : SortsWeight12 net)
    (x y : Fin n) (hxy : x ≠ y) :
    let out := applyNetNat net (probe2 x y)
    (∀ w : Fin n, out w = 0 ↔ w.val < n - 2) ∧
    out ⟨n - 1, by omega⟩ = 2 ∧ out ⟨n - 2, by omega⟩ = 1 := by
  intro out
  let v1 : Fin n → Bool := fun w => decide (2 ≤ probe2 x y w)
  let v2 : Fin n → Bool := fun w => decide (1 ≤ probe2 x y w)
  have hc1 : countTrue v1 = 1 := by
    unfold countTrue; rw [sumFin_split_one x]
    rw [sumFin_zero_of fun i => by unfold v1 probe2; grind]; unfold v1 probe2; simp
  have hc2 : countTrue v2 = 2 := by
    unfold countTrue; rw [sumFin_split_two x y hxy]
    rw [sumFin_zero_of fun i => by unfold v2 probe2; grind]; unfold v2 probe2; simp [Ne.symm hxy]
  have h1 : ∀ w : Fin n, 2 ≤ out w ↔ n - 1 ≤ w.val := fun w => by
    have := sorted_bool_iff (hs v1 (Or.inl hc1)) w
    rw [countTrue_applyNet, hc1, applyNet_threshold] at this; simpa [v1, out] using this
  have h2 : ∀ w : Fin n, 1 ≤ out w ↔ n - 2 ≤ w.val := fun w => by
    have := sorted_bool_iff (hs v2 (Or.inr hc2)) w
    rw [countTrue_applyNet, hc2, applyNet_threshold] at this; simpa [v2, out] using this
  have hle2 : ∀ w, out w ≤ 2 := applyNetNat_le_const 2 net _ fun w => by unfold probe2; grind
  refine ⟨fun w => by have := h2 w; omega, ?_, ?_⟩
  · have := (h1 ⟨n - 1, by omega⟩).mpr (Nat.le_refl _); have := hle2 ⟨n - 1, by omega⟩; omega
  · have a2 := (h2 ⟨n - 2, by omega⟩).mpr (Nat.le_refl _)
    have a1 : ¬ (2 ≤ out ⟨n - 2, by omega⟩) := by rw [h1]; dsimp; omega
    omega

theorem sortsWeight12_implies_top2Correct {n : Nat} (hn : 2 ≤ n) (net : Net n)
    (hs : SortsWeight12 net) : Top2Correct net ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ :=
  fun x y hxy => (sortsWeight12_probe2_vals hn net hs x y hxy).2

/-! ### Part 2: Reindexing and Generic High-Channel Pruning (`S(n) ≥ S(n - 2) + P(2, n)`) -/

theorem ce_applyNat_permVecNat_swap {n : Nat} {pi : Fin n → Fin n}
    (hpi : ∀ x y, pi x = pi y → x = y) (c : CE n) (v : Fin n → Nat)
    (hlt : v (c.permute pi).hi < v (c.permute pi).lo) :
    c.applyNat (permVecNat pi v) =
      permVecNat (fun w => swapFin (c.permute pi).lo (c.permute pi).hi (pi w)) v := by
  rw [ce_applyNat_permVecNat hpi c v, ce_applyNat_eq_ite_swap]; simp [hlt]; rfl

def reindexNet {n m : Nat} {P : Fin n → Prop}
    (proj : (x : Fin n) → P x → Fin m) :
    (pnet : Net n) → (∀ d ∈ pnet, P d.lo ∧ P d.hi) → Net m
  | [], _ => []
  | d :: ds, h =>
    let hd := h d (List.mem_cons_self ..)
    ⟨proj d.lo hd.1, proj d.hi hd.2⟩ :: reindexNet proj ds (fun e he => h e (List.mem_cons_of_mem d he))

theorem reindexNet_length {n m : Nat} {P : Fin n → Prop}
    (proj : (x : Fin n) → P x → Fin m) :
    ∀ (pnet : Net n) (h : ∀ d ∈ pnet, P d.lo ∧ P d.hi), (reindexNet proj pnet h).length = pnet.length
  | [], _ => rfl
  | d :: ds, h => by simp only [reindexNet, List.length_cons, reindexNet_length proj ds _]

theorem reindexNet_applyNat {n m : Nat} {P : Fin n → Prop}
    (emb : Fin m → Fin n) (hemb : ∀ k, P (emb k))
    (proj : (x : Fin n) → P x → Fin m)
    (hpe : ∀ k, proj (emb k) (hemb k) = k) (hep : ∀ x (hx : P x), emb (proj x hx) = x) :
    ∀ (pnet : Net n) (h : ∀ d ∈ pnet, P d.lo ∧ P d.hi) (u : Fin n → Nat) (u0 : Fin m → Nat),
      (∀ k, u (emb k) = u0 k) → ∀ k, applyNetNat pnet u (emb k) = applyNetNat (reindexNet proj pnet h) u0 k
  | [], _, _, _, hag, k => hag k
  | d :: ds, h, u, u0, hag, k => by
    simp only [applyNetNat, reindexNet]; have hd := h d (List.mem_cons_self ..)
    apply reindexNet_applyNat emb hemb proj hpe hep ds (fun e he => h e (List.mem_cons_of_mem d he)) (d.applyNat u) _ _ k
    intro j
    have hlo : emb j = d.lo ↔ j = proj d.lo hd.1 :=
      ⟨fun e => by rw [← hpe j]; simp [e], fun e => by rw [e, hep]⟩
    have hhi : emb j = d.hi ↔ j = proj d.hi hd.2 :=
      ⟨fun e => by rw [← hpe j]; simp [e], fun e => by rw [e, hep]⟩
    have ulo : u d.lo = u0 (proj d.lo hd.1) := by rw [← hag, hep]
    have uhi : u d.hi = u0 (proj d.hi hd.2) := by rw [← hag, hep]
    unfold CE.applyNat; simp only [hlo, hhi, ulo, uhi, hag j]

theorem reindexNet_touchedCount {n m : Nat} {P : Fin n → Prop}
    (emb : Fin m → Fin n) (hemb : ∀ k, P (emb k))
    (proj : (x : Fin n) → P x → Fin m)
    (hpe : ∀ k, proj (emb k) (hemb k) = k) (hep : ∀ x (hx : P x), emb (proj x hx) = x) :
    ∀ (pnet : Net n) (h : ∀ d ∈ pnet, P d.lo ∧ P d.hi) (u : Fin n → Nat) (u0 : Fin m → Nat),
      (∀ k, u (emb k) = u0 k) → touchedCount (reindexNet proj pnet h) u0 = touchedCount pnet u
  | [], _, _, _, _ => rfl
  | d :: ds, h, u, u0, hag => by
    simp only [reindexNet, touchedCount]; have hd := h d (List.mem_cons_self ..)
    have ulo : u d.lo = u0 (proj d.lo hd.1) := by rw [← hag, hep]
    have uhi : u d.hi = u0 (proj d.hi hd.2) := by rw [← hag, hep]
    have ht : (CE.mk (proj d.lo hd.1) (proj d.hi hd.2)).touched u0 = d.touched u := by
      unfold CE.touched; rw [ulo, uhi]
    rw [ht]; congr 1
    apply reindexNet_touchedCount emb hemb proj hpe hep ds (fun e he => h e (List.mem_cons_of_mem d he))
    intro j
    have hlo : emb j = d.lo ↔ j = proj d.lo hd.1 :=
      ⟨fun e => by rw [← hpe j]; simp [e], fun e => by rw [e, hep]⟩
    have hhi : emb j = d.hi ↔ j = proj d.hi hd.2 :=
      ⟨fun e => by rw [← hpe j]; simp [e], fun e => by rw [e, hep]⟩
    unfold CE.applyNat; simp only [hlo, hhi, ulo, uhi, hag j]

def pruneNetAux {n : Nat} (pi piInv : Fin n → Fin n) : Net n → (Fin n → Nat) →
    Net n × (Fin n → Fin n) × (Fin n → Fin n)
  | [], _ => ([], pi, piInv)
  | c :: cs, v =>
    let c' := c.permute pi
    if c'.touched v then
      if v c'.lo ≠ 0 ∧ v c'.hi = 0 then
        let sw := swapFin c'.lo c'.hi
        pruneNetAux (fun w => sw (pi w)) (fun w => piInv (sw w)) cs v
      else pruneNetAux pi piInv cs (c'.applyNat v)
    else
      let (pnet, pi', piInv') := pruneNetAux pi piInv cs (c'.applyNat v)
      (c' :: pnet, pi', piInv')

def Dominates {n : Nat} (M : Nat) (v u : Fin n → Nat) : Prop :=
  ∀ w : Fin n, (v w = 0 → u w ≤ M) ∧ (v w ≠ 0 → u w = M + v w)

private theorem dominates_step {n : Nat} (M : Nat) (c : CE n) (v u : Fin n → Nat)
    (hdom : Dominates M v u) : Dominates M (c.applyNat v) (c.applyNat u) := by
  intro w; have := hdom c.lo; have := hdom c.hi; have := hdom w; unfold CE.applyNat; grind

private theorem applyNetNat_congr_zero {n : Nat} (pnet : Net n) (v u1 u2 : Fin n → Nat)
    (honly : ∀ d ∈ pnet, v d.lo = 0 ∧ v d.hi = 0)
    (hag : ∀ x : Fin n, v x = 0 → u1 x = u2 x) :
    ∀ x : Fin n, v x = 0 → applyNetNat pnet u1 x = applyNetNat pnet u2 x := by
  induction pnet generalizing u1 u2 with
  | nil => exact hag
  | cons d ds ih =>
    have ⟨hdlo, hdhi⟩ := honly d (List.mem_cons_self ..)
    apply ih (d.applyNat u1) (d.applyNat u2) (fun e he => honly e (List.mem_cons_of_mem d he))
    intro x hx; have := hag d.lo hdlo; have := hag d.hi hdhi; have := hag x hx
    unfold CE.applyNat; grind

private theorem pruneNetAux_spec {n : Nat} (net : Net n) :
    ∀ (pi piInv : Fin n → Fin n)
      (_ : ∀ w, piInv (pi w) = w) (_ : ∀ w, pi (piInv w) = w) (v : Fin n → Nat),
      let res := pruneNetAux pi piInv net v
      (res.1.length + touchedCount net (permVecNat pi v) = net.length) ∧
      (∀ d ∈ res.1, v d.lo = 0 ∧ v d.hi = 0) ∧
      (∀ w : Fin n, applyNetNat net (permVecNat pi v) w = 0 ↔ v (res.2.1 w) = 0) ∧
      (∀ (M : Nat) (u : Fin n → Nat), Dominates M v u →
        ∀ w : Fin n, applyNetNat net (permVecNat pi v) w = 0 →
          applyNetNat res.1 u (res.2.1 w) = applyNetNat net (permVecNat pi u) w) ∧
      ((∀ w, res.2.2 (res.2.1 w) = w) ∧ (∀ w, res.2.1 (res.2.2 w) = w)) := by
  induction net with
  | nil =>
    intro _ _ h1 h2 _
    exact ⟨rfl, (fun _ hd => nomatch hd), fun _ => Iff.rfl, fun _ _ _ _ _ => rfl, h1, h2⟩
  | cons c cs ih =>
    intro pi piInv h1 h2 v
    have hpi : ∀ x y, pi x = pi y → x = y := fun x y h => by simpa [h1] using congrArg piInv h
    have hstep := ce_applyNat_permVecNat hpi c v
    have ht_eq : c.touched (permVecNat pi v) = (c.permute pi).touched v := rfl
    simp only [pruneNetAux, touchedCount, applyNetNat, ht_eq, List.length_cons]
    split
    · rename_i ht; split
      · rename_i hswap
        have hv_sw := ce_applyNat_permVecNat_swap hpi c v (by omega)
        have ⟨hlen, honly, hzero, hag, hbi⟩ := ih
          (fun w => swapFin (c.permute pi).lo (c.permute pi).hi (pi w))
          (fun w => piInv (swapFin (c.permute pi).lo (c.permute pi).hi w))
          (fun w => by simp [swapFin_involutive, h1]) (fun w => by simp [h2, swapFin_involutive]) v
        refine ⟨by rw [hv_sw]; omega, honly, fun w => by rw [hv_sw]; exact hzero w, ?_, hbi⟩
        intro M u hdom w hw
        have := (hdom (c.permute pi).lo).2 hswap.1; have := (hdom (c.permute pi).hi).1 hswap.2
        rw [ce_applyNat_permVecNat_swap hpi c u (by omega)]; exact hag M u hdom w (hv_sw ▸ hw)
      · rename_i hnoswap
        have ⟨hlen, honly, hzero, hag, hbi⟩ := ih pi piInv h1 h2 ((c.permute pi).applyNat v)
        have hiff : ∀ x, (c.permute pi).applyNat v x = 0 ↔ v x = 0 := fun x => by unfold CE.applyNat; grind
        refine ⟨by rw [hstep]; omega,
                fun d hd => ⟨(hiff d.lo).mp (honly d hd).1, (hiff d.hi).mp (honly d hd).2⟩,
                fun w => by rw [hstep]; exact (hzero w).trans (hiff _), ?_, hbi⟩
        intro M u hdom w hw
        have hag0 : ∀ x, (c.permute pi).applyNat v x = 0 → u x = (c.permute pi).applyNat u x := by
          intro x hx; have := hdom (c.permute pi).lo; have := hdom (c.permute pi).hi
          unfold CE.touched at ht; unfold CE.applyNat at hx ⊢; grind
        rw [ce_applyNat_permVecNat hpi c u]
        exact (applyNetNat_congr_zero _ _ u _ honly hag0 _ ((hzero w).mp (hstep ▸ hw))).trans
          (hag M _ (dominates_step M _ v u hdom) w (hstep ▸ hw))
    · rename_i hnt
      have h0 : v (c.permute pi).lo = 0 ∧ v (c.permute pi).hi = 0 := by unfold CE.touched at hnt; grind
      have hv_eq : (c.permute pi).applyNat v = v := by rw [ce_applyNat_eq_ite_swap]; simp [h0.1, h0.2]
      have ⟨hlen, honly, hzero, hag, hbi⟩ := ih pi piInv h1 h2 ((c.permute pi).applyNat v)
      refine ⟨by rw [hstep]; simp only [List.length_cons, Nat.zero_add]; omega,
              fun d hd => (List.mem_cons.mp hd).elim (fun h => h ▸ h0) (fun h => by simpa [hv_eq] using honly d h),
              fun w => by rw [hstep]; simpa [hv_eq] using hzero w, ?_, hbi⟩
      intro M u hdom w hw
      rw [ce_applyNat_permVecNat hpi c u]
      exact hag M _ (dominates_step M _ v u hdom) w (hstep ▸ hw)

/-- **2-Value Sorting-Network Pruning (`S(n) ≥ S(n - 2) + P(2, n)`):**
    Every sorting network `net` on `n ≥ 2` wires yields a sorting network `net'` on `n - 2` wires
    with `net'.length + B ≤ net.length` whenever `P2AtLeast n B`. -/
theorem prune2_sort {n B : Nat} (hn : 2 ≤ n) (hP2 : P2AtLeast n B) (net : Net n) (hsort : Sorts n net) :
    ∃ net' : Net (n - 2), Sorts (n - 2) net' ∧ net'.length + B ≤ net.length := by
  let net0 : Net n := net.filter (fun c => decide (c.lo ≠ c.hi))
  have hnet0_eq : ∀ u, applyNetNat net0 u = applyNetNat net u := applyNetNat_filter_ne net
  have hsort0 : IsSortNet net0 := fun u i j hij => by rw [hnet0_eq u]; exact sorts_implies_isSortNet hsort u i j hij
  have hsw0 : SortsWeight12 net0 := sorts_implies_sortsWeight12 (isSortNet_implies_sorts hsort0)
  have hneq0 : ∀ c ∈ net0, c.lo ≠ c.hi := fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2
  have ho : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  rcases hP2 net0 ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ hneq0 ho
      (sortsWeight12_implies_top2Correct hn net0 hsw0) with ⟨i1, i2, h12, hB⟩
  let v := probe2 i1 i2
  have hBv : B ≤ touchedCount net0 v := hB
  have hzero_out : ∀ w : Fin n, applyNetNat net0 v w = 0 ↔ w.val < n - 2 :=
    (sortsWeight12_probe2_vals hn net0 hsw0 i1 i2 h12).1
  have hspec := pruneNetAux_spec net0 id id (fun _ => rfl) (fun _ => rfl) v
  let res := pruneNetAux id id net0 v
  have hplen : res.1.length + touchedCount net0 v = net0.length := hspec.1
  have honly : ∀ d ∈ res.1, v d.lo = 0 ∧ v d.hi = 0 := hspec.2.1
  have hzero_pi : ∀ w : Fin n, applyNetNat net0 v w = 0 ↔ v (res.2.1 w) = 0 := hspec.2.2.1
  have hag : ∀ (M : Nat) (u : Fin n → Nat), Dominates M v u →
      ∀ w : Fin n, applyNetNat net0 v w = 0 → applyNetNat res.1 u (res.2.1 w) = applyNetNat net0 u w := hspec.2.2.2.1
  have hinv1 : ∀ w, res.2.2 (res.2.1 w) = w := hspec.2.2.2.2.1
  have hinv2 : ∀ w, res.2.1 (res.2.2 w) = w := hspec.2.2.2.2.2
  let emb : Fin (n - 2) → Fin n := fun k => res.2.1 ⟨k.val, by omega⟩
  have hemb : ∀ k, v (emb k) = 0 := fun k => (hzero_pi ⟨k.val, by omega⟩).mp ((hzero_out ⟨k.val, by omega⟩).mpr k.isLt)
  let proj : (x : Fin n) → v x = 0 → Fin (n - 2) := fun x hx =>
    ⟨(res.2.2 x).val, (hzero_out (res.2.2 x)).mp ((hzero_pi (res.2.2 x)).mpr (by rw [hinv2]; exact hx))⟩
  have hpe : ∀ k, proj (emb k) (hemb k) = k := fun k => Fin.ext (by simp only [proj, emb, hinv1])
  have hep : ∀ x (hx : v x = 0), emb (proj x hx) = x := fun x hx => by simp only [emb, proj, hinv2]
  let net' : Net (n - 2) := reindexNet proj res.1 honly
  have hlen0 : net0.length ≤ net.length := List.length_filter_le _ _
  refine ⟨net', isSortNet_implies_sorts ?_, by rw [reindexNet_length]; omega⟩
  intro u0 i j hij
  let M := sumFin u0
  let u : Fin n → Nat := fun x => if hx : v x = 0 then u0 (proj x hx) else M + v x
  have hdom : Dominates M v u := fun x => ⟨fun hx => by
    simp only [u, hx, ↓reduceDIte, M]; rw [sumFin_split_one (proj x hx) u0]; omega,
    fun hx => by simp only [u, hx, ↓reduceDIte]⟩
  have heval : ∀ k : Fin (n - 2), applyNetNat net' u0 k = applyNetNat net0 u ⟨k.val, by omega⟩ := fun k => by
    rw [← reindexNet_applyNat emb hemb proj hpe hep res.1 honly u u0 (fun t => by simp only [u, hemb t, ↓reduceDIte, hpe t]) k]
    exact hag M u hdom ⟨k.val, by omega⟩ ((hzero_out ⟨k.val, by omega⟩).mpr k.isLt)
  rw [heval i, heval j]; exact hsort0 u ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij

end TwoValue
