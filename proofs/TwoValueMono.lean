module

public import TwoValuePrune

/-!
# `TwoValueMono`: Monotonicity of `P(2, n)` (`P(2, n) ≤ P(2, n + 1)`) and Base `P(2, 2) ≥ 1`

Pure core Lean 4.35 (zero Mathlib, zero custom axioms).
-/

@[expose] public section

namespace TwoValue

private def pruneMinAux {n : Nat} (pi piInv : Fin n → Fin n) : Net n → Fin n →
    Net n × (Fin n → Fin n) × (Fin n → Fin n)
  | [], _ => ([], pi, piInv)
  | c :: cs, z =>
    let c' := c.permute pi
    if c'.lo = z ∨ c'.hi = z then
      if c'.hi = z then
        let sw := swapFin c'.lo c'.hi
        pruneMinAux (fun w => sw (pi w)) (fun w => piInv (sw w)) cs z
      else pruneMinAux pi piInv cs z
    else
      let (pnet, pi', piInv') := pruneMinAux pi piInv cs z
      (c' :: pnet, pi', piInv')

private theorem pruneMinAux_spec {n : Nat} (net : Net n) (hneq : ∀ c ∈ net, c.lo ≠ c.hi) :
    ∀ (pi piInv : Fin n → Fin n)
      (_ : ∀ w, piInv (pi w) = w) (_ : ∀ w, pi (piInv w) = w) (z : Fin n),
      let res := pruneMinAux pi piInv net z
      (∀ d ∈ res.1, d.lo ≠ d.hi ∧ d.lo ≠ z ∧ d.hi ≠ z) ∧
      ((∀ w, res.2.2 (res.2.1 w) = w) ∧ (∀ w, res.2.1 (res.2.2 w) = w)) ∧
      (∀ u : Fin n → Nat, u z = 0 → (∀ w, w ≠ z → 1 ≤ u w) →
        (∀ w, res.2.1 w ≠ z → applyNetNat res.1 u (res.2.1 w) = applyNetNat net (permVecNat pi u) w) ∧
        (∀ w, res.2.1 w = z → applyNetNat net (permVecNat pi u) w = 0) ∧
        touchedCount res.1 (fun w => u w - 1) ≤ touchedCount net (permVecNat pi (fun w => u w - 1))) := by
  induction net with
  | nil =>
    intro pi piInv h1 h2 z
    dsimp only [pruneMinAux]
    refine ⟨(fun _ h => nomatch h), ⟨h1, h2⟩, fun u hz _ => ?_⟩
    exact ⟨fun _ _ => rfl, fun w hw => by simp [applyNetNat, permVecNat, hw, hz], Nat.le_refl 0⟩
  | cons c cs ih =>
    intro pi piInv h1 h2 z
    have hpi : ∀ x y, pi x = pi y → x = y := fun x y h => by simpa [h1] using congrArg piInv h
    have hcneq : c.lo ≠ c.hi := hneq c (List.mem_cons_self ..)
    have hcsneq : ∀ d ∈ cs, d.lo ≠ d.hi := fun d hd => hneq d (List.mem_cons_of_mem c hd)
    have hc'neq : (c.permute pi).lo ≠ (c.permute pi).hi := fun h => hcneq (hpi _ _ h)
    simp only [pruneMinAux, applyNetNat, touchedCount]
    split
    · rename_i hit; split
      · rename_i hhi
        have ⟨honly, hbi, hrun⟩ := ih hcsneq
          (fun w => swapFin (c.permute pi).lo (c.permute pi).hi (pi w))
          (fun w => piInv (swapFin (c.permute pi).lo (c.permute pi).hi w))
          (fun w => by simp [swapFin_involutive, h1]) (fun w => by simp [h2, swapFin_involutive]) z
        refine ⟨honly, hbi, fun u hz hpos => ?_⟩
        have h1lo : 1 ≤ u (c.permute pi).lo := hpos _ (hhi ▸ hc'neq)
        have hstepu : c.applyNat (permVecNat pi u) =
            permVecNat (fun w => swapFin (c.permute pi).lo (c.permute pi).hi (pi w)) u :=
          ce_applyNat_permVecNat_swap hpi c u (by rw [hhi, hz]; omega)
        have hstepm : c.applyNat (permVecNat pi (fun w => u w - 1)) =
            permVecNat (fun w => swapFin (c.permute pi).lo (c.permute pi).hi (pi w)) (fun w => u w - 1) := by
          rw [ce_applyNat_permVecNat hpi c (fun w => u w - 1), ce_applyNat_eq_ite_swap]
          by_cases hgt : u (c.permute pi).hi - 1 < u (c.permute pi).lo - 1
          · simp [hgt]; rfl
          · have h0 : u (c.permute pi).lo - 1 = 0 ∧ u (c.permute pi).hi - 1 = 0 := by rw [hhi, hz] at hgt ⊢; omega
            simp only [hgt, ↓reduceIte]; funext w; unfold permVecNat swapFin; grind
        have ⟨ha, hb, hc⟩ := hrun u hz hpos
        exact ⟨fun w hw => by rw [hstepu]; exact ha w hw, fun w hw => by rw [hstepu]; exact hb w hw,
               by rw [hstepm]; omega⟩
      · rename_i hnhi
        have hlo : (c.permute pi).lo = z := hit.resolve_right hnhi
        have ⟨honly, hbi, hrun⟩ := ih hcsneq pi piInv h1 h2 z
        refine ⟨honly, hbi, fun u hz hpos => ?_⟩
        have hstepu : c.applyNat (permVecNat pi u) = permVecNat pi u := by
          rw [ce_applyNat_permVecNat hpi c u, ce_applyNat_eq_ite_swap]; simp [hlo, hz]
        have hstepm : c.applyNat (permVecNat pi (fun w => u w - 1)) = permVecNat pi (fun w => u w - 1) := by
          rw [ce_applyNat_permVecNat hpi c _, ce_applyNat_eq_ite_swap]; simp [hlo, hz]
        have ⟨ha, hb, hc⟩ := hrun u hz hpos
        exact ⟨fun w hw => by rw [hstepu]; exact ha w hw, fun w hw => by rw [hstepu]; exact hb w hw,
               by rw [hstepm]; omega⟩
    · rename_i hmiss
      have hlo : (c.permute pi).lo ≠ z := fun h => hmiss (Or.inl h)
      have hhi : (c.permute pi).hi ≠ z := fun h => hmiss (Or.inr h)
      have ⟨honly, hbi, hrun⟩ := ih hcsneq pi piInv h1 h2 z
      refine ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ ⟨hc'neq, hlo, hhi⟩) (honly d), hbi, fun u hz hpos => ?_⟩
      have hu'z : (c.permute pi).applyNat u z = 0 := by unfold CE.applyNat; simp [Ne.symm hlo, Ne.symm hhi, hz]
      have hu'pos : ∀ w, w ≠ z → 1 ≤ (c.permute pi).applyNat u w := fun w hw => by
        have := hpos (c.permute pi).lo hlo; have := hpos (c.permute pi).hi hhi; have := hpos w hw
        unfold CE.applyNat; grind
      have ⟨ha, hb, hc⟩ := hrun ((c.permute pi).applyNat u) hu'z hu'pos
      have hsub : (c.permute pi).applyNat (fun w => u w - 1) = fun w => (c.permute pi).applyNat u w - 1 := by
        funext w; unfold CE.applyNat; grind
      have ht : (c.permute pi).touched (fun w => u w - 1) = c.touched (permVecNat pi (fun w => u w - 1)) := rfl
      refine ⟨fun w hw => by rw [ce_applyNat_permVecNat hpi c u]; exact ha w hw,
              fun w hw => by rw [ce_applyNat_permVecNat hpi c u]; exact hb w hw, ?_⟩
      rw [ce_applyNat_permVecNat hpi c (fun w => u w - 1), ← ht, touchedCount, hsub]
      omega

/-- Deleting the trajectory of a fixed minimum input gives `P(2, n) ≤ P(2, n + 1)` for `n ≥ 2`. -/
theorem p2AtLeast_succ {n B : Nat} (hn : 2 ≤ n) (hP : P2AtLeast n B) : P2AtLeast (n + 1) B := by
  intro net o1 o2 hneq ho12 htop
  let z : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hspec := pruneMinAux_spec net hneq id id (fun _ => rfl) (fun _ => rfl) z
  let res := pruneMinAux id id net z
  have honly : ∀ d ∈ res.1, d.lo ≠ d.hi ∧ d.lo ≠ z ∧ d.hi ≠ z := hspec.1
  have h1 : ∀ w, res.2.2 (res.2.1 w) = w := hspec.2.1.1
  have hrun := hspec.2.2
  let emb : Fin n → Fin (n + 1) := fun k => ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have hemb : ∀ k, emb k ≠ z := fun k h => by have := congrArg Fin.val h; dsimp [emb, z] at this; omega
  let proj : (x : Fin (n + 1)) → x ≠ z → Fin n := fun x hx => ⟨x.val, by
    have : x.val ≠ n := fun h => hx (Fin.ext h); omega⟩
  have hpe : ∀ k, proj (emb k) (hemb k) = k := fun k => Fin.ext rfl
  have hep : ∀ x (hx : x ≠ z), emb (proj x hx) = x := fun x _ => Fin.ext rfl
  let net' : Net n := reindexNet proj res.1 (fun d hd => ⟨(honly d hd).2.1, (honly d hd).2.2⟩)
  have hneq' : ∀ d ∈ net', d.lo ≠ d.hi := by
    suffices ∀ (l : Net (n + 1)) (hl : ∀ d ∈ l, d.lo ≠ d.hi ∧ d.lo ≠ z ∧ d.hi ≠ z)
        d, d ∈ reindexNet proj l (fun e he => ⟨(hl e he).2.1, (hl e he).2.2⟩) → d.lo ≠ d.hi from
      this res.1 honly
    intro l; induction l with
    | nil => intro _ _ hd; cases hd
    | cons d ds ih =>
      intro hl e he
      rcases List.mem_cons.mp he with rfl | hmem
      · intro hproj; have := congrArg emb hproj
        have hdm := hl d (List.mem_cons_self ..)
        rw [hep d.lo hdm.2.1, hep d.hi hdm.2.2] at this; exact hdm.1 this
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem d hx)) e hmem
  have hmk : ∀ (x y : Fin n),
      let u : Fin (n + 1) → Nat := fun w => if w = z then 0 else probe2 (emb x) (emb y) w + 1
      u z = 0 ∧ (∀ w, w ≠ z → 1 ≤ u w) ∧ (fun w => u w - 1) = probe2 (emb x) (emb y) := fun x y =>
    ⟨by simp, fun w hw => by simp [hw], funext fun w => by
      by_cases hw : w = z
      · subst hw; unfold probe2; simp [Ne.symm (hemb x), Ne.symm (hemb y)]
      · simp [hw]⟩
  have hzero_out : res.2.1 o1 ≠ z ∧ res.2.1 o2 ≠ z := by
    let x0 : Fin n := ⟨0, by omega⟩; let y0 : Fin n := ⟨1, by omega⟩
    have hxy0 : x0 ≠ y0 := fun h => by have := congrArg Fin.val h; dsimp [x0, y0] at this; omega
    have ⟨hz, hpos, hsub⟩ := hmk x0 y0
    let u : Fin (n + 1) → Nat := fun w => if w = z then 0 else probe2 (emb x0) (emb y0) w + 1
    have hmap := applyNetNat_map (fun t => t - 1) (fun a b h => by omega) net u
    have htop0 := htop (emb x0) (emb y0) (fun h => hxy0 (by rw [← hpe x0, ← hpe y0]; simp [h]))
    have hb : ∀ w, res.2.1 w = z → applyNetNat net u w = 0 := (hrun u hz hpos).2.1
    rw [hsub] at hmap
    exact ⟨fun h => by have h0 := hb o1 h; have := congrFun hmap o1; rw [h0] at this; omega,
           fun h => by have h0 := hb o2 h; have := congrFun hmap o2; rw [h0] at this; omega⟩
  let o1' : Fin n := proj (res.2.1 o1) hzero_out.1
  let o2' : Fin n := proj (res.2.1 o2) hzero_out.2
  have ho12' : o1' ≠ o2' := fun h => ho12 (by
    have e := congrArg emb h; rw [hep _ hzero_out.1, hep _ hzero_out.2] at e; simpa [h1] using congrArg res.2.2 e)
  have htop' : Top2Correct net' o1' o2' := by
    intro x y hxy
    have ⟨hz, hpos, hsub⟩ := hmk x y
    let u : Fin (n + 1) → Nat := fun w => if w = z then 0 else probe2 (emb x) (emb y) w + 1
    have hmap := applyNetNat_map (fun t => t - 1) (fun a b h => by omega) net u
    have hmap' := applyNetNat_map (fun t => t - 1) (fun a b h => by omega) res.1 u
    have ha : ∀ w, res.2.1 w ≠ z → applyNetNat res.1 u (res.2.1 w) = applyNetNat net u w := (hrun u hz hpos).1
    have hre : ∀ k, applyNetNat res.1 (probe2 (emb x) (emb y)) (emb k) = applyNetNat net' (probe2 x y) k :=
      reindexNet_applyNat emb hemb proj hpe hep res.1 _ _ _ fun k => by
        unfold probe2; simp only [show (emb k = emb x) ↔ (k = x) from ⟨fun e => by rw [← hpe k, ← hpe x]; simp [e], congrArg emb⟩,
          show (emb k = emb y) ↔ (k = y) from ⟨fun e => by rw [← hpe k, ← hpe y]; simp [e], congrArg emb⟩]
    have htopxy := htop (emb x) (emb y) (fun h => hxy (by rw [← hpe x, ← hpe y]; simp [h]))
    rw [hsub] at hmap hmap'
    exact ⟨by rw [← hre o1', hep _ hzero_out.1, congrFun hmap' (res.2.1 o1), ha o1 hzero_out.1, ← congrFun hmap o1]; exact htopxy.1,
           by rw [← hre o2', hep _ hzero_out.2, congrFun hmap' (res.2.1 o2), ha o2 hzero_out.2, ← congrFun hmap o2]; exact htopxy.2⟩
  rcases hP net' o1' o2' hneq' ho12' htop' with ⟨x, y, hxy, hB⟩
  have ⟨hz, hpos, hsub⟩ := hmk x y
  let u : Fin (n + 1) → Nat := fun w => if w = z then 0 else probe2 (emb x) (emb y) w + 1
  have htc : touchedCount res.1 (fun w => u w - 1) ≤ touchedCount net (fun w => u w - 1) := (hrun u hz hpos).2.2
  rw [hsub] at htc
  have hre_tc : touchedCount net' (probe2 x y) = touchedCount res.1 (probe2 (emb x) (emb y)) :=
    reindexNet_touchedCount emb hemb proj hpe hep res.1 _ _ _ fun k => by
      unfold probe2; simp only [show (emb k = emb x) ↔ (k = x) from ⟨fun e => by rw [← hpe k, ← hpe x]; simp [e], congrArg emb⟩,
        show (emb k = emb y) ↔ (k = y) from ⟨fun e => by rw [← hpe k, ← hpe y]; simp [e], congrArg emb⟩]
  exact ⟨emb x, emb y, fun h => hxy (by rw [← hpe x, ← hpe y]; simp [h]), by omega⟩

theorem p2AtLeast_mono {n m B : Nat} (hn : 2 ≤ n) (hle : n ≤ m) (hP : P2AtLeast n B) :
    P2AtLeast m B := by
  induction hle with
  | refl => exact hP
  | step h ih => exact p2AtLeast_succ (Nat.le_trans hn h) ih

theorem p2AtLeast_two : P2AtLeast 2 1 := by
  intro net o1 o2 _ ho12 htop
  have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by decide
  have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by decide
  cases net with
  | nil =>
    have a := htop ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have b := htop ⟨1, by omega⟩ ⟨0, by omega⟩ h10
    simp only [applyNetNat, probe2] at a b; grind
  | cons c cs =>
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01, ?_⟩
    simp only [touchedCount]
    have ht : c.touched (probe2 ⟨0, by omega⟩ ⟨1, by omega⟩) = true := by
      unfold CE.touched probe2
      have hlo : c.lo = ⟨0, by omega⟩ ∨ c.lo = ⟨1, by omega⟩ := by omega
      rcases hlo with h | h <;> simp [h]
    rw [ht]; simp

end TwoValue
