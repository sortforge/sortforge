module

public import PeriodicMerge
public import YoungCornerSort

/-!
# Disjoint Periodic-Gate Closed Form, Inversion Helper, and Row-Stride Slice Commutation

Pure-core Lean 4.35 shared lemmas for `B2Pair`, `CornerLiftTransfer`, and `TerminalCapsFold`.
-/

@[expose] public section

namespace PGateDisjoint

open PeriodicMerge

theorem sub_mod_eq {g u s w : Nat} (hg : 0 < g) (hu : u < g)
    (hs : s ≤ w) (hm : w % g = (u + s) % g) : (w - s) % g = u := by
  have hmod : ((w - s) % g + s) % g = (u + s) % g := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hs, hm]
  have hlt1 := Nat.mod_lt (w - s) hg
  have h1 := (Nat.div_add_mod ((w - s) % g + s) g).symm
  have h2 := (Nat.div_add_mod (u + s) g).symm
  have hq : ((w - s) % g + s) / g = (u + s) / g := by
    by_cases hlt : ((w - s) % g + s) / g < (u + s) / g
    · have := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this; omega
    · by_cases hgt : (u + s) / g < ((w - s) % g + s) / g
      · have := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at this; omega
      · omega
  rw [hq] at h1; omega

theorem applyPGate_disjoint (g R : Nat) (hg : 0 < g) (gt : PGate) (hgt : gt.WellFormed g)
    (hdisj : gt.u ≠ (gt.u + gt.s) % g) (v : Nat → Bool) :
    ∀ w, applyPGate g R gt v w =
      if w % g = gt.u ∧ w + gt.s < g * R then v w && v (w + gt.s)
      else if w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ w < g * R then v (w - gt.s) || v w
      else v w := by
  have hrec : ∀ m (u : Nat → Bool) (w : Nat),
      PeriodicMerge.applyCEs ((List.range m).map fun k => (gt.u + k * g, gt.u + k * g + gt.s)) u w =
        if w % g = gt.u ∧ w / g < m then u w && u (w + gt.s)
        else if w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < m then u (w - gt.s) || u w
        else u w := by
    intro m; induction m with
    | zero => intro u w; simp [PeriodicMerge.applyCEs]
    | succ k ih =>
      intro u w
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, PeriodicMerge.applyCEs_append]
      change PeriodicMerge.applyCE (gt.u + k * g) (gt.u + k * g + gt.s) _ w = _
      have ha_dm : (gt.u + k * g) / g = k ∧ (gt.u + k * g) % g = gt.u := by
        rw [Nat.add_comm]; exact div_mod_mul_add hg hgt.1
      have hb_m : (gt.u + k * g + gt.s) % g = (gt.u + gt.s) % g := by
        rw [show gt.u + k * g + gt.s = gt.u + gt.s + k * g by omega, Nat.add_mul_mod_self_right]
      have hva : PeriodicMerge.applyCEs ((List.range k).map fun j => (gt.u + j * g, gt.u + j * g + gt.s)) u
          (gt.u + k * g) = u (gt.u + k * g) := by rw [ih]; simp [ha_dm.1, ha_dm.2, hdisj]
      have hvb : PeriodicMerge.applyCEs ((List.range k).map fun j => (gt.u + j * g, gt.u + j * g + gt.s)) u
          (gt.u + k * g + gt.s) = u (gt.u + k * g + gt.s) := by
        rw [ih]; simp [hb_m, hdisj.symm, Nat.add_sub_cancel, ha_dm.1]
      unfold PeriodicMerge.applyCE
      by_cases hwa : w = gt.u + k * g
      · subst hwa; simp [hva, hvb, ha_dm.1, ha_dm.2]
      · by_cases hwb : w = gt.u + k * g + gt.s
        · subst hwb; have hgt2 := hgt.2
          simp only [show ¬ (gt.u + k * g + gt.s = gt.u + k * g) by omega, ↓reduceIte,
            hva, hvb, hb_m, hdisj.symm, false_and, Nat.add_sub_cancel, ha_dm.1, Nat.le_add_left,
            Nat.lt_succ_self, and_self]
        · simp only [hwa, hwb, ↓reduceIte]; rw [ih]
          have h1 : (w % g = gt.u ∧ w / g < k) ↔ (w % g = gt.u ∧ w / g < k + 1) :=
            ⟨fun ⟨hm, hl⟩ => ⟨hm, by omega⟩, fun ⟨hm, hl⟩ => ⟨hm, by
              by_cases he : w / g = k
              · exfalso; apply hwa; have := Nat.div_add_mod w g; rw [he, hm, Nat.mul_comm] at this; omega
              · omega⟩⟩
          have h2 : (w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < k) ↔
              (w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < k + 1) :=
            ⟨fun ⟨hm, hs, hl⟩ => ⟨hm, hs, by omega⟩, fun ⟨hm, hs, hl⟩ => ⟨hm, hs, by
              by_cases he : (w - gt.s) / g = k
              · exfalso; apply hwb; have hsub := sub_mod_eq hg hgt.1 hs hm
                have := Nat.div_add_mod (w - gt.s) g; rw [he, hsub, Nat.mul_comm] at this; omega
              · omega⟩⟩
          by_cases hc1 : w % g = gt.u ∧ w / g < k
          · simp [hc1, h1.mp hc1]
          · simp only [hc1, ↓reduceIte, show ¬ (w % g = gt.u ∧ w / g < k + 1) from fun h => hc1 (h1.mpr h)]
            by_cases hc2 : w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < k
            · simp [hc2, h2.mp hc2]
            · simp [hc2, show ¬ (w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < k + 1) from
                fun h => hc2 (h2.mpr h)]
  intro w; unfold applyPGate; rw [instantiateOne_eq_map g R hg gt, hrec]
  have h1 : (w % g = gt.u ∧ w / g < R - gt.delta g) ↔ (w % g = gt.u ∧ w + gt.s < g * R) := by
    constructor <;> rintro ⟨hm, hl⟩ <;> refine ⟨hm, ?_⟩
    · have hdm := Nat.div_add_mod w g; rw [hm, Nat.mul_comm] at hdm
      have h0 : 0 ≤ w / g := Nat.zero_le _
      have hgl := (gate_lt_rows_iff g R (w / g) hg gt).mpr (by omega); omega
    · have hdm := Nat.div_add_mod w g; rw [hm, Nat.mul_comm] at hdm
      have h0 : 0 ≤ w / g := Nat.zero_le _
      have hgl := (gate_lt_rows_iff g R (w / g) hg gt).mp (by omega); omega
  have h2 : (w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < R - gt.delta g) ↔
      (w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ w < g * R) := by
    constructor <;> rintro ⟨hm, hs, hl⟩ <;> refine ⟨hm, hs, ?_⟩
    · have hsub := sub_mod_eq hg hgt.1 hs hm
      have hdm := Nat.div_add_mod (w - gt.s) g; rw [hsub, Nat.mul_comm] at hdm
      have h0 : 0 ≤ (w - gt.s) / g := Nat.zero_le _
      have hgl := (gate_lt_rows_iff g R ((w - gt.s) / g) hg gt).mpr (by omega); omega
    · have hsub := sub_mod_eq hg hgt.1 hs hm
      have hdm := Nat.div_add_mod (w - gt.s) g; rw [hsub, Nat.mul_comm] at hdm
      have h0 : 0 ≤ (w - gt.s) / g := Nat.zero_le _
      have hgl := (gate_lt_rows_iff g R ((w - gt.s) / g) hg gt).mp (by omega); omega
  by_cases hc1 : w % g = gt.u ∧ w / g < R - gt.delta g
  · simp [hc1, h1.mp hc1]
  · simp only [hc1, ↓reduceIte, show ¬ (w % g = gt.u ∧ w + gt.s < g * R) from fun h => hc1 (h1.mpr h)]
    by_cases hc2 : w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ (w - gt.s) / g < R - gt.delta g
    · simp [hc2, h2.mp hc2]
    · simp [hc2, show ¬ (w % g = (gt.u + gt.s) % g ∧ gt.s ≤ w ∧ w < g * R) from fun h => hc2 (h2.mpr h)]

theorem invert_disjoint_pgate (R : Nat) (gt : PGate) (hgt : gt.WellFormed 4)
    (hdisj : gt.u ≠ (gt.u + gt.s) % 4) (u : Nat → Bool) (f : Nat → Bool) (w : Nat) (hw : w < 4 * R)
    (hself : applyPGate 4 R gt u w = f w)
    (hleft : w % 4 = gt.u → w + gt.s < 4 * R → applyPGate 4 R gt u (w + gt.s) = f w)
    (hright : w % 4 = (gt.u + gt.s) % 4 → gt.s ≤ w → applyPGate 4 R gt u (w - gt.s) = f w) :
    u w = f w := by
  have h1 := applyPGate_disjoint 4 R (by omega) gt hgt hdisj u
  by_cases hc1 : w % 4 = gt.u ∧ w + gt.s < 4 * R
  · have ha := hself; rw [h1 w] at ha; simp only [hc1] at ha
    have hb := hleft hc1.1 hc1.2; rw [h1 (w + gt.s)] at hb
    have hm : (w + gt.s) % 4 = (gt.u + gt.s) % 4 := by
      have : (w % 4 + gt.s) % 4 = (gt.u + gt.s) % 4 := by rw [hc1.1]
      rwa [Nat.mod_add_mod] at this
    simp only [hm, hdisj.symm, false_and, ↓reduceIte, show gt.s ≤ w + gt.s by omega, hc1.2, and_self,
      Nat.add_sub_cancel] at hb
    cases hua : u w <;> cases hub : u (w + gt.s) <;> cases hfw : f w <;> simp_all
  · by_cases hc2 : w % 4 = (gt.u + gt.s) % 4 ∧ gt.s ≤ w
    · have ha := hright hc2.1 hc2.2; rw [h1 (w - gt.s)] at ha
      have hsub := sub_mod_eq (by omega) hgt.1 hc2.2 hc2.1
      simp only [hsub, show w - gt.s + gt.s = w by omega, hw, and_self, ↓reduceIte] at ha
      have hb := hself; rw [h1 w] at hb
      simp only [hc2.1, hc2.2, hw, and_self, ↓reduceIte] at hb
      cases hua : u (w - gt.s) <;> cases hub : u w <;> cases hfw : f w <;> simp_all
    · rw [h1 w] at hself
      simp only [hc1, show ¬ (w % 4 = (gt.u + gt.s) % 4 ∧ gt.s ≤ w ∧ w < 4 * R) from fun h => hc2 ⟨h.1, h.2.1⟩,
        ↓reduceIte] at hself
      exact hself

theorem sliceClass_applyPNet_lift' (g R d2 t : Nat) (hg : 0 < g) (hd2 : 0 < d2) (ht : t < d2)
    (net : List PGate) (hwf : ∀ gt ∈ net, gt.WellFormed g) (v : Nat → Bool) :
    sliceClass g d2 t (applyPNet g R (liftRowStride g d2 net) v) =
      applyPNet g (classRows R d2 t) net (sliceClass g d2 t v) := by
  induction net generalizing v with
  | nil => rfl
  | cons gt rest ih =>
    have hgt := hwf gt (List.mem_cons_self ..)
    have h1 : sliceClass g d2 t (applyPGate g R (liftRowStrideOne g d2 gt) v) =
        applyPGate g (classRows R d2 t) gt (sliceClass g d2 t v) := by
      unfold applyPGate
      have hadd := liftRowStrideOne_add g d2 hd2 gt hgt
      have hdel := liftRowStrideOne_delta g d2 hg hd2 gt hgt
      have ha_dm : ∀ k, ((liftRowStrideOne g d2 gt).u + k * g) / g = k ∧
          ((liftRowStrideOne g d2 gt).u + k * g) % g = gt.u := fun k => by
        change (gt.u + k * g) / g = k ∧ (gt.u + k * g) % g = gt.u; rw [Nat.add_comm]; exact div_mod_mul_add hg hgt.1
      have hb_dm : ∀ k, ((liftRowStrideOne g d2 gt).u + k * g + (liftRowStrideOne g d2 gt).s) / g = k + d2 * gt.delta g ∧
          ((liftRowStrideOne g d2 gt).u + k * g + (liftRowStrideOne g d2 gt).s) % g = (gt.u + gt.s) % g := fun k => by
        rw [show (liftRowStrideOne g d2 gt).u + k * g + (liftRowStrideOne g d2 gt).s =
            (k + d2 * gt.delta g) * g + (gt.u + gt.s) % g by
            have := Nat.add_mul k (d2 * gt.delta g) g; omega]
        exact div_mod_mul_add hg (Nat.mod_lt _ hg)
      change sliceClass g d2 t (PeriodicMerge.applyCEs (instantiateOne g R (liftRowStrideOne g d2 gt)) v) = _
      rw [instantiateOne_eq_map g R hg _, instantiateOne_eq_map g (classRows R d2 t) hg gt, hdel]
      have hsame : ∀ p ∈ (List.range (R - d2 * gt.delta g)).map
            (fun k => ((liftRowStrideOne g d2 gt).u + k * g, (liftRowStrideOne g d2 gt).u + k * g + (liftRowStrideOne g d2 gt).s)),
          (p.1 / g) % d2 = (p.2 / g) % d2 := by
        intro p hp; rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
        rw [(ha_dm k).1, (hb_dm k).1, Nat.add_comm, Nat.mul_add_mod]
      rw [sliceClass_applyCEs g d2 t hg hd2 ht _ hsame v]; congr 1; unfold filterClass
      have hsub : classRows (R - d2 * gt.delta g) d2 t = classRows R d2 t - gt.delta g :=
        nat_eq_of_lt_iff fun q => by
          rw [← classRows_iff (R - d2 * gt.delta g) d2 t q hd2 ht,
              show q < classRows R d2 t - gt.delta g ↔ q + gt.delta g < classRows R d2 t by omega,
              ← classRows_iff R d2 t (q + gt.delta g) hd2 ht, Nat.add_mul, Nat.mul_comm (gt.delta g) d2]; omega
      rw [List.filterMap_map, ← hsub, ← range_filterMap_mod (R - d2 * gt.delta g) d2 t hd2 ht,
          ← filterMap_some, List.filterMap_filterMap]
      refine filterMap_congr _ _ _ fun k _ => ?_
      by_cases hkt : k % d2 = t
      · have hpa : projClass g d2 ((liftRowStrideOne g d2 gt).u + k * g) = gt.u + (k / d2) * g := by
          unfold projClass; rw [(ha_dm k).1, (ha_dm k).2, Nat.add_comm]
        have hpb : projClass g d2 ((liftRowStrideOne g d2 gt).u + k * g + (liftRowStrideOne g d2 gt).s) = gt.u + (k / d2) * g + gt.s := by
          unfold projClass; rw [(hb_dm k).1, (hb_dm k).2, Nat.add_comm k _, Nat.mul_add_div hd2, Nat.add_mul]
          have := Nat.div_add_mod (gt.u + gt.s) g; unfold PGate.delta
          rw [Nat.mul_comm ((gt.u + gt.s) / g) g]; omega
        simp [Function.comp, hkt, (ha_dm k).1, hpa, hpb]
      · simp [Function.comp, hkt, (ha_dm k).1]
    have h2 := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (applyPGate g R (liftRowStrideOne g d2 gt) v)
    have hcons : ∀ g' R' gt' rest' u',
        applyPNet g' R' (gt' :: rest') u' = applyPNet g' R' rest' (applyPGate g' R' gt' u') := by
      intro g' R' gt' rest' u'; unfold applyPNet applyPGate instantiate
      rw [List.flatMap_cons, PeriodicMerge.applyCEs_append]
    change sliceClass g d2 t (applyPNet g R (liftRowStrideOne g d2 gt :: liftRowStride g d2 rest) v) = _
    rw [hcons, hcons, h2, h1]

theorem instantiate_valid_gates (g R : Nat) (net : List PGate) (hwf : ∀ gt ∈ net, gt.WellFormed g) :
    ∀ p ∈ instantiate g R net, p.1 < p.2 ∧ p.2 < g * R := by
  intro p hp
  unfold instantiate at hp; rcases List.mem_flatMap.mp hp with ⟨gt, hgt, hmem⟩
  unfold instantiateOne at hmem; rcases List.mem_filterMap.mp hmem with ⟨k, _, hsome⟩
  have hwf_gt := hwf gt hgt; dsimp only at hsome
  split at hsome
  · next hlt => have heq := Option.some.inj hsome; rw [← heq]; exact ⟨by have := hwf_gt.2; omega, hlt⟩
  · cases hsome

theorem applyPNet_congr (g R : Nat) (net : List PGate) (hwf : ∀ gt ∈ net, gt.WellFormed g)
    (u1 u2 : Nat → Bool) (heq : ∀ w, w < g * R → u1 w = u2 w) :
    ∀ w, w < g * R → applyPNet g R net u1 w = applyPNet g R net u2 w :=
  PeriodicMerge.applyCEs_congr (g * R) (instantiate g R net) u1 u2
    (fun p hp => ⟨Nat.lt_trans (instantiate_valid_gates g R net hwf p hp).1
                  (instantiate_valid_gates g R net hwf p hp).2,
                  (instantiate_valid_gates g R net hwf p hp).2⟩) heq

end PGateDisjoint
