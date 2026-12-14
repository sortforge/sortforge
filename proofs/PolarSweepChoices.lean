module

public import PolarSweepProdConc

/-!
# `PolarSweepChoices`: Without-Replacement Sequence Exposure (`allChoices`) & MGF Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves `allChoices_mgf_bound`: `k`-step bounded-difference `QReal` MGF inequality for
without-replacement choices `allChoices rem k` via transposition coupling.
-/

@[expose] public section

namespace PolarSweepChoices

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords PolarSweepConc PolarSweepProdConc

def swapBit {n : Nat} (y : Fin n → Bool) (u v : Fin n) : Fin n → Bool :=
  fun i => if i = u then y v else if i = v then y u else y i

private def swapFin {n : Nat} (u v x : Fin n) : Fin n :=
  if x = u then v else if x = v then u else x

private theorem swapFin_invol {n : Nat} (u v x : Fin n) : swapFin u v (swapFin u v x) = x := by
  unfold swapFin; by_cases h1 : x = u
  · subst h1; by_cases h2 : v = x <;> simp [h2]
  · by_cases h2 : x = v
    · subst h2; simp [show x ≠ u from h1]
    · simp [h1, h2]

def wordOfList {n : Nat} (s : List (Fin n)) : Fin n → Bool :=
  fun i => s.any (· == i)

def allChoices {n : Nat} (rem : List (Fin n)) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => rem.flatMap fun u => (allChoices (rem.erase u) k).map (u :: ·)

private theorem allChoices_length_pos {n : Nat} : ∀ (k : Nat) (rem : List (Fin n)),
    rem.Nodup → k ≤ rem.length → 0 < (allChoices rem k).length
  | 0, _, _, _ => by simp [allChoices]
  | k + 1, rem, hnd, hle => by
    cases rem with
    | nil => simp at hle
    | cons u us =>
      simp only [allChoices, List.flatMap_cons, List.length_append, List.length_map]
      have her : ((u :: us).erase u).length = (u :: us).length - 1 := List.length_erase_of_mem (a := u) (l := u :: us) (List.Mem.head us)
      have h1 := allChoices_length_pos k ((u :: us).erase u) (hnd.erase u) (by omega)
      omega

private theorem list_flatMap_const_len {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.Mem.head _), ih fun x hx => h x (List.Mem.tail _ hx)]; omega

private theorem allChoices_len_eq {n : Nat} : ∀ (k : Nat) (rem1 rem2 : List (Fin n)),
    rem1.Nodup → rem2.Nodup → rem1.length = rem2.length →
    (allChoices rem1 k).length = (allChoices rem2 k).length
  | 0, _, _, _, _, _ => rfl
  | k + 1, rem1, rem2, h1, h2, hlen => by
    cases rem1 with
    | nil => cases rem2 with | nil => rfl | cons _ _ => simp at hlen
    | cons u1 us1 =>
      cases rem2 with
      | nil => simp at hlen
      | cons u2 us2 =>
        let c := (allChoices ((u1 :: us1).erase u1) k).length
        have hlen1 : (allChoices (u1 :: us1) (k + 1)).length = (u1 :: us1).length * c :=
          list_flatMap_const_len _ _ c fun u hu => by
            rw [List.length_map]; exact allChoices_len_eq k _ _ (h1.erase u) (h1.erase u1)
              (by rw [List.length_erase_of_mem hu, List.length_erase_of_mem (a := u1) (l := u1 :: us1) (List.Mem.head _)])
        have hlen2 : (allChoices (u2 :: us2) (k + 1)).length = (u2 :: us2).length * c :=
          list_flatMap_const_len _ _ c fun u hu => by
            rw [List.length_map]; exact allChoices_len_eq k _ _ (h2.erase u) (h1.erase u1)
              (by rw [List.length_erase_of_mem hu, List.length_erase_of_mem (a := u1) (l := u1 :: us1) (List.Mem.head _), hlen])
        rw [hlen1, hlen2, hlen]

theorem allChoices_sum_nodup_congr {n : Nat} : ∀ (k : Nat) (rem1 rem2 : List (Fin n)),
    rem1.Nodup → rem2.Nodup → (∀ x, x ∈ rem1 ↔ x ∈ rem2) →
    ∀ (pre : List (Fin n)) (g : (Fin n → Bool) → Rat),
      sumListRat (fun s => g (wordOfList (pre ++ s))) (allChoices rem1 k) =
      sumListRat (fun s => g (wordOfList (pre ++ s))) (allChoices rem2 k)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, rem1, rem2, h1, h2, heq, pre, g => by
    have hstep : ∀ rem : List (Fin n),
        sumListRat (fun s => g (wordOfList (pre ++ s))) (allChoices rem (k + 1)) =
        sumListRat (fun u => sumListRat (fun s => g (wordOfList ((pre ++ [u]) ++ s))) (allChoices (rem.erase u) k)) rem := fun rem => by
      simp only [allChoices, sumListRat_flatMap]
      exact sumListRat_congr fun u _ => by rw [sumListRat_map]; exact sumListRat_congr fun s _ => by simp [List.append_assoc]
    rw [hstep rem1, hstep rem2, sumListRat_nodup_eq h1 h2 heq]
    refine sumListRat_congr fun u _ => allChoices_sum_nodup_congr k (rem1.erase u) (rem2.erase u) (h1.erase u) (h2.erase u)
      (fun x => by
        by_cases hxu : x = u
        · subst hxu; exact ⟨fun h => absurd h h1.not_mem_erase, fun h => absurd h h2.not_mem_erase⟩
        · rw [List.mem_erase_of_ne hxu, List.mem_erase_of_ne hxu]; exact heq x) (pre ++ [u]) g

private theorem allChoices_sum_map_invol {n : Nat} (φ : Fin n → Fin n) (hφ : ∀ x, φ (φ x) = x) :
    ∀ (k : Nat) (rem : List (Fin n)) (h : List (Fin n) → Rat), rem.Nodup →
      sumListRat (fun s => h (s.map φ)) (allChoices rem k) = sumListRat h (allChoices (rem.map φ) k)
  | 0, _, _, _ => rfl
  | k + 1, rem, h, hnd => by
    have hinj : ∀ x y, φ x = φ y → x = y := fun x y hxy => by have := congrArg φ hxy; rwa [hφ, hφ] at this
    have her : ∀ u, (rem.map φ).erase (φ u) = (rem.erase u).map φ := fun u => by
      clear hnd; induction rem with | nil => rfl | cons a as ih =>
        simp only [List.map_cons, List.erase_cons]
        by_cases hau : a = u
        · subst hau; simp
        · have hne : φ a ≠ φ u := fun e => hau (hinj a u e)
          simp [beq_eq_false_iff_ne.mpr hau, beq_eq_false_iff_ne.mpr hne, ih]
    simp only [allChoices, sumListRat_flatMap, sumListRat_map]
    refine sumListRat_congr fun u _ => ?_
    rw [her u]
    exact allChoices_sum_map_invol φ hφ k (rem.erase u) (fun s => h (φ u :: s)) (hnd.erase u)

private theorem allChoices_mem_subset {n : Nat} : ∀ (k : Nat) (rem : List (Fin n)) (s : List (Fin n)),
    s ∈ allChoices rem k → ∀ x ∈ s, x ∈ rem
  | 0, _, _, hs, _, hx => by simp [allChoices] at hs; subst hs; cases hx
  | k + 1, rem, s, hs, x, hx => by
    rw [allChoices, List.mem_flatMap] at hs; rcases hs with ⟨u, hu, hm⟩
    rw [List.mem_map] at hm; rcases hm with ⟨t, ht, rfl⟩
    cases hx with | head => exact hu | tail _ hxt => exact List.mem_of_mem_erase (allChoices_mem_subset k _ t ht x hxt)

theorem allChoices_mgf_bound {n : Nat} {δ : Rat} (hδ : 0 < δ) (f : (Fin n → Bool) → Nat)
    (hswap : ∀ (y : Fin n → Bool) (u v : Fin n), y u = true → y v = false →
      (f y : Rat) - (f (swapBit y u v) : Rat) ≤ 1) :
    ∀ (k : Nat) (rem pre : List (Fin n)), rem.Nodup → k ≤ rem.length → (∀ x ∈ rem, x ∉ pre) →
      ln (sumListRat (fun s => (1 + δ) ^ f (wordOfList (pre ++ s))) (allChoices rem k) / ((allChoices rem k).length : Rat)) ≤
        (sumListRat (fun s => (f (wordOfList (pre ++ s)) : Rat)) (allChoices rem k) / ((allChoices rem k).length : Rat)) • ln (1 + δ) +
        QReal.ofRat ((k : Rat) * mgfConst δ)
  | 0, _, pre, _, _, _ => by
    simp only [allChoices, sumListRat, List.length_cons, List.length_nil, Nat.zero_add,
      show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero, Rat.zero_mul]
    rw [show (1 + δ) ^ f (wordOfList (pre ++ [])) / (1 : Rat) = (1 + δ) ^ f (wordOfList (pre ++ [])) by grind,
        show (f (wordOfList (pre ++ [])) : Rat) / (1 : Rat) = (f (wordOfList (pre ++ [])) : Rat) by grind,
        ln_pow (by grind), show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]
    exact QReal.le_refl _
  | k + 1, rem, pre, hnd, hle, hdisj => by
    have hrem_pos : 0 < rem.length := by omega
    obtain ⟨u0, hu0⟩ : ∃ u0, u0 ∈ rem := by cases rem with | nil => simp at hrem_pos | cons a _ => exact ⟨a, List.Mem.head _⟩
    let c := (allChoices (rem.erase u0) k).length
    have hc_eq : ∀ u ∈ rem, (allChoices (rem.erase u) k).length = c := fun u hu =>
      allChoices_len_eq k _ _ (hnd.erase u) (hnd.erase u0) (by rw [List.length_erase_of_mem hu, List.length_erase_of_mem hu0])
    have hc_pos : 0 < c := allChoices_length_pos k (rem.erase u0) (hnd.erase u0) (by rw [List.length_erase_of_mem hu0]; omega)
    have htot_len : (allChoices rem (k + 1)).length = rem.length * c :=
      list_flatMap_const_len rem _ c fun u hu => by rw [List.length_map, hc_eq u hu]
    have havg : ∀ h : List (Fin n) → Rat,
        sumListRat h (allChoices rem (k + 1)) / ((allChoices rem (k + 1)).length : Rat) =
        sumListRat (fun u => sumListRat (fun s => h (u :: s)) (allChoices (rem.erase u) k) / ((allChoices (rem.erase u) k).length : Rat))
          rem / (rem.length : Rat) := fun h => by
      have hrp : (0 : Rat) < (rem.length : Rat) := rat_natCast_pos hrem_pos
      have hcp : (0 : Rat) < (c : Rat) := rat_natCast_pos hc_pos
      have hfm : sumListRat h (allChoices rem (k + 1)) =
          sumListRat (fun u => sumListRat h ((allChoices (rem.erase u) k).map (u :: ·))) rem := by
        change sumListRat h (rem.flatMap fun u => (allChoices (rem.erase u) k).map (u :: ·)) = _
        rw [sumListRat_flatMap]
      rw [hfm, htot_len, Rat.natCast_mul, ← rat_div_div (by grind) (by grind),
          show sumListRat (fun u => sumListRat h ((allChoices (rem.erase u) k).map (u :: ·))) rem / (rem.length : Rat) / (c : Rat) =
               sumListRat (fun u => sumListRat h ((allChoices (rem.erase u) k).map (u :: ·))) rem / (c : Rat) / (rem.length : Rat) by
                 rw [rat_div_div (by grind) (by grind), rat_div_div (by grind) (by grind), Rat.mul_comm]]
      congr 1; rw [Rat.div_def, Rat.mul_comm, ← sumListRat_smul]
      exact sumListRat_congr fun u hu => by rw [sumListRat_map, hc_eq u hu, Rat.div_def, Rat.mul_comm]
    rw [havg (fun s => (1 + δ) ^ f (wordOfList (pre ++ s))), havg (fun s => (f (wordOfList (pre ++ s)) : Rat))]
    have hstep := mgf_avg_step hrem_pos hδ
      (μ := fun u => sumListRat (fun s => (f (wordOfList (pre ++ u :: s)) : Rat)) (allChoices (rem.erase u) k) / ((allChoices (rem.erase u) k).length : Rat))
      (M := fun u => sumListRat (fun s => (1 + δ) ^ f (wordOfList (pre ++ u :: s))) (allChoices (rem.erase u) k) / ((allChoices (rem.erase u) k).length : Rat))
      (B := QReal.ofRat ((k : Rat) * mgfConst δ))
      (fun u hu => rat_div_pos (sumListRat_pos (hc_eq u hu ▸ hc_pos) fun _ _ => rat_pow_pos (by grind) _) (rat_natCast_pos (hc_eq u hu ▸ hc_pos)))
      (fun u hu v hv => by
        by_cases huv : u = v
        · subst huv; grind
        · rw [hc_eq u hu, hc_eq v hv, rat_div_sub_div]; refine (rat_div_le_iff (rat_natCast_pos hc_pos)).mpr ?_
          have hmap_nd : ((rem.erase u).map (swapFin u v)).Nodup := by
            have hinj : ∀ x y, swapFin u v x = swapFin u v y → x = y := fun x y e => by have := congrArg (swapFin u v) e; rwa [swapFin_invol, swapFin_invol] at this
            suffices ∀ l : List (Fin n), l.Nodup → (l.map (swapFin u v)).Nodup from this _ (hnd.erase u)
            intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ihl =>
              intro h'; rw [List.nodup_cons] at h'; rw [List.map_cons, List.nodup_cons]
              exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; rw [hinj b a hba] at hb; exact h'.1 hb, ihl h'.2⟩
          have hmap_mem : ∀ x, x ∈ (rem.erase u).map (swapFin u v) ↔ x ∈ rem.erase v := fun x => by
            rw [List.mem_map]; constructor
            · rintro ⟨y, hy, rfl⟩
              have hyne : y ≠ u := fun e => hnd.not_mem_erase (e ▸ hy); have hyr := List.mem_of_mem_erase hy
              by_cases hyv : y = v
              · subst hyv; simp only [swapFin, Ne.symm huv, ↓reduceIte]; exact (List.mem_erase_of_ne huv).mpr hu
              · simp only [swapFin, hyne, hyv, ↓reduceIte]; exact (List.mem_erase_of_ne hyv).mpr hyr
            · intro hx
              have hxne : x ≠ v := fun e => hnd.not_mem_erase (e ▸ hx); have hxr := List.mem_of_mem_erase hx
              refine ⟨swapFin u v x, ?_, swapFin_invol u v x⟩
              by_cases hxu : x = u
              · subst hxu; simp only [swapFin, ↓reduceIte]; exact (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
              · simp only [swapFin, hxu, hxne, ↓reduceIte]; exact (List.mem_erase_of_ne hxu).mpr hxr
          have hrew_v : sumListRat (fun s => (f (wordOfList (pre ++ v :: s)) : Rat)) (allChoices (rem.erase v) k) =
              sumListRat (fun s => (f (wordOfList (pre ++ v :: s.map (swapFin u v))) : Rat)) (allChoices (rem.erase u) k) := by
            have h1 := allChoices_sum_nodup_congr k ((rem.erase u).map (swapFin u v)) (rem.erase v) hmap_nd (hnd.erase v) hmap_mem (pre ++ [v]) (fun w => (f w : Rat))
            have h2 := allChoices_sum_map_invol (swapFin u v) (swapFin_invol u v) k (rem.erase u) (fun s => (f (wordOfList ((pre ++ [v]) ++ s)) : Rat)) (hnd.erase u)
            rw [← h2] at h1
            have hcon1 : sumListRat (fun s => (f (wordOfList (pre ++ v :: s)) : Rat)) (allChoices (rem.erase v) k) =
                sumListRat (fun s => (f (wordOfList ((pre ++ [v]) ++ s)) : Rat)) (allChoices (rem.erase v) k) := sumListRat_congr fun s _ => by simp [List.append_assoc]
            have hcon2 : sumListRat (fun s => (f (wordOfList (pre ++ v :: s.map (swapFin u v))) : Rat)) (allChoices (rem.erase u) k) =
                sumListRat (fun s => (f (wordOfList ((pre ++ [v]) ++ s.map (swapFin u v))) : Rat)) (allChoices (rem.erase u) k) := sumListRat_congr fun s _ => by simp [List.append_assoc]
            rw [hcon1, hcon2, h1]
          rw [hrew_v, ← hc_eq u hu]
          have hsum := sumListRat_mono (l := allChoices (rem.erase u) k)
            (f := fun s => (f (wordOfList (pre ++ u :: s)) : Rat)) (g := fun s => (f (wordOfList (pre ++ v :: s.map (swapFin u v))) : Rat) + 1)
            fun s hs => by
              have hu_ns : u ∉ s := fun hm => hnd.not_mem_erase (allChoices_mem_subset k _ s hs u hm)
              have hu_np := hdisj u hu; have hv_np := hdisj v hv
              by_cases hvs : v ∈ s
              · have heq_w : wordOfList (pre ++ u :: s) = wordOfList (pre ++ v :: s.map (swapFin u v)) := by
                  funext i; unfold wordOfList; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, beq_iff_eq, List.mem_append, List.mem_cons, List.mem_map]
                  constructor
                  · rintro ⟨x, (hp | rfl | hxs), rfl⟩
                    · exact ⟨x, Or.inl hp, rfl⟩
                    · exact ⟨x, Or.inr (Or.inr ⟨v, hvs, by simp [swapFin, Ne.symm huv]⟩), rfl⟩
                    · by_cases hxv : x = v; · subst hxv; exact ⟨x, Or.inr (Or.inl rfl), rfl⟩
                      · have hxu : x ≠ u := fun e => hu_ns (e ▸ hxs); exact ⟨x, Or.inr (Or.inr ⟨x, hxs, by simp [swapFin, hxu, hxv]⟩), rfl⟩
                  · rintro ⟨x, (hp | rfl | ⟨y, hys, rfl⟩), rfl⟩
                    · exact ⟨x, Or.inl hp, rfl⟩
                    · exact ⟨x, Or.inr (Or.inr hvs), rfl⟩
                    · by_cases hyv : y = v; · subst hyv; simp only [swapFin, Ne.symm huv, ↓reduceIte]; exact ⟨u, Or.inr (Or.inl rfl), rfl⟩
                      · have hyu : y ≠ u := fun e => hu_ns (e ▸ hys); simp only [swapFin, hyu, hyv, ↓reduceIte]; exact ⟨y, Or.inr (Or.inr hys), rfl⟩
                rw [heq_w]; grind
              · have hu1 : wordOfList (pre ++ u :: s) u = true := List.any_eq_true.mpr ⟨u, List.mem_append_right _ (List.Mem.head _), by simp⟩
                have hv0 : wordOfList (pre ++ u :: s) v = false := List.any_eq_false.mpr fun x hx => by
                  simp only [beq_iff_eq]; intro hxv; subst hxv
                  rcases List.mem_append.mp hx with hp | hcs; · exact hv_np hp
                  · cases hcs with | head => exact huv rfl | tail _ hs' => exact hvs hs'
                have hw_eq : wordOfList (pre ++ v :: s.map (swapFin u v)) = swapBit (wordOfList (pre ++ u :: s)) u v := by
                  funext i; unfold swapBit
                  by_cases hiu : i = u
                  · rw [hiu]; simp only [↓reduceIte, hv0]
                    exact List.any_eq_false.mpr fun x hx => by
                      simp only [beq_iff_eq]; intro hxu; rw [hxu] at hx
                      rcases List.mem_append.mp hx with hp | hcs; · exact hu_np hp
                      · cases hcs with | head => exact huv rfl | tail _ hm =>
                          rcases List.mem_map.mp hm with ⟨y, hys, hyu⟩; have hyne : y ≠ u := fun e => hu_ns (e ▸ hys)
                          by_cases hyv : y = v; · exact hvs (hyv ▸ hys)
                          · simp [swapFin, hyne, hyv] at hyu
                  · by_cases hiv : i = v
                    · rw [hiv]; simp only [Ne.symm huv, ↓reduceIte, hu1]; exact List.any_eq_true.mpr ⟨v, List.mem_append_right _ (List.Mem.head _), by simp⟩
                    · simp only [hiu, hiv, ↓reduceIte]; unfold wordOfList; rw [Bool.eq_iff_iff]
                      simp only [List.any_eq_true, beq_iff_eq, List.mem_append, List.mem_cons, List.mem_map]
                      constructor
                      · rintro ⟨x, (hp | rfl | ⟨y, hys, rfl⟩), rfl⟩
                        · exact ⟨x, Or.inl hp, rfl⟩
                        · exact absurd rfl hiv
                        · have hyu : y ≠ u := fun e => hu_ns (e ▸ hys); have hyv : y ≠ v := fun e => hvs (e ▸ hys)
                          simp only [swapFin, hyu, hyv, ↓reduceIte]; exact ⟨y, Or.inr (Or.inr hys), rfl⟩
                      · rintro ⟨x, (hp | rfl | hxs), rfl⟩
                        · exact ⟨x, Or.inl hp, rfl⟩
                        · exact absurd rfl hiu
                        · exact ⟨x, Or.inr (Or.inr ⟨x, hxs, by simp [swapFin, hiu, hiv]⟩), rfl⟩
                have := hswap (wordOfList (pre ++ u :: s)) u v hu1 hv0; rw [← hw_eq] at this; grind
          rw [sumListRat_add, sumListRat_const] at hsum; grind)
      (fun u hu => by
        have hcon1 : sumListRat (fun s => (1 + δ) ^ f (wordOfList (pre ++ u :: s))) (allChoices (rem.erase u) k) =
            sumListRat (fun s => (1 + δ) ^ f (wordOfList ((pre ++ [u]) ++ s))) (allChoices (rem.erase u) k) := sumListRat_congr fun s _ => by simp [List.append_assoc]
        have hcon2 : sumListRat (fun s => (f (wordOfList (pre ++ u :: s)) : Rat)) (allChoices (rem.erase u) k) =
            sumListRat (fun s => (f (wordOfList ((pre ++ [u]) ++ s)) : Rat)) (allChoices (rem.erase u) k) := sumListRat_congr fun s _ => by simp [List.append_assoc]
        rw [hcon1, hcon2]
        exact allChoices_mgf_bound hδ f hswap k (rem.erase u) (pre ++ [u]) (hnd.erase u)
          (by rw [List.length_erase_of_mem hu]; omega)
          fun x hx hmem => by
            rcases List.mem_append.mp hmem with hp | h1
            · exact hdisj x (List.mem_of_mem_erase hx) hp
            · rcases List.mem_singleton.mp h1 with rfl; exact hnd.not_mem_erase hx)
    refine QReal.le_trans hstep ?_
    rw [QReal.add_assoc, ← QReal.ofRat_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
        show (k : Rat) * mgfConst δ + mgfConst δ = ((k : Rat) + 1) * mgfConst δ by grind]
    exact QReal.le_refl _

end PolarSweepChoices

end
