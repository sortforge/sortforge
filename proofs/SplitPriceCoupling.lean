module

public import SplitPriceProb

/-!
# `SplitPriceCoupling`: Seed Laws on `Fin 1000` and the 1999-Atom Discrete Quantile Coupling

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Defines `unifLaw`, `tiltLaw t`, `pinLaw`, thresholds `thresh a`, seed reversal `revSeed`,
and the explicit 1999-atom monotone discrete quantile coupling `(qU, qX)` on `Fin 1999`.
-/

@[expose] public section

namespace SplitPriceCoupling

open SplinePotential ButterflyBarrierLB SplitPriceProb

def thresh (a : Nat) (x : Fin 1000) : Bool := decide (1000 - a ≤ x.val)
def revSeed (x : Fin 1000) : Fin 1000 := ⟨999 - x.val, by omega⟩

theorem thresh_mono (a : Nat) {x y : Fin 1000} (hxy : x ≤ y) :
    indBool (thresh a x) ≤ indBool (thresh a y) := by
  simp only [thresh, indBool]
  by_cases hx : 1000 - a ≤ x.val
  · have hy : 1000 - a ≤ y.val := Nat.le_trans hx hxy
    simp [hx, hy]
  · by_cases hy : 1000 - a ≤ y.val <;> simp [hx, hy] <;> grind

theorem thresh_le_mono {a b : Nat} (hab : a ≤ b) (x : Fin 1000) :
    thresh a x = true → thresh b x = true := by
  simp only [thresh, decide_eq_true_eq]; omega

theorem revSeed_invol (x : Fin 1000) : revSeed (revSeed x) = x :=
  Fin.ext (by simp only [revSeed]; omega)

theorem thresh_rev {a : Nat} (ha : a ≤ 1000) (x : Fin 1000) :
    !(thresh a (revSeed x)) = thresh (1000 - a) x := by
  simp only [thresh, revSeed]
  by_cases h : 1000 - (1000 - a) ≤ x.val
  · simp [h, show ¬(1000 - a ≤ 999 - x.val) by omega]
  · simp [h, show 1000 - a ≤ 999 - x.val by omega]

/-! ### Part 1: Finite-Prefix Sum Helpers -/

def sumPrefix (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumPrefix f k + f k

theorem sumListRat_append {α : Type} (f : α → Rat) (l1 l2 : List α) :
    sumListRat f (l1 ++ l2) = sumListRat f l1 + sumListRat f l2 := by
  induction l1 with | nil => simp [sumListRat]; grind | cons a as ih => simp only [List.cons_append, sumListRat, ih]; grind
theorem sumFinRat_eq_sumPrefix {n : Nat} (f : Fin n → Rat) :
    sumFinRat f = sumPrefix (fun k => if h : k < n then f ⟨k, h⟩ else 0) n := by
  suffices ∀ m, m ≤ n → sumListRat f ((List.finRange n).take m) =
      sumPrefix (fun k => if h : k < n then f ⟨k, h⟩ else 0) m by
    have h := this n (Nat.le_refl n)
    rwa [List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))] at h
  intro m hm; induction m with
  | zero => simp [sumListRat, sumPrefix]
  | succ k ih =>
    have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (show k < n by omega))]; simp [List.getElem_finRange]
    rw [htake, sumListRat_append, ih (by omega), sumPrefix]; simp only [sumListRat, show k < n by omega, ↓reduceDIte]; grind
theorem sumPrefix_congr (f g : Nat → Rat) (n : Nat) (h : ∀ k, k < n → f k = g k) :
    sumPrefix f n = sumPrefix g n := by
  induction n with | zero => rfl | succ k ih => simp only [sumPrefix, ih (fun j hj => h j (by omega)), h k (by omega)]
theorem sumPrefix_add (f g : Nat → Rat) (n : Nat) :
    sumPrefix (fun k => f k + g k) n = sumPrefix f n + sumPrefix g n := by
  induction n with | zero => simp [sumPrefix]; grind | succ k ih => simp only [sumPrefix, ih]; grind
theorem sumPrefix_const (c : Rat) (n : Nat) : sumPrefix (fun _ => c) n = (n : Rat) * c := by
  induction n with | zero => simp [sumPrefix] | succ k ih => simp only [sumPrefix, ih, Rat.natCast_add]; grind

theorem sumPrefix_indicator (n k0 : Nat) (c : Rat) (hk : k0 < n) :
    sumPrefix (fun k => if k = k0 then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumPrefix]
    by_cases heq : m = k0
    · subst heq; simp only [↓reduceIte]
      have hz : sumPrefix (fun k => if k = m then c else 0) m = 0 := by
        rw [sumPrefix_congr _ (fun _ => 0) m (fun j hj => by simp [show j ≠ m by omega]), sumPrefix_const]; grind
      rw [hz]; grind
    · simp only [heq, ↓reduceIte, ih (by omega)]; grind

theorem sumPrefix_ge (n a : Nat) (ha : a ≤ n) :
    sumPrefix (fun k => if n - a ≤ k then (1 : Rat) else 0) n = (a : Rat) := by
  suffices ∀ m, m ≤ n → sumPrefix (fun k => if n - a ≤ k then (1 : Rat) else 0) m =
      if m ≤ n - a then 0 else ((m - (n - a) : Nat) : Rat) by
    have h := this n (Nat.le_refl n)
    by_cases ha0 : a = 0
    · subst ha0; simp at h ⊢; exact h
    · simp only [show ¬(n ≤ n - a) by omega, ↓reduceIte] at h; rwa [show n - (n - a) = a by omega] at h
  intro m hm; induction m with
  | zero => simp [sumPrefix]
  | succ r ih =>
    simp only [sumPrefix, ih (by omega)]
    by_cases h1 : n - a ≤ r
    · by_cases h3 : r ≤ n - a
      · simp only [h1, show ¬(r + 1 ≤ n - a) by omega, h3, ↓reduceIte, show r + 1 - (n - a) = 1 by omega]; grind
      · simp only [h1, show ¬(r + 1 ≤ n - a) by omega, h3, ↓reduceIte, show r + 1 - (n - a) = (r - (n - a)) + 1 by omega, Rat.natCast_add]; grind
    · simp only [h1, show r + 1 ≤ n - a by omega, show r ≤ n - a by omega, ↓reduceIte]; grind

theorem sumPrefix_rev (f : Nat → Rat) (n : Nat) :
    sumPrefix (fun k => f (n - 1 - k)) n = sumPrefix f n := by
  suffices ∀ m, m ≤ n → sumPrefix (fun k => f (n - 1 - k)) m + sumPrefix f (n - m) = sumPrefix f n by
    have h := this n (Nat.le_refl n); simp only [Nat.sub_self, sumPrefix] at h; grind
  intro m hm; induction m with
  | zero => simp only [sumPrefix, Nat.sub_zero]; grind
  | succ r ih =>
    have h1 := ih (by omega)
    rw [show n - r = (n - (r + 1)) + 1 by omega, sumPrefix] at h1
    simp only [sumPrefix, show n - 1 - r = n - (r + 1) by omega]; grind

/-! ### Part 2: Seed Laws on `Fin 1000` -/

def unifLaw : Fin 1000 → Rat := fun _ => 1 / 1000

def tiltLaw (t : Rat) : Fin 1000 → Rat :=
  fun x => if x.val = 0 then 1 / 1000 - t else if x.val = 999 then 1 / 1000 + t else 1 / 1000

def pinLaw : Fin 1000 → Rat := fun x => if x.val = 999 then 1 else 0

def seedLaw {S : Nat} (t : Rat) (pinned : Fin S → Bool) : Fin S → (Fin 1000 → Rat) :=
  fun i => if pinned i then pinLaw else tiltLaw t

theorem unifLaw_isProb : IsProb unifLaw := by
  refine ⟨fun _ => by unfold unifLaw; grind, ?_⟩
  unfold unifLaw; rw [sumFinRat_const]; grind

theorem tiltLaw_isProb {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) : IsProb (tiltLaw t) := by
  refine ⟨fun x => by unfold tiltLaw; split <;> (try split) <;> grind, ?_⟩
  rw [sumFinRat_eq_sumPrefix]
  have hfn : ∀ k, k < 1000 → (if h : k < 1000 then tiltLaw t ⟨k, h⟩ else 0) =
      (1 / 1000 : Rat) + ((if k = 999 then t else 0) + (if k = 0 then -t else 0)) := fun k hk => by
    simp only [hk, ↓reduceDIte, tiltLaw]
    by_cases h0 : k = 0
    · simp [h0]; grind
    · by_cases h9 : k = 999 <;> simp [h0, h9] <;> grind
  rw [sumPrefix_congr _ _ 1000 hfn, sumPrefix_add, sumPrefix_add, sumPrefix_const,
      sumPrefix_indicator 1000 999 t (by omega), sumPrefix_indicator 1000 0 (-t) (by omega)]; grind

theorem tiltLaw_zero : tiltLaw 0 = unifLaw := by
  funext x; unfold tiltLaw unifLaw; split <;> (try split) <;> grind

theorem tiltLaw_lb {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2000) (x : Fin 1000) :
    1 / 2000 ≤ tiltLaw t x := by
  unfold tiltLaw; split <;> (try split) <;> grind

theorem pinLaw_isProb : IsProb pinLaw := by
  refine ⟨fun x => by unfold pinLaw; split <;> decide, ?_⟩
  rw [sumFinRat_eq_sumPrefix]
  rw [sumPrefix_congr _ (fun k => if k = 999 then (1 : Rat) else 0) 1000 (fun k hk => by simp [hk, pinLaw])]
  exact sumPrefix_indicator 1000 999 1 (by omega)

theorem seedLaw_isProb {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) (i : Fin S) : IsProb (seedLaw t pinned i) := by
  unfold seedLaw; cases pinned i
  · exact tiltLaw_isProb ht0 ht1
  · exact pinLaw_isProb

theorem unifLaw_thresh {a : Nat} (ha : a ≤ 1000) :
    sumFinRat (fun x : Fin 1000 => unifLaw x * indBool (thresh a x)) = (a : Rat) / 1000 := by
  unfold unifLaw
  rw [sumFinRat_mul_left, sumFinRat_eq_sumPrefix]
  have hcongr : sumPrefix (fun k => if h : k < 1000 then indBool (thresh a ⟨k, h⟩) else 0) 1000 =
      sumPrefix (fun k => if 1000 - a ≤ k then (1 : Rat) else 0) 1000 :=
    sumPrefix_congr _ _ 1000 fun k hk => by
      simp only [hk, ↓reduceDIte, thresh, indBool]
      by_cases h : 1000 - a ≤ k <;> simp [h]
  rw [hcongr, sumPrefix_ge 1000 a ha]; grind

theorem unifLaw_rev (f : Fin 1000 → Rat) :
    sumFinRat (fun x : Fin 1000 => unifLaw x * f (revSeed x)) =
    sumFinRat (fun x : Fin 1000 => unifLaw x * f x) := by
  rw [sumFinRat_eq_sumPrefix, sumFinRat_eq_sumPrefix]
  let g : Nat → Rat := fun k => if h : k < 1000 then unifLaw ⟨k, h⟩ * f ⟨k, h⟩ else 0
  have h1 : sumPrefix (fun k => if h : k < 1000 then unifLaw ⟨k, h⟩ * f (revSeed ⟨k, h⟩) else 0) 1000 =
      sumPrefix (fun k => g (1000 - 1 - k)) 1000 :=
    sumPrefix_congr _ _ 1000 fun k hk => by
      have hk' : 1000 - 1 - k < 1000 := by omega
      simp only [hk, hk', ↓reduceDIte, g, revSeed, unifLaw]
  rw [h1, sumPrefix_rev]

/-! ### Part 3: 1999-Atom Discrete Quantile Coupling `(qU, qX)` -/

def qU (q : Fin 1999) : Fin 1000 := ⟨q.val / 2, by omega⟩
def qX (q : Fin 1999) : Fin 1000 := ⟨min 999 ((q.val + 1) / 2), by omega⟩

def qWeight (t : Rat) (q : Fin 1999) : Rat :=
  if q.val = 1998 then 1 / 1000 else if q.val % 2 = 0 then 1 / 1000 - t else t

def coupledLaw {S : Nat} (t : Rat) (pinned : Fin S → Bool) : Fin S → (Fin 1999 → Rat) :=
  fun i => if pinned i then (fun q => if q.val = 1998 then 1 else 0) else qWeight t

def projU {S : Nat} (ω : Fin S → Fin 1999) : Fin S → Fin 1000 := fun i => qU (ω i)
def projX {S : Nat} (ω : Fin S → Fin 1999) : Fin S → Fin 1000 := fun i => qX (ω i)

theorem qU_mono {q₁ q₂ : Fin 1999} (h : q₁ ≤ q₂) : qU q₁ ≤ qU q₂ := Nat.div_le_div_right h
theorem qX_mono {q₁ q₂ : Fin 1999} (h : q₁ ≤ q₂) : qX q₁ ≤ qX q₂ := by
  show min 999 ((q₁.val + 1) / 2) ≤ min 999 ((q₂.val + 1) / 2)
  have h1 : (q₁.val + 1) / 2 ≤ (q₂.val + 1) / 2 := Nat.div_le_div_right (Nat.add_le_add_right h 1); omega
private theorem sumPrefix_pairs (g : Nat → Rat) (m : Nat) :
    sumPrefix g (2 * m) = sumPrefix (fun j => g (2 * j) + g (2 * j + 1)) m := by
  induction m with | zero => rfl | succ k ih => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sumPrefix, sumPrefix, ih, sumPrefix]; grind

theorem qU_marginal (t : Rat) (f : Fin 1000 → Rat) :
    sumFinRat (fun q : Fin 1999 => qWeight t q * f (qU q)) =
    sumFinRat (fun x : Fin 1000 => unifLaw x * f x) := by
  rw [sumFinRat_eq_sumPrefix, sumFinRat_eq_sumPrefix]
  let g : Nat → Rat := fun k => if h : k < 1999 then qWeight t ⟨k, h⟩ * f (qU ⟨k, h⟩) else 0
  let h : Nat → Rat := fun k => if hk : k < 1000 then unifLaw ⟨k, hk⟩ * f ⟨k, hk⟩ else 0
  have hL : sumPrefix g 1999 = sumPrefix (fun j => g (2 * j) + g (2 * j + 1)) 999 + g 1998 := by
    change sumPrefix g (2 * 999 + 1) = _; rw [sumPrefix, sumPrefix_pairs]
  have hR : sumPrefix h 1000 = sumPrefix h 999 + h 999 := rfl
  rw [hL, hR]
  have hbody : sumPrefix (fun j => g (2 * j) + g (2 * j + 1)) 999 = sumPrefix h 999 := by
    apply sumPrefix_congr; intro j hj
    have hu1 : qU ⟨2 * j, by omega⟩ = ⟨j, by omega⟩ := Fin.ext (by simp [qU])
    have hu2 : qU ⟨2 * j + 1, by omega⟩ = ⟨j, by omega⟩ := Fin.ext (by simp [qU]; omega)
    simp only [g, h, show 2 * j < 1999 by omega, show 2 * j + 1 < 1999 by omega, show j < 1000 by omega,
               ↓reduceDIte, qWeight, show 2 * j ≠ 1998 by omega, show 2 * j + 1 ≠ 1998 by omega,
               show (2 * j) % 2 = 0 by omega, show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte, hu1, hu2, unifLaw]; grind
  have hlast : g 1998 = h 999 := by
    change qWeight t ⟨1998, by omega⟩ * f (qU ⟨1998, by omega⟩) = unifLaw ⟨999, by omega⟩ * f ⟨999, by omega⟩
    have hq : qU ⟨1998, by omega⟩ = ⟨999, by omega⟩ := Fin.ext (by decide)
    rw [hq]; simp [qWeight, unifLaw]
  rw [hbody, hlast]

theorem qX_marginal (t : Rat) (f : Fin 1000 → Rat) :
    sumFinRat (fun q : Fin 1999 => qWeight t q * f (qX q)) =
    sumFinRat (fun x : Fin 1000 => tiltLaw t x * f x) := by
  rw [sumFinRat_eq_sumPrefix, sumFinRat_eq_sumPrefix]
  let g : Nat → Rat := fun k => if h : k < 1999 then qWeight t ⟨k, h⟩ * f (qX ⟨k, h⟩) else 0
  let h : Nat → Rat := fun k => if hk : k < 1000 then tiltLaw t ⟨k, hk⟩ * f ⟨k, hk⟩ else 0
  have hshift : ∀ m, sumPrefix g (2 * m + 1) = g 0 + sumPrefix (fun j => g (2 * j + 1) + g (2 * j + 2)) m := by
    intro m; induction m with
    | zero => simp only [sumPrefix]; grind
    | succ k ih => rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, sumPrefix, sumPrefix, ih, sumPrefix]; grind
  have hshift2 : ∀ m, sumPrefix h (m + 1) = h 0 + sumPrefix (fun j => h (j + 1)) m := by
    intro m; induction m with
    | zero => simp only [sumPrefix]; grind
    | succ k ih => rw [sumPrefix, ih, sumPrefix]; grind
  change sumPrefix g (2 * 999 + 1) = sumPrefix h (999 + 1)
  rw [hshift 999, hshift2 999]
  have h0 : g 0 = h 0 := by
    simp only [g, h, show 0 < 1999 by omega, show 0 < 1000 by omega, ↓reduceDIte, qWeight, tiltLaw]
    rfl
  have hbody : sumPrefix (fun j => g (2 * j + 1) + g (2 * j + 2)) 999 = sumPrefix (fun j => h (j + 1)) 999 := by
    apply sumPrefix_congr; intro j hj
    have hx1 : qX ⟨2 * j + 1, by omega⟩ = ⟨j + 1, by omega⟩ := Fin.ext (by simp [qX]; omega)
    have hx2 : qX ⟨2 * j + 2, by omega⟩ = ⟨j + 1, by omega⟩ := Fin.ext (by simp [qX]; omega)
    simp only [g, h, show 2 * j + 1 < 1999 by omega, show 2 * j + 2 < 1999 by omega, show j + 1 < 1000 by omega,
               ↓reduceDIte, qWeight, show 2 * j + 1 ≠ 1998 by omega, show (2 * j + 1) % 2 ≠ 0 by omega,
               show (2 * j + 2) % 2 = 0 by omega, ↓reduceIte, hx1, hx2, tiltLaw]
    by_cases hlast : j = 998
    · subst hlast; simp; grind
    · simp [show 2 * j + 2 ≠ 1998 by omega, show j + 1 ≠ 999 by omega]; grind
  rw [h0, hbody]

theorem qWeight_isProb {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) : IsProb (qWeight t) := by
  refine ⟨fun q => by unfold qWeight; split <;> (try split) <;> grind, ?_⟩
  have h := qU_marginal t (fun _ => 1)
  simp only [Rat.mul_one] at h; rw [h, unifLaw_isProb.2]

theorem coupledLaw_isProb {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) (i : Fin S) : IsProb (coupledLaw t pinned i) := by
  unfold coupledLaw; cases pinned i
  · exact qWeight_isProb ht0 ht1
  · refine ⟨fun q => by by_cases h : q.val = 1998 <;> simp [h] <;> grind, ?_⟩
    rw [sumFinRat_eq_sumPrefix]
    rw [sumPrefix_congr _ (fun k => if k = 1998 then (1 : Rat) else 0) 1999 (fun k hk => by simp [hk])]
    exact sumPrefix_indicator 1999 1998 1 (by omega)

theorem qThresh_diff_le {t : Rat} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1 / 1000) {a : Nat} (ha : a ≤ 1000) :
    sumFinRat (fun q : Fin 1999 => qWeight t q * indBool (thresh a (qU q) != thresh a (qX q))) ≤ t := by
  rw [sumFinRat_eq_sumPrefix]
  by_cases ha0 : a = 0 ∨ a = 1000
  · have hz : ∀ k, k < 1999 →
        (if h : k < 1999 then qWeight t ⟨k, h⟩ * indBool (thresh a (qU ⟨k, h⟩) != thresh a (qX ⟨k, h⟩)) else 0) = 0 := by
      intro k hk; simp only [hk, ↓reduceDIte, thresh, qU, qX, indBool]
      rcases ha0 with rfl | rfl
      · have h1 : ¬(1000 - 0 ≤ k / 2) := by omega
        have h2 : ¬(1000 - 0 ≤ min 999 ((k + 1) / 2)) := by omega
        simp [h1, h2]
      · simp
    rw [sumPrefix_congr _ (fun _ => 0) 1999 hz, sumPrefix_const]; grind
  · let k0 : Nat := 2 * (1000 - a) - 1
    have hk0 : k0 < 1999 := by omega
    have hmatch : ∀ k, k < 1999 →
        (if h : k < 1999 then qWeight t ⟨k, h⟩ * indBool (thresh a (qU ⟨k, h⟩) != thresh a (qX ⟨k, h⟩)) else 0) =
        if k = k0 then t else 0 := by
      intro k hk; simp only [hk, ↓reduceDIte]
      by_cases heq : k = k0
      · subst heq
        have hb : (thresh a (qU ⟨k0, hk⟩) != thresh a (qX ⟨k0, hk⟩)) = true := by
          simp only [thresh, qU, qX, show ¬(1000 - a ≤ k0 / 2) by omega,
                     show 1000 - a ≤ min 999 ((k0 + 1) / 2) by omega, decide_false, decide_true]; rfl
        rw [hb]; simp [indBool, qWeight, show k0 ≠ 1998 by omega, show k0 % 2 ≠ 0 by omega]
      · have hb : (thresh a (qU ⟨k, hk⟩) != thresh a (qX ⟨k, hk⟩)) = false := by
          simp only [thresh, qU, qX]
          by_cases h1 : 1000 - a ≤ k / 2
          · simp [h1, show 1000 - a ≤ min 999 ((k + 1) / 2) by omega]
          · simp [h1, show ¬(1000 - a ≤ min 999 ((k + 1) / 2)) by omega]
        rw [hb]; simp [indBool, heq]
    rw [sumPrefix_congr _ _ 1999 hmatch, sumPrefix_indicator 1999 k0 t hk0]; grind

theorem expProd_projX {S : Nat} (t : Rat) (pinned : Fin S → Bool) (f : (Fin S → Fin 1000) → Rat) :
    expProd (coupledLaw t pinned) (fun ω => f (projX ω)) = expProd (seedLaw t pinned) f := by
  induction S with
  | zero => simp only [expProd]; congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [expProd]
    have htail : ∀ q : Fin 1999,
        expProd (tailFin (coupledLaw t pinned)) (fun y => f (projX (consFin q y))) =
        expProd (tailFin (seedLaw t pinned)) (fun y => f (consFin (qX q) y)) := fun q => by
      rw [expProd_congr _ _ (fun y => f (consFin (qX q) (projX y)))
            (fun y => by congr 1; funext i; simp only [projX, consFin]; split <;> rfl)]
      exact ih (tailFin pinned) (fun y => f (consFin (qX q) y))
    rw [sumFinRat_congr _ (fun q => coupledLaw t pinned ⟨0, Nat.succ_pos _⟩ q *
          expProd (tailFin (seedLaw t pinned)) (fun y => f (consFin (qX q) y))) (fun q => by rw [htail q])]
    by_cases hp0 : pinned ⟨0, Nat.succ_pos _⟩ = true
    · simp only [coupledLaw, seedLaw, hp0, ↓reduceIte]
      rw [sumFinRat_eq_sumPrefix, sumFinRat_eq_sumPrefix]
      let E := expProd (tailFin (seedLaw t pinned)) (fun y => f (consFin ⟨999, by omega⟩ y))
      have hL : sumPrefix (fun m => if h : m < 1999 then (if m = 1998 then (1 : Rat) else 0) *
            expProd (tailFin (seedLaw t pinned)) (fun y => f (consFin (qX ⟨m, h⟩) y)) else 0) 1999 =
          sumPrefix (fun m => if m = 1998 then E else 0) 1999 :=
        sumPrefix_congr _ _ 1999 fun m hm => by
          by_cases h1 : m = 1998
          · subst h1
            have hq : qX ⟨1998, hm⟩ = ⟨999, by omega⟩ := Fin.ext (by show min 999 ((1998 + 1) / 2) = 999; omega)
            simp only [hm, ↓reduceDIte, ↓reduceIte, hq, Rat.one_mul, E]
          · simp [hm, h1]
      have hR : sumPrefix (fun m => if h : m < 1000 then pinLaw ⟨m, h⟩ *
            expProd (tailFin (seedLaw t pinned)) (fun y => f (consFin ⟨m, h⟩ y)) else 0) 1000 =
          sumPrefix (fun m => if m = 999 then E else 0) 1000 :=
        sumPrefix_congr _ _ 1000 fun m hm => by
          by_cases h1 : m = 999
          · subst h1; simp only [hm, ↓reduceDIte, ↓reduceIte, pinLaw, Rat.one_mul, E]
          · simp [hm, h1, pinLaw]
      rw [hL, hR, sumPrefix_indicator 1999 1998 E (by omega), sumPrefix_indicator 1000 999 E (by omega)]
    · have hpF : pinned ⟨0, Nat.succ_pos _⟩ = false := by cases h : pinned ⟨0, Nat.succ_pos _⟩ <;> simp_all
      simp only [coupledLaw, seedLaw, hpF, Bool.false_eq_true, ↓reduceIte]
      exact qX_marginal t (fun x => expProd (tailFin (seedLaw t pinned)) (fun y => f (consFin x y)))

end SplitPriceCoupling
