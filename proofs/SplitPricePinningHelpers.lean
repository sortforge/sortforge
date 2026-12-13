module

public import SplitPriceCoupling
public import SplitPriceSpectral

/-!
# `SplitPricePinningHelpers`: Finite Pinning Helpers and Coordinate-Law Swaps

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides finite pin-mask maximization, pigeonhole telescoping, Bernoulli's inequality,
measure-scaling comparison, `expProd_swap_law`, and `diffCoord_abs_le` for Lemma 1.
-/

@[expose] public section

namespace SplitPricePinning

open SplinePotential ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceHyper SplitPriceSpectral

def countPins {S : Nat} (pinned : Fin S → Bool) : Nat :=
  (List.finRange S).foldr (fun i acc => (if pinned i then 1 else 0) + acc) 0

def setPin {S : Nat} (pinned : Fin S → Bool) (i : Fin S) (b : Bool) : Fin S → Bool :=
  fun j => if j = i then b else pinned j

def allPins : (S : Nat) → List (Fin S → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (allPins k).map (fun p i => if h : i.val = 0 then false else p ⟨i.val - 1, by omega⟩) ++
      (allPins k).map (fun p i => if h : i.val = 0 then true else p ⟨i.val - 1, by omega⟩)

theorem mem_allPins {S : Nat} (p : Fin S → Bool) : p ∈ allPins S := by
  induction S with
  | zero => simp only [allPins, List.mem_singleton]; funext i; exact Fin.elim0 i
  | succ k ih =>
    let p' : Fin k → Bool := fun j => p ⟨j.val + 1, by omega⟩
    have hm : p' ∈ allPins k := ih p'
    simp only [allPins, List.mem_append, List.mem_map]
    cases h0 : p ⟨0, Nat.succ_pos _⟩
    · left; refine ⟨p', hm, ?_⟩
      funext i; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]; rw [show i = ⟨0, Nat.succ_pos _⟩ from Fin.ext hi, h0]
      · simp only [hi, ↓reduceDIte, p']; congr 1; apply Fin.ext; show i.val - 1 + 1 = i.val; omega
    · right; refine ⟨p', hm, ?_⟩
      funext i; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]; rw [show i = ⟨0, Nat.succ_pos _⟩ from Fin.ext hi, h0]
      · simp only [hi, ↓reduceDIte, p']; congr 1; apply Fin.ext; show i.val - 1 + 1 = i.val; omega

theorem exists_max_pins {S : Nat} (φ : (Fin S → Bool) → Rat) :
    ∃ p : Fin S → Bool, ∀ q : Fin S → Bool, φ q ≤ φ p := by
  suffices ∀ l : List (Fin S → Bool), l ≠ [] → ∃ p ∈ l, ∀ q ∈ l, φ q ≤ φ p by
    have hne : allPins S ≠ [] := fun h => by have := mem_allPins (fun _ : Fin S => false); rw [h] at this; cases this
    rcases this (allPins S) hne with ⟨p, _, hp⟩
    exact ⟨p, fun q => hp q (mem_allPins q)⟩
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons a as ih =>
    intro _; cases as with
    | nil => exact ⟨a, List.mem_cons_self .., fun q hq => by rw [List.mem_singleton.mp hq]; grind⟩
    | cons b bs =>
      rcases ih (by simp) with ⟨p, hp, hmax⟩
      by_cases hle : φ a ≤ φ p
      · exact ⟨p, List.mem_cons_of_mem a hp, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'; exact hle; exact hmax q hq'⟩
      · exact ⟨a, List.mem_cons_self .., fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'; grind; have := hmax q hq'; grind⟩

theorem countPins_false {S : Nat} : countPins (fun _ : Fin S => false) = 0 := by
  unfold countPins
  suffices ∀ l : List (Fin S), l.foldr (fun _ acc => 0 + acc) 0 = 0 by simpa using this (List.finRange S)
  intro l; induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, Nat.zero_add, ih]

theorem countPins_set_true {S : Nat} (pinned : Fin S → Bool) (i : Fin S) (hi : pinned i = false) :
    countPins (setPin pinned i true) = countPins pinned + 1 := by
  unfold countPins
  suffices ∀ l : List (Fin S), l.Nodup → i ∈ l →
      l.foldr (fun j acc => (if setPin pinned i true j then 1 else 0) + acc) 0 =
      l.foldr (fun j acc => (if pinned j then 1 else 0) + acc) 0 + 1 from
    this (List.finRange S) (List.nodup_finRange S) (List.mem_finRange i)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons a as ih =>
    intro hnd hmem; rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    simp only [List.foldr_cons]
    by_cases hai : a = i
    · subst hai
      have hrest : as.foldr (fun j acc => (if setPin pinned a true j then 1 else 0) + acc) 0 =
          as.foldr (fun j acc => (if pinned j then 1 else 0) + acc) 0 := by
        suffices ∀ m : List (Fin S), (∀ j ∈ m, j ≠ a) →
            m.foldr (fun j acc => (if setPin pinned a true j then 1 else 0) + acc) 0 =
            m.foldr (fun j acc => (if pinned j then 1 else 0) + acc) 0 from this as (fun j hj h => ha (h ▸ hj))
        intro m; induction m with
        | nil => intro _; rfl
        | cons z zs ihm =>
          intro hz; rw [List.foldr_cons, List.foldr_cons, ihm (fun j hj => hz j (List.mem_cons_of_mem z hj))]
          simp [setPin, hz z (List.mem_cons_self ..)]
      rw [hrest]; simp [setPin, hi]; omega
    · have hmem' := (List.mem_cons.mp hmem).resolve_left (Ne.symm hai)
      rw [ih has hmem']; simp [setPin, hai]; omega

theorem pigeonhole_step (F : Nat → Rat) {L : Nat} (hL : 1 ≤ L) (hbd : F L - F 0 ≤ 1) :
    ∃ r : Nat, r < L ∧ F (r + 1) - F r ≤ 1 / (L : Rat) := by
  have hsum : ∀ n, sumPrefix (fun r => F (r + 1) - F r) n = F n - F 0 := fun n => by
    induction n with | zero => simp [sumPrefix]; grind | succ k ih => simp only [sumPrefix, ih]; grind
  by_cases hex : ∃ r, r < L ∧ F (r + 1) - F r ≤ 1 / (L : Rat)
  · exact hex
  · exfalso
    have hall : ∀ r, r < L → 1 / (L : Rat) < F (r + 1) - F r := fun r hr => by
      by_cases h : F (r + 1) - F r ≤ 1 / (L : Rat); exact absurd ⟨r, hr, h⟩ hex; grind
    have hgt : ∀ m, 1 ≤ m → m ≤ L → (m : Rat) * (1 / (L : Rat)) < sumPrefix (fun r => F (r + 1) - F r) m := by
      intro m hm hml; induction m with
      | zero => omega
      | succ k ih =>
        simp only [sumPrefix, Rat.natCast_add]; have hk := hall k (by omega)
        by_cases hk0 : k = 0
        · subst hk0; simp [sumPrefix] at hk ⊢; grind
        · have := ih (by omega) (by omega); grind
    have hfull := hgt L hL (Nat.le_refl L); rw [hsum L] at hfull
    have hLne : (L : Rat) ≠ 0 := by have : ((0 : Nat) : Rat) < (L : Rat) := Rat.natCast_lt_natCast.mpr (by omega); grind
    have h1 : (L : Rat) * (1 / (L : Rat)) = 1 := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel hLne
    grind

theorem bernoulli_ge {u : Rat} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : Nat) :
    1 - (n : Rat) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ, Rat.natCast_add]
    have h1 := rat_mul_nonneg (show 0 ≤ 1 - u by grind) (show 0 ≤ (1 - u) ^ k - (1 - (k : Rat) * u) by grind)
    have h2 := rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le k)) (rat_sq_nonneg u)
    grind

theorem expProd_scale_ge {M S : Nat} (μ₁ μ₂ : Fin S → (Fin M → Rat)) (c : Rat) (hc : 0 ≤ c)
    (hnn : ∀ i x, 0 ≤ μ₁ i x) (hle : ∀ i x, c * μ₁ i x ≤ μ₂ i x)
    (h : (Fin S → Fin M) → Rat) (hh : ∀ ω, 0 ≤ h ω) :
    c ^ S * expProd μ₁ h ≤ expProd μ₂ h := by
  have hcpow : ∀ n : Nat, 0 ≤ c ^ n := fun n => by
    induction n with | zero => rw [Rat.pow_zero]; decide | succ m ihm => rw [Rat.pow_succ]; exact rat_mul_nonneg ihm hc
  induction S with
  | zero => simp only [expProd, Rat.pow_zero]; grind
  | succ k ih =>
    simp only [expProd, Rat.pow_succ]; rw [← sumFinRat_mul_left]
    apply sumFinRat_mono; intro x
    have htail1 : ∀ j v, 0 ≤ tailFin μ₁ j v := fun j v => hnn ⟨j.val + 1, by omega⟩ v
    have htail2 : ∀ j v, c * tailFin μ₁ j v ≤ tailFin μ₂ j v := fun j v => hle ⟨j.val + 1, by omega⟩ v
    have hih := ih (tailFin μ₁) (tailFin μ₂) htail1 htail2 (fun y => h (consFin x y)) (fun y => hh (consFin x y))
    have hμ2_nn : 0 ≤ μ₂ ⟨0, Nat.succ_pos _⟩ x := by
      have := hle ⟨0, Nat.succ_pos _⟩ x; have := rat_mul_nonneg hc (hnn ⟨0, Nat.succ_pos _⟩ x); grind
    have hE1_nn : 0 ≤ expProd (tailFin μ₁) (fun y => h (consFin x y)) := expProd_nonneg _ htail1 _ (fun y => hh _)
    have h1 := rat_mul_nonneg hμ2_nn (show 0 ≤ expProd (tailFin μ₂) (fun y => h (consFin x y)) -
        c ^ k * expProd (tailFin μ₁) (fun y => h (consFin x y)) by grind)
    have h2 := rat_mul_nonneg (show 0 ≤ μ₂ ⟨0, Nat.succ_pos _⟩ x - c * μ₁ ⟨0, Nat.succ_pos _⟩ x by have := hle ⟨0, Nat.succ_pos _⟩ x; grind)
        (rat_mul_nonneg (hcpow k) hE1_nn)
    grind

theorem expProd_swap_law {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ j, IsProb (μ j))
    (i : Fin S) (q : Fin M → Rat) (f : (Fin S → Fin M) → Rat) :
    expProd (fun j => if j = i then q else μ j) f - expProd μ f =
    expProd μ (fun ω => sumFinRat (fun x => (q x - μ i x) * f (setCoord ω i x))) := by
  induction S with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0; subst hi
      have htl : tailFin (fun j => if j = ⟨0, Nat.succ_pos _⟩ then q else μ j) = tailFin μ := by
        funext j; simp only [tailFin]; simp
      have hRHS : expProd μ (fun ω => sumFinRat (fun x => (q x - μ ⟨0, Nat.succ_pos _⟩ x) * f (setCoord ω ⟨0, Nat.succ_pos _⟩ x))) =
          expProd (tailFin μ) (fun y => sumFinRat (fun x => (q x - μ ⟨0, Nat.succ_pos _⟩ x) * f (consFin x y))) := by
        rw [expProd_succ_swap μ hμ]; apply expProd_congr; intro y
        have hset : ∀ z x, setCoord (consFin z y) ⟨0, Nat.succ_pos _⟩ x = consFin x y := fun z x => by
          funext j; simp only [setCoord, consFin]
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj; simp [hj0]
          · simp [hj, show j ≠ 0 from fun h => hj (by rw [h]; rfl)]
        rw [sumFinRat_congr _ (fun z => μ ⟨0, Nat.succ_pos _⟩ z * sumFinRat (fun x => (q x - μ ⟨0, Nat.succ_pos _⟩ x) * f (consFin x y)))
              (fun z => by congr 1; apply sumFinRat_congr; intro x; rw [hset z x]),
            sumFinRat_mul_right, (hμ ⟨0, Nat.succ_pos _⟩).2]; grind
      rw [hRHS, expProd_sumFin (tailFin μ) htail]
      simp only [expProd, ↓reduceIte, htl, ← sumFinRat_sub]
      apply sumFinRat_congr; intro x; rw [expProd_mul_left]; grind
    · let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hi_val : (⟨i'.val + 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by simp [i']; omega)
      have h0ne : (⟨0, Nat.succ_pos _⟩ : Fin (k + 1)) ≠ i := fun h => hi0 (by rw [← h])
      have htl : tailFin (fun j => if j = i then q else μ j) = fun j => if j = i' then q else tailFin μ j := by
        funext j; simp only [tailFin]
        by_cases hj : j = i'
        · subst hj; simp [hi_val]
        · have hne : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) ≠ i := fun h => hj (Fin.ext (by have := congrArg Fin.val h; simp [i'] at this ⊢; omega))
          simp [hj, hne]
      simp only [expProd, h0ne, ↓reduceIte, htl, ← sumFinRat_sub]
      apply sumFinRat_congr; intro x
      have hsub : μ ⟨0, Nat.succ_pos _⟩ x * expProd (fun j => if j = i' then q else tailFin μ j) (fun y => f (consFin x y)) -
          μ ⟨0, Nat.succ_pos _⟩ x * expProd (tailFin μ) (fun y => f (consFin x y)) =
          μ ⟨0, Nat.succ_pos _⟩ x * (expProd (fun j => if j = i' then q else tailFin μ j) (fun y => f (consFin x y)) -
          expProd (tailFin μ) (fun y => f (consFin x y))) := by grind
      rw [hsub, ih (tailFin μ) htail i' (fun y => f (consFin x y))]
      congr 1; apply expProd_congr; intro y; apply sumFinRat_congr; intro v
      have hset : consFin x (setCoord y i' v) = setCoord (consFin x y) i v := by
        funext j; simp only [consFin, setCoord]
        by_cases hj0 : j.val = 0
        · simp [hj0, show j ≠ i from fun h => hi0 (by rw [← h]; exact hj0)]
        · simp only [hj0, ↓reduceDIte]
          by_cases hji : j = i
          · subst hji; simp [i']
          · have hne : (⟨j.val - 1, by omega⟩ : Fin k) ≠ i' := fun h => hji (Fin.ext (by have := congrArg Fin.val h; simp [i'] at this; omega))
            simp [hji, hne]
      rw [hset, show tailFin μ i' = μ i by simp only [tailFin, hi_val]]

def rangeCoord {S : Nat} (i : Fin S) (f : (Fin S → Fin 1000) → Rat) (ω : Fin S → Fin 1000) : Rat :=
  f (setCoord ω i ⟨999, by omega⟩) - f (setCoord ω i ⟨0, by omega⟩)

theorem rangeCoord_nonneg {S : Nat} {f : (Fin S → Fin 1000) → Rat} (hf : MonoFin f) (i : Fin S) (ω : Fin S → Fin 1000) :
    0 ≤ rangeCoord i f ω := by
  have hle : f (setCoord ω i ⟨0, by omega⟩) ≤ f (setCoord ω i ⟨999, by omega⟩) :=
    hf _ _ fun j => by
      unfold setCoord
      by_cases h : j = i
      · simp [h]
      · simp [h]
  unfold rangeCoord; grind

theorem diffCoord_abs_le {S : Nat} (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2000) (pinned : Fin S → Bool)
    (f : (Fin S → Fin 1000) → Rat) (hf_mono : MonoFin f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) (i : Fin S) :
    (∀ ω, (diffCoord (seedLaw t pinned) i f ω).abs ≤ 1) ∧
    expProd (seedLaw t pinned) (fun ω => (diffCoord (seedLaw t pinned) i f ω).abs) ≤
      if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f) := by
  have hprob : ∀ j, IsProb (seedLaw t pinned j) := seedLaw_isProb ht0 (by grind) pinned
  have hbounds : ∀ ω, 0 ≤ avgCoord (seedLaw t pinned) i f ω ∧ avgCoord (seedLaw t pinned) i f ω ≤ 1 := fun ω => by
    unfold avgCoord; constructor
    · exact sumFinRat_nonneg _ fun x => rat_mul_nonneg ((hprob i).1 x) (hf0 _)
    · have h := sumFinRat_mono (fun x => seedLaw t pinned i x * f (setCoord ω i x)) (fun x => seedLaw t pinned i x)
        (fun x => by
          have := rat_mul_nonneg ((hprob i).1 x) (show 0 ≤ 1 - f (setCoord ω i x) by have := hf1 (setCoord ω i x); grind)
          grind)
      rw [(hprob i).2] at h; exact h
  constructor
  · intro ω; unfold diffCoord Rat.abs; have h1 := hf0 ω; have h2 := hf1 ω; have h3 := hbounds ω; grind
  · by_cases hpi : pinned i = true
    · simp only [hpi, ↓reduceIte]
      have havg999 : ∀ ω, avgCoord (seedLaw t pinned) i f ω = f (setCoord ω i ⟨999, by omega⟩) := fun ω => by
        unfold avgCoord seedLaw; simp only [hpi, ↓reduceIte]; rw [sumFinRat_eq_sumPrefix]
        rw [sumPrefix_congr _ (fun k => if k = 999 then f (setCoord ω i ⟨999, by omega⟩) else 0) 1000
              (fun k hk => by
                by_cases h9 : k = 999
                · subst h9; simp [hk, pinLaw]
                · simp [hk, pinLaw, h9]),
            sumPrefix_indicator 1000 999 _ (by omega)]
      have hle : expProd (seedLaw t pinned) (fun ω => (diffCoord (seedLaw t pinned) i f ω).abs) ≤
          expProd (seedLaw t pinned) (fun ω => if ω i = ⟨999, by omega⟩ then (0 : Rat) else 1) := by
        apply expProd_mono _ (fun j => (hprob j).1); intro ω
        by_cases h9 : ω i = ⟨999, by omega⟩
        · have hset : setCoord ω i ⟨999, by omega⟩ = ω := by
            funext j; simp only [setCoord]
            by_cases hj : j = i
            · subst hj; simp [h9]
            · simp [hj]
          simp only [h9, ↓reduceIte, diffCoord, havg999, hset, Rat.sub_self, Rat.abs_zero]; grind
        · simp only [h9, ↓reduceIte]; unfold diffCoord Rat.abs; have := hf0 ω; have := hf1 ω; have := hbounds ω; grind
      rw [expProd_marginal_coord _ hprob i (fun x => if x = ⟨999, by omega⟩ then (0 : Rat) else 1)] at hle
      have hsum0 : sumFinRat (fun x : Fin 1000 => seedLaw t pinned i x * (if x = ⟨999, by omega⟩ then (0 : Rat) else 1)) = 0 := by
        rw [sumFinRat_congr _ (fun _ => 0) (fun x => by
          unfold seedLaw pinLaw; simp only [hpi, ↓reduceIte]
          by_cases h9 : x.val = 999
          · have : x = ⟨999, by omega⟩ := Fin.ext h9; simp [this]
          · simp [h9]), sumFinRat_const]; grind
      grind
    · simp only [hpi, Bool.false_eq_true, ↓reduceIte]
      have hle0 : ∀ (ω : Fin S → Fin 1000), ∀ j, setCoord ω i ⟨0, by omega⟩ j ≤ ω j := fun ω j => by
        unfold setCoord
        by_cases hj : j = i
        · simp [hj]
        · simp [hj]
      have hle9 : ∀ (ω : Fin S → Fin 1000), ∀ j, ω j ≤ setCoord ω i ⟨999, by omega⟩ j := fun ω j => by
        unfold setCoord
        by_cases hj : j = i
        · simp only [hj, ↓reduceIte]; show (ω i).val ≤ 999; omega
        · simp [hj]
      apply expProd_mono _ (fun j => (hprob j).1); intro ω
      have hlo : f (setCoord ω i ⟨0, by omega⟩) ≤ f ω := hf_mono _ _ (hle0 ω)
      have hhi : f ω ≤ f (setCoord ω i ⟨999, by omega⟩) := hf_mono _ _ (hle9 ω)
      have halo : f (setCoord ω i ⟨0, by omega⟩) ≤ avgCoord (seedLaw t pinned) i f ω := by
        unfold avgCoord
        have h := sumFinRat_mono (fun x => seedLaw t pinned i x * f (setCoord ω i ⟨0, by omega⟩))
          (fun x => seedLaw t pinned i x * f (setCoord ω i x))
          (fun x => Rat.mul_le_mul_of_nonneg_left (hf_mono _ _ fun j => by
            unfold setCoord
            by_cases hj : j = i
            · simp [hj]
            · simp [hj]) ((hprob i).1 x))
        rw [sumFinRat_mul_right, (hprob i).2] at h; grind
      have hahi : avgCoord (seedLaw t pinned) i f ω ≤ f (setCoord ω i ⟨999, by omega⟩) := by
        unfold avgCoord
        have h := sumFinRat_mono (fun x => seedLaw t pinned i x * f (setCoord ω i x))
          (fun x => seedLaw t pinned i x * f (setCoord ω i ⟨999, by omega⟩))
          (fun x => Rat.mul_le_mul_of_nonneg_left (hf_mono _ _ fun j => by
            unfold setCoord
            by_cases hj : j = i
            · simp only [hj, ↓reduceIte]; show x.val ≤ 999; omega
            · simp [hj]) ((hprob i).1 x))
        rw [sumFinRat_mul_right, (hprob i).2] at h; grind
      unfold diffCoord rangeCoord Rat.abs; grind

end SplitPricePinning
