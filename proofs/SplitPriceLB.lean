module

public import SplitPriceRun

/-!
# `SplitPriceLB`: Unconditional `S(N) ≥ 1.4 N log₂ N - O(N)` Sorting-Network Lower Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Assembles:
1. `SplitPriceRun.network_telescope_bound` (full-network 12-state adversary & 24 spline rules),
2. `SplitPriceRun.output_h_sum_sq_le` (terminal potential vs output Hamming variance),
3. `SplitPricePinning.pinning_lemma` (Lemma 1: spectral pinning / hypercontractivity), and
4. `ButterflyBarrierLB.binomial_pruning` (exact 0/1 subnetwork recursion)

to prove `S(N) ≥ (7/5) N log₂ N - O(N)` unconditionally for every sorting network.
-/

@[expose] public section

namespace SplitPriceLB

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceHyper SplitPricePinning SplitPriceSplineCore SplitPriceRules SplitPriceRun
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

/-! ### Part 1: Finite Probabilistic Method & Symbolic `rho` Identity -/

private theorem exists_pos_of_isProb {M : Nat} {p : Fin M → Rat} (hp : IsProb p) :
    ∃ v : Fin M, 0 < p v := by
  refine Classical.byContradiction fun hall => ?_
  have hle0 : ∀ v : Fin M, p v ≤ 0 := fun v => by
    by_cases h : 0 < p v
    · exact absurd ⟨v, h⟩ hall
    · grind
  have hsum : sumFinRat p ≤ 0 := by
    have h1 := sumFinRat_mono p (fun _ => (0 : Rat)) hle0
    rw [sumFinRat_const] at h1; grind
  have := hp.2; grind

private theorem sumFinRat_strict_lt {M : Nat} {p f : Fin M → Rat} (hp : IsProb p) {c : Rat}
    (hlt : ∀ v : Fin M, f v < c) :
    sumFinRat (fun v => p v * f v) < c := by
  obtain ⟨v0, hv0⟩ := exists_pos_of_isProb hp
  have hdiff : 0 < sumFinRat (fun v => p v * (c - f v)) := by
    rw [sumFinRat_split_one v0]
    have hfirst : 0 < p v0 * (c - f v0) := by
      have hcf : 0 < c - f v0 := by have := hlt v0; grind
      have := Rat.mul_lt_mul_of_pos_left hcf hv0; simpa using this
    have hrest : 0 ≤ sumFinRat (fun v => if v = v0 then (0 : Rat) else p v * (c - f v)) :=
      sumFinRat_nonneg _ (fun v => by
        by_cases h : v = v0
        · simp [h]
        · simp only [h, ↓reduceIte]; exact rat_mul_nonneg (hp.1 v) (by have := hlt v; grind))
    grind
  have hlin : sumFinRat (fun v => p v * (c - f v)) = c - sumFinRat (fun v => p v * f v) := by
    have h1 : sumFinRat (fun v => p v * (c - f v)) = sumFinRat (fun v => p v * c - p v * f v) :=
      sumFinRat_congr _ _ (fun v => by grind)
    rw [h1, sumFinRat_sub, sumFinRat_mul_right, hp.2]; grind
  grind

theorem exists_ge_of_expProd_ge {M S : Nat} {μ : Fin S → Fin M → Rat} (hμ : ∀ j, IsProb (μ j))
    (g : (Fin S → Fin M) → Rat) {c : Rat} (hge : c ≤ expProd μ g) :
    ∃ ω : Fin S → Fin M, c ≤ g ω := by
  induction S with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simpa [expProd] using hge
  | succ S ih =>
    refine Classical.byContradiction fun hall => ?_
    have hlt_sub : ∀ v : Fin M,
        expProd (tailFin μ) (fun ω' => g (consFin v ω')) < c := fun v =>
      Classical.byContradiction fun hnot => by
        have hge' : c ≤ expProd (tailFin μ) (fun ω' => g (consFin v ω')) := by grind
        obtain ⟨ω', hω'⟩ := ih (fun i => hμ i.succ) (fun ω' => g (consFin v ω')) hge'
        exact hall ⟨consFin v ω', hω'⟩
    have hlt := sumFinRat_strict_lt (hμ ⟨0, Nat.succ_pos _⟩) hlt_sub
    have hdef : expProd μ g = sumFinRat (fun v => μ ⟨0, Nat.succ_pos _⟩ v * expProd (tailFin μ) (fun ω' => g (consFin v ω'))) := rfl
    grind

private theorem rho_mul_pow180 (k : Nat) : rho ^ k * ((180 ^ k : Nat) : Rat) = 1 := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, Nat.pow_succ, Rat.natCast_mul]
    have hr : rho * ((180 : Nat) : Rat) = 1 := by unfold rho; grind
    have h1 : rho ^ k * rho * (((180 ^ k : Nat) : Rat) * ((180 : Nat) : Rat)) =
        (rho ^ k * ((180 ^ k : Nat) : Rat)) * (rho * ((180 : Nat) : Rat)) := by grind
    rw [h1, ih, hr]; grind

private theorem inv_rho_pow (k : Nat) : 1 / rho ^ k = ((180 ^ k : Nat) : Rat) := by
  have hmul := rho_mul_pow180 k
  have hne : rho ^ k ≠ 0 := fun h => by rw [h] at hmul; grind
  apply rat_mul_right_cancel hne
  rw [Rat.div_mul_cancel hne]; grind

/-! ### Part 2: Single-Pass `7/5 * n` Collision Bound for Large `n` -/

private theorem single_pass_1400_body (d B m n0 : Nat)
    (hd_eq : d = 10000000000000000000000000000)
    (hB_eq : B = 180 ^ (2 * d))
    (hm_eq : m = 2000 * (d * B) * (d * B))
    (hn0_eq : n0 = 10000000000 * m)
    {n : Nat} (hn : n0 ≤ n) (net : Net n) (hsort : Sorts n net) :
    ∃ x : Fin n → Bool, 7 * n ≤ 5 * collisions net x := by
  let S := net.length
  obtain ⟨y_end, x_of, hsorted, _, hmono, htel⟩ := network_telescope_bound net hsort
  have hBpos : 0 < B := by rw [hB_eq]; exact Nat.pow_pos (by decide : 0 < 180)
  have hd_ge : 1 ≤ d := by omega
  have hm_ge : 1 ≤ m := by
    rw [hm_eq]; have hd0 : 0 < d := by omega
    have h1 : 0 < d * B := Nat.mul_pos hd0 hBpos
    have h2 : 0 < 2000 * (d * B) := Nat.mul_pos (by decide) h1
    exact Nat.mul_pos h2 h1
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr hn_pos
  let f : (Fin S → Fin 1000) → Rat := fun ω => (countOnes (y_end ω) : Rat) / (n : Rat)
  have hf_mono : MonoFin f := fun ω1 ω2 hle => by
    dsimp only [f]
    have hc : (countOnes (y_end ω1) : Rat) ≤ (countOnes (y_end ω2) : Rat) := by
      rw [countOnes_eq_sumFinRat, countOnes_eq_sumFinRat]
      refine sumFinRat_mono _ _ (fun w => ?_)
      cases h1 : y_end ω1 w
      · cases y_end ω2 w <;> simp [indBool]; decide
      · have h2 : y_end ω2 w = true := hmono w ω1 ω2 hle h1
        rw [h2]; simp [indBool]
    have hnn := rat_div_nonneg (show 0 ≤ (countOnes (y_end ω2) : Rat) - (countOnes (y_end ω1) : Rat) by grind) hn_rpos
    rw [Rat.div_def] at hnn; rw [Rat.div_def, Rat.div_def]; grind
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hn_rpos
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by
    have hle : (countOnes (y_end ω) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (countOnes_le _)
    have hnn := rat_div_nonneg (show 0 ≤ (n : Rat) - (countOnes (y_end ω) : Rat) by grind) hn_rpos
    have hnn1 : ((n : Rat) - (countOnes (y_end ω) : Rat)) / (n : Rat) = 1 - f ω := by
      apply rat_mul_right_cancel (show (n : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      have hfc : f ω * (n : Rat) = (countOnes (y_end ω) : Rat) := Rat.div_mul_cancel (by grind)
      grind
    grind
  let ε : Rat := 1 / 100000000000
  have hB_rpos : (0 : Rat) < (B : Rat) := Rat.natCast_lt_natCast.mpr hBpos
  have hd_rpos : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 1) hd_ge)
  have hDB_pos : (0 : Rat) < (d : Rat) * (B : Rat) := by
    have := Rat.mul_lt_mul_of_pos_left hB_rpos hd_rpos; simpa using this
  let β : Rat := 1 / ((d : Rat) * (B : Rat))
  have hβ0 : 0 < β := Classical.byContradiction fun hle => by
    have hm := Rat.mul_le_mul_of_nonneg_right (show β ≤ 0 by grind) (show 0 ≤ (d : Rat) * (B : Rat) by grind)
    dsimp only [β] at hm; rw [Rat.div_mul_cancel (by grind), Rat.zero_mul] at hm; grind
  have hβ_eq : 2000 / (m : Rat) ≤ β * β := by
    have hm_r : (m : Rat) = 2000 * ((d : Rat) * (B : Rat)) * ((d : Rat) * (B : Rat)) := by
      rw [hm_eq]; simp only [Rat.natCast_mul]; grind
    have hsq_pos : (0 : Rat) < ((d : Rat) * (B : Rat)) * ((d : Rat) * (B : Rat)) := by
      have := Rat.mul_lt_mul_of_pos_left hDB_pos hDB_pos; simpa using this
    have heq : 2000 / (m : Rat) = β * β := by
      apply rat_mul_right_cancel (show (m : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind), hm_r]
      have h1 : β * ((d : Rat) * (B : Rat)) = 1 := Rat.div_mul_cancel (by grind)
      have h2 : β * β * (2000 * ((d : Rat) * (B : Rat)) * ((d : Rat) * (B : Rat))) =
          2000 * (β * ((d : Rat) * (B : Rat))) * (β * ((d : Rat) * (B : Rat))) := by grind
      rw [h2, h1]; grind
    grind
  obtain ⟨t, pinned, ht0, htε, hpins_le, hvar_f⟩ :=
    pinning_lemma f hf_mono hf0 hf1 (ε := ε) (by dsimp only [ε]; grind) (by dsimp only [ε]; grind) hd_ge hm_ge hβ0 hβ_eq
  have hprob := seedLaw_isProb ht0 (by dsimp only [ε] at htε; grind) pinned
  have hvar_bd : expProd (seedLaw t pinned) (fun ω => sq (f ω)) - sq (expProd (seedLaw t pinned) f) ≤ 4 / 100000000000000000 := by
    have hterm1 : (1 / rho ^ (2 * d)) * β = 1 / (d : Rat) := by
      rw [inv_rho_pow (2 * d), ← hB_eq]
      dsimp only [β]
      apply rat_mul_right_cancel (show (d : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      have h1 : (B : Rat) * (1 / ((d : Rat) * (B : Rat))) * (d : Rat) =
          (1 / ((d : Rat) * (B : Rat))) * ((d : Rat) * (B : Rat)) := by grind
      rw [h1, Rat.div_mul_cancel (by grind)]
    rw [hterm1] at hvar_f
    have hd_val : (d : Rat) = 10000000000000000000000000000 := by rw [hd_eq]; rfl
    rw [hd_val] at hvar_f; dsimp only [ε] at hvar_f; grind
  let H := sumFinRat (fun w => h (expProd (seedLaw t pinned) (fun ω => indBool (y_end ω w))))
  let K : (Fin S → Fin 1000) → Rat := fun ω => (countOnes (y_end ω) : Rat)
  have hK_eq : ∀ ω, K ω = (n : Rat) * f ω := fun ω => by
    dsimp only [K, f]; rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]
  have hEK : expProd (seedLaw t pinned) K = (n : Rat) * expProd (seedLaw t pinned) f := by
    rw [expProd_congr _ K (fun ω => (n : Rat) * f ω) hK_eq, expProd_mul_left]
  have hEK2 : expProd (seedLaw t pinned) (fun ω => K ω * K ω) =
      ((n : Rat) * (n : Rat)) * expProd (seedLaw t pinned) (fun ω => sq (f ω)) := by
    have hpt : ∀ ω, K ω * K ω = ((n : Rat) * (n : Rat)) * sq (f ω) := fun ω => by
      rw [hK_eq ω]; unfold sq; grind
    rw [expProd_congr _ _ _ hpt, expProd_mul_left]
  have hH_sq := output_h_sum_sq_le hprob y_end hsorted
  have hH_le : H ≤ (1 / 1000000 : Rat) * (n : Rat) := by
    have hvar_K : expProd (seedLaw t pinned) (fun ω => K ω * K ω) - expProd (seedLaw t pinned) K * expProd (seedLaw t pinned) K ≤
        ((n : Rat) * (n : Rat)) * (4 / 100000000000000000) := by
      rw [hEK2, hEK]
      have hn2 : 0 ≤ (n : Rat) * (n : Rat) := rat_mul_nonneg (by grind) (by grind)
      have := rat_mul_nonneg hn2 (show 0 ≤ 4 / 100000000000000000 - (expProd (seedLaw t pinned) (fun ω => sq (f ω)) - sq (expProd (seedLaw t pinned) f)) by grind)
      unfold sq at this ⊢; grind
    have hH2 : H * H ≤ ((1 / 1000000 : Rat) * (n : Rat)) * ((1 / 1000000 : Rat) * (n : Rat)) := by
      have h1 : H * H ≤ 8192 * (((n : Rat) * (n : Rat)) * (4 / 100000000000000000)) := by
        have := hH_sq.2; dsimp only [H, K] at this ⊢; grind
      have hn2 : 0 ≤ (n : Rat) * (n : Rat) := rat_mul_nonneg (by grind) (by grind)
      have h2 := rat_mul_nonneg hn2 (show (0 : Rat) ≤ (1 / 1000000 : Rat) * (1 / 1000000 : Rat) - 8192 * (4 / 100000000000000000) by grind)
      grind
    refine Classical.byContradiction fun hgt => ?_
    have hpos : 0 < H - (1 / 1000000 : Rat) * (n : Rat) := by grind
    have hsum : 0 < H + (1 / 1000000 : Rat) * (n : Rat) := by have := hH_sq.1; grind
    have hprod := Rat.mul_lt_mul_of_pos_left hsum hpos; simp at hprod; grind
  have htel_inst := htel ht0 (by dsimp only [ε] at htε; grind) pinned
  have ht_loss : 19920 * (n : Rat) * t ≤ (2 / 10000000 : Rat) * (n : Rat) := by
    have h1 := rat_mul_nonneg (show (0 : Rat) ≤ (n : Rat) by grind) (show 0 ≤ ε - t by grind)
    dsimp only [ε] at h1; grind
  have hpin_loss : 1200 * (countPins pinned : Rat) + 74 ≤ (2 / 10000000 : Rat) * (n : Rat) := by
    have hnat : 10000000 * (1200 * countPins pinned + 74) ≤ 2 * n := by omega
    have hrat := Rat.natCast_le_natCast.mpr hnat
    simp only [Rat.natCast_mul, Rat.natCast_add] at hrat; grind
  have hV_val : V = 1400002 / 1000000 := by unfold V SplitPriceCert.Vn SplitPriceCert.Vd; grind
  have hexp_ge : (7 / 5 : Rat) * (n : Rat) ≤ expProd (seedLaw t pinned) (fun ω => (collisions net (x_of ω) : Rat)) := by
    dsimp only [H] at hH_le; rw [hV_val] at htel_inst; grind
  obtain ⟨ω, hω⟩ := exists_ge_of_expProd_ge hprob (fun ω => (collisions net (x_of ω) : Rat)) hexp_ge
  refine ⟨x_of ω, ?_⟩
  have hrat : ((7 * n : Nat) : Rat) ≤ ((5 * collisions net (x_of ω) : Nat) : Rat) := by
    simp only [Rat.natCast_mul]; grind
  exact Rat.natCast_le_natCast.mp hrat

/-- **Single-Pass Collision Theorem:** For all sufficiently large `n ≥ n₀` and every
    sorting network `net` on `n` wires, there exists a binary input `x` incurring at least
    `(7/5) * n` cross-cut (`0`-`1`) collisions. -/
theorem single_pass_1400 :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net →
      ∃ x : Fin n → Bool, 7 * n ≤ 5 * collisions net x :=
  let d : Nat := 10000000000000000000000000000
  let B : Nat := 180 ^ (2 * d)
  let m : Nat := 2000 * (d * B) * (d * B)
  let n0 : Nat := 10000000000 * m
  ⟨n0, fun _ hn net hsort => single_pass_1400_body d B m n0 rfl rfl rfl rfl hn net hsort⟩

/-! ### Part 3: Recursive Binomial Pruning and Headline Theorems -/

private theorem succ_le_pow2_sub_one (m : Nat) : m + 1 ≤ 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
    have hnext : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

private theorem pruning_induction (n0 : Nat)
    (hsp : ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net → ∃ x : Fin n → Bool, 7 * n ≤ 5 * collisions net x)
    (m : Nat) :
    ∀ (n : Nat) (net : Net n), Sorts n net →
      7 * m * n ≤ 5 * net.length + 7 * n0 * (2 ^ m - 1) := by
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro n net hsort
    by_cases hsmall : n < n0
    · have hle := succ_le_pow2_sub_one m
      have h1 : (m + 1) * n ≤ (2 ^ (m + 1) - 1) * n0 :=
        Nat.mul_le_mul hle (Nat.le_of_lt hsmall)
      have h2 : 7 * (m + 1) * n ≤ 7 * n0 * (2 ^ (m + 1) - 1) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm n0]; exact Nat.mul_le_mul_left 7 h1
      omega
    · have hge : n0 ≤ n := Nat.le_of_not_lt hsmall
      obtain ⟨x, hx⟩ := hsp n hge net hsort
      obtain ⟨net0, net1, hs0, hs1, hlen⟩ := binomial_pruning net hsort x
      have ih0 := ih (n - countOnes x) net0 hs0
      have ih1 := ih (countOnes x) net1 hs1
      have hk_le : countOnes x ≤ n := countOnes_le x
      have hsplit_n : 7 * m * (n - countOnes x) + 7 * m * countOnes x = 7 * m * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hk_le]
      have hpow : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have herr : 7 * n0 * (2 ^ m - 1) + 7 * n0 * (2 ^ m - 1) ≤ 7 * n0 * (2 ^ (m + 1) - 1) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have hstep : 7 * (m + 1) * n = 7 * m * n + 7 * n := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega

/-- **Headline Theorem 1 (All `n`, pure `Nat` statement):**
    There exists a universal constant `C : Nat` such that for every `n, m : Nat` with
    `2 ^ m ≤ n` and every `n`-wire sorting network `net`,
    `7 * m * n ≤ 5 * net.length + C * n`, i.e., `|net| ≥ 1.4 * n * ⌊log₂ n⌋ - O(n)`. -/
theorem split_price_lower_bound_all_n :
    ∃ C : Nat, ∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net →
      7 * m * n ≤ 5 * net.length + C * n := by
  obtain ⟨n0, hsp⟩ := single_pass_1400
  refine ⟨7 * n0, fun n m hmn net hsort => ?_⟩
  have h := pruning_induction n0 hsp m n net hsort
  have hsub : 2 ^ m - 1 ≤ n := Nat.le_trans (Nat.sub_le _ _) hmn
  have herr : 7 * n0 * (2 ^ m - 1) ≤ 7 * n0 * n := Nat.mul_le_mul_left _ hsub
  omega

/-- **Headline Theorem 2 (Powers of two, pure `Nat` statement):**
    There exists a universal constant `C : Nat` such that for every `m : Nat` and every
    `(2^m)`-wire sorting network `net`,
    `7 * m * 2 ^ m ≤ 5 * net.length + C * 2 ^ m`, i.e., `S(2^m) ≥ 1.4 * N * log₂ N - O(N)`. -/
theorem split_price_lower_bound_pow2 :
    ∃ C : Nat, ∀ m : Nat, ∀ net : Net (2 ^ m), Sorts (2 ^ m) net →
      7 * m * 2 ^ m ≤ 5 * net.length + C * 2 ^ m := by
  obtain ⟨C, hC⟩ := split_price_lower_bound_all_n
  exact ⟨C, fun m net hsort => hC (2 ^ m) m (Nat.le_refl _) net hsort⟩

end SplitPriceLB
