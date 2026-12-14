module

public import SubtreeBudgetSparse
public import SubtreeBudgetCell

/-!
# `SubtreeBudgetDual`: Complete Proof of Continuous Dual Inequality (Lemma `dual`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves quadtree vertex soundness and trapezoid interpolation, dispatches the 15 certified
compact strips `[2^-16, 1/2] × [0, 1]`, and combines them with `SubtreeBudgetSparse` and
`p ↔ 1 - p` symmetry to establish `lemma_dual` for every allowed rational transition `(p, d)`.
-/

@[expose] public section

namespace SubtreeBudgetDual

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNegLog SubtreeBudgetSparse SubtreeBudgetCert SubtreeBudgetCell

private theorem rat_ne_zero_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := by grind
private theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by grind
private theorem rat_lin_interp0 (a b : Rat) : (1 - 0) * a + 0 * b = a := by grind
private theorem rat_lin_interp1 (a b : Rat) : (1 - 1) * a + 1 * b = b := by grind
private theorem rat_add4_nonneg {a b c d : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a + b + c + d := by grind

private theorem checkVertex_pos {p d pc dc a b : Nat} {entP nl_lc nl_slc nl_rc nl_src nl_dc : Int}
    (hok : checkVertex p d pc dc a b entP nl_lc nl_slc nl_rc nl_src nl_dc = true) :
    let l := p - d; let r := p + d; let lc := pc - dc; let rc := pc + dc
    let tl := tangentWith l lc nl_lc; let tsl := tangentWith (S_grid - l) (S_grid - lc) nl_slc
    let tr := tangentWith r rc nl_rc; let tsr := tangentWith (S_grid - r) (S_grid - rc) nl_src
    let td := tangentWith d dc nl_dc
    (0 : Rat) <
      (24 * (M_wt : Rat) * (entP : Rat) - 7 * (M_wt : Rat) * ((tl : Rat) + (tsr : Rat) + 2 * (td : Rat))
        - (5 * (M_wt : Rat) + 12 * (a : Rat)) * ((tl : Rat) + (tsl : Rat))
        - (5 * (M_wt : Rat) + 12 * (b : Rat)) * ((tr : Rat) + (tsr : Rat))) * (S_grid : Rat)
      + (20 * (M_wt : Rat) * ((dc : Rat) * (2 * (d : Rat) - (dc : Rat)))
        + 10 * (a : Rat) * ((lc : Rat) * (2 * (l : Rat) - (lc : Rat)) - (S_grid : Rat) * (l : Rat))
        + 10 * (b : Rat) * ((rc : Rat) * (2 * (r : Rat) - (rc : Rat)) - (S_grid : Rat) * (r : Rat))) * (U_scale : Rat) := by
  have hpos := of_decide_eq_true hok
  have hcast := Rat.intCast_lt_intCast.mpr hpos
  simp only [squareLin, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast,
             show ((0 : Int) : Rat) = 0 from rfl,
             show ((24 : Int) : Rat) = 24 from rfl, show ((7 : Int) : Rat) = 7 from rfl,
             show ((5 : Int) : Rat) = 5 from rfl, show ((12 : Int) : Rat) = 12 from rfl,
             show ((20 : Int) : Rat) = 20 from rfl, show ((10 : Int) : Rat) = 10 from rfl,
             show ((2 : Int) : Rat) = 2 from rfl] at hcast
  exact hcast

private theorem checkVertex_sound {p0 p1 pN dN pc dc a b : Nat} {θ : Rat}
    (hpN : (θ = 0 ∧ pN = p0) ∨ (θ = 1 ∧ pN = p1))
    (hdN : dN ≤ pN) (hpr : pN + dN ≤ S_grid)
    (hok : checkVertex pN dN pc dc a b (entropyLo pN)
      (negLog (pc - dc)).2 (negLog (S_grid - (pc - dc))).2
      (negLog (pc + dc)).2 (negLog (S_grid - (pc + dc))).2 (negLog dc).2 = true) :
    0 ≤ affMargin p0 p1 pc dc a b θ ((pN : Rat) / (S_grid : Rat)) ((dN : Rat) / (S_grid : Rat)) := by
  have hMpos : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hSpos : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hUpos : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hM0 := rat_ne_zero_of_pos hMpos
  have hS0 := rat_ne_zero_of_pos hSpos
  have hU0 := rat_ne_zero_of_pos hUpos
  have hden : (0 : Rat) < 5 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat) :=
    rat_mul_pos (rat_mul_pos (rat_mul_pos (rat_natCast_pos (by decide)) hMpos) (rat_mul_pos hSpos hSpos)) hUpos
  suffices hmul : 0 < affMargin p0 p1 pc dc a b θ ((pN : Rat) / (S_grid : Rat)) ((dN : Rat) / (S_grid : Rat)) *
      (5 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat)) by
    have hlt := rat_mul_pos hmul (rat_inv_pos hden)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hden), Rat.mul_one] at hlt
    exact Rat.le_of_lt hlt
  have hent_eq : (1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat) = (entropyLo pN : Rat) := by
    rcases hpN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rat_lin_interp0 _ _
    · exact rat_lin_interp1 _ _
  have hS1 : (1 : Rat) = (S_grid : Rat) / (S_grid : Rat) := by rw [Rat.div_def, Rat.mul_inv_cancel _ hS0]
  have hsub_nat : ∀ x y : Nat, y ≤ x →
      (x : Rat) / (S_grid : Rat) - (y : Rat) / (S_grid : Rat) = ((x - y : Nat) : Rat) / (S_grid : Rat) := by
    intro x y hyx
    have hc := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel hyx)
    rw [Rat.natCast_add] at hc; rw [rat_div_sub_div, ← hc, rat_add_sub_cancel]
  have hsub_l := hsub_nat pN dN hdN
  have hadd_r : (pN : Rat) / (S_grid : Rat) + (dN : Rat) / (S_grid : Rat) = ((pN + dN : Nat) : Rat) / (S_grid : Rat) := by
    rw [rat_div_add_div, Rat.natCast_add]
  have hsub_sl : 1 - ((pN - dN : Nat) : Rat) / (S_grid : Rat) = ((S_grid - (pN - dN) : Nat) : Rat) / (S_grid : Rat) := by
    rw [hS1]; exact hsub_nat S_grid (pN - dN) (by omega)
  have hsub_sr : 1 - ((pN + dN : Nat) : Rat) / (S_grid : Rat) = ((S_grid - (pN + dN) : Nat) : Rat) / (S_grid : Rat) := by
    rw [hS1]; exact hsub_nat S_grid (pN + dN) hpr
  unfold affMargin; dsimp only []
  rw [hent_eq, hsub_l, hadd_r, hsub_sl, hsub_sr, affTan_grid, affTan_grid, affTan_grid, affTan_grid, affTan_grid]
  simp only [Rat.div_def, rat_inv_SU]; rw [vertex_alg hM0 hS0 hU0]; exact checkVertex_pos hok

theorem checkTree_sound {p0 p1 z0 z1 : Nat} {t : CellTree}
    (hp_ord : p0 < p1) (hp1_half : 2 * p1 ≤ S_grid) (hz_ord : z0 < z1) (hz1_le : z1 ≤ S_grid)
    (hok : checkTree p0 p1 z0 z1 t = true)
    {p d : Rat}
    (hp_lo : (p0 : Rat) / (S_grid : Rat) ≤ p) (hp_hi : p ≤ (p1 : Rat) / (S_grid : Rat))
    (hd_lo : ((z0 : Rat) / (S_grid : Rat)) * p ≤ d) (hd_hi : d ≤ ((z1 : Rat) / (S_grid : Rat)) * p) :
    ∃ a b : Rat, 0 ≤ a ∧ 0 ≤ b ∧
      ((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹ ≤ 2 * rho ^ 10 ∧
      0 ≤ BRat p d a b := by
  induction t generalizing p0 p1 z0 z1 with
  | split c00 c01 c10 c11 ih00 ih01 ih10 ih11 =>
    unfold checkTree at hok
    split at hok
    · exact absurd hok (by decide)
    · rename_i hmod
      have hev_p : (p0 + p1) % 2 = 0 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hmod
        exact Classical.not_not.mp hmod.1
      have hev_z : (z0 + z1) % 2 = 0 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hmod
        exact Classical.not_not.mp hmod.2
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
      let pc := (p0 + p1) / 2
      let zc := (z0 + z1) / 2
      by_cases hp_le : p ≤ (pc : Rat) / (S_grid : Rat)
      · by_cases hd_le : d ≤ ((zc : Rat) / (S_grid : Rat)) * p
        · exact ih00 (by omega) (by omega) (by omega) (by omega) h00 hp_lo hp_le hd_lo hd_le
        · exact ih01 (by omega) (by omega) (by omega) (by omega) h01 hp_lo hp_le (by grind) hd_hi
      · by_cases hd_le : d ≤ ((zc : Rat) / (S_grid : Rat)) * p
        · exact ih10 (by omega) (by omega) (by omega) (by omega) h10 (by grind) hp_hi hd_lo hd_le
        · exact ih11 (by omega) (by omega) (by omega) (by omega) h11 (by grind) hp_hi (by grind) hd_hi
  | leaf a b =>
    unfold checkTree checkLeaf at hok
    split at hok; · exact absurd hok (by decide)
    rename_i hwt; split at hok; · exact absurd hok (by decide)
    rename_i hmod; simp +zetaHave only [] at hok
    split at hok; · exact absurd hok (by decide)
    rename_i hdiv; split at hok; · exact absurd hok (by decide)
    rename_i hbounds
    simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hwt hmod hdiv hbounds hok
    have hwt_true : weightsOk a b = true := by cases hw : weightsOk a b <;> simp_all
    have hbool_true : ∀ x : Bool, ¬(x = false) → x = true := by intro x; cases x <;> decide
    have hb := hbool_true _ hbounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨⟨hdc0, hdcp⟩, hpcd⟩, hp0_pos⟩, hp1_lt⟩
    have hdiv00 : (p0 * z0) % S_grid = 0 := Classical.not_not.mp hdiv.1.1.1.2
    have hdiv01 : (p0 * z1) % S_grid = 0 := Classical.not_not.mp hdiv.1.1.2
    have hdiv10 : (p1 * z0) % S_grid = 0 := Classical.not_not.mp hdiv.1.2
    have hdiv11 : (p1 * z1) % S_grid = 0 := Classical.not_not.mp hdiv.2
    rcases hok with ⟨⟨⟨hv00, hv01⟩, hv10⟩, hv11⟩
    clear hwt hmod hdiv hbounds
    refine ⟨(a : Rat) / (M_wt : Rat), (b : Rat) / (M_wt : Rat),
      rat_div_nonneg (rat_natCast_nonneg a) (rat_natCast_pos (by decide)),
      rat_div_nonneg (rat_natCast_nonneg b) (rat_natCast_pos (by decide)),
      weightsOk_sound hwt_true, ?_⟩
    have hSpos : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
    let p0r : Rat := (p0 : Rat) / (S_grid : Rat)
    let p1r : Rat := (p1 : Rat) / (S_grid : Rat)
    let z0r : Rat := (z0 : Rat) / (S_grid : Rat)
    let z1r : Rat := (z1 : Rat) / (S_grid : Rat)
    have hp_pos : 0 < p := by have : 0 < p0r := rat_div_pos (rat_natCast_pos hp0_pos) hSpos; grind
    have hdp_pos : 0 < p1r - p0r := by
      have hlt : (p0 : Rat) < (p1 : Rat) := Rat.natCast_lt_natCast.mpr hp_ord
      have h := rat_div_pos (by grind : 0 < (p1 : Rat) - (p0 : Rat)) hSpos
      rwa [rat_div_sub_div]
    have hdz_pos : 0 < z1r - z0r := by
      have hlt : (z0 : Rat) < (z1 : Rat) := Rat.natCast_lt_natCast.mpr hz_ord
      have h := rat_div_pos (by grind : 0 < (z1 : Rat) - (z0 : Rat)) hSpos
      rwa [rat_div_sub_div]
    let θ : Rat := (p - p0r) / (p1r - p0r)
    let φ : Rat := (d / p - z0r) / (z1r - z0r)
    have hθ0 : 0 ≤ θ := rat_div_nonneg (by grind) hdp_pos
    have hθ1 : θ ≤ 1 := by rw [rat_div_le_iff hdp_pos]; grind
    have hφ0 : 0 ≤ φ := rat_div_nonneg
      (by rw [show 0 ≤ d / p - z0r ↔ z0r ≤ d / p by grind, rat_le_div_iff hp_pos]; grind) hdz_pos
    have hφ1 : φ ≤ 1 := by
      rw [rat_div_le_iff hdz_pos, show d / p - z0r ≤ 1 * (z1r - z0r) ↔ d / p ≤ z1r by grind,
          rat_div_le_iff hp_pos]; grind
    have hp_eq : p = (1 - θ) * p0r + θ * p1r := by
      have := rat_div_mul_cancel (a := p - p0r) (b := p1r - p0r) (by grind)
      show p = (1 - (p - p0r) / (p1r - p0r)) * p0r + (p - p0r) / (p1r - p0r) * p1r; grind
    have hd_eq : d = ((1 - φ) * z0r + φ * z1r) * p := by
      have h1 := rat_div_mul_cancel (a := d / p - z0r) (b := z1r - z0r) (by grind)
      have h2 := rat_div_mul_cancel (a := d) (b := p) (by grind)
      show d = ((1 - (d / p - z0r) / (z1r - z0r)) * z0r + (d / p - z0r) / (z1r - z0r) * z1r) * p; grind
    have hgrid_d : ∀ (pN zN : Nat), (pN * zN) % S_grid = 0 →
        (((pN * zN) / S_grid : Nat) : Rat) / (S_grid : Rat) = ((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat)) := by
      intro pN zN hrem
      have hmul : ((pN * zN) / S_grid) * S_grid = pN * zN := by
        have := Nat.div_add_mod (pN * zN) S_grid; rw [hrem, Nat.add_zero, Nat.mul_comm] at this; exact this
      have hc := congrArg (fun k : Nat => (k : Rat)) hmul
      rw [Rat.natCast_mul, Rat.natCast_mul] at hc
      have hSk := Rat.mul_inv_cancel (S_grid : Rat) (by grind)
      simp only [Rat.div_def]; grind
    have hmul_div_le : ∀ pN zN : Nat, zN ≤ S_grid → (pN * zN) / S_grid ≤ pN := fun pN zN hz =>
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm S_grid pN]; exact Nat.mul_le_mul_left pN hz)
    have h00_ge := checkVertex_sound (p0 := p0) (p1 := p1) (θ := 0) (Or.inl ⟨rfl, rfl⟩)
      (hmul_div_le p0 z0 (by omega)) (by have := hmul_div_le p0 z0 (by omega); omega) hv00
    have h01_ge := checkVertex_sound (p0 := p0) (p1 := p1) (θ := 0) (Or.inl ⟨rfl, rfl⟩)
      (hmul_div_le p0 z1 hz1_le) (by have := hmul_div_le p0 z1 hz1_le; omega) hv01
    have h10_ge := checkVertex_sound (p0 := p0) (p1 := p1) (θ := 1) (Or.inr ⟨rfl, rfl⟩)
      (hmul_div_le p1 z0 (by omega)) (by have := hmul_div_le p1 z0 (by omega); omega) hv10
    have h11_ge := checkVertex_sound (p0 := p0) (p1 := p1) (θ := 1) (Or.inr ⟨rfl, rfl⟩)
      (hmul_div_le p1 z1 hz1_le) (by have := hmul_div_le p1 z1 hz1_le; omega) hv11
    rw [hgrid_d p0 z0 hdiv00] at h00_ge; rw [hgrid_d p0 z1 hdiv01] at h01_ge
    rw [hgrid_d p1 z0 hdiv10] at h10_ge; rw [hgrid_d p1 z1 hdiv11] at h11_ge
    have haff :
        affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b θ p d =
        (1 - φ) * (1 - θ) * affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b 0 p0r (p0r * z0r) +
        φ * (1 - θ) * affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b 0 p0r (p0r * z1r) +
        (1 - φ) * θ * affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b 1 p1r (p1r * z0r) +
        φ * θ * affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b 1 p1r (p1r * z1r) := by
      have haff_gen : ∀ (F : Rat → Rat → Rat → Rat),
          (∃ A B C D : Rat, ∀ t x y, F t x y = A * t + B * x + C * y + D) →
          F θ ((1 - θ) * p0r + θ * p1r) (((1 - φ) * z0r + φ * z1r) * ((1 - θ) * p0r + θ * p1r)) =
          (1 - φ) * (1 - θ) * F 0 p0r (p0r * z0r) + φ * (1 - θ) * F 0 p0r (p0r * z1r) +
          (1 - φ) * θ * F 1 p1r (p1r * z0r) + φ * θ * F 1 p1r (p1r * z1r) := by
        intro F ⟨A, B, C, D, hF⟩; simp only [hF]; grind
      rw [hd_eq, hp_eq]
      apply haff_gen (fun t x y => affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b t x y)
      let pc := (p0 + p1) / 2
      let dc := (pc * ((z0 + z1) / 2)) / S_grid
      let lc := pc - dc; let rc := pc + dc
      let S : Rat := (S_grid : Rat); let U : Rat := (U_scale : Rat)
      obtain ⟨A, B, C, D, hlin⟩ := aff_lin_decomp
        ((entropyLo p0 : Rat) / (S * U)) ((entropyLo p1 : Rat) / (S * U))
        (((negLog lc).2 : Rat) / U - 1) ((lc : Rat) / S)
        (((negLog (S_grid - lc)).2 : Rat) / U - 1) (((S_grid - lc : Nat) : Rat) / S)
        (((negLog rc).2 : Rat) / U - 1) ((rc : Rat) / S)
        (((negLog (S_grid - rc)).2 : Rat) / U - 1) (((S_grid - rc : Nat) : Rat) / S)
        (((negLog dc).2 : Rat) / U - 1) ((dc : Rat) / S)
        ((dc : Rat) / S) ((lc : Rat) / S) ((rc : Rat) / S)
        ((a : Rat) / (M_wt : Rat)) ((b : Rat) / (M_wt : Rat))
      refine ⟨A, B, C, D, fun t x y => ?_⟩
      unfold affMargin affTan; dsimp only []
      rw [show ((1 - t) * (entropyLo p0 : Rat) + t * (entropyLo p1 : Rat)) / (S * U) =
          (1 - t) * ((entropyLo p0 : Rat) / (S * U)) + t * ((entropyLo p1 : Rat) / (S * U)) by
            rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc]]
      exact hlin t x y
    have hge0 : 0 ≤ affMargin p0 p1 ((p0 + p1) / 2) (((p0 + p1) / 2 * ((z0 + z1) / 2)) / S_grid) a b θ p d := by
      rw [haff]
      exact rat_add4_nonneg
        (rat_mul_nonneg (rat_mul_nonneg (by grind : 0 ≤ 1 - φ) (by grind : 0 ≤ 1 - θ)) h00_ge)
        (rat_mul_nonneg (rat_mul_nonneg hφ0 (by grind : 0 ≤ 1 - θ)) h01_ge)
        (rat_mul_nonneg (rat_mul_nonneg (by grind : 0 ≤ 1 - φ) hθ0) h10_ge)
        (rat_mul_nonneg (rat_mul_nonneg hφ0 hθ0) h11_ge)
    have hd_nn : 0 ≤ d := by
      have := rat_mul_nonneg (rat_div_nonneg (rat_natCast_nonneg z0) hSpos) (by grind : 0 ≤ p); grind
    have hd_lep : d ≤ p := by
      have : z1r ≤ 1 := by rw [rat_div_le_iff hSpos]; have := Rat.natCast_le_natCast.mpr hz1_le; grind
      have := rat_mul_le_mul_of_nonneg_right this (by grind : 0 ≤ p); grind
    have hpd1 : p + d ≤ 1 := by
      have : p1r ≤ 1 / 2 := by
        rw [rat_div_le_iff hSpos]
        have := Rat.natCast_le_natCast.mpr hp1_half; rw [Rat.natCast_mul] at this; grind
      grind
    exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr hge0)
      (affMargin_le_BRat hp0_pos hp_ord hp1_lt hdc0 hdcp hpcd hθ0 hθ1 hp_eq hd_nn hd_lep hpd1)

private theorem strip_frac (k : Nat) (hk : k ≤ 16) :
    ((S_grid / 2 ^ k : Nat) : Rat) / (S_grid : Rat) = 1 / ((2 ^ k : Nat) : Rat) := by
  have hS : S_grid = 2 ^ (30 - k) * 2 ^ k := by
    unfold S_grid; rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
  have hdiv : S_grid / 2 ^ k = 2 ^ (30 - k) := by
    rw [hS, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  rw [hdiv, hS, Rat.natCast_mul]
  have h1 : (0 : Rat) < ((2 ^ (30 - k) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have h2 : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  rw [show ((2 ^ (30 - k) : Nat) : Rat) / (((2 ^ (30 - k) : Nat) : Rat) * ((2 ^ k : Nat) : Rat)) =
      (((2 ^ (30 - k) : Nat) : Rat) * 1) / (((2 ^ (30 - k) : Nat) : Rat) * ((2 ^ k : Nat) : Rat)) by grind]
  exact rat_mul_div_mul_left (by grind) (by grind)

private theorem lemma_dual_half {p d : Rat} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    (hd0 : 0 ≤ d) (hdp : d ≤ p) :
    ∃ a b : Rat, 0 ≤ a ∧ 0 ≤ b ∧
      ((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹ ≤ 2 * rho ^ 10 ∧
      0 ≤ BRat p d a b := by
  by_cases hsp : p ≤ 1 / 65536
  · exact ⟨7 / 20, 0, by grind, by grind, sparse_weights_valid, BRat_sparse_nonneg hp0 hsp hd0 hdp⟩
  have hstrip : ∀ (k : Nat) (t : CellTree), 2 ≤ k → k ≤ 16 →
      checkTree (S_grid / 2 ^ k) (S_grid / 2 ^ (k - 1)) 0 S_grid t = true →
      1 / ((2 ^ k : Nat) : Rat) ≤ p → p ≤ 1 / ((2 ^ (k - 1) : Nat) : Rat) →
      ∃ a b : Rat, 0 ≤ a ∧ 0 ≤ b ∧
        ((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹ ≤ 2 * rho ^ 10 ∧ 0 ≤ BRat p d a b := by
    intro k t hk2 hk16 hok hlo hhi
    have hlt1 : S_grid / 2 ^ k < S_grid / 2 ^ (k - 1) := by
      have h1 : S_grid / 2 ^ k = 2 ^ (30 - k) := by
        have h30 : S_grid = 2 ^ (30 - k) * 2 ^ k := by
          unfold S_grid; rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
        rw [h30, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
      have h2 : S_grid / 2 ^ (k - 1) = 2 ^ (30 - (k - 1)) := by
        have h30 : S_grid = 2 ^ (30 - (k - 1)) * 2 ^ (k - 1) := by
          unfold S_grid; rw [← Nat.pow_add, show 30 - (k - 1) + (k - 1) = 30 by omega]
        rw [h30, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
      rw [h1, h2, show 30 - (k - 1) = (30 - k) + 1 by omega, Nat.pow_succ]
      have : 0 < 2 ^ (30 - k) := Nat.pow_pos (by decide); omega
    have hlt2 : 2 * (S_grid / 2 ^ (k - 1)) ≤ S_grid := by
      have h2 : 2 ≤ 2 ^ (k - 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ k - 1); simpa using this
      calc 2 * (S_grid / 2 ^ (k - 1)) ≤ 2 ^ (k - 1) * (S_grid / 2 ^ (k - 1)) := Nat.mul_le_mul_right _ h2
        _ ≤ S_grid := Nat.mul_div_le S_grid _
    rw [← strip_frac k hk16] at hlo
    rw [← strip_frac (k - 1) (by omega)] at hhi
    exact checkTree_sound hlt1 hlt2 (by decide) (Nat.le_refl S_grid) hok hlo hhi
      (by rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul, Rat.zero_mul]; exact hd0)
      (by have : (S_grid : Rat) / (S_grid : Rat) = 1 := by
            rw [Rat.div_def, Rat.mul_inv_cancel _ (by have := rat_natCast_pos (by decide : 0 < S_grid); grind)]
          rw [this, Rat.one_mul]; exact hdp)
  by_cases h2 : 1 / 4 ≤ p; · exact hstrip 2 stripTree2 (by decide) (by decide) strip2_ok (by grind) (by grind)
  by_cases h3 : 1 / 8 ≤ p; · exact hstrip 3 stripTree3 (by decide) (by decide) strip3_ok (by grind) (by grind)
  by_cases h4 : 1 / 16 ≤ p; · exact hstrip 4 stripTree4 (by decide) (by decide) strip4_ok (by grind) (by grind)
  by_cases h5 : 1 / 32 ≤ p; · exact hstrip 5 stripTree5 (by decide) (by decide) strip5_ok (by grind) (by grind)
  by_cases h6 : 1 / 64 ≤ p; · exact hstrip 6 stripTree6 (by decide) (by decide) strip6_ok (by grind) (by grind)
  by_cases h7 : 1 / 128 ≤ p; · exact hstrip 7 stripTree7 (by decide) (by decide) strip7_ok (by grind) (by grind)
  by_cases h8 : 1 / 256 ≤ p; · exact hstrip 8 stripTree8 (by decide) (by decide) strip8_ok (by grind) (by grind)
  by_cases h9 : 1 / 512 ≤ p; · exact hstrip 9 stripTree9 (by decide) (by decide) strip9_ok (by grind) (by grind)
  by_cases h10 : 1 / 1024 ≤ p; · exact hstrip 10 stripTree10 (by decide) (by decide) strip10_ok (by grind) (by grind)
  by_cases h11 : 1 / 2048 ≤ p; · exact hstrip 11 stripTree11 (by decide) (by decide) strip11_ok (by grind) (by grind)
  by_cases h12 : 1 / 4096 ≤ p; · exact hstrip 12 stripTree12 (by decide) (by decide) strip12_ok (by grind) (by grind)
  by_cases h13 : 1 / 8192 ≤ p; · exact hstrip 13 stripTree13 (by decide) (by decide) strip13_ok (by grind) (by grind)
  by_cases h14 : 1 / 16384 ≤ p; · exact hstrip 14 stripTree14 (by decide) (by decide) strip14_ok (by grind) (by grind)
  by_cases h15 : 1 / 32768 ≤ p; · exact hstrip 15 stripTree15 (by decide) (by decide) strip15_ok (by grind) (by grind)
  exact hstrip 16 stripTree16 (by decide) (by decide) strip16_ok (by grind) (by grind)

/-- **Lemma `dual` (Continuous Inequality):** For every allowed rational transition `(p, d)`,
    there exist `a, b ≥ 0` with `(1 + a)⁻⁹ + (1 + b)⁻⁹ ≤ 2 ρ¹⁰` and
    `a A(p - d) + b A(p + d) ≤ L(p, d)`. -/
theorem lemma_dual {p d : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd0 : 0 ≤ d) (hdp : d ≤ p) (hd1 : p + d ≤ 1) :
    ∃ a b : Rat, 0 ≤ a ∧ 0 ≤ b ∧
      ((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹ ≤ 2 * rho ^ 10 ∧
      a • ARat (p - d) + b • ARat (p + d) ≤ LRat p d := by
  have hmain : ∃ a b : Rat, 0 ≤ a ∧ 0 ≤ b ∧
      ((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹ ≤ 2 * rho ^ 10 ∧ 0 ≤ BRat p d a b := by
    by_cases hp : p ≤ 1 / 2
    · exact lemma_dual_half hp0 hp hd0 hdp
    · obtain ⟨a, b, ha, hb, hwt, hB⟩ :=
        lemma_dual_half (p := 1 - p) (d := d) (by grind) (by grind) hd0 (by grind)
      refine ⟨b, a, hb, ha, by rwa [Rat.add_comm], ?_⟩
      rwa [← BRat_symm]
  obtain ⟨a, b, ha, hb, hwt, hB⟩ := hmain
  refine ⟨a, b, ha, hb, hwt, ?_⟩
  rw [← qreal_sub_nonneg_iff]
  unfold BRat at hB
  rwa [QReal.sub_eq_add_neg, QReal.sub_eq_add_neg, QReal.add_assoc, ← QReal.neg_add,
       ← QReal.sub_eq_add_neg] at hB

end SubtreeBudgetDual

end
