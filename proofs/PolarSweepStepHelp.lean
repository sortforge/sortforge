module

public import PolarSweepCert
public import PolarSweepLocal
public import ReserveLiftWindow

/-!
# `PolarSweepStepHelp`: Disjoint-Window Pass & Local-Window Wrapper for Lemma 3

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides:
1. `exists_disjoint_windows_pass`: executes independent local-window sorters on pairwise
   disjoint windows simultaneously with additive gate count.
2. `local_window_at`: instantiates `PolarSweepLocal.exists_local_window_net` at the `m = 64`
   parameters of `PolarSweepCert` (`cutError < D / 8`, cost `≤ treePrice * n`).
3. `countZerosRange_applyCEs_suffix_le`: standard networks never increase suffix zeros.
-/

@[expose] public section

namespace PolarSweepStepHelp

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepCert PolarSweepLocal

theorem cutError_congr {n : Nat} {u1 u2 : Nat → Bool}
    (h : ∀ i, i < n → u1 i = u2 i) : cutError n u1 = cutError n u2 := by
  have hz : countZerosRange 0 n u1 = countZerosRange 0 n u2 :=
    countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact h i hi
  have hz_le : countZerosRange 0 n u1 ≤ n := countZerosRange_le 0 n u1
  unfold cutError; rw [hz]
  exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact h i (by omega)

theorem countZerosRange_applyCEs_suffix_le {M U : Nat} (hUM : U ≤ M)
    {net : List (Nat × Nat)} (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < M) (u : Nat → Bool) :
    countZerosRange U (M - U) (applyCEs net u) ≤ countZerosRange U (M - U) u := by
  have hcons := countOnesRange_applyCEs_conserved (start := 0) (len := M)
    (fun g hg => by have := hstd g hg; omega) u
  have hpre := countOnesRange_applyCEs_prefix_le (c := U) (fun g hg => (hstd g hg).1) u
  have hsp1 := countOnesRange_split 0 U (M - U) (applyCEs net u)
  have hsp2 := countOnesRange_split 0 U (M - U) u
  rw [Nat.zero_add, Nat.add_sub_of_le hUM] at hsp1 hsp2
  have ha1 := countOnesRange_add_zeros U (M - U) (applyCEs net u)
  have ha2 := countOnesRange_add_zeros U (M - U) u
  omega

private theorem applyCEs_congr_gates {gs : List (Nat × Nat)} {P : Nat → Prop}
    (hin : ∀ g ∈ gs, P g.1 ∧ P g.2) {u1 u2 : Nat → Bool}
    (heq : ∀ i, P i → u1 i = u2 i) : ∀ i, P i → applyCEs gs u1 i = applyCEs gs u2 i := by
  induction gs generalizing u1 u2 with
  | nil => exact heq
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hin (a, b) (List.Mem.head _)
    exact ih (fun x hx => hin x (List.Mem.tail _ hx)) fun i hi => by
      unfold applyCE; rw [heq a hg.1, heq b hg.2, heq i hi]

theorem exists_disjoint_windows_pass {M : Nat} {C : Rat}
    (wins : List (Nat × Nat))
    (hvalid : ∀ w ∈ wins, w.1 + w.2 ≤ M)
    (hdisj : wins.Pairwise fun w1 w2 => w1.1 + w1.2 ≤ w2.1 ∨ w2.1 + w2.2 ≤ w1.1)
    (F : List (Nat → Bool)) (B : Nat)
    (hwin : ∀ w ∈ wins, ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < w.2) ∧
      (net.length : Rat) ≤ C * (w.2 : Rat) ∧
      ∀ x ∈ F, cutError w.2 (applyCEs net (fun i => x (w.1 + i))) < B) :
    ∃ passNet : List (Nat × Nat),
      (∀ g ∈ passNet, g.1 < g.2 ∧ g.2 < M) ∧
      (∀ g ∈ passNet, ∃ w ∈ wins, w.1 ≤ g.1 ∧ g.2 < w.1 + w.2) ∧
      (passNet.length : Rat) ≤ C * (((wins.map Prod.snd).sum : Nat) : Rat) ∧
      ∀ w ∈ wins, ∀ x ∈ F, cutError w.2 (fun i => applyCEs passNet x (w.1 + i)) < B := by
  induction wins with
  | nil =>
    refine ⟨[], fun _ h => (by cases h), fun _ h => (by cases h), by simp, fun _ h => (by cases h)⟩
  | cons w rest ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨net, hnet_val, hnet_len, hnet_ok⟩ := hwin w (List.Mem.head _)
    obtain ⟨rnet, hrnet_val, hrnet_in, hrnet_len, hrnet_ok⟩ :=
      ih (fun u hu => hvalid u (List.Mem.tail _ hu)) hdisj.2 (fun u hu => hwin u (List.Mem.tail _ hu))
    have hwM := hvalid w (List.Mem.head _)
    let shNet := shiftNet w.1 net
    have hsh_val : ∀ g ∈ shNet, g.1 < g.2 ∧ g.2 < M := fun g hg => by
      dsimp only [shNet] at hg; rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
      have := hnet_val g' hg'; exact ⟨by omega, by omega⟩
    have hsh_in : ∀ g ∈ shNet, w.1 ≤ g.1 ∧ g.2 < w.1 + w.2 := fun g hg => by
      dsimp only [shNet] at hg; rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
      have := hnet_val g' hg'; exact ⟨by omega, by omega⟩
    have hpass_len : ((shNet ++ rnet).length : Rat) ≤ C * (((((w :: rest).map Prod.snd).sum : Nat) : Rat)) := by
      dsimp only [shNet]
      simp only [List.length_append, shiftNet_length, List.map_cons, List.sum_cons, Rat.natCast_add]
      suffices ∀ a b x y : Rat, a ≤ C * x → b ≤ C * y → a + b ≤ C * (x + y) from
        this (net.length : Rat) (rnet.length : Rat) (w.2 : Rat) (((rest.map Prod.snd).sum : Nat) : Rat) hnet_len hrnet_len
      intro a b x y ha hb; grind
    refine ⟨shNet ++ rnet, fun g hg => (List.mem_append.mp hg).elim (hsh_val g) (hrnet_val g),
      fun g hg => (List.mem_append.mp hg).elim
        (fun h => ⟨w, List.Mem.head _, hsh_in g h⟩)
        (fun h => let ⟨u, hu, h1, h2⟩ := hrnet_in g h; ⟨u, List.Mem.tail _ hu, h1, h2⟩),
      hpass_len, fun u hu x hx => ?_⟩
    cases hu with
    | head =>
      have heq : ∀ i, i < w.2 → applyCEs (shNet ++ rnet) x (w.1 + i) = applyCEs net (fun j => x (w.1 + j)) i := fun i hi => by
        rw [applyCEs_append]
        have hfr : applyCEs rnet (applyCEs shNet x) (w.1 + i) = applyCEs shNet x (w.1 + i) :=
          applyCEs_frame rnet _ (w.1 + i) fun g hg => by
            obtain ⟨u', hu', h1, h2⟩ := hrnet_in g hg
            have hgv := hrnet_val g hg; have hd := hdisj.1 u' hu'; omega
        rw [hfr]; exact applyCEs_shiftNet w.1 net x i
      rw [cutError_congr heq]; exact hnet_ok x hx
    | tail _ hu_rest =>
      let P : Nat → Prop := fun idx => ∃ u' ∈ rest, u'.1 ≤ idx ∧ idx < u'.1 + u'.2
      have hPin : ∀ g ∈ rnet, P g.1 ∧ P g.2 := fun g hg => by
        obtain ⟨u', hu', h1, h2⟩ := hrnet_in g hg
        have hgv := hrnet_val g hg
        exact ⟨⟨u', hu', h1, by omega⟩, ⟨u', hu', by omega, h2⟩⟩
      have hPeq : ∀ idx, P idx → applyCEs shNet x idx = x idx := fun idx ⟨u', hu', h1, h2⟩ =>
        applyCEs_frame shNet x idx fun g hg => by
          have := hsh_in g hg; have := hsh_val g hg; have hd := hdisj.1 u' hu'; omega
      have heq : ∀ i, i < u.2 → applyCEs (shNet ++ rnet) x (u.1 + i) = applyCEs rnet x (u.1 + i) := fun i hi => by
        rw [applyCEs_append]
        exact applyCEs_congr_gates hPin hPeq (u.1 + i) ⟨u, hu_rest, by omega, by omega⟩
      rw [cutError_congr heq]; exact hrnet_ok u hu_rest x hx

theorem local_window_at {e kT n : Nat} (he : d0 ≤ e)
    (hn_pos : 0 < n) (hdvd : 2 ^ d0 ∣ n)
    (hn_le : n ≤ A0 * (2 ^ e * 2 ^ kT))
    (hn_ge : 2 ^ e * 2 ^ kT ≤ n)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hFln : ln (F.length : Rat) ≤ QReal.ofRat ((16 * 2 ^ kT : Nat) : Rat)) :
    let D := 2 ^ (e - b0) * 2 ^ kT
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) ∧
      (net.length : Rat) ≤ treePrice * (n : Rat) ∧
      ∀ x ∈ F, cutError n (applyCEs net x) < D / 8 := by
  let T0 := 2 ^ kT; let E := 2 ^ e * T0; let D := 2 ^ (e - b0) * T0
  have hT0_pos : 1 ≤ T0 := Nat.pow_pos (by decide)
  have hE_eq : E = 2 ^ b0 * D := by
    calc E = 2 ^ (b0 + (e - b0)) * T0 := by
          dsimp only [E]; rw [show b0 + (e - b0) = e by have := step_exp_bounds; omega]
      _ = 2 ^ b0 * D := by dsimp only [D]; rw [Nat.pow_add, Nat.mul_assoc]
  have hD_pos : 0 < D := Nat.mul_pos (Nat.pow_pos (by decide)) hT0_pos
  have hD16 : 16 * (D / 16) = D := by
    have hex : 4 ≤ e - b0 := by have := step_exp_bounds; omega
    have hpow : 2 ^ (e - b0) = 16 * 2 ^ (e - b0 - 4) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (e - b0 - 4) = e - b0 by omega]
    dsimp only [D]; rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  let r : Rat := (D : Rat) / 64; let s : Rat := (D : Rat) / 64; let δ : Rat := s / (n : Rat)
  have hnrat : (0 : Rat) < (n : Rat) := rat_natCast_pos hn_pos
  have hDrat : (0 : Rat) < (D : Rat) := rat_natCast_pos hD_pos
  have hr0 : 0 ≤ r := by dsimp only [r]; grind
  have hs0 : 0 < s := by dsimp only [s]; grind
  have hδ : 0 < δ := rat_div_pos hs0 hnrat
  have hA0_pow : A0 = 2 ^ 108 := by rw [A0_val]
  have h4096_n_le_D2 : 4096 * n ≤ D * D := by
    have h1 : 4096 * n ≤ 2 ^ 120 * E := by
      calc 4096 * n ≤ 4096 * (A0 * E) := Nat.mul_le_mul_left 4096 hn_le
        _ = (4096 * A0) * E := (Nat.mul_assoc _ _ _).symm
        _ = 2 ^ 120 * E := by rw [hA0_pow, show 4096 = 2 ^ 12 by decide, ← Nat.pow_add]
    have h2 : 2 ^ 120 * E ≤ D * D := by
      have hex : 120 + e ≤ (e - b0) + (e - b0) := by have := step_exp_bounds; omega
      calc 2 ^ 120 * E = 2 ^ (120 + e) * T0 := by dsimp only [E]; rw [← Nat.mul_assoc, ← Nat.pow_add]
        _ ≤ 2 ^ ((e - b0) + (e - b0)) * T0 := Nat.mul_le_mul_right T0 (Nat.pow_le_pow_right (by decide) hex)
        _ ≤ 2 ^ ((e - b0) + (e - b0)) * (T0 * T0) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T0 hT0_pos)
        _ = D * D := by dsimp only [D]; rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.le_trans h1 h2
  have hr2 : (n : Rat) ≤ r * r := by
    have hrat := Rat.natCast_le_natCast.mpr h4096_n_le_D2
    rw [Rat.natCast_mul, Rat.natCast_mul] at hrat
    suffices ∀ a d : Rat, 4096 * a ≤ d * d → a ≤ (d / 64) * (d / 64) from this (n : Rat) (D : Rat) hrat
    intro a d h; grind
  have h4nK : 4 * (n : Rat) / ((2 ^ h0 : Nat) : Rat) ≤ (D : Rat) / 64 := by
    have hnat : 256 * n ≤ 2 ^ h0 * D := by
      have h1 : 256 * n ≤ 2 ^ 116 * E := by
        calc 256 * n ≤ 256 * (A0 * E) := Nat.mul_le_mul_left 256 hn_le
          _ = (256 * A0) * E := (Nat.mul_assoc _ _ _).symm
          _ = 2 ^ 116 * E := by rw [hA0_pow, show 256 = 2 ^ 8 by decide, ← Nat.pow_add]
      have h2 : 2 ^ 116 * E ≤ 2 ^ h0 * D := by
        have hex : 116 + b0 ≤ h0 := by have := step_exp_bounds; omega
        rw [hE_eq, ← Nat.mul_assoc, ← Nat.pow_add]; exact Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hex)
      exact Nat.le_trans h1 h2
    have hKpos : (0 : Rat) < ((2 ^ h0 : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    have hrat := Rat.natCast_le_natCast.mpr hnat
    rw [Rat.natCast_mul, Rat.natCast_mul] at hrat
    refine (rat_div_le_iff hKpos).mpr ?_
    suffices ∀ a k d : Rat, 256 * a ≤ k * d → 4 * a ≤ d / 64 * k from this (n : Rat) ((2 ^ h0 : Nat) : Rat) (D : Rat) hrat
    intro a k d h; grind
  have ht_le : 4 * (n : Rat) / ((2 ^ h0 : Nat) : Rat) + r + s ≤ ((D / 16 : Nat) : Rat) := by
    have h16 : (16 : Rat) * ((D / 16 : Nat) : Rat) = (D : Rat) := by
      have := congrArg (fun k : Nat => (k : Rat)) hD16; rwa [Rat.natCast_mul] at this
    suffices ∀ x d q : Rat, 0 < d → x ≤ d / 64 → 16 * q = d → x + d / 64 + d / 64 ≤ q from
      this (4 * (n : Rat) / ((2 ^ h0 : Nat) : Rat)) (D : Rat) ((D / 16 : Nat) : Rat) hDrat h4nK h16
    intro x d q hd hx hq; grind
  have hbad : ln (2 * (F.length : Rat)) + QReal.ofRat (-s * (δ - δ ^ 2 / 2) + (n : Rat) * mgfConst δ) ≤ QReal.ofRat (-1) := by
    have hlnF : ln (2 * (F.length : Rat)) ≤ QReal.ofRat (1 + (16 * T0 : Nat)) := by
      rw [ln_mul (by grind) (rat_natCast_pos hFpos), QReal.ofRat_add]
      exact QReal.add_le_add ln_two_le_one hFln
    have hD_le_n : D ≤ n := by
      have : D ≤ 2 ^ b0 * D := Nat.le_mul_of_pos_left D (Nat.pow_pos (by decide))
      rw [← hE_eq] at this; exact Nat.le_trans this hn_ge
    have hδ_le : δ ≤ 1 / 64 := by
      have hdn : (D : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hD_le_n
      dsimp only [δ, s]; rw [rat_div_div (by grind) (by grind)]
      refine (rat_div_le_iff (by suffices ∀ a : Rat, 0 < a → 0 < 64 * a from this _ hnrat; intro a ha; grind)).mpr ?_
      suffices ∀ d a : Rat, d ≤ a → d ≤ 1 / 64 * (64 * a) from this _ _ hdn
      intro d a h; grind
    have hδ_coeff : -s * (δ - δ ^ 2 / 2) + (n : Rat) * mgfConst δ ≤ -(1 / 2 : Rat) * (s * s / (n : Rat)) := by
      have hsn : s = (n : Rat) * δ := by
        dsimp only [δ]; rw [Rat.mul_comm, rat_div_mul_cancel (by suffices ∀ a : Rat, 0 < a → a ≠ 0 from this _ hnrat; intro a ha; grind)]
      have hss : s * s / (n : Rat) = (n : Rat) * δ ^ 2 := by
        rw [hsn]
        suffices ∀ a x : Rat, 0 < a → a * x * (a * x) / a = a * x ^ 2 from this (n : Rat) δ hnrat
        intro a x ha; rw [show a * x * (a * x) = a * x ^ 2 * a by grind, rat_mul_div_cancel (by grind)]
      rw [hss, hsn]; unfold mgfConst
      suffices ∀ a x : Rat, 0 < a → 0 < x → x ≤ 1 / 64 →
          -(a * x) * (x - x ^ 2 / 2) + a * (x ^ 2 / 8 + x ^ 3 / 3) ≤ -(1 / 2 : Rat) * (a * x ^ 2) from
        this (n : Rat) δ hnrat hδ hδ_le
      intro a x ha hx hxle
      have hx2 : 0 ≤ x ^ 2 := rat_pow_nonneg (by grind) 2
      have hx3 : x ^ 3 ≤ (1 / 64 : Rat) * x ^ 2 := by
        rw [show x ^ 3 = x ^ 2 * x by grind]; have := rat_mul_le_mul_of_nonneg_right hxle hx2; grind
      have hax2 : 0 ≤ a * x ^ 2 := rat_mul_nonneg (by grind) hx2
      have hax3 : a * x ^ 3 ≤ a * ((1 / 64 : Rat) * x ^ 2) := by
        rw [Rat.mul_comm a (x ^ 3), Rat.mul_comm a _]; exact rat_mul_le_mul_of_nonneg_right hx3 (by grind)
      grind
    have hratio : (1024 : Rat) * (T0 : Rat) ≤ s * s / (n : Rat) := by
      have hnat : 1024 * T0 * (4096 * n) ≤ D * D := by
        have h1 : 1024 * T0 * (4096 * n) ≤ 2 ^ (130 + e) * (T0 * T0) := by
          calc 1024 * T0 * (4096 * n) = (1024 * 4096) * T0 * n := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (1024 * 4096) * T0 * (A0 * (2 ^ e * T0)) := Nat.mul_le_mul_left _ hn_le
            _ = (1024 * 4096 * A0 * 2 ^ e) * (T0 * T0) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 2 ^ (130 + e) * (T0 * T0) := by rw [hA0_pow, show 1024 * 4096 * 2 ^ 108 = 2 ^ 130 by decide, ← Nat.pow_add]
        have h2 : 2 ^ (130 + e) * (T0 * T0) ≤ D * D := by
          have hex : 130 + e ≤ (e - b0) + (e - b0) := by have := step_exp_bounds; omega
          calc 2 ^ (130 + e) * (T0 * T0) ≤ 2 ^ ((e - b0) + (e - b0)) * (T0 * T0) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)
            _ = D * D := by dsimp only [D]; rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        exact Nat.le_trans h1 h2
      have hrat := Rat.natCast_le_natCast.mpr hnat
      simp only [Rat.natCast_mul] at hrat
      dsimp only [s]; refine (rat_le_div_iff hnrat).mpr ?_
      suffices ∀ t a d : Rat, 1024 * t * (4096 * a) ≤ d * d → 1024 * t * a ≤ d / 64 * (d / 64) from
        this (T0 : Rat) (n : Rat) (D : Rat) hrat
      intro t a d h; grind
    have hcoeff_le : -s * (δ - δ ^ 2 / 2) + (n : Rat) * mgfConst δ ≤ -(512 : Rat) * (T0 : Rat) := by
      refine Rat.le_trans hδ_coeff ?_
      suffices ∀ t x : Rat, 1024 * t ≤ x → -(1 / 2 : Rat) * x ≤ -512 * t from this (T0 : Rat) (s * s / (n : Rat)) hratio
      intro t x h; grind
    have htot := QReal.add_le_add hlnF (QReal.ofRat_le_ofRat.mpr hcoeff_le)
    rw [← QReal.ofRat_add] at htot
    refine QReal.le_trans htot (QReal.ofRat_le_ofRat.mpr ?_)
    have hT0r : (1 : Rat) ≤ (T0 : Rat) := Rat.natCast_le_natCast.mpr hT0_pos
    rw [Rat.natCast_mul, show ((16 : Nat) : Rat) = 16 from rfl]
    suffices ∀ t : Rat, 1 ≤ t → 1 + 16 * t + -(512 : Rat) * t ≤ -1 from this (T0 : Rat) hT0r
    intro t ht; grind
  have htree_lt : (((h0 : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m0 + 1 : Nat) : Rat) * (1 + 524288)) < 4 * ((2 ^ m0 : Nat) : Rat) := by
    have h := two_mul_treePrice_lt_four_b
    unfold treePrice gammaLo at h
    have hb_eq : b0 = 2 ^ m0 := rfl
    rw [hb_eq] at h
    suffices ∀ x y : Rat, 2 * (x / 2) < y → x < y from this _ _ h
    intro x y hxy; grind
  obtain ⟨net, hval, hlen, hok⟩ := exists_local_window_net (m := m0) (h := h0) (K := 2 ^ h0) (d := d0)
    (by decide) rfl rfl rfl hn_pos hdvd ln2Lo_gt_half ln2Lo_le_ln2 htree_lt
    hr0 hr2 hs0 ht_le hδ F hFpos hbad
  refine ⟨net, hval, ?_, fun x hx => ?_⟩
  · unfold treePrice gammaLo; exact hlen
  · change cutError n (applyCEs net x) < D / 8; have := hok x hx; omega

theorem list_sum_map_const (k c : Nat) : (((List.range k).map fun _ => c).sum) = k * c := by
  induction k with
  | zero => simp
  | succ t ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]

theorem pairwise_range_windows {k : Nat} (f : Nat → Nat × Nat)
    (hstep : ∀ i j, i < j → j < k → (f i).1 + (f i).2 ≤ (f j).1) :
    ((List.range k).map f).Pairwise fun w1 w2 => w1.1 + w1.2 ≤ w2.1 ∨ w2.1 + w2.2 ≤ w1.1 := by
  suffices ∀ l : List Nat, l.Pairwise (· < ·) → (∀ i ∈ l, i < k) →
      (l.map f).Pairwise fun w1 w2 => w1.1 + w1.2 ≤ w2.1 ∨ w2.1 + w2.2 ≤ w1.1 from
    this (List.range k) List.pairwise_lt_range fun _ h => List.mem_range.mp h
  intro l; induction l with
  | nil => intros; exact List.Pairwise.nil
  | cons a as ih =>
    intro hp hlt; rw [List.pairwise_cons] at hp; rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun w hw => ?_, ih hp.2 fun i hi => hlt i (List.Mem.tail _ hi)⟩
    rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
    exact Or.inl (hstep a b (hp.1 b hb) (hlt b (List.Mem.tail _ hb)))

theorem countZeros_conserved {N : Nat} {net : List (Nat × Nat)}
    (hval : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (x : Nat → Bool) :
    countZerosRange 0 N (applyCEs net x) = countZerosRange 0 N x := by
  have h1 := countOnesRange_applyCEs_conserved (start := 0) (len := N)
    (fun g hg => by have := hval g hg; omega) x
  have h2 := countOnesRange_add_zeros 0 N (applyCEs net x)
  have h3 := countOnesRange_add_zeros 0 N x; omega

theorem treePrice_nonneg : (0 : Rat) ≤ treePrice := by
  unfold treePrice gammaLo ln2Lo m0; rw [h0_val]; grind

end PolarSweepStepHelp

end
