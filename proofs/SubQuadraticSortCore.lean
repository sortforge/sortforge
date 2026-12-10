module

public import SubQuadraticSortCert
public import SubQuadraticSortBase
public import SubQuadraticSortWrap
public import SubQuadraticSortCHWrap
public import SubQuadraticSortZigZag

/-!
# SubQuadraticSortCore: Concrete Instantiation of the All-`2^m` `O(N log2 N)` Sorting Network Records

Pure core Lean 4.35.0 (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):
1. `exists_unconditional_nlogn_sort` (`CHmix5-R5-ZZ`): unconditional all-`m` sorting network on `2^m`
   wires with `2000 * net.length ≤ 129300 * m * 2^m` (`≤ 64.65 N log2 N`, `C0 = 0`).
2. `exists_unconditional_beats_quarter_nlog2sq`: strict `< 0.25 N (log2 N)^2` crossover for all
   `m ≥ 256` (`4 * net.length < m * m * 2^m`).
3. `exists_ramanujan_nlogn_sort` (`RamEvS-R3-4SW`): assuming `HasBalancedRamanujanHalvers`, all-`m`
   sorting network on `2^m` wires with `21 * net.length ≤ 3499 * m * 2^m` (`≤ 166.62 N log2 N`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SubQuadraticSortCore

open HalverCore AlgebraicHalvers SubQuadraticSortCert SubQuadraticSortBase
open SubQuadraticSortWrap SubQuadraticSortCHWrap SubQuadraticSortZigZag

/-! ### Section 0: Chunk-Stitching & Algebraic Helpers -/

private theorem allRange_merge {a b c : Nat} {p : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < b → p i = true)
    (h2 : allRange b c p = true) :
    ∀ i, a ≤ i → i < c → p i = true := by
  intro i ha hc
  by_cases hlt : i < b
  · exact h1 i ha hlt
  · exact allRange_true h2 i (by omega) hc

private theorem allRange_4 {n0 n1 n2 n3 n4 : Nat} {p : Nat → Bool}
    (h0 : allRange n0 n1 p = true) (h1 : allRange n1 n2 p = true)
    (h2 : allRange n2 n3 p = true) (h3 : allRange n3 n4 p = true) :
    ∀ i, n0 ≤ i → i < n4 → p i = true :=
  allRange_merge (allRange_merge (allRange_merge (allRange_true h0) h1) h2) h3

private theorem allRange_16 {p : Nat → Bool}
    (h0 : allRange 0 16 p = true) (h1 : allRange 16 32 p = true)
    (h2 : allRange 32 48 p = true) (h3 : allRange 48 64 p = true)
    (h4 : allRange 64 80 p = true) (h5 : allRange 80 96 p = true)
    (h6 : allRange 96 112 p = true) (h7 : allRange 112 128 p = true)
    (h8 : allRange 128 144 p = true) (h9 : allRange 144 160 p = true)
    (h10 : allRange 160 176 p = true) (h11 : allRange 176 192 p = true)
    (h12 : allRange 192 208 p = true) (h13 : allRange 208 224 p = true)
    (h14 : allRange 224 240 p = true) (h15 : allRange 240 256 p = true) :
    ∀ i, i < 256 → p i = true := by
  have hA := allRange_4 h0 h1 h2 h3
  have hB := allRange_merge (allRange_merge (allRange_merge (allRange_merge hA h4) h5) h6) h7
  have hC := allRange_merge (allRange_merge (allRange_merge (allRange_merge hB h8) h9) h10) h11
  have hD := allRange_merge (allRange_merge (allRange_merge (allRange_merge hC h12) h13) h14) h15
  exact fun i hi => hD i (Nat.zero_le i) hi

private theorem verifyCurveChunk_true_mem {d G packed lo hi i : Nat}
    (h : verifyCurveChunk true d 1 1 1 1 G packed lo hi = true) :
    lo ≤ i → i < hi →
    let v := getCol BITS_V MASK_V packed i
    (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
    (match i with
      | 0 => true
      | _ =>
        let xSC := ceilDiv (i * SC) G
        let cap := natMin SC (ceilDiv xSC 2)
        Nat.ble cap v || chEntryOk d 1 1 100 33 SC xSC v) = true := by
  intro hlo hhi
  have hi' := allRange_true h i hlo hhi
  dsimp only at hi'
  simp only [Bool.and_eq_true, eagerReduce_eq, nat_mul_eq, nat_sub_eq, Nat.mul_one] at hi'
  exact hi'

private theorem verifyCurveChunk_false_mem {d knum kden xnum xden G packed lo hi i : Nat}
    (h : verifyCurveChunk false d knum kden xnum xden G packed lo hi = true) :
    lo ≤ i → i < hi →
    let v := getCol BITS_V MASK_V packed i
    (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
    (match i with
      | 0 => true
      | _ =>
        let xSC := ceilDiv (i * xnum * SC) (G * xden)
        let cap := natMin (ceilDiv (knum * SC) kden) xSC
        Nat.ble cap v || chEntryOk d knum kden 400 199 SC xSC v) = true := by
  intro hlo hhi
  have hi' := allRange_true h i hlo hhi
  dsimp only at hi'
  simp only [Bool.and_eq_true, eagerReduce_eq, nat_mul_eq, nat_sub_eq] at hi'
  exact hi'

private theorem curve400_of_chunks {d packed : Nat}
    (h0 : verifyCurveChunk true d 1 1 1 1 400 packed 0 100 = true)
    (h1 : verifyCurveChunk true d 1 1 1 1 400 packed 100 200 = true)
    (h2 : verifyCurveChunk true d 1 1 1 1 400 packed 200 300 = true)
    (h3 : verifyCurveChunk true d 1 1 1 1 400 packed 300 400 = true)
    (h4 : verifyCurveChunk true d 1 1 1 1 400 packed 400 401 = true) :
    ∀ i, i ≤ 400 →
      let v := getCol BITS_V MASK_V packed i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * SC) 400
          let cap := natMin SC (ceilDiv xSC 2)
          Nat.ble cap v || chEntryOk d 1 1 100 33 SC xSC v) = true := by
  intro i hi
  by_cases c0 : i < 100
  · exact verifyCurveChunk_true_mem h0 (Nat.zero_le _) c0
  · by_cases c1 : i < 200
    · exact verifyCurveChunk_true_mem h1 (by omega) c1
    · by_cases c2 : i < 300
      · exact verifyCurveChunk_true_mem h2 (by omega) c2
      · by_cases c3 : i < 400
        · exact verifyCurveChunk_true_mem h3 (by omega) c3
        · exact verifyCurveChunk_true_mem h4 (by omega) (by omega)

private theorem curve200_of_chunks {d knum kden xnum xden packed : Nat}
    (h0 : verifyCurveChunk false d knum kden xnum xden 200 packed 0 100 = true)
    (h1 : verifyCurveChunk false d knum kden xnum xden 200 packed 100 200 = true)
    (h2 : verifyCurveChunk false d knum kden xnum xden 200 packed 200 201 = true) :
    ∀ i, i ≤ 200 →
      let v := getCol BITS_V MASK_V packed i
      (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
      (match i with
        | 0 => true
        | _ =>
          let xSC := ceilDiv (i * xnum * SC) (200 * xden)
          let cap := natMin (ceilDiv (knum * SC) kden) xSC
          Nat.ble cap v || chEntryOk d knum kden 400 199 SC xSC v) = true := by
  intro i hi
  by_cases c0 : i < 100
  · exact verifyCurveChunk_false_mem h0 (Nat.zero_le _) c0
  · by_cases c1 : i < 200
    · exact verifyCurveChunk_false_mem h1 (by omega) c1
    · exact verifyCurveChunk_false_mem h2 (by omega) (by omega)

private theorem chain_muSC {x y c z k : Nat}
    (h1 : x * SC ≤ y * k) (h2 : z * SC ≤ c * x) :
    z * SC ≤ muSC y c * k := by
  have hSC_pos : 0 < SC := by decide
  apply Nat.le_of_mul_le_mul_right _ hSC_pos
  calc z * SC * SC ≤ (c * x) * SC := Nat.mul_le_mul_right SC h2
    _ = c * (x * SC) := Nat.mul_assoc ..
    _ ≤ c * (y * k) := Nat.mul_le_mul_left c h1
    _ = (y * c) * k := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (SC * muSC y c) * k := Nat.mul_le_mul_right k (muSC_spec y c)
    _ = muSC y c * k * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem sumFin_le_const {n C : Nat} {f : Nat → Nat}
    (h : ∀ r, r < n → f r ≤ C) :
    sumFin n f ≤ n * C := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, Nat.add_mul, Nat.one_mul]
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumFin_mul_left (c n : Nat) (f : Nat → Nat) :
    c * sumFin n f = sumFin n (fun r => c * f r) := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, Nat.mul_add, ih]

private theorem sumFin_add_fn (n : Nat) (f g : Nat → Nat) :
    sumFin n (fun r => f r + g r) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih]; omega

private theorem pow2_lt_iff_exp_lt {e k : Nat} (h : 2 ^ e < 2 ^ k) : e < k := by
  apply Classical.byContradiction; intro hge
  have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : k ≤ e)
  omega

private theorem pow2_dvd_iff_exp_le {k e : Nat} (h : 2 ^ k ∣ 2 ^ e) : k ≤ e := by
  have hle := Nat.le_of_dvd (Nat.two_pow_pos e) h
  apply Classical.byContradiction; intro hgt
  have := Nat.pow_lt_pow_right (a := 2) (by omega) (by omega : e < k)
  omega

/-! ### Section 1: Record 1 — Unconditional Pure-`Nat` `CHmix5-R5-ZZ` (`≤ 64.65 N log2 N`) -/

private def chCore0 : CHCoreSpec where
  invb := 2; s1 := 4; s2 := 4
  dA1 := 24; dA2 := 19; dH1 := 16; dB1 := 18; dB2 := 12
  crADn := 251658; crAUp := 251659; crtDn := 471859; crtUp := 471860
  x2m1 := 62241; coDx := 126514
  P1 := CHmix5_slope_0_P; tinyA1 := 27; boxes1 := CHmix5_slope_0_boxes
  P2 := CHmix5_slope_1_P; tinyA2 := 279; boxes2 := CHmix5_slope_1_boxes
  cCA1P := CHmix5_cCA1_0; cCH1P := CHmix5_cCH1_0
  coreNum := 41; coreDen := 1
  hinvb_pow := ⟨1, rfl⟩
  hs1_pow := ⟨2, by omega, rfl⟩
  hs2_pow := ⟨2, by omega, rfl⟩
  hdA1 := (by omega)
  hdA2 := (by omega)
  hdH1 := (by omega)
  hdB1 := (by omega)
  hdB2 := (by omega)
  hdvd_H1 := ⟨⟨2, rfl⟩, ⟨8, rfl⟩⟩
  hdvd_B1 := ⟨6, rfl⟩
  hdvd_B2 := ⟨4, rfl⟩
  hcrA_le := (by omega)
  hcrt_le := (by omega)
  hcrt_lt := (by decide)
  hP1_le := (by decide)
  hP2_le := (by decide)
  hcoDx_le := (by decide)
  hs1_x2m1 := by decide
  hs2_dx := by decide
  hfp := by decide
  hchH1 := by decide +kernel
  hpeelB1 := CHmix5_core0_peelB1_ok
  hpeelB2 := CHmix5_core0_peelB2_ok
  hslope1 := CHmix5_slope_0_ok
  hslope2 := CHmix5_slope_1_ok
  hboxes1_lt := by decide
  hboxes2_lt := by decide
  htiny1_lt := by decide
  htiny2_lt := by decide
  hsmall_s := by decide
  hcurveCA1 := curve200_of_chunks CHmix5_cCA1_0_ok_0 CHmix5_cCA1_0_ok_100 CHmix5_cCA1_0_ok_200
  hcurveCH1 := curve200_of_chunks CHmix5_cCH1_0_ok_0 CHmix5_cCH1_0_ok_100 CHmix5_cCH1_0_ok_200
  hcoreDen_pos := by omega
  hcost_rec := fun nA hdiv => by
    rcases hdiv with ⟨q, rfl⟩
    have h1 : 2 * 4 * 4 * q = 32 * q := by omega
    rw [h1]; omega
  hbase_cost := fun e hd hlt => by
    have h1 : 1 ≤ e := pow2_dvd_iff_exp_le (k := 1) hd
    have h2 : e < 5 := pow2_lt_iff_exp_lt (k := 5) hlt
    have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩

private def chCore1 : CHCoreSpec where
  invb := 1; s1 := 4; s2 := 4
  dA1 := 21; dA2 := 11; dH1 := 24; dB1 := 15; dB2 := 12
  crADn := 167772; crAUp := 167773; crtDn := 471859; crtUp := 471860
  x2m1 := 39944; coDx := 209914
  P1 := CHmix5_slope_2_P; tinyA1 := 14; boxes1 := CHmix5_slope_2_boxes
  P2 := CHmix5_slope_3_P; tinyA2 := 62; boxes2 := CHmix5_slope_3_boxes
  cCA1P := CHmix5_cCA1_1; cCH1P := CHmix5_cCH1_1
  coreNum := 453; coreDen := 11
  hinvb_pow := ⟨0, rfl⟩
  hs1_pow := ⟨2, by omega, rfl⟩
  hs2_pow := ⟨2, by omega, rfl⟩
  hdA1 := (by omega)
  hdA2 := (by omega)
  hdH1 := (by omega)
  hdB1 := (by omega)
  hdB2 := (by omega)
  hdvd_H1 := ⟨⟨4, rfl⟩, ⟨6, rfl⟩⟩
  hdvd_B1 := ⟨5, rfl⟩
  hdvd_B2 := ⟨4, rfl⟩
  hcrA_le := (by omega)
  hcrt_le := (by omega)
  hcrt_lt := (by decide)
  hP1_le := (by decide)
  hP2_le := (by decide)
  hcoDx_le := (by decide)
  hs1_x2m1 := by decide
  hs2_dx := by decide
  hfp := by decide
  hchH1 := by decide +kernel
  hpeelB1 := CHmix5_core1_peelB1_ok
  hpeelB2 := CHmix5_core1_peelB2_ok
  hslope1 := CHmix5_slope_2_ok
  hslope2 := CHmix5_slope_3_ok
  hboxes1_lt := by decide
  hboxes2_lt := by decide
  htiny1_lt := by decide
  htiny2_lt := by decide
  hsmall_s := by decide
  hcurveCA1 := curve200_of_chunks CHmix5_cCA1_1_ok_0 CHmix5_cCA1_1_ok_100 CHmix5_cCA1_1_ok_200
  hcurveCH1 := curve200_of_chunks CHmix5_cCH1_1_ok_0 CHmix5_cCH1_1_ok_100 CHmix5_cCH1_1_ok_200
  hcoreDen_pos := by omega
  hcost_rec := fun nA hdiv => by
    rcases hdiv with ⟨q, rfl⟩
    have h1 : 1 * 4 * 4 * q = 16 * q := by omega
    rw [h1]; omega
  hbase_cost := fun e _ hlt => by
    have h2 : e < 4 := pow2_lt_iff_exp_lt (k := 4) hlt
    have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩

private def chCore2 : CHCoreSpec where
  invb := 4; s1 := 4; s2 := 4
  dA1 := 15; dA2 := 10; dH1 := 19; dB1 := 24; dB2 := 21
  crADn := 377487; crAUp := 377488; crtDn := 650117; crtUp := 650118
  x2m1 := 91885; coDx := 210395
  P1 := CHmix5_slope_4_P; tinyA1 := 24; boxes1 := CHmix5_slope_4_boxes
  P2 := CHmix5_slope_5_P; tinyA2 := 107; boxes2 := CHmix5_slope_5_boxes
  cCA1P := CHmix5_cCA1_2; cCH1P := CHmix5_cCH1_2
  coreNum := 1261; coreDen := 44
  hinvb_pow := ⟨2, rfl⟩
  hs1_pow := ⟨2, by omega, rfl⟩
  hs2_pow := ⟨2, by omega, rfl⟩
  hdA1 := (by omega)
  hdA2 := (by omega)
  hdH1 := (by omega)
  hdB1 := (by omega)
  hdB2 := (by omega)
  hdvd_H1 := ⟨⟨1, rfl⟩, ⟨19, rfl⟩⟩
  hdvd_B1 := ⟨8, rfl⟩
  hdvd_B2 := ⟨7, rfl⟩
  hcrA_le := (by omega)
  hcrt_le := (by omega)
  hcrt_lt := (by decide)
  hP1_le := (by decide)
  hP2_le := (by decide)
  hcoDx_le := (by decide)
  hs1_x2m1 := by decide
  hs2_dx := by decide
  hfp := by decide
  hchH1 := by decide +kernel
  hpeelB1 := CHmix5_core2_peelB1_ok
  hpeelB2 := CHmix5_core2_peelB2_ok
  hslope1 := CHmix5_slope_4_ok
  hslope2 := CHmix5_slope_5_ok
  hboxes1_lt := by decide
  hboxes2_lt := by decide
  htiny1_lt := by decide
  htiny2_lt := by decide
  hsmall_s := by decide
  hcurveCA1 := curve200_of_chunks CHmix5_cCA1_2_ok_0 CHmix5_cCA1_2_ok_100 CHmix5_cCA1_2_ok_200
  hcurveCH1 := curve200_of_chunks CHmix5_cCH1_2_ok_0 CHmix5_cCH1_2_ok_100 CHmix5_cCH1_2_ok_200
  hcoreDen_pos := by omega
  hcost_rec := fun nA hdiv => by
    rcases hdiv with ⟨q, rfl⟩
    have h1 : 4 * 4 * 4 * q = 64 * q := by omega
    rw [h1]; omega
  hbase_cost := fun e hd hlt => by
    have h1 : 2 ≤ e := pow2_dvd_iff_exp_le (k := 2) hd
    have h2 : e < 6 := pow2_lt_iff_exp_lt (k := 6) hlt
    have hcases : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩

private def chCore3 : CHCoreSpec where
  invb := 4; s1 := 4; s2 := 8
  dA1 := 22; dA2 := 13; dH1 := 19; dB1 := 24; dB2 := 42
  crADn := 377487; crAUp := 377488; crtDn := 650117; crtUp := 650118
  x2m1 := 91885; coDx := 126239
  P1 := CHmix5_slope_6_P; tinyA1 := 37; boxes1 := CHmix5_slope_6_boxes
  P2 := CHmix5_slope_7_P; tinyA2 := 112; boxes2 := CHmix5_slope_7_boxes
  cCA1P := CHmix5_cCA1_3; cCH1P := CHmix5_cCH1_3
  coreNum := 1659; coreDen := 46
  hinvb_pow := ⟨2, rfl⟩
  hs1_pow := ⟨2, by omega, rfl⟩
  hs2_pow := ⟨3, by omega, rfl⟩
  hdA1 := (by omega)
  hdA2 := (by omega)
  hdH1 := (by omega)
  hdB1 := (by omega)
  hdB2 := (by omega)
  hdvd_H1 := ⟨⟨1, rfl⟩, ⟨19, rfl⟩⟩
  hdvd_B1 := ⟨8, rfl⟩
  hdvd_B2 := ⟨6, rfl⟩
  hcrA_le := (by omega)
  hcrt_le := (by omega)
  hcrt_lt := (by decide)
  hP1_le := (by decide)
  hP2_le := (by decide)
  hcoDx_le := (by decide)
  hs1_x2m1 := by decide
  hs2_dx := by decide
  hfp := by decide
  hchH1 := by decide +kernel
  hpeelB1 := CHmix5_core3_peelB1_ok
  hpeelB2 := CHmix5_core3_peelB2_ok
  hslope1 := CHmix5_slope_6_ok
  hslope2 := CHmix5_slope_7_ok
  hboxes1_lt := by decide
  hboxes2_lt := by decide
  htiny1_lt := by decide
  htiny2_lt := by decide
  hsmall_s := by decide
  hcurveCA1 := curve200_of_chunks CHmix5_cCA1_3_ok_0 CHmix5_cCA1_3_ok_100 CHmix5_cCA1_3_ok_200
  hcurveCH1 := curve200_of_chunks CHmix5_cCH1_3_ok_0 CHmix5_cCH1_3_ok_100 CHmix5_cCH1_3_ok_200
  hcoreDen_pos := by omega
  hcost_rec := fun nA hdiv => by
    rcases hdiv with ⟨q, rfl⟩
    have h1 : 4 * 4 * 8 * q = 128 * q := by omega
    rw [h1]; omega
  hbase_cost := fun e hd hlt => by
    have h1 : 2 ≤ e := pow2_dvd_iff_exp_le (k := 2) hd
    have h2 : e < 7 := pow2_lt_iff_exp_lt (k := 7) hlt
    have hcases : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩

private def chStage0 : CHStageSpec where
  s := 8; dA := 11; dH := 24; hasH := true; core := chCore0
  cAP := CHmix5_cA_0; cHP := CHmix5_cH_0
  rIn := 53426; rOut := 17216; rtUp := CHmix5_rtUp; x2m := 13879
  P := CHmix5_slope_8_P; tinyA := 13; boxes := CHmix5_slope_8_boxes
  hs_pow := ⟨3, by omega, rfl⟩
  hdA := by omega
  hH_cfg := Or.inr ⟨rfl, by omega, ⟨3, rfl⟩, by decide +kernel,
    curve200_of_chunks CHmix5_cH_0_ok_0 CHmix5_cH_0_ok_100 CHmix5_cH_0_ok_200⟩
  hnoH_x2m := fun h => by cases h
  hMb_x2m := by decide
  hMb_tot := by decide
  hP_le := by decide
  hsmall_s := by decide
  htiny_lt := by decide
  hboxes_lt := by decide
  hslope := CHmix5_slope_8_ok
  hcurveA := curve200_of_chunks CHmix5_cA_0_ok_0 CHmix5_cA_0_ok_100 CHmix5_cA_0_ok_200

private def chStage1 : CHStageSpec where
  s := 8; dA := 7; dH := 0; hasH := false; core := chCore1
  cAP := CHmix5_cA_1; cHP := 0
  rIn := 17216; rOut := 7059; rtUp := CHmix5_rtUp; x2m := 17216
  P := CHmix5_slope_9_P; tinyA := 34; boxes := CHmix5_slope_9_boxes
  hs_pow := ⟨3, by omega, rfl⟩
  hdA := by omega
  hH_cfg := Or.inl ⟨rfl, rfl⟩
  hnoH_x2m := fun _ => rfl
  hMb_x2m := by decide
  hMb_tot := by decide
  hP_le := by decide
  hsmall_s := by decide
  htiny_lt := by decide
  hboxes_lt := by decide
  hslope := CHmix5_slope_9_ok
  hcurveA := curve200_of_chunks CHmix5_cA_1_ok_0 CHmix5_cA_1_ok_100 CHmix5_cA_1_ok_200

private def chStage2 : CHStageSpec where
  s := 8; dA := 5; dH := 0; hasH := false; core := chCore2
  cAP := CHmix5_cA_2; cHP := 0
  rIn := 7059; rOut := 3266; rtUp := CHmix5_rtUp; x2m := 7059
  P := CHmix5_slope_10_P; tinyA := 65; boxes := CHmix5_slope_10_boxes
  hs_pow := ⟨3, by omega, rfl⟩
  hdA := by omega
  hH_cfg := Or.inl ⟨rfl, rfl⟩
  hnoH_x2m := fun _ => rfl
  hMb_x2m := by decide
  hMb_tot := by decide
  hP_le := by decide
  hsmall_s := by decide
  htiny_lt := by decide
  hboxes_lt := by decide
  hslope := CHmix5_slope_10_ok
  hcurveA := curve200_of_chunks CHmix5_cA_2_ok_0 CHmix5_cA_2_ok_100 CHmix5_cA_2_ok_200

private def chStage3 : CHStageSpec where
  s := 16; dA := 5; dH := 0; hasH := false; core := chCore3
  cAP := CHmix5_cA_3; cHP := 0
  rIn := 3266; rOut := 1373; rtUp := CHmix5_rtUp; x2m := 3266
  P := CHmix5_slope_11_P; tinyA := 66; boxes := CHmix5_slope_11_boxes
  hs_pow := ⟨4, by omega, rfl⟩
  hdA := by omega
  hH_cfg := Or.inl ⟨rfl, rfl⟩
  hnoH_x2m := fun _ => rfl
  hMb_x2m := by decide
  hMb_tot := by decide
  hP_le := by decide
  hsmall_s := by decide
  htiny_lt := by decide
  hboxes_lt := by decide
  hslope := CHmix5_slope_11_ok
  hcurveA := curve200_of_chunks CHmix5_cA_3_ok_0 CHmix5_cA_3_ok_100 CHmix5_cA_3_ok_200

private def chStage4 : CHStageSpec where
  s := 16; dA := 5; dH := 0; hasH := false; core := chCore3
  cAP := CHmix5_cA_3; cHP := 0
  rIn := 1373; rOut := 541; rtUp := CHmix5_rtUp; x2m := 1373
  P := CHmix5_slope_12_P; tinyA := 173; boxes := CHmix5_slope_12_boxes
  hs_pow := ⟨4, by omega, rfl⟩
  hdA := by omega
  hH_cfg := Or.inl ⟨rfl, rfl⟩
  hnoH_x2m := fun _ => rfl
  hMb_x2m := by decide
  hMb_tot := by decide
  hP_le := by decide
  hsmall_s := by decide
  htiny_lt := by decide
  hboxes_lt := by decide
  hslope := CHmix5_slope_12_ok
  hcurveA := curve200_of_chunks CHmix5_cA_3_ok_0 CHmix5_cA_3_ok_100 CHmix5_cA_3_ok_200

private theorem chmix5_ec2_exists (e : Nat) (he : 20 ≤ e) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      net.length ≤ (506917 * 2 ^ e) / 8096 ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ CHmix5_rtDn * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ CHmix5_dx * countOnesRange (2 ^ e) (2 ^ e) v) ∧
      (∀ v : Nat → Bool, ∀ a t,
        countOnesRange 0 (2 ^ e) v * SC ≤ a * 2 ^ e →
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ t * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ CHmix5_evalWrap a t * 2 ^ e) := by
  let m := 2 ^ e
  have hm_pos : 0 < m := Nat.two_pow_pos e
  have hSCm : SC ∣ m := by
    have : SC = 2 ^ 20 := by decide
    rw [this]; exact Nat.pow_dvd_pow 2 he
  have hdiv2048 : 2048 ∣ m := by
    change 2 ^ 11 ∣ 2 ^ e; exact Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv2048 with ⟨q, hmq⟩
  change 2 ^ e = 2048 * q at hmq
  -- Initial `d0 = 7` balanced CH halver + 5 wrap stages!
  rcases exists_balanced_ch_curve_halver (d := 7) (G := 400) (packed := CHmix5_t11_7)
      (by omega) (by omega)
      (curve400_of_chunks CHmix5_t11_7_ok_0 CHmix5_t11_7_ok_100 CHmix5_t11_7_ok_200 CHmix5_t11_7_ok_300 CHmix5_t11_7_ok_400)
      m hm_pos hSCm (some (CHmix5_rtUp, 53426))
      (fun _ _ h => by cases h; exact ⟨by decide, by decide +kernel⟩) with
    ⟨H0, hH0_mf, hH0_len, hH0_crv, hH0_pt⟩
  have hH0_std : ∀ g ∈ H0, g.1 < g.2 ∧ g.2 < 2 * m :=
    fun g hg => ⟨Nat.lt_of_lt_of_le (hH0_mf.1 g hg).1 (hH0_mf.1 g hg).2.1, (hH0_mf.1 g hg).2.2⟩
  rcases exists_ch_stage chStage0 e he (by rw [hmq]; exact ⟨8 * q, by dsimp [chStage0, chCore0]; omega⟩) with
    ⟨st0, hst0_std, hst0_len, hst0_box, hst0_gl⟩
  rcases exists_ch_stage chStage1 e he (by rw [hmq]; exact ⟨16 * q, by dsimp [chStage1, chCore1]; omega⟩) with
    ⟨st1, hst1_std, hst1_len, hst1_box, hst1_gl⟩
  rcases exists_ch_stage chStage2 e he (by rw [hmq]; exact ⟨4 * q, by dsimp [chStage2, chCore2]; omega⟩) with
    ⟨st2, hst2_std, hst2_len, hst2_box, hst2_gl⟩
  rcases exists_ch_stage chStage3 e he (by rw [hmq]; exact ⟨q, by dsimp [chStage3, chCore3]⟩) with
    ⟨st3, hst3_std, hst3_len, hst3_box, hst3_gl⟩
  rcases exists_ch_stage chStage4 e he (by rw [hmq]; exact ⟨q, by dsimp [chStage4, chCore3]⟩) with
    ⟨st4, hst4_std, hst4_len, hst4_box, hst4_gl⟩
  let net := H0 ++ st0 ++ st1 ++ st2 ++ st3 ++ st4
  refine ⟨net, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [net, List.mem_append] at hg
    rcases hg with ((((h | h) | h) | h) | h) | h
    · exact hH0_std g h
    · exact hst0_std g h
    · exact hst1_std g h
    · exact hst2_std g h
    · exact hst3_std g h
    · exact hst4_std g h
  · -- Exact rational cost: `8096 * net.length ≤ 506917 * 2^e`!
    dsimp only [chStage0, chStage1, chStage2, chStage3, chStage4, chCore0, chCore1, chCore2, chCore3] at hst0_len hst1_len hst2_len hst3_len hst4_len
    change H0.length ≤ 7 * 2 ^ e at hH0_len
    rw [hmq] at hH0_len hst0_len hst1_len hst2_len hst3_len hst4_len
    have hsum : 8096 * net.length ≤ 506917 * 2 ^ e := by
      rw [hmq]
      simp only [net, List.length_append]
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 8096)).mpr (by rw [Nat.mul_comm]; exact hsum)
  · -- Box contraction across `H0` + 5 stages!
    intro v htot
    have htotUp : countOnesRange 0 (2 * m) v * SC ≤ CHmix5_rtUp * m :=
      Nat.le_trans htot (Nat.mul_le_mul_right m (by decide))
    let v0 := applyCEs H0 v
    let v1 := applyCEs st0 v0
    let v2 := applyCEs st1 v1
    let v3 := applyCEs st2 v2
    let v4 := applyCEs st3 v3
    let v5 := applyCEs st4 v4
    have hnet_eq : applyCEs net v = v5 := by simp only [net, v5, v4, v3, v2, v1, v0, applyCEs_append]
    have hpres : ∀ (u : Nat → Bool) (ns : List (Nat × Nat)),
        (∀ g ∈ ns, g.1 < g.2 ∧ g.2 < 2 * m) →
        countOnesRange 0 (2 * m) (applyCEs ns u) = countOnesRange 0 (2 * m) u := fun u ns hs =>
      countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hs g hg).1 (hs g hg).2, (hs g hg).2⟩) u
    have hv0_tot : countOnesRange 0 (2 * m) v0 * SC ≤ CHmix5_rtUp * m := by rw [hpres v H0 hH0_std]; exact htotUp
    have hv1_tot : countOnesRange 0 (2 * m) v1 * SC ≤ CHmix5_rtUp * m := by rw [hpres v0 st0 hst0_std]; exact hv0_tot
    have hv2_tot : countOnesRange 0 (2 * m) v2 * SC ≤ CHmix5_rtUp * m := by rw [hpres v1 st1 hst1_std]; exact hv1_tot
    have hv3_tot : countOnesRange 0 (2 * m) v3 * SC ≤ CHmix5_rtUp * m := by rw [hpres v2 st2 hst2_std]; exact hv2_tot
    have hv4_tot : countOnesRange 0 (2 * m) v4 * SC ≤ CHmix5_rtUp * m := by rw [hpres v3 st3 hst3_std]; exact hv3_tot
    have hv0_le_B : countOnesRange 0 m v0 ≤ countOnesRange m m v :=
      Nat.le_trans (firstMatching_min_ones hH0_mf v) (Nat.min_le_right ..)
    have hv0_a : countOnesRange 0 m v0 * SC ≤ 53426 * m := hH0_pt _ _ rfl v htotUp
    have hv1_slp := hst0_box v0 hv0_a hv0_tot
    have hv1_a : countOnesRange 0 m v1 * SC ≤ 17216 * m :=
      Nat.le_trans (chain_muSC hv0_a hv1_slp) (Nat.mul_le_mul_right m (by decide))
    have hv1_c : countOnesRange 0 m v1 * SC ≤ 337886 * countOnesRange 0 m v0 :=
      Nat.le_trans hv1_slp (Nat.mul_le_mul_right _ (by decide))
    have hv2_slp := hst1_box v1 hv1_a hv1_tot
    have hv2_a : countOnesRange 0 m v2 * SC ≤ 7059 * m :=
      Nat.le_trans (chain_muSC hv1_a hv2_slp) (Nat.mul_le_mul_right m (by decide))
    have hv2_c : countOnesRange 0 m v2 * SC ≤ 138524 * countOnesRange 0 m v0 :=
      Nat.le_trans (chain_muSC hv1_c hv2_slp) (Nat.mul_le_mul_right _ (by decide))
    have hv3_slp := hst2_box v2 hv2_a hv2_tot
    have hv3_a : countOnesRange 0 m v3 * SC ≤ 3266 * m :=
      Nat.le_trans (chain_muSC hv2_a hv3_slp) (Nat.mul_le_mul_right m (by decide))
    have hv3_c : countOnesRange 0 m v3 * SC ≤ 64080 * countOnesRange 0 m v0 :=
      Nat.le_trans (chain_muSC hv2_c hv3_slp) (Nat.mul_le_mul_right _ (by decide))
    have hv4_slp := hst3_box v3 hv3_a hv3_tot
    have hv4_a : countOnesRange 0 m v4 * SC ≤ 1373 * m :=
      Nat.le_trans (chain_muSC hv3_a hv4_slp) (Nat.mul_le_mul_right m (by decide))
    have hv4_c : countOnesRange 0 m v4 * SC ≤ 26924 * countOnesRange 0 m v0 :=
      Nat.le_trans (chain_muSC hv3_c hv4_slp) (Nat.mul_le_mul_right _ (by decide))
    have hv5_slp := hst4_box v4 hv4_a hv4_tot
    have hv5_c : countOnesRange 0 m v5 * SC ≤ CHmix5_dx * countOnesRange 0 m v0 :=
      Nat.le_trans (chain_muSC hv4_c hv5_slp) (Nat.mul_le_mul_right _ (by decide))
    rw [hnet_eq]
    exact Nat.le_trans hv5_c (Nat.mul_le_mul_left CHmix5_dx hv0_le_B)
  · -- Global `CHmix5_evalWrap a t` bound!
    intro v a t ha ht
    unfold CHmix5_evalWrap
    simp only [eagerReduce_eq, nat_mul_eq, natMin_eq_min]
    let v0 := applyCEs H0 v
    let v1 := applyCEs st0 v0
    let v2 := applyCEs st1 v1
    let v3 := applyCEs st2 v2
    let v4 := applyCEs st3 v3
    let v5 := applyCEs st4 v4
    have hnet_eq : applyCEs net v = v5 := by simp only [net, v5, v4, v3, v2, v1, v0, applyCEs_append]
    have hpres : ∀ (u : Nat → Bool) (ns : List (Nat × Nat)),
        (∀ g ∈ ns, g.1 < g.2 ∧ g.2 < 2 * m) →
        countOnesRange 0 (2 * m) (applyCEs ns u) = countOnesRange 0 (2 * m) u := fun u ns hs =>
      countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hs g hg).1 (hs g hg).2, (hs g hg).2⟩) u
    have htot_2SC : countOnesRange 0 (2 * m) v * SC ≤ min t (2 * SC) * m := by
      have h2 : countOnesRange 0 (2 * m) v * SC ≤ (2 * SC) * m := by
        have := countOnesRange_le 0 (2 * m) v
        calc countOnesRange 0 (2 * m) v * SC ≤ (2 * m) * SC := Nat.mul_le_mul_right SC this
          _ = (2 * SC) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      by_cases h : t ≤ 2 * SC
      · rw [Nat.min_eq_left h]; exact ht
      · rw [Nat.min_eq_right (by omega)]; exact h2
    have hv0_tot : countOnesRange 0 (2 * m) v0 * SC ≤ min t (2 * SC) * m := by rw [hpres v H0 hH0_std]; exact htot_2SC
    have hv1_tot : countOnesRange 0 (2 * m) v1 * SC ≤ min t (2 * SC) * m := by rw [hpres v0 st0 hst0_std]; exact hv0_tot
    have hv2_tot : countOnesRange 0 (2 * m) v2 * SC ≤ min t (2 * SC) * m := by rw [hpres v1 st1 hst1_std]; exact hv1_tot
    have hv3_tot : countOnesRange 0 (2 * m) v3 * SC ≤ min t (2 * SC) * m := by rw [hpres v2 st2 hst2_std]; exact hv2_tot
    have hv4_tot : countOnesRange 0 (2 * m) v4 * SC ≤ min t (2 * SC) * m := by rw [hpres v3 st3 hst3_std]; exact hv3_tot
    have hv0_a : countOnesRange 0 m v0 * SC ≤ min a (min (ceilDiv t 2) (CHmix5_t11 7 t)) * m := by
      have hmin := firstMatching_min_ones hH0_mf v
      have h1 : countOnesRange 0 m v0 * SC ≤ a * m :=
        Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans hmin (Nat.min_le_left ..))) ha
      have h2 : countOnesRange 0 m v0 * SC ≤ ceilDiv t 2 * m := by
        have h2s : 2 * countOnesRange 0 m v0 ≤ countOnesRange 0 (2 * m) v := by
          have hsp : countOnesRange 0 (2 * m) v = countOnesRange 0 m v + countOnesRange m m v := by
            rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add]
          dsimp only [v0] at hmin ⊢; omega
        have hsp := ceilDiv_spec (a := t) (b := 2) (by omega)
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2)
        calc 2 * (countOnesRange 0 m v0 * SC) = (2 * countOnesRange 0 m v0) * SC := (Nat.mul_assoc ..).symm
          _ ≤ countOnesRange 0 (2 * m) v * SC := Nat.mul_le_mul_right SC h2s
          _ ≤ t * m := ht
          _ ≤ (2 * ceilDiv t 2) * m := Nat.mul_le_mul_right m hsp
          _ = 2 * (ceilDiv t 2 * m) := Nat.mul_assoc ..
      have h3 : countOnesRange 0 m v0 * SC ≤ CHmix5_t11 7 t * m := (hH0_crv v t).1 ht
      by_cases c1 : a ≤ min (ceilDiv t 2) (CHmix5_t11 7 t)
      · rw [Nat.min_eq_left c1]; exact h1
      · rw [Nat.min_eq_right (by omega)]
        by_cases c2 : ceilDiv t 2 ≤ CHmix5_t11 7 t
        · rw [Nat.min_eq_left c2]; exact h2
        · rw [Nat.min_eq_right (by omega)]; exact h3
    have ha1 := hst0_gl v0 _ _ hv0_a hv0_tot
    have ha2 := hst1_gl v1 _ _ ha1 hv1_tot
    have ha3 := hst2_gl v2 _ _ ha2 hv2_tot
    have ha4 := hst3_gl v3 _ _ ha3 hv3_tot
    have ha5 := hst4_gl v4 _ _ ha4 hv4_tot
    rw [hnet_eq]; exact ha5

private def chmix5ZoomDeg (d : Nat) : Prop :=
  d = 9 ∨ d = 12 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21

private theorem chmix5_halverAt (e : Nat) (he : 20 ≤ e) (d : Nat) (hd : chmix5ZoomDeg d) :
    ∃ H : List (Nat × Nat),
      (∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      H.length ≤ d * 2 ^ e ∧
      (∀ u : Nat → Bool, ∀ X,
        (countOnesRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countOnesRange 0 (2 ^ e) (applyCEs H u) * SC ≤ CHmix5_t11 d X * 2 ^ e) ∧
        (countZerosRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countZerosRange (2 ^ e) (2 ^ e) (applyCEs H u) * SC ≤ CHmix5_t11 d X * 2 ^ e)) := by
  have hm_pos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hSCm : SC ∣ 2 ^ e := by
    have : SC = 2 ^ 20 := by decide
    rw [this]; exact Nat.pow_dvd_pow 2 he
  have hmk : ∀ (d' packed : Nat), 1 ≤ d' →
      (∀ i, i ≤ 400 →
        let v := getCol BITS_V MASK_V packed i
        (match i with | 0 => Nat.beq v 0 | _ => Nat.ble (getCol BITS_V MASK_V packed (i - 1)) v) = true ∧
        (match i with
          | 0 => true
          | _ =>
            let xSC := ceilDiv (i * SC) 400
            let cap := natMin SC (ceilDiv xSC 2)
            Nat.ble cap v || chEntryOk d' 1 1 100 33 SC xSC v) = true) →
      (∀ X, CHmix5_t11 d' X = lookupHalfSym 400 packed X) →
      ∃ H : List (Nat × Nat),
        (∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
        H.length ≤ d' * 2 ^ e ∧
        (∀ u : Nat → Bool, ∀ X,
          (countOnesRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countOnesRange 0 (2 ^ e) (applyCEs H u) * SC ≤ CHmix5_t11 d' X * 2 ^ e) ∧
          (countZerosRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countZerosRange (2 ^ e) (2 ^ e) (applyCEs H u) * SC ≤ CHmix5_t11 d' X * 2 ^ e)) := by
    intro d' packed hd' hcrv hteq
    rcases exists_balanced_ch_curve_halver hd' (by omega : 0 < 400) hcrv (2 ^ e) hm_pos hSCm none (fun _ _ h => by cases h) with
      ⟨H, hmf, hlen, hbd, _⟩
    exact ⟨H, fun g hg => ⟨Nat.lt_of_lt_of_le (hmf.1 g hg).1 (hmf.1 g hg).2.1, (hmf.1 g hg).2.2⟩,
      hlen, fun u X => by rw [hteq X]; exact hbd u X⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmk 9 CHmix5_t11_9 (by omega)
      (curve400_of_chunks CHmix5_t11_9_ok_0 CHmix5_t11_9_ok_100 CHmix5_t11_9_ok_200 CHmix5_t11_9_ok_300 CHmix5_t11_9_ok_400) (fun _ => rfl)
  · exact hmk 12 CHmix5_t11_12 (by omega)
      (curve400_of_chunks CHmix5_t11_12_ok_0 CHmix5_t11_12_ok_100 CHmix5_t11_12_ok_200 CHmix5_t11_12_ok_300 CHmix5_t11_12_ok_400) (fun _ => rfl)
  · exact hmk 18 CHmix5_t11_18 (by omega)
      (curve400_of_chunks CHmix5_t11_18_ok_0 CHmix5_t11_18_ok_100 CHmix5_t11_18_ok_200 CHmix5_t11_18_ok_300 CHmix5_t11_18_ok_400) (fun _ => rfl)
  · exact hmk 19 CHmix5_t11_19 (by omega)
      (curve400_of_chunks CHmix5_t11_19_ok_0 CHmix5_t11_19_ok_100 CHmix5_t11_19_ok_200 CHmix5_t11_19_ok_300 CHmix5_t11_19_ok_400) (fun _ => rfl)
  · exact hmk 20 CHmix5_t11_20 (by omega)
      (curve400_of_chunks CHmix5_t11_20_ok_0 CHmix5_t11_20_ok_100 CHmix5_t11_20_ok_200 CHmix5_t11_20_ok_300 CHmix5_t11_20_ok_400) (fun _ => rfl)
  · exact hmk 21 CHmix5_t11_21 (by omega)
      (curve400_of_chunks CHmix5_t11_21_ok_0 CHmix5_t11_21_ok_100 CHmix5_t11_21_ok_200 CHmix5_t11_21_ok_300 CHmix5_t11_21_ok_400) (fun _ => rfl)

private def chmix5PeriodR : PeriodRSpec where
  F := CHmix5_F; H := CHmix5_H; fdepth := CHmix5_fdepth; R := 5
  rtDn := CHmix5_rtDn; dx := CHmix5_dx
  PL0 := CHmix5_PL0; SR0 := CHmix5_SR0; PL1 := CHmix5_PL1; SR1 := CHmix5_SR1
  zoomStages := [
    (CHmix5_sch.getD 0 [], CHmix5_PL2, CHmix5_SR2),
    (CHmix5_sch.getD 1 [], CHmix5_PL3, CHmix5_SR3),
    (CHmix5_sch.getD 2 [], CHmix5_PL4, CHmix5_SR4),
    (CHmix5_sch.getD 3 [], CHmix5_PL5, CHmix5_SR5),
    (CHmix5_sch.getD 4 [], CHmix5_PL0, CHmix5_SR0)
  ]
  evalFn := CHmix5_evalWrap; t11Fn := CHmix5_t11
  hF_pos := (by decide)
  hF_even := (by decide)
  hR_pos := (by omega)
  hstages_len := rfl
  hlast_eq := fun last h => by simp at h; rw [← h]; exact ⟨rfl, rfl⟩
  hRzig := allRange_16
    CHmix5_rzig_0 CHmix5_rzig_16 CHmix5_rzig_32 CHmix5_rzig_48
    CHmix5_rzig_64 CHmix5_rzig_80 CHmix5_rzig_96 CHmix5_rzig_112
    CHmix5_rzig_128 CHmix5_rzig_144 CHmix5_rzig_160 CHmix5_rzig_176
    CHmix5_rzig_192 CHmix5_rzig_208 CHmix5_rzig_224 CHmix5_rzig_240
  hZoom := fun k hk => by
    have hk5 : k < 5 := hk
    match k with
    | 0 =>
      exact allRange_16 CHmix5_zoom0_0 CHmix5_zoom0_16 CHmix5_zoom0_32 CHmix5_zoom0_48
        CHmix5_zoom0_64 CHmix5_zoom0_80 CHmix5_zoom0_96 CHmix5_zoom0_112
        CHmix5_zoom0_128 CHmix5_zoom0_144 CHmix5_zoom0_160 CHmix5_zoom0_176
        CHmix5_zoom0_192 CHmix5_zoom0_208 CHmix5_zoom0_224 CHmix5_zoom0_240
    | 1 =>
      exact allRange_16 CHmix5_zoom1_0 CHmix5_zoom1_16 CHmix5_zoom1_32 CHmix5_zoom1_48
        CHmix5_zoom1_64 CHmix5_zoom1_80 CHmix5_zoom1_96 CHmix5_zoom1_112
        CHmix5_zoom1_128 CHmix5_zoom1_144 CHmix5_zoom1_160 CHmix5_zoom1_176
        CHmix5_zoom1_192 CHmix5_zoom1_208 CHmix5_zoom1_224 CHmix5_zoom1_240
    | 2 =>
      exact allRange_16 CHmix5_zoom2_0 CHmix5_zoom2_16 CHmix5_zoom2_32 CHmix5_zoom2_48
        CHmix5_zoom2_64 CHmix5_zoom2_80 CHmix5_zoom2_96 CHmix5_zoom2_112
        CHmix5_zoom2_128 CHmix5_zoom2_144 CHmix5_zoom2_160 CHmix5_zoom2_176
        CHmix5_zoom2_192 CHmix5_zoom2_208 CHmix5_zoom2_224 CHmix5_zoom2_240
    | 3 =>
      exact allRange_16 CHmix5_zoom3_0 CHmix5_zoom3_16 CHmix5_zoom3_32 CHmix5_zoom3_48
        CHmix5_zoom3_64 CHmix5_zoom3_80 CHmix5_zoom3_96 CHmix5_zoom3_112
        CHmix5_zoom3_128 CHmix5_zoom3_144 CHmix5_zoom3_160 CHmix5_zoom3_176
        CHmix5_zoom3_192 CHmix5_zoom3_208 CHmix5_zoom3_224 CHmix5_zoom3_240
    | 4 =>
      exact allRange_16 CHmix5_zoom4_0 CHmix5_zoom4_16 CHmix5_zoom4_32 CHmix5_zoom4_48
        CHmix5_zoom4_64 CHmix5_zoom4_80 CHmix5_zoom4_96 CHmix5_zoom4_112
        CHmix5_zoom4_128 CHmix5_zoom4_144 CHmix5_zoom4_160 CHmix5_zoom4_176
        CHmix5_zoom4_192 CHmix5_zoom4_208 CHmix5_zoom4_224 CHmix5_zoom4_240
    | k' + 5 => omega

private theorem chmix5_Pdeg : ∀ st ∈ chmix5PeriodR.zoomStages, ∀ op ∈ st.1, zoomOpDegOK chmix5ZoomDeg op := by
  intro st hst op hop
  simp only [chmix5PeriodR, CHmix5_sch, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.mem_cons, List.not_mem_nil, or_false] at hop;
     rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [zoomOpDegOK, chmix5ZoomDeg])

/-- **Headline Record 1 (`CHmix5-R5-ZZ`, `≤ 64.65 N log2 N`):**
    Unconditional pure-core-Lean sorting network on `2^m` wires for every `m : Nat`,
    with `2000 * net.length ≤ 129300 * m * 2^m` (`C0 = 0`, zero unproven hypotheses!). -/
theorem exists_unconditional_nlogn_sort (m : Nat) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ m) net ∧
      2000 * net.length ≤ 129300 * m * 2 ^ m := by
  rcases exists_periodR_sort chmix5PeriodR 20 (by omega) chmix5ZoomDeg chmix5_Pdeg
      (fun e => (506917 * 2 ^ e) / 8096) chmix5_ec2_exists chmix5_halverAt m with
    ⟨net, hsort, hsmall, hbig⟩
  refine ⟨net, hsort, ?_⟩
  by_cases hm : m < 25
  · have hlen := hsmall hm
    have hbit := bitonicSort_length 0 m
    rw [← hlen] at hbit
    have h1 : 4 * net.length ≤ 25 * m * 2 ^ m := by
      rw [hbit]
      have : m * (m + 1) ≤ 25 * m := by
        calc m * (m + 1) ≤ m * 25 := Nat.mul_le_mul_left m (by omega)
          _ = 25 * m := Nat.mul_comm ..
      exact Nat.mul_le_mul_right (2 ^ m) this
    calc 2000 * net.length = 500 * (4 * net.length) := by omega
      _ ≤ 500 * (25 * m * 2 ^ m) := Nat.mul_le_mul_left 500 h1
      _ = 12500 * (m * 2 ^ m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 129300 * (m * 2 ^ m) := Nat.mul_le_mul_right _ (by omega)
      _ = 129300 * m * 2 ^ m := by simp [Nat.mul_assoc]
  · have hge : 25 ≤ m := by omega
    have hbd := hbig hge
    have hzoomC : periodRZoomCost2 chmix5PeriodR.zoomStages = 396 := by decide
    rw [hzoomC] at hbd
    dsimp only [chmix5PeriodR] at hbd
    let nRounds := (m - 20) / 5
    let eLeaf := m - nRounds * 5
    have hmul_le : nRounds * 5 ≤ m - 20 := Nat.div_mul_le_self (m - 20) 5
    have hm_eq : m = nRounds * 5 + eLeaf := by omega
    have heL_lo : 20 ≤ eLeaf := by omega
    have heL_hi : eLeaf ≤ 24 := by
      have hdm := Nat.div_add_mod (m - 20) 5
      have hmd := Nat.mod_lt (m - 20) (by omega : 0 < 5)
      dsimp only [eLeaf, nRounds]; omega
    -- Bound `2024 * sumFin nRounds ... ≤ 506917 * nRounds * 2^m`!
    have hsum_bd : 2024 * sumFin nRounds (fun r => 4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096)) ≤
        506917 * nRounds * 2 ^ m := by
      rw [sumFin_mul_left]
      have hterm : ∀ r, r < nRounds →
          2024 * (4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096)) ≤ 506917 * 2 ^ m := by
        intro r hr
        have hr_le : r * 5 ≤ m := by
          have : r * 5 ≤ nRounds * 5 := Nat.mul_le_mul_right 5 (by omega)
          omega
        have hpow_eq : 2 ^ (r * 5) * 2 ^ (m - r * 5) = 2 ^ m := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hr_le]
        have hdiv := Nat.mul_div_le (506917 * 2 ^ (m - r * 5)) 8096
        calc 2024 * (4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096))
            = (2 ^ (r * 5) - 1) * (8096 * ((506917 * 2 ^ (m - r * 5)) / 8096)) := by
                rw [show (8096 : Nat) = 2024 * 4 from rfl]
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 2 ^ (r * 5) * (506917 * 2 ^ (m - r * 5)) := Nat.mul_le_mul (Nat.sub_le ..) hdiv
          _ = 506917 * (2 ^ (r * 5) * 2 ^ (m - r * 5)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 506917 * 2 ^ m := by rw [hpow_eq]
      have hs := sumFin_le_const hterm
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs
    -- Bound leaf bitonic finisher: `4 * (2^(nRounds*5) - 1) * (bitonicSort 0 (eLeaf + 1)).length ≤ 1300 * 2^m`!
    have hleaf_bd : 4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length ≤ 1300 * 2 ^ m := by
      have hbit := bitonicSort_length 0 (eLeaf + 1)
      have hpow_m : 2 ^ (nRounds * 5) * 2 ^ (eLeaf + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.pow_add, ← hm_eq, Nat.mul_comm]
      have he25 : (eLeaf + 1) * (eLeaf + 2) ≤ 650 := by
        calc (eLeaf + 1) * (eLeaf + 2) ≤ 25 * 26 := Nat.mul_le_mul (by omega) (by omega)
          _ = 650 := rfl
      calc 4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length
          = (2 ^ (nRounds * 5) - 1) * (4 * (bitonicSort 0 (eLeaf + 1)).length) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ (nRounds * 5) * ((eLeaf + 1) * (eLeaf + 2) * 2 ^ (eLeaf + 1)) := by
              rw [hbit]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
        _ = ((eLeaf + 1) * (eLeaf + 2)) * (2 ^ (nRounds * 5) * 2 ^ (eLeaf + 1)) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 650 * (2 * 2 ^ m) := by rw [hpow_m]; exact Nat.mul_le_mul_right _ he25
        _ = 1300 * 2 ^ m := by rw [← Nat.mul_assoc]
    -- Combine: `2024 * (2 * net.length) ≤ 1308421 * nRounds * 2^m + 2024 * 1300 * 2^m`!
    have h4048 : 4048 * net.length ≤ 1308421 * nRounds * 2 ^ m + 2631200 * 2 ^ m := by
      have hmul := Nat.mul_le_mul_left 2024 hbd
      rw [Nat.mul_add, Nat.mul_add] at hmul
      change 2024 * (2 * net.length) ≤
        2024 * sumFin nRounds (fun r => 4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096)) +
        2024 * (nRounds * 396 * 2 ^ m) +
        2024 * (4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length) at hmul
      have e1 : 2024 * (2 * net.length) = 4048 * net.length := by rw [← Nat.mul_assoc]
      have e2 : 2024 * (nRounds * 396 * 2 ^ m) = 801504 * nRounds * 2 ^ m := by
        rw [show (801504 : Nat) = 2024 * 396 from rfl]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have e3 : 2024 * (4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length) ≤ 2631200 * 2 ^ m :=
        Nat.le_trans (Nat.mul_le_mul_left 2024 hleaf_bd) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
      have e4 : 506917 * nRounds * 2 ^ m + 801504 * nRounds * 2 ^ m = 1308421 * nRounds * 2 ^ m := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      rw [e1, e2] at hmul
      exact Nat.le_trans hmul (Nat.add_le_add (by rw [← e4]; exact Nat.add_le_add_right hsum_bd _) e3)
    -- Compare against `4048 * (129300 / 2000) * m * 2^m`: multiply by `1000` -> `2024 * 129300 = 261703200`!
    -- Wait: `1000 * (4048 * net.length) = 2024 * (2000 * net.length)`!
    -- `1308421000 * nRounds + 2631200000 ≤ 261703200 * (5 * nRounds + eLeaf) = 1308516000 * nRounds + 261703200 * eLeaf`!
    have hfinal : 2024 * (2000 * net.length) ≤ 2024 * (129300 * m * 2 ^ m) := by
      have h1000 := Nat.mul_le_mul_left 1000 h4048
      have hL : 1000 * (4048 * net.length) = 2024 * (2000 * net.length) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have hR : 2024 * (129300 * m * 2 ^ m) = 1308516000 * nRounds * 2 ^ m + 261703200 * eLeaf * 2 ^ m := by
        rw [hm_eq, Nat.mul_add, Nat.add_mul, Nat.mul_add]
        rw [show (1308516000 : Nat) = 2024 * 129300 * 5 from rfl, show (261703200 : Nat) = 2024 * 129300 from rfl]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hcmp1 : 1000 * (1308421 * nRounds * 2 ^ m) ≤ 1308516000 * nRounds * 2 ^ m := by
        have : 1000 * (1308421 * nRounds * 2 ^ m) = 1308421000 * (nRounds * 2 ^ m) := by
          rw [show (1308421000 : Nat) = 1000 * 1308421 from rfl]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [this, show 1308516000 * nRounds * 2 ^ m = 1308516000 * (nRounds * 2 ^ m) by simp [Nat.mul_assoc]]
        exact Nat.mul_le_mul_right _ (by omega)
      have hcmp2 : 1000 * (2631200 * 2 ^ m) ≤ 261703200 * eLeaf * 2 ^ m := by
        have : 1000 * (2631200 * 2 ^ m) = 2631200000 * 2 ^ m := by rw [← Nat.mul_assoc]
        rw [this]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [hL, Nat.mul_add] at h1000
      rw [hR]; exact Nat.le_trans h1000 (Nat.add_le_add hcmp1 hcmp2)
    exact Nat.le_of_mul_le_mul_left hfinal (by omega : 0 < 2024)

/-- **Strict `< 0.25 N (log2 N)^2` Crossover Corollary (`m ≥ 256`):**
    For every `m ≥ 256`, there exists an unconditional sorting network on `N = 2^m` wires with
    strictly fewer than `(1/4) N (log2 N)^2` comparators (`4 * net.length < m * m * 2^m`).
    (For `m ≥ 259`, `64.65 m < 0.25 m^2` already gives this immediately; for `m ∈ [256, 258]`,
    the sharp `CHmix5-R5-ZZ` bound `≤ 64.6454 * 5 * nRounds + 650` is strictly below `0.25 * 256^2`.) -/
theorem exists_unconditional_beats_quarter_nlog2sq (m : Nat) (hm : 256 ≤ m) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ m) net ∧
      4 * net.length < m * m * 2 ^ m := by
  rcases exists_periodR_sort chmix5PeriodR 20 (by omega) chmix5ZoomDeg chmix5_Pdeg
      (fun e => (506917 * 2 ^ e) / 8096) chmix5_ec2_exists chmix5_halverAt m with
    ⟨net, hsort, _, hbig⟩
  refine ⟨net, hsort, ?_⟩
  have hbd := hbig (by dsimp only [chmix5PeriodR]; omega)
  have hzoomC : periodRZoomCost2 chmix5PeriodR.zoomStages = 396 := by decide
  rw [hzoomC] at hbd
  dsimp only [chmix5PeriodR] at hbd
  let nRounds := (m - 20) / 5
  let eLeaf := m - nRounds * 5
  have hmul_le : nRounds * 5 ≤ m - 20 := Nat.div_mul_le_self (m - 20) 5
  have hm_eq : m = nRounds * 5 + eLeaf := by omega
  have heL_lo : 20 ≤ eLeaf := by omega
  have heL_hi : eLeaf ≤ 24 := by
    have hdm := Nat.div_add_mod (m - 20) 5
    have hmd := Nat.mod_lt (m - 20) (by omega : 0 < 5)
    dsimp only [eLeaf, nRounds]; omega
  have hsum_bd : 2024 * sumFin nRounds (fun r => 4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096)) ≤
      506917 * nRounds * 2 ^ m := by
    rw [sumFin_mul_left]
    have hterm : ∀ r, r < nRounds →
        2024 * (4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096)) ≤ 506917 * 2 ^ m := by
      intro r hr
      have hr_le : r * 5 ≤ m := by
        have : r * 5 ≤ nRounds * 5 := Nat.mul_le_mul_right 5 (by omega)
        omega
      have hpow_eq : 2 ^ (r * 5) * 2 ^ (m - r * 5) = 2 ^ m := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hr_le]
      have hdiv := Nat.mul_div_le (506917 * 2 ^ (m - r * 5)) 8096
      calc 2024 * (4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096))
          = (2 ^ (r * 5) - 1) * (8096 * ((506917 * 2 ^ (m - r * 5)) / 8096)) := by
              rw [show (8096 : Nat) = 2024 * 4 from rfl]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ (r * 5) * (506917 * 2 ^ (m - r * 5)) := Nat.mul_le_mul (Nat.sub_le ..) hdiv
        _ = 506917 * (2 ^ (r * 5) * 2 ^ (m - r * 5)) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 506917 * 2 ^ m := by rw [hpow_eq]
    have hs := sumFin_le_const hterm
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs
  have hleaf_bd : 4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length ≤ 1300 * 2 ^ m := by
    have hbit := bitonicSort_length 0 (eLeaf + 1)
    have hpow_m : 2 ^ (nRounds * 5) * 2 ^ (eLeaf + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.pow_add, ← hm_eq, Nat.mul_comm]
    have he25 : (eLeaf + 1) * (eLeaf + 2) ≤ 650 := by
      calc (eLeaf + 1) * (eLeaf + 2) ≤ 25 * 26 := Nat.mul_le_mul (by omega) (by omega)
        _ = 650 := rfl
    calc 4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length
        = (2 ^ (nRounds * 5) - 1) * (4 * (bitonicSort 0 (eLeaf + 1)).length) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2 ^ (nRounds * 5) * ((eLeaf + 1) * (eLeaf + 2) * 2 ^ (eLeaf + 1)) := by
            rw [hbit]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ = ((eLeaf + 1) * (eLeaf + 2)) * (2 ^ (nRounds * 5) * 2 ^ (eLeaf + 1)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 650 * (2 * 2 ^ m) := by rw [hpow_m]; exact Nat.mul_le_mul_right _ he25
      _ = 1300 * 2 ^ m := by rw [← Nat.mul_assoc]
  have h4048 : 4048 * net.length ≤ (1308421 * nRounds + 2631200) * 2 ^ m := by
    have hmul := Nat.mul_le_mul_left 2024 hbd
    rw [Nat.mul_add, Nat.mul_add] at hmul
    change 2024 * (2 * net.length) ≤
      2024 * sumFin nRounds (fun r => 4 * (2 ^ (r * 5) - 1) * ((506917 * 2 ^ (m - r * 5)) / 8096)) +
      2024 * (nRounds * 396 * 2 ^ m) +
      2024 * (4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length) at hmul
    have e1 : 2024 * (2 * net.length) = 4048 * net.length := by rw [← Nat.mul_assoc]
    have e2 : 2024 * (nRounds * 396 * 2 ^ m) = 801504 * nRounds * 2 ^ m := by
      rw [show (801504 : Nat) = 2024 * 396 from rfl]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have e3 : 2024 * (4 * (2 ^ (nRounds * 5) - 1) * (bitonicSort 0 (eLeaf + 1)).length) ≤ 2631200 * 2 ^ m :=
      Nat.le_trans (Nat.mul_le_mul_left 2024 hleaf_bd) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
    rw [Nat.add_mul]
    have e4 : 506917 * nRounds * 2 ^ m + 801504 * nRounds * 2 ^ m = 1308421 * nRounds * 2 ^ m := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [e1, e2] at hmul
    exact Nat.le_trans hmul (Nat.add_le_add (by rw [← e4]; exact Nat.add_le_add_right hsum_bd _) e3)
  have hstrict : 2 * (1308421 * nRounds + 2631200) < 2024 * (m * m) := by
    by_cases h259 : 259 ≤ m
    · have h10 : 5 * (2 * (1308421 * nRounds + 2631200)) < 5 * (2024 * (m * m)) := by
        have hnr : 5 * nRounds ≤ m - 20 := by omega
        have h1 : 10 * (1308421 * nRounds) ≤ 2616842 * (m - 20) := by
          have : 10 * (1308421 * nRounds) = 2616842 * (5 * nRounds) := by
            rw [show (10 : Nat) = 2 * 5 from rfl, show (2616842 : Nat) = 2 * 1308421 from rfl]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [this]; exact Nat.mul_le_mul_left _ hnr
        have h2 : 2616842 * m ≤ 10120 * (m * m) := by
          have : 2616842 ≤ 10120 * m := by omega
          calc 2616842 * m ≤ (10120 * m) * m := Nat.mul_le_mul_right m this
            _ = 10120 * (m * m) := Nat.mul_assoc ..
        have h3 : 2616842 * (m - 20) + 26312000 < 2616842 * m := by
          have hsub : 2616842 * (m - 20) + 2616842 * 20 = 2616842 * m := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          rw [← hsub]
          exact Nat.add_lt_add_left (by decide) _
        calc 5 * (2 * (1308421 * nRounds + 2631200))
            = 10 * (1308421 * nRounds) + 26312000 := by rw [← Nat.mul_assoc, Nat.mul_add]
          _ ≤ 2616842 * (m - 20) + 26312000 := Nat.add_le_add_right h1 _
          _ < 2616842 * m := h3
          _ ≤ 10120 * (m * m) := h2
          _ = 5 * (2024 * (m * m)) := by rw [← Nat.mul_assoc 5 2024 (m * m)]
      exact Nat.lt_of_mul_lt_mul_left h10
    · have hcases : m = 256 ∨ m = 257 ∨ m = 258 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
  have hlt : 2024 * (4 * net.length) < 2024 * (m * m * 2 ^ m) := by
    calc 2024 * (4 * net.length) = 2 * (4048 * net.length) := by omega
      _ ≤ 2 * ((1308421 * nRounds + 2631200) * 2 ^ m) := Nat.mul_le_mul_left 2 h4048
      _ = (2 * (1308421 * nRounds + 2631200)) * 2 ^ m := (Nat.mul_assoc ..).symm
      _ < (2024 * (m * m)) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hstrict (Nat.two_pow_pos m)
      _ = 2024 * (m * m * 2 ^ m) := Nat.mul_assoc ..
  exact Nat.lt_of_mul_lt_mul_left hlt

/-! ### Section 2: Geometric `3^e` Error-Sum Helper for `SpecCert` (`RamEvS`) -/

private theorem spec_3pow_decay (e0 : Nat) (he0 : 33 ≤ e0) :
    ∀ k : Nat, 2 ^ k * (225000 * 3 ^ (e0 + 3 * k)) ≤ 18 * 4 ^ (e0 + 3 * k) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
    -- Prove `225000 * 3^e0 ≤ 18 * 4^e0` for all `e0 ≥ 33`!
    obtain ⟨d, rfl⟩ : ∃ d, e0 = 33 + d := ⟨e0 - 33, by omega⟩
    clear he0
    induction d with
    | zero => decide
    | succ d' ihd =>
      rw [show 33 + (d' + 1) = (33 + d') + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      calc 225000 * (3 ^ (33 + d') * 3) = 3 * (225000 * 3 ^ (33 + d')) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 3 * (18 * 4 ^ (33 + d')) := Nat.mul_le_mul_left 3 ihd
        _ ≤ 4 * (18 * 4 ^ (33 + d')) := Nat.mul_le_mul_right _ (by omega)
        _ = 18 * (4 ^ (33 + d') * 4) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  | succ k' ih =>
    have heq : e0 + 3 * (k' + 1) = (e0 + 3 * k') + 3 := by omega
    rw [heq, Nat.pow_succ 2 k', Nat.pow_add 3 (e0 + 3 * k') 3, Nat.pow_add 4 (e0 + 3 * k') 3]
    calc 2 ^ k' * 2 * (225000 * (3 ^ (e0 + 3 * k') * 3 ^ 3))
        = 54 * (2 ^ k' * (225000 * 3 ^ (e0 + 3 * k'))) := by
            rw [show (54 : Nat) = 2 * 3 ^ 3 from rfl]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 54 * (18 * 4 ^ (e0 + 3 * k')) := Nat.mul_le_mul_left 54 ih
      _ ≤ 64 * (18 * 4 ^ (e0 + 3 * k')) := Nat.mul_le_mul_right _ (by omega)
      _ = 18 * (4 ^ (e0 + 3 * k') * 4 ^ 3) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem sumFin_pow2_shift (n : Nat) :
    sumFin n (fun r => 2 ^ (r + 1)) ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    rw [sumFin, Nat.pow_succ 2 k]
    omega

private theorem spec_period3_cost_sum (K m : Nat) (hm : 33 ≤ m) :
    let nRounds := (m - 30) / 3
    7 * sumFin nRounds (fun r =>
      4 * (2 ^ (r * 3) - 1) *
        ((K * 2 ^ (m - r * 3) * 2 ^ (m - r * 3) + 7 * 225000 * 3 ^ (m - r * 3)) / (7 * 2 ^ (m - r * 3)))) ≤
      4 * K * nRounds * 2 ^ m + 1008 * 2 ^ m := by
  dsimp only
  let nRounds := (m - 30) / 3
  let eLeaf := m - nRounds * 3
  have hmul_le : nRounds * 3 ≤ m - 30 := Nat.div_mul_le_self (m - 30) 3
  have hm_eq : m = eLeaf + nRounds * 3 := by omega
  have heL_ge : 30 ≤ eLeaf := by omega
  -- Multiply both sides by `2^nRounds`!
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos nRounds)
  rw [sumFin_mul_left, sumFin_mul_left]
  -- Bound each term `r < nRounds` by `2^nRounds * (4 * K * 2^m) + 2^(r + 1) * (504 * 2^m)`!
  have hterm : ∀ r, r < nRounds →
      2 ^ nRounds * (7 * (4 * (2 ^ (r * 3) - 1) *
        ((K * 2 ^ (m - r * 3) * 2 ^ (m - r * 3) + 7 * 225000 * 3 ^ (m - r * 3)) / (7 * 2 ^ (m - r * 3))))) ≤
      2 ^ nRounds * (4 * K * 2 ^ m) + 2 ^ (r + 1) * (504 * 2 ^ m) := by
    intro r hr
    let k := nRounds - 1 - r
    let er := m - r * 3
    have her_eq : er = (eLeaf + 3) + 3 * k := by dsimp only [er, k]; omega
    have hr_le : r * 3 ≤ m := by
      have : r * 3 ≤ nRounds * 3 := Nat.mul_le_mul_right 3 (by omega)
      omega
    have hpow_m : 2 ^ (r * 3) * 2 ^ er = 2 ^ m := by
      rw [← Nat.pow_add, show r * 3 + er = m by omega]
    have h4_eq : 4 ^ er = 2 ^ er * 2 ^ er := by
      rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]
    have hdec := spec_3pow_decay (eLeaf + 3) (by omega) k
    rw [← her_eq, h4_eq] at hdec
    have h2n_eq : 2 ^ nRounds = 2 ^ (r + 1) * 2 ^ k := by
      rw [← Nat.pow_add, show r + 1 + k = nRounds by dsimp only [k]; omega]
    have hdiv := Nat.mul_div_le (K * 2 ^ er * 2 ^ er + 7 * 225000 * 3 ^ er) (7 * 2 ^ er)
    -- Cancel `2^er > 0`!
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos er)
    have hstep1 : 2 ^ nRounds * (7 * (4 * (2 ^ (r * 3) - 1) *
        ((K * 2 ^ er * 2 ^ er + 7 * 225000 * 3 ^ er) / (7 * 2 ^ er)))) * 2 ^ er ≤
        2 ^ nRounds * (4 * 2 ^ (r * 3) * (K * 2 ^ er * 2 ^ er + 7 * 225000 * 3 ^ er)) := by
      calc 2 ^ nRounds * (7 * (4 * (2 ^ (r * 3) - 1) *
              ((K * 2 ^ er * 2 ^ er + 7 * 225000 * 3 ^ er) / (7 * 2 ^ er)))) * 2 ^ er
          = 2 ^ nRounds * (4 * (2 ^ (r * 3) - 1) *
              (7 * 2 ^ er * ((K * 2 ^ er * 2 ^ er + 7 * 225000 * 3 ^ er) / (7 * 2 ^ er)))) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ nRounds * (4 * 2 ^ (r * 3) * (K * 2 ^ er * 2 ^ er + 7 * 225000 * 3 ^ er)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.sub_le ..)) hdiv)
    have hstep2 : 2 ^ nRounds * (4 * 2 ^ (r * 3) * (K * 2 ^ er * 2 ^ er)) =
        2 ^ nRounds * (4 * K * 2 ^ m) * 2 ^ er := by
      calc 2 ^ nRounds * (4 * 2 ^ (r * 3) * (K * 2 ^ er * 2 ^ er))
          = 2 ^ nRounds * (4 * K * (2 ^ (r * 3) * 2 ^ er)) * 2 ^ er := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 ^ nRounds * (4 * K * 2 ^ m) * 2 ^ er := by rw [hpow_m]
    have hstep3 : 2 ^ nRounds * (4 * 2 ^ (r * 3) * (7 * 225000 * 3 ^ er)) ≤
        2 ^ (r + 1) * (504 * 2 ^ m) * 2 ^ er := by
      rw [h2n_eq]
      calc 2 ^ (r + 1) * 2 ^ k * (4 * 2 ^ (r * 3) * (7 * 225000 * 3 ^ er))
          = 2 ^ (r + 1) * (28 * 2 ^ (r * 3)) * (2 ^ k * (225000 * 3 ^ er)) := by
              rw [show (28 : Nat) = 4 * 7 from rfl]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ (r + 1) * (28 * 2 ^ (r * 3)) * (18 * (2 ^ er * 2 ^ er)) :=
              Nat.mul_le_mul_left _ hdec
        _ = 2 ^ (r + 1) * (504 * (2 ^ (r * 3) * 2 ^ er)) * 2 ^ er := by
              rw [show (504 : Nat) = 28 * 18 from rfl]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 ^ (r + 1) * (504 * 2 ^ m) * 2 ^ er := by rw [hpow_m]
    rw [Nat.mul_add, Nat.mul_add] at hstep1
    rw [Nat.add_mul]
    exact Nat.le_trans hstep1 (by rw [hstep2]; exact Nat.add_le_add_left hstep3 _)
  have hsum_le : sumFin nRounds (fun r =>
      2 ^ nRounds * (7 * (4 * (2 ^ (r * 3) - 1) *
        ((K * 2 ^ (m - r * 3) * 2 ^ (m - r * 3) + 7 * 225000 * 3 ^ (m - r * 3)) / (7 * 2 ^ (m - r * 3)))))) ≤
      sumFin nRounds (fun r => 2 ^ nRounds * (4 * K * 2 ^ m) + 2 ^ (r + 1) * (504 * 2 ^ m)) :=
    sumFin_le hterm
  rw [sumFin_add_fn] at hsum_le
  have hpart1 : sumFin nRounds (fun _ => 2 ^ nRounds * (4 * K * 2 ^ m)) ≤
      2 ^ nRounds * (4 * K * nRounds * 2 ^ m) := by
    have := sumFin_le_const (n := nRounds) (C := 2 ^ nRounds * (4 * K * 2 ^ m)) (fun _ _ => Nat.le_refl _)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  have hpart2 : sumFin nRounds (fun r => 2 ^ (r + 1) * (504 * 2 ^ m)) ≤ 2 ^ nRounds * (1008 * 2 ^ m) := by
    have heq : sumFin nRounds (fun r => 2 ^ (r + 1) * (504 * 2 ^ m)) =
        (504 * 2 ^ m) * sumFin nRounds (fun r => 2 ^ (r + 1)) := by
      rw [sumFin_mul_left]; apply sumFin_congr; intro r _; exact Nat.mul_comm ..
    rw [heq]
    calc (504 * 2 ^ m) * sumFin nRounds (fun r => 2 ^ (r + 1))
        ≤ (504 * 2 ^ m) * (2 * 2 ^ nRounds) := Nat.mul_le_mul_left _ (sumFin_pow2_shift nRounds)
      _ = 2 ^ nRounds * (1008 * 2 ^ m) := by
          rw [show (1008 : Nat) = 504 * 2 from rfl]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [Nat.mul_add]
  exact Nat.le_trans hsum_le (Nat.add_le_add hpart1 hpart2)

private theorem spec_halverAt {P : Nat → Prop} (oracle : TannerOracle P)
    (e : Nat) (_he : 30 ≤ e) (d : Nat) (hd : P d) :
    ∃ H : List (Nat × Nat),
      (∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      H.length ≤ d * 2 ^ e ∧
      (∀ u : Nat → Bool, ∀ X,
        (countOnesRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countOnesRange 0 (2 ^ e) (applyCEs H u) * SC ≤ specEvalTab d X * 2 ^ e) ∧
        (countZerosRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countZerosRange (2 ^ e) (2 ^ e) (applyCEs H u) * SC ≤ specEvalTab d X * 2 ^ e)) := by
  have hm_pos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hH := oracle (2 ^ e) d hm_pos hd
  refine ⟨hH.1, fun g hg => ⟨Nat.lt_of_lt_of_le (hH.2.1.1 g hg).1 (hH.2.1.1 g hg).2.1, (hH.2.1.1 g hg).2.2⟩,
    hH.2.2.1, fun u X => specEvalTab_sound hm_pos hH.2.1 hH.2.2.2 u⟩

private theorem spec_ec2At {P : Nat → Prop} (B : SpecCertBundle P)
    (evalFn : Nat → Nat → Nat)
    (heval : ∀ a t, evalFn a t = lkSpec2D B.EG B.rdepth B.R (min a (min (ceilDiv t 2) (specEvalTab B.d0 t))) t)
    (e : Nat) (he : 30 ≤ e) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      net.length ≤ ((7 * B.d0 + B.stepCost16) * 2 ^ e * 2 ^ e + 7 * 225000 * 3 ^ e) / (7 * 2 ^ e) ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ B.rtDn * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ B.dx * countOnesRange (2 ^ e) (2 ^ e) v) ∧
      (∀ v : Nat → Bool, ∀ a t,
        countOnesRange 0 (2 ^ e) v * SC ≤ a * 2 ^ e →
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ t * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ evalFn a t * 2 ^ e) := by
  rcases exists_spec_ec2 B e (by omega) with ⟨ec2, hstd, hlen, hbox, htab⟩
  refine ⟨ec2, hstd, ?_, hbox, fun v a t ha ht => by rw [heval a t]; exact htab v a t ha ht⟩
  have hpos : 0 < 7 * 2 ^ e := Nat.mul_pos (by omega) (Nat.two_pow_pos e)
  exact (Nat.le_div_iff_mul_le hpos).mpr (by
    have heq : ec2.length * (7 * 2 ^ e) = 7 * ec2.length * 2 ^ e := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [heq]; exact hlen)

/-! ### Section 3: Record 2 — `RamEvS-R3-4SW` (`≤ 3499/21 ≈ 166.62 N log2 N`) -/

private noncomputable def ramEvSBundle (hRam : HasBalancedRamanujanHalvers) :
    SpecCertBundle (fun d => 2 ≤ d ∧ 2 ∣ d) where
  oracle := ramanujanOracle hRam
  d0 := 10; dH1 := 10
  wA1 := [(68, 66292)]; dsB1 := [14]
  wA2 := [(22, 156500), (34, 109845), (56, 72302)]; dsB2 := [4, 4, 4]
  EG := RamEvS_EG; rdepth := RamEvS_rdepth; NS := RamEvS_NS
  rADn := RamEvS_rADn; rAUp := RamEvS_rAUp; rtDn := RamEvS_rtDn; rtUp := RamEvS_rtUp
  a1 := RamEvS_a1; a2 := RamEvS_a2; dx := RamEvS_dx
  R := RamEvS_R; R2 := RamEvS_R2
  stepCost16 := 976
  hd0_P := ⟨by omega, ⟨5, rfl⟩⟩
  hdH1_P := ⟨by omega, ⟨5, rfl⟩⟩
  hA1_len := rfl; hB1_len := rfl; hA2_len := rfl; hB2_len := rfl
  hA1_P := fun d hd => by simp at hd; rw [hd]; exact ⟨by omega, ⟨34, rfl⟩⟩
  hB1_P := fun d hd => by simp at hd; rw [hd]; exact ⟨by omega, ⟨7, rfl⟩⟩
  hA2_P := fun d hd => by
    simp at hd; rcases hd with rfl | rfl | rfl
    · exact ⟨by omega, ⟨11, rfl⟩⟩
    · exact ⟨by omega, ⟨17, rfl⟩⟩
    · exact ⟨by omega, ⟨28, rfl⟩⟩
  hB2_P := fun d hd => by simp at hd; rw [hd]; exact ⟨by omega, ⟨2, rfl⟩⟩
  hEG_pos := (by decide)
  hNS_pos := (by decide)
  hrA_le := (by decide)
  hrA_8 := (by decide)
  hrt_le := (by decide)
  hrt_lt := (by decide)
  ha1_le := (by decide)
  ha2_le := (by decide)
  hdx_le := (by decide)
  hcost_eq := fun m hdiv => by
    rcases hdiv with ⟨q, rfl⟩
    simp [bpCost]; omega
  hspec_d0 := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact Nat.ble_eq.mp h.1.1.1.1.1.1.1
  hspec_dH1 := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact Nat.ble_eq.mp h.1.1.1.1.1.1.2
  hslope1 := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2
  hslope2 := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2
  hfp := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact Nat.ble_eq.mp h.1.1.1.2
  h8dx := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact Nat.ble_eq.mp h.1.1.2
  hpeelB1 := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact h.1.2
  hpeelB2 := by
    have h := RamEvS_scalars_verified; unfold RamEvS_scalarsOk at h
    simp only [Bool.and_eq_true] at h; exact h.2
  hMono := fun i hi => by
    have hall := allRange_4 RamEvS_mono_0 RamEvS_mono_32 RamEvS_mono_64 RamEvS_mono_96 i (Nat.zero_le i) (Nat.lt_succ_of_le hi)
    exact Bool.and_eq_true _ _ |>.mp hall
  hKT1 := fun i hi => by
    have h0 := allRange_4 RamEvS_kt1_0 RamEvS_kt1_8 RamEvS_kt1_16 RamEvS_kt1_24
    have h1 := allRange_merge (allRange_merge (allRange_merge (allRange_merge h0 RamEvS_kt1_32) RamEvS_kt1_40) RamEvS_kt1_48) RamEvS_kt1_56
    have h2 := allRange_merge (allRange_merge (allRange_merge (allRange_merge h1 RamEvS_kt1_64) RamEvS_kt1_72) RamEvS_kt1_80) RamEvS_kt1_88
    have h3 := allRange_merge h2 RamEvS_kt1_96
    exact h3 i (Nat.zero_le i) (Nat.lt_succ_of_le hi)
  hKT2 := fun i hi => by
    have h0 := allRange_4 RamEvS_kt2_0 RamEvS_kt2_8 RamEvS_kt2_16 RamEvS_kt2_24
    have h1 := allRange_merge (allRange_merge (allRange_merge (allRange_merge h0 RamEvS_kt2_32) RamEvS_kt2_40) RamEvS_kt2_48) RamEvS_kt2_56
    have h2 := allRange_merge (allRange_merge (allRange_merge (allRange_merge h1 RamEvS_kt2_64) RamEvS_kt2_72) RamEvS_kt2_80) RamEvS_kt2_88
    have h3 := allRange_merge h2 RamEvS_kt2_96
    exact h3 i (Nat.zero_le i) (Nat.lt_succ_of_le hi)

private def ramEvSPeriodR : PeriodRSpec where
  F := RamEvS_F; H := RamEvS_H; fdepth := RamEvS_fdepth; R := 3
  rtDn := RamEvS_rtDn; dx := RamEvS_dx
  PL0 := RamEvS_PL0; SR0 := RamEvS_SR0; PL1 := RamEvS_PL1; SR1 := RamEvS_SR1
  zoomStages := [
    (RamEvS_sch.getD 0 [], RamEvS_PL2, RamEvS_SR2),
    (RamEvS_sch.getD 1 [], RamEvS_PL3, RamEvS_SR3),
    (RamEvS_sch.getD 2 [], RamEvS_PL0, RamEvS_SR0)
  ]
  evalFn := RamEvS_evalEc2; t11Fn := specEvalTab
  hF_pos := (by decide)
  hF_even := (by decide)
  hR_pos := (by omega)
  hstages_len := rfl
  hlast_eq := fun last h => by simp at h; rw [← h]; exact ⟨rfl, rfl⟩
  hRzig := fun fb hfb => allRange_4 RamEvS_rzig_0 RamEvS_rzig_16 RamEvS_rzig_32 RamEvS_rzig_48 fb (Nat.zero_le _) hfb
  hZoom := fun k hk => by
    have hk3 : k < 3 := hk
    match k with
    | 0 => exact fun fb hfb => allRange_4 RamEvS_zoom0_0 RamEvS_zoom0_16 RamEvS_zoom0_32 RamEvS_zoom0_48 fb (Nat.zero_le _) hfb
    | 1 => exact fun fb hfb => allRange_4 RamEvS_zoom1_0 RamEvS_zoom1_16 RamEvS_zoom1_32 RamEvS_zoom1_48 fb (Nat.zero_le _) hfb
    | 2 => exact fun fb hfb => allRange_4 RamEvS_zoom2_0 RamEvS_zoom2_16 RamEvS_zoom2_32 RamEvS_zoom2_48 fb (Nat.zero_le _) hfb
    | k' + 3 => omega

private theorem ramEvS_Pdeg :
    ∀ st ∈ ramEvSPeriodR.zoomStages, ∀ op ∈ st.1, zoomOpDegOK (fun d => 2 ≤ d ∧ 2 ∣ d) op := by
  intro st hst op hop
  simp only [ramEvSPeriodR, RamEvS_sch, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;>
    (simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.mem_cons, List.not_mem_nil, or_false] at hop;
     rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [zoomOpDegOK] <;> decide)

/-- **Headline Record 2 (`RamEvS-R3-4SW`, `≤ 3499/21 ≈ 166.62 N log2 N`):**
    Assuming `HasBalancedRamanujanHalvers`, for every `m : Nat` there exists a sorting network
    on `2^m` wires with `21 * net.length ≤ 3499 * m * 2^m`. -/
theorem exists_ramanujan_nlogn_sort (hRam : HasBalancedRamanujanHalvers) (m : Nat) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ m) net ∧
      21 * net.length ≤ 3499 * m * 2 ^ m := by
  let B := ramEvSBundle hRam
  have heval : ∀ a t, RamEvS_evalEc2 a t = lkSpec2D B.EG B.rdepth B.R (min a (min (ceilDiv t 2) (specEvalTab B.d0 t))) t := by
    intro a t; unfold RamEvS_evalEc2; simp only [eagerReduce_eq, natMin_eq_min]; rfl
  rcases exists_periodR_sort ramEvSPeriodR 30 (by omega) (fun d => 2 ≤ d ∧ 2 ∣ d) ramEvS_Pdeg
      (fun e => ((7 * B.d0 + B.stepCost16) * 2 ^ e * 2 ^ e + 7 * 225000 * 3 ^ e) / (7 * 2 ^ e))
      (spec_ec2At B RamEvS_evalEc2 heval) (spec_halverAt (ramanujanOracle hRam)) m with
    ⟨net, hsort, hsmall, hbig⟩
  refine ⟨net, hsort, ?_⟩
  by_cases hm : m < 33
  · have hlen := hsmall hm
    have hbit := bitonicSort_length 0 m
    rw [← hlen] at hbit
    have h1 : 4 * (21 * net.length) ≤ 4 * (3499 * m * 2 ^ m) := by
      have h2 : 4 * net.length ≤ 33 * m * 2 ^ m := by
        rw [hbit]
        have : m * (m + 1) ≤ 33 * m := by
          calc m * (m + 1) ≤ m * 33 := Nat.mul_le_mul_left m (by omega)
            _ = 33 * m := Nat.mul_comm ..
        exact Nat.mul_le_mul_right (2 ^ m) this
      have h3 : 4 * (21 * net.length) = 21 * (4 * net.length) := by omega
      have h4 : 21 * (33 * m * 2 ^ m) ≤ 4 * (3499 * m * 2 ^ m) := by
        have : 21 * (33 * m * 2 ^ m) = 693 * (m * 2 ^ m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [this, show 4 * (3499 * m * 2 ^ m) = 13996 * (m * 2 ^ m) by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · have hge : 33 ≤ m := by omega
    have hbd := hbig hge
    have hzoomC : periodRZoomCost2 ramEvSPeriodR.zoomStages = 402 := by decide
    rw [hzoomC] at hbd
    dsimp only [ramEvSPeriodR] at hbd
    let nRounds := (m - 30) / 3
    let eLeaf := m - nRounds * 3
    have hmul_le : nRounds * 3 ≤ m - 30 := Nat.div_mul_le_self (m - 30) 3
    have hm_eq : m = nRounds * 3 + eLeaf := by omega
    have heL_lo : 30 ≤ eLeaf := by omega
    have heL_hi : eLeaf ≤ 32 := by
      have hdm := Nat.div_add_mod (m - 30) 3
      have hmd := Nat.mod_lt (m - 30) (by omega : 0 < 3)
      dsimp only [eLeaf, nRounds]; omega
    have hK_eq : 7 * B.d0 + B.stepCost16 = 1046 := rfl
    rw [hK_eq] at hbd
    have hsum_bd := spec_period3_cost_sum 1046 m hge
    have hleaf_bd : 4 * (2 ^ (nRounds * 3) - 1) * (bitonicSort 0 (eLeaf + 1)).length ≤ 2244 * 2 ^ m := by
      have hbit := bitonicSort_length 0 (eLeaf + 1)
      have hpow_m : 2 ^ (nRounds * 3) * 2 ^ (eLeaf + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.pow_add, ← hm_eq, Nat.mul_comm]
      have he33 : (eLeaf + 1) * (eLeaf + 2) ≤ 1122 := by
        calc (eLeaf + 1) * (eLeaf + 2) ≤ 33 * 34 := Nat.mul_le_mul (by omega) (by omega)
          _ = 1122 := rfl
      calc 4 * (2 ^ (nRounds * 3) - 1) * (bitonicSort 0 (eLeaf + 1)).length
          = (2 ^ (nRounds * 3) - 1) * (4 * (bitonicSort 0 (eLeaf + 1)).length) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ (nRounds * 3) * ((eLeaf + 1) * (eLeaf + 2) * 2 ^ (eLeaf + 1)) := by
              rw [hbit]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
        _ = ((eLeaf + 1) * (eLeaf + 2)) * (2 ^ (nRounds * 3) * 2 ^ (eLeaf + 1)) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 1122 * (2 * 2 ^ m) := by rw [hpow_m]; exact Nat.mul_le_mul_right _ he33
        _ = 2244 * 2 ^ m := by rw [← Nat.mul_assoc]
    have h14 : 14 * net.length ≤ 6998 * nRounds * 2 ^ m + 16716 * 2 ^ m := by
      have hmul := Nat.mul_le_mul_left 7 hbd
      rw [Nat.mul_add, Nat.mul_add] at hmul
      change 7 * (2 * net.length) ≤
        7 * sumFin nRounds (fun r => 4 * (2 ^ (r * 3) - 1) *
          ((1046 * 2 ^ (m - r * 3) * 2 ^ (m - r * 3) + 7 * 225000 * 3 ^ (m - r * 3)) / (7 * 2 ^ (m - r * 3)))) +
        7 * (nRounds * 402 * 2 ^ m) +
        7 * (4 * (2 ^ (nRounds * 3) - 1) * (bitonicSort 0 (eLeaf + 1)).length) at hmul
      have e1 : 7 * (2 * net.length) = 14 * net.length := by rw [← Nat.mul_assoc]
      have e2 : 7 * (nRounds * 402 * 2 ^ m) = 2814 * nRounds * 2 ^ m := by
        rw [show (2814 : Nat) = 7 * 402 from rfl]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have e3 : 7 * (4 * (2 ^ (nRounds * 3) - 1) * (bitonicSort 0 (eLeaf + 1)).length) ≤ 15708 * 2 ^ m :=
        Nat.le_trans (Nat.mul_le_mul_left 7 hleaf_bd) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
      have e4 : 4 * 1046 * nRounds * 2 ^ m + 2814 * nRounds * 2 ^ m = 6998 * nRounds * 2 ^ m := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have e5 : 1008 * 2 ^ m + 15708 * 2 ^ m = 16716 * 2 ^ m := by rw [← Nat.add_mul]
      rw [e1, e2] at hmul
      have h1 : 14 * net.length ≤ (4 * 1046 * nRounds * 2 ^ m + 1008 * 2 ^ m) + 2814 * nRounds * 2 ^ m + 15708 * 2 ^ m :=
        Nat.le_trans hmul (Nat.add_le_add (Nat.add_le_add_right hsum_bd _) e3)
      omega
    have h42 : 2 * (21 * net.length) ≤ 2 * (3499 * m * 2 ^ m) := by
      have h3 := Nat.mul_le_mul_left 3 h14
      rw [Nat.mul_add] at h3
      have hL : 3 * (14 * net.length) = 2 * (21 * net.length) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have hR : 2 * (3499 * m * 2 ^ m) = 3 * (6998 * nRounds * 2 ^ m) + 6998 * eLeaf * 2 ^ m := by
        rw [hm_eq, Nat.mul_add, Nat.add_mul, Nat.mul_add]
        rw [show (6998 : Nat) = 2 * 3499 from rfl]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hcmp : 3 * (16716 * 2 ^ m) ≤ 6998 * eLeaf * 2 ^ m := by
        have : 3 * (16716 * 2 ^ m) = 50148 * 2 ^ m := by rw [← Nat.mul_assoc]
        rw [this]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [hL] at h3; rw [hR]; exact Nat.le_trans h3 (Nat.add_le_add_left hcmp _)
    omega

end SubQuadraticSortCore
