module

/-
  CornerLift.lean — Headline formalization of the `CornerLift` paper:
  - Re-exports Lemma 1 (`tri_scale_identity`, `proj_dual`, `lemma1_round`),
    Lemma 2 (`lemma2_partner_low`, `lemma2_partner_high`),
    Theorem 3 (`theorem3_scale_transfer_iff`, `theorem3_full_join`),
    explicit radix-4 failure witness (`radix4_failure_witness`),
    general `L ≥ 128 → 128` active-band reduction (`splice_spec_all`, `splice_sorts_inQ`),
    and the recursive `2^r × 2^r` Young merger family (`cornerLiftYoung_sorts`).
  - Proves exact concrete sorting-network upper bounds:
    `S(512) ≤ 9,327`, `S(1024) ≤ 23,093`, `S(2048) ≤ 56,139`,
    `S(65536) ≤ 3,860,979`, `S(131072) ≤ 8,770,535`,
    `S(262144) ≤ 19,725,605`, `S(524288) ≤ 44,096,051`.
  - Proves unconditionally for EVERY `m ≥ 1`:
    `S(2^m) ≤ (1/4) m^2 2^m - 0.413600975269 m 2^m + 65 * 2^m` (exact integer form).
-/

public import AsymptoticBound
public import CornerLiftCore
public import CornerLiftTransfer
public import CornerLiftJoin
public import CornerLiftBand
public import CornerLiftYoung
public import F8Valid
public import PackMonoSound

@[expose] public section

namespace CornerLift

open AsymptoticBound BinaryMerge CornerLiftYoung F8Valid GridSort LeafSorters LeafSort64 LeafYoung NetAlgebra PackMonoSound PeriodicMerge YoungCornerSort

/-! ### 1. Exact Recurrence Function `clLen r` and `cornerLiftYoung_length_eq` -/

def clSig4 (k : Nat) : Nat :=
  (11 * 2 ^ k - (if k % 2 = 0 then 11 else 13)) / 3

def clLen : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 221
  | 4 => 1719
  | m + 5 => 4 * clLen (m + 4) + (4 * (m + 5) - 2) * 4 ^ (m + 4) -
      (61 * 2 ^ (m + 1) + 3 * 2 ^ m + clSig4 m)

theorem clSig4_eq (k : Nat) : clSig4 k = sigma 4 (f4Pow2 k) := by
  have h := f4Pow2_sigma k; unfold clSig4; omega

theorem cornerLiftYoung_length_eq : ∀ r, 3 ≤ r → (cornerLiftYoung r).length = clLen r := by
  intro r; induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk; match k with
    | 0 | 1 => omega
    | 2 => exact cornerLiftYoung_length_base.1
    | 3 => exact cornerLiftYoung_length_base.2
    | m + 4 =>
      have hstep := cornerLiftYoung_length_step m
      rw [ih (by omega), ← clSig4_eq m] at hstep
      change (cornerLiftYoung (m + 5)).length = clLen (m + 5)
      unfold clLen; omega

/-! ### 2. Periodic Merger Bridge (`ValidPeriodic k d F` → `rectYoungMerger` Cleanup) -/

private theorem applyCEs_pm_eq (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat) :
    PeriodicMerge.applyCEs net v w = YoungCornerSort.applyCEs net v w := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (PeriodicMerge.applyCE g.1 g.2 v)

private theorem validPeriodic_cleanup (k d R : Nat) (hk : 0 < k) (F : List PGate)
    (hFwf : ∀ gt ∈ F, gt.WellFormed k) (hFval : ValidPeriodic k d F) :
    (∀ g ∈ instantiate k R F, g.1 < g.2 ∧ g.2 < k * R) ∧
    ∀ z, IsMonotoneProfile k d R z → IsSorted (k * R) (YoungCornerSort.applyCEs (instantiate k R F) (ProfileInit k z)) := by
  refine ⟨fun g hg => ?_, fun z hz i j hij hj hi => ?_⟩
  · rcases List.mem_flatMap.mp hg with ⟨gt, hgt, hm⟩
    rw [instantiateOne_eq_map k R hk gt] at hm; rcases List.mem_map.mp hm with ⟨r, hr, rfl⟩
    have hwf := hFwf gt hgt; unfold PGate.WellFormed at hwf
    have hlt := (gate_lt_rows_iff k R r hk gt).mpr (by have := List.mem_range.mp hr; omega)
    exact ⟨by omega, hlt⟩
  · have hs := hFval R z hz
    unfold applyPNet at hs; rw [← applyCEs_pm_eq] at hi ⊢
    rw [hs.2 i (by omega)] at hi; rw [hs.2 j hj]; simp only [decide_eq_true_eq] at hi ⊢; omega

/-- Helper: build a sorting network on `k * d * d` wires from `S(k*d)`, `S(d)`, `Y(d)`, and `k`-way cleanup. -/
private theorem rectSort_of_cleanup (k d : Nat) (hk : 0 < k) (r : Nat) (hr : 3 ≤ r) (hd : d = 2 ^ r)
    (colNet rowNet sqNet cleanNet : List (Nat × Nat))
    (hcol : IsSortingNet (k * d) colNet) (hrow : IsSortingNet d rowNet)
    (hsq : IsYoungMerger d d (cell r) sqNet)
    (hcl_wf : ∀ g ∈ cleanNet, g.1 < g.2 ∧ g.2 < k * (d * d))
    (hcl_sorts : ∀ z, IsMonotoneProfile k d (d * d) z →
      IsSorted (k * (d * d)) (YoungCornerSort.applyCEs cleanNet (ProfileInit k z))) :
    ∃ net : List (Nat × Nat), IsSortingNet (k * d * d) net ∧
      net.length = d * colNet.length + k * d * rowNet.length + k * sqNet.length + cleanNet.length := by
  subst hd
  have hrm := rectYoungMerger_sorts k (2 ^ r) hk (cell r) (cell_gridBijection r hr) sqNet cleanNet hsq hcl_wf hcl_sorts
  have hgr := gridSort_sorts (k * 2 ^ r) (2 ^ r) (rectWire k (cell r))
    (rectWire_gridBijection k (2 ^ r) hk (cell r) (cell_gridBijection r hr)) colNet rowNet _ hcol hrow hrm
  refine ⟨_, hgr.1, ?_⟩
  rw [hgr.2, List.length_append, GridSort.mapCopies_length]; omega

/-! ### 3. Concrete `CornerLift` Bounds (`512`, `1024`, `2048`, `65536`, `131072`, `262144`, `524288`) -/

theorem cornerLiftYoung_len_8 : (cornerLiftYoung 8).length = 1997811 := by
  rw [cornerLiftYoung_length_eq 8 (by omega)]; decide

theorem exists_sort512_9327 : ∃ net : List (Nat × Nat), IsSortingNet 512 net ∧ net.length = 9327 := by
  rcases exists_sort16_60 with ⟨s16, hs16, hl16⟩
  have hcl := binaryNet_valid 256 4
  have hcls : ∀ z, IsMonotoneProfile 2 16 256 z → IsSorted 512 (YoungCornerSort.applyCEs (binaryNet 256 4) (ProfileInit 2 z)) := by
    intro z hz i j hij hj hi
    have hpeq : ProfileInit 2 z = ProfileInit 2 (fun c => if c = 0 then z 0 else z 1) := by
      funext w; unfold ProfileInit; have : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hpeq] at hi ⊢
    have h1 := binaryNet_sorts 256 4 (z 0) (z 1) (hz.2.1 (by omega)) (hz.1 0 1 (by omega) (by omega)) (hz.2.2 (by omega))
    rw [h1 i (by omega)] at hi; rw [h1 j hj]; simp only [decide_eq_true_eq] at hi ⊢; omega
  have h := rectSort_of_cleanup 2 16 (by omega) 4 (by omega) rfl s32Net s16 (cornerLiftYoung 4) (binaryNet 256 4)
    s32_sorts.1 hs16 (cornerLiftYoung_sorts 4 (by omega)) hcl hcls
  rcases h with ⟨net, hn, hl⟩
  have hb := binaryNet_length 256 4 (by decide)
  exact ⟨net, hn, by rw [hl, s32_sorts.2, hl16, cornerLiftYoung_length_base.2]; omega⟩

theorem exists_sort1024_23093 : ∃ net : List (Nat × Nat), IsSortingNet 1024 net ∧ net.length = 23093 := by
  rcases exists_sort16_60 with ⟨s16, hs16, hl16⟩
  rcases exists_sort64_521 with ⟨s64, hs64, hl64⟩
  have hcl := validPeriodic_cleanup 4 16 256 (by omega) promotedF4_16 (promotedF4Pow4_wf 2) cor_f4_16_valid
  have h := rectSort_of_cleanup 4 16 (by omega) 4 (by omega) rfl s64 s16 (cornerLiftYoung 4) (instantiate 4 256 promotedF4_16)
    hs64 hs16 (cornerLiftYoung_sorts 4 (by omega)) hcl.1 hcl.2
  rcases h with ⟨net, hn, hl⟩
  have hi := instantiate_length 4 256 (by omega) promotedF4_16 (by decide)
  have hp : promotedF4_16.length = 16 := promotedF4Pow4_length 2
  rw [hp, cor_f4_16_sigma] at hi
  exact ⟨net, hn, by rw [hl, hl64, hl16, cornerLiftYoung_length_base.2]; omega⟩

theorem exists_sort2048_56139 : ∃ net : List (Nat × Nat), IsSortingNet 2048 net ∧ net.length = 56139 := by
  rcases exists_sort16_60 with ⟨s16, hs16, hl16⟩
  rcases exists_sort128_1409 with ⟨s128, hs128, hl128⟩
  have hcl4 := validPeriodic_cleanup 4 16 256 (by omega) promotedF4_16 (promotedF4Pow4_wf 2) cor_f4_16_valid
  -- 8-way cleanup = 2 interleaved copies of F(4, 16) on 256 rows + binaryNet 1024 4 (4041 + 4041 + 4081 = 12163)
  let clean8 := mapCopies 2 (fun c i => 2 * i + c) (instantiate 4 256 promotedF4_16) ++ binaryNet 1024 4
  have hcl8_wf : ∀ g ∈ clean8, g.1 < g.2 ∧ g.2 < 2048 := fun g hg => by
    rcases List.mem_append.mp hg with h1 | h2
    · unfold mapCopies relabelNet at h1; rcases List.mem_flatMap.mp h1 with ⟨c, hc, hm⟩
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have := List.mem_range.mp hc; have := hcl4.1 e he; dsimp only; omega
    · exact binaryNet_valid 1024 4 g h2
  have hcl8_sorts : ∀ z, IsMonotoneProfile 8 16 256 z → IsSorted 2048 (YoungCornerSort.applyCEs clean8 (ProfileInit 8 z)) := by
    intro z hz
    dsimp only [clean8]; rw [YoungCornerSort.applyCEs_append]
    let ze := fun j => z (2 * j); let zo := fun j => z (2 * j + 1)
    have hze : IsMonotoneProfile 4 16 256 ze :=
      ⟨fun c1 c2 h12 h2 => hz.1 (2 * c1) (2 * c2) (by omega) (by omega), fun _ => hz.2.1 (by omega),
       fun _ => Nat.le_trans (hz.2.2 (by omega)) (Nat.add_le_add_right (hz.1 6 7 (by omega) (by omega)) _)⟩
    have hzo : IsMonotoneProfile 4 16 256 zo :=
      ⟨fun c1 c2 h12 h2 => hz.1 (2 * c1 + 1) (2 * c2 + 1) (by omega) (by omega),
       fun _ => Nat.le_trans (hz.1 0 1 (by omega) (by omega)) (hz.2.1 (by omega)),
       fun _ => Nat.le_trans (hz.1 0 1 (by omega) (by omega)) (hz.2.2 (by omega))⟩
    have hmc := (applyCEs_mapCopies 2 1024 (fun c i => 2 * i + c) (fun _ _ _ _ h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      (instantiate 4 256 promotedF4_16) (fun g hg => ⟨Nat.lt_trans (hcl4.1 g hg).1 (hcl4.1 g hg).2, (hcl4.1 g hg).2⟩) (ProfileInit 8 z)).1
    have hafter : ∀ u, u < 2048 →
        YoungCornerSort.applyCEs (mapCopies 2 (fun c i => 2 * i + c) (instantiate 4 256 promotedF4_16)) (ProfileInit 8 z) u =
        ProfileInit 2 (fun c => if c = 0 then sumRange ze 4 else sumRange zo 4) u := fun u hu => by
      have heq := hmc (u % 2) (u / 2) (by omega) (by omega)
      rw [show 2 * (u / 2) + u % 2 = u by omega] at heq; rw [heq]
      have hpeq : (fun k => ProfileInit 8 z (2 * k + u % 2)) = ProfileInit 4 (if u % 2 = 0 then ze else zo) := by
        funext k; unfold ProfileInit
        rw [show (2 * k + u % 2) / 8 = k / 4 by omega, show (2 * k + u % 2) % 8 = 2 * (k % 4) + u % 2 by omega]
        by_cases h0 : u % 2 = 0
        · simp [h0, ze]
        · have h1 : u % 2 = 1 := by omega
          simp [h1, zo]
      rw [hpeq]; unfold ProfileInit
      by_cases h0 : u % 2 = 0
      · simp only [h0, ↓reduceIte]
        have hs := cor_f4_16_valid 256 ze hze; rw [← applyCEs_pm_eq]; exact hs.2 (u / 2) (by omega)
      · simp only [h0, ↓reduceIte]
        have hs := cor_f4_16_valid 256 zo hzo; rw [← applyCEs_pm_eq]; exact hs.2 (u / 2) (by omega)
    have hcongr := YoungCornerSort.applyCEs_congr 2048 (binaryNet 1024 4) _ _
      (fun g hg => ⟨Nat.lt_trans (binaryNet_valid 1024 4 g hg).1 (binaryNet_valid 1024 4 g hg).2, (binaryNet_valid 1024 4 g hg).2⟩) hafter
    have hz_le : sumRange ze 4 ≤ 1024 := by
      have := sumRange_mono ze (fun _ => 256) 4 fun c hc => Nat.le_trans (hze.1 0 c (Nat.zero_le _) hc) (hze.2.1 (by omega))
      rwa [sumRange_const] at this
    have hz_ge : sumRange zo 4 ≤ sumRange ze 4 := sumRange_mono zo ze 4 fun c hc => hz.1 (2 * c) (2 * c + 1) (by omega) (by omega)
    have hz_sk : sumRange ze 4 ≤ sumRange zo 4 + 16 := by
      have h1 := hz.1 1 2 (by omega) (by omega); have h2 := hz.1 3 4 (by omega) (by omega)
      have h3 := hz.1 5 6 (by omega) (by omega); have h4 := hz.2.2 (by omega)
      simp only [sumRange, ze, zo, Nat.mul_zero, Nat.mul_one, show 2 * 2 = 4 by decide,
        show 2 * 3 = 6 by decide, show 8 - 1 = 7 by decide, show 0 + 1 = 1 by decide,
        show 2 + 1 = 3 by decide, show 4 + 1 = 5 by decide, show 6 + 1 = 7 by decide] at h4 ⊢; omega
    intro i j hij hj hi
    rw [hcongr i (by omega)] at hi; rw [hcongr j hj]
    have hb := binaryNet_sorts 1024 4 (sumRange ze 4) (sumRange zo 4) hz_le hz_ge hz_sk
    rw [hb i (by omega)] at hi; rw [hb j hj]; simp only [decide_eq_true_eq] at hi ⊢; omega
  have h := rectSort_of_cleanup 8 16 (by omega) 4 (by omega) rfl s128 s16 (cornerLiftYoung 4) clean8
    hs128 hs16 (cornerLiftYoung_sorts 4 (by omega)) hcl8_wf hcl8_sorts
  rcases h with ⟨net, hn, hl⟩
  have hi := instantiate_length 4 256 (by omega) promotedF4_16 (by decide)
  have hp : promotedF4_16.length = 16 := promotedF4Pow4_length 2
  rw [hp, cor_f4_16_sigma] at hi
  have hb := binaryNet_length 1024 4 (by decide)
  have hcl8_len : clean8.length = 12163 := by
    dsimp only [clean8]; rw [List.length_append, GridSort.mapCopies_length]; omega
  exact ⟨net, hn, by rw [hl, hl128, hl16, cornerLiftYoung_length_base.2, hcl8_len]⟩

theorem exists_sort65536_3860979 : ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3860979 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases squareSplit_step 8 (by omega) s256 (cornerLiftYoung 8) hs256 (cornerLiftYoung_sorts 8 (by omega)) with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, hl256, cornerLiftYoung_len_8]⟩

theorem exists_sort131072_8770535 : ∃ net : List (Nat × Nat), IsSortingNet 131072 net ∧ net.length = 8770535 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases exists_sort512_9327 with ⟨s512, hs512, hl512⟩
  have hcls : ∀ z, IsMonotoneProfile 2 256 65536 z → IsSorted 131072 (YoungCornerSort.applyCEs (binaryNet 65536 8) (ProfileInit 2 z)) := by
    intro z hz i j hij hj hi
    have hpeq : ProfileInit 2 z = ProfileInit 2 (fun c => if c = 0 then z 0 else z 1) := by
      funext w; unfold ProfileInit; have : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hpeq] at hi ⊢
    have h1 := binaryNet_sorts 65536 8 (z 0) (z 1) (hz.2.1 (by omega)) (hz.1 0 1 (by omega) (by omega)) (hz.2.2 (by omega))
    rw [h1 i (by omega)] at hi; rw [h1 j hj]; simp only [decide_eq_true_eq] at hi ⊢; omega
  have h := rectSort_of_cleanup 2 256 (by omega) 8 (by omega) rfl s512 s256 (cornerLiftYoung 8) (binaryNet 65536 8)
    hs512 hs256 (cornerLiftYoung_sorts 8 (by omega)) (binaryNet_valid 65536 8) hcls
  rcases h with ⟨net, hn, hl⟩
  have hb := binaryNet_length 65536 8 (by decide)
  have hb' : (binaryNet 65536 8).length = 524033 := by
    revert hb; generalize (binaryNet 65536 8).length = L; intro h; omega
  exact ⟨net, hn, by rw [hl, hl512, hl256, cornerLiftYoung_len_8, hb']⟩

theorem exists_sort262144_19725605 : ∃ net : List (Nat × Nat), IsSortingNet 262144 net ∧ net.length = 19725605 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases exists_sort1024_23093 with ⟨s1024, hs1024, hl1024⟩
  have hcl := validPeriodic_cleanup 4 256 65536 (by omega) (promotedF4Pow4 4) (promotedF4Pow4_wf 4) (promotedF4Pow4_valid 4)
  have h := rectSort_of_cleanup 4 256 (by omega) 8 (by omega) rfl s1024 s256 (cornerLiftYoung 8) (instantiate 4 65536 (promotedF4Pow4 4))
    hs1024 hs256 (cornerLiftYoung_sorts 8 (by omega)) hcl.1 hcl.2
  rcases h with ⟨net, hn, hl⟩
  have hdel : ∀ gt ∈ promotedF4Pow4 4, gt.delta 4 ≤ 65536 := fun gt hgt => by
    have hsig := promotedF4Pow4_sigma 4
    have hle : ∀ net : List PGate, ∀ p ∈ net, p.delta 4 ≤ sigma 4 net := by
      intro net; induction net with | nil => intro _ h; cases h | cons q rest ih =>
        intro p hp; simp only [sigma]; rcases List.mem_cons.mp hp with rfl | hr; { omega }; { have := ih p hr; omega }
    have := hle (promotedF4Pow4 4) gt hgt; omega
  have hi := instantiate_length 4 65536 (by omega) (promotedF4Pow4 4) hdel
  have hsig := promotedF4Pow4_sigma 4
  rw [promotedF4Pow4_length 4] at hi
  exact ⟨net, hn, by rw [hl, hl1024, hl256, cornerLiftYoung_len_8]; omega⟩

theorem exists_sort524288_44096051 : ∃ net : List (Nat × Nat), IsSortingNet 524288 net ∧ net.length = 44096051 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases exists_sort2048_56139 with ⟨s2048, hs2048, hl2048⟩
  have hcl := validPeriodic_cleanup 8 256 65536 (by omega) f8_256 f8_256_wf f8_256_valid
  have h := rectSort_of_cleanup 8 256 (by omega) 8 (by omega) rfl s2048 s256 (cornerLiftYoung 8) (instantiate 8 65536 f8_256)
    hs2048 hs256 (cornerLiftYoung_sorts 8 (by omega)) hcl.1 hcl.2
  rcases h with ⟨net, hn, hl⟩
  have hdel : ∀ gt ∈ f8_256, gt.delta 8 ≤ 65536 := fun gt hgt => by
    have hle : ∀ net : List PGate, ∀ p ∈ net, p.delta 8 ≤ sigma 8 net := by
      intro net; induction net with | nil => intro _ h; cases h | cons q rest ih =>
        intro p hp; simp only [sigma]; rcases List.mem_cons.mp hp with rfl | hr; { omega }; { have := ih p hr; omega }
    have := hle f8_256 gt hgt; rw [f8_256_sigma] at this; omega
  have hi := instantiate_length 8 65536 (by omega) f8_256 hdel
  rw [f8_256_length, f8_256_sigma] at hi
  have hi' : (instantiate 8 65536 f8_256).length = 6289307 := by
    revert hi; generalize (instantiate 8 65536 f8_256).length = L; intro h; omega
  exact ⟨net, hn, by rw [hl, hl2048, hl256, cornerLiftYoung_len_8, hi']⟩

/-! ### 4. Unconditional All-Power-of-Two Asymptotic Bound (`c < -0.413600975269`) -/

private theorem clLen_a_le : ∀ r, 3 ≤ r → 2 * clLen r + 2 * 4 ^ r ≤ r * r * 4 ^ r := by
  intro r; induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk; match k with
    | 0 | 1 => omega
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hih := ih (by omega)
      change 2 * clLen (m + 5) + 2 * 4 ^ (m + 5) ≤ (m + 5) * (m + 5) * 4 ^ (m + 5)
      have hstep : clLen (m + 5) ≤ 4 * clLen (m + 4) + (4 * (m + 5) - 2) * 4 ^ (m + 4) := by
        have hdef : clLen (m + 5) = 4 * clLen (m + 4) + (4 * (m + 5) - 2) * 4 ^ (m + 4) -
            (61 * 2 ^ (m + 1) + 3 * 2 ^ m + clSig4 m) := rfl
        omega
      have h4p : 4 ^ (m + 5) = 4 * 4 ^ (m + 4) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmul := Nat.mul_le_mul_left 4 hih
      rw [Nat.mul_add, ← Nat.mul_assoc 4 2, Nat.mul_comm 4 2, Nat.mul_assoc 2 4, ← Nat.mul_assoc 4 2,
          Nat.mul_comm 4 2, Nat.mul_assoc 2 4, ← h4p, Nat.mul_left_comm 4 ((m + 4) * (m + 4)), ← h4p] at hmul
      have hsq : (m + 5) * (m + 5) * 4 ^ (m + 5) = (m + 4) * (m + 4) * 4 ^ (m + 5) + 2 * ((4 * (m + 5) - 2) * 4 ^ (m + 4)) := by
        rw [h4p, show 2 * ((4 * (m + 5) - 2) * 4 ^ (m + 4)) = (2 * (m + 4) + 1) * (4 * 4 ^ (m + 4)) by
          rw [← Nat.mul_assoc 2, ← Nat.mul_assoc (2 * (m + 4) + 1)]; congr 1; omega]
        rw [← Nat.add_mul]; congr 1
        have h1 : (m + 5) * (m + 5) = (m + 4 + 1) * (m + 4 + 1) := rfl
        rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

private theorem cl64_ineq :
    1000000000000 * (8 * 3639 * 4 ^ 60 + 4 * clLen 8 * 4 ^ 56 + 2 * clLen 16 * 4 ^ 48 +
      clLen 32 * 4 ^ 32 + clLen 64) + 64 * 413600975269 * 4 ^ 64 ≤
    3072 * 1000000000000 * 4 ^ 64 := by decide +kernel

/-- **Unconditional `CornerLift` Asymptotic Bound (`c < -0.413600975269`):**
    For EVERY `m ≥ 1`, there exists an explicit `2^m`-wire sorting network satisfying
    `S(2^m) ≤ (1/4) m^2 2^m - (413600975269 / 10^12) m 2^m + 65 * 2^m`. -/
theorem cornerLift_asymptotic :
    ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * 1000000000000 * net.length + 4 * 413600975269 * m * 2 ^ m ≤
        1000000000000 * m * m * 2 ^ m + 260 * 1000000000000 * 2 ^ m := by
  refine asymptotic_sort_pow2 cornerLiftYoung cornerLiftYoung_sorts
    (fun r hr => by rw [cornerLiftYoung_length_eq r hr]; exact clLen_a_le r hr)
    413600975269 1000000000000 (by omega) (by omega) ?_
  rw [cornerLiftYoung_length_eq 8 (by omega), cornerLiftYoung_length_eq 16 (by omega),
      cornerLiftYoung_length_eq 32 (by omega), cornerLiftYoung_length_eq 64 (by omega)]
  exact cl64_ineq

end CornerLift
