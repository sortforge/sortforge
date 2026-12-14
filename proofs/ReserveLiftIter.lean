module

public import ReserveLiftCover
public import ReserveLiftPromote

/-!
# `ReserveLiftIter`: Period Iteration, Geometric Padding, and Exact Finish

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Given any single-period contraction step reducing `cutError` from `E = 2 ^ e` to `2 ^ (e - b)`
on `J^3 * E`-aligned arrays at per-wire cost `rate_num / rate_den`, iterates down to `< 2 ^ K`,
prunes geometric high-sentinel padding (`O(N)` total), and finishes with `exists_exact_finish`
to produce an unconditional `IsSortingNet N` of size `≤ (rate / b) N log2Ceil N + O(N)`.
-/

@[expose] public section

namespace ReserveLiftIter

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveLiftCore ReserveLiftWindow
open ReserveLiftCover ReserveLiftPromote

private theorem div_mul_ge_self {n m : Nat} (hm : 0 < m) : n ≤ ((n + m - 1) / m) * m := by
  have hdm := Nat.div_add_mod (n + m - 1) m
  have hlt := Nat.mod_lt (n + m - 1) hm
  rw [Nat.mul_comm]; omega

private theorem div_mul_lt_add {n m : Nat} (hm : 0 < m) : ((n + m - 1) / m) * m < n + m := by
  have hdm := Nat.div_add_mod (n + m - 1) m
  have hlt := Nat.mod_lt (n + m - 1) hm
  rw [Nat.mul_comm]; omega

/-- Iterate `p` contraction periods starting at exponent `e`, dividing `E = 2 ^ e` by `2 ^ b`
    each period while `e ≥ K`. Returns a standard network on `N` wires with exact tracking
    of period count `p` and geometric padding sum. -/
private theorem iterate_periods {b K J rate_num rate_den : Nat}
    (hb : 1 ≤ b) (hKb : b < K) (hJ : 1 ≤ J)
    (hstep : ∀ (e numWin : Nat), K ≤ e → 1 ≤ numWin →
      let E := 2 ^ e
      let M := numWin * (J * J * J * E)
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < M) ∧
        rate_den * net.length ≤ rate_num * M ∧
        ∀ v : Nat → Bool, cutError M v ≤ E → cutError M (applyCEs net v) ≤ 2 ^ (e - b))
    (N : Nat) (hN : 1 ≤ N) :
    ∀ e : Nat,
      ∃ (p : Nat) (net : List (Nat × Nat)),
        p * b ≤ e ∧
        e - p * b < K ∧
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
        rate_den * net.length ≤ rate_num * (p * N + 2 * J * J * J * 2 ^ e) ∧
        ∀ v : Nat → Bool, cutError N v ≤ 2 ^ e → cutError N (applyCEs net v) ≤ 2 ^ (e - p * b) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases hK : e < K
    · refine ⟨0, [], by omega, by omega, fun _ h => (by cases h), ?_, fun v hv => by simpa [applyCEs] using hv⟩
      simp
    · have hKe : K ≤ e := by omega
      have hlt : e - b < e := by omega
      obtain ⟨p', net', hpb', hrem', hval', hlen', herr'⟩ := ih (e - b) hlt
      let E := 2 ^ e
      let winLen := J * J * J * E
      have hEpos : 0 < E := Nat.pow_pos (by decide)
      have hwin_pos : 0 < winLen := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hEpos
      let numWin := (N + winLen - 1) / winLen
      have hnumWin_pos : 1 ≤ numWin := by
        have h1 : N ≤ numWin * winLen := div_mul_ge_self (n := N) hwin_pos
        by_cases hz : numWin = 0
        · rw [hz, Nat.zero_mul] at h1; omega
        · exact Nat.pos_of_ne_zero hz
      let M := numWin * winLen
      have hNM : N ≤ M := div_mul_ge_self hwin_pos
      have hMlt : M < N + winLen := div_mul_lt_add hwin_pos
      obtain ⟨stepNet, hstep_val, hstep_len, hstep_err⟩ := hstep e numWin hKe hnumWin_pos
      let pruned := pruneNet N stepNet
      refine ⟨p' + 1, pruned ++ net', ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.succ_mul, show e - (p' * b + b) = e - b - p' * b by omega]; exact hrem'
      · intro g hg; rw [List.mem_append] at hg
        rcases hg with h | h
        · exact pruneNet_valid (fun g' hg' => (hstep_val g' hg').1) g h
        · exact hval' g h
      · rw [List.length_append, Nat.mul_add]
        have hpr_le : rate_den * pruned.length ≤ rate_num * M :=
          Nat.le_trans (Nat.mul_le_mul_left rate_den (pruneNet_length_le N stepNet)) hstep_len
        have hgeom : winLen + 2 * J * J * J * 2 ^ (e - b) ≤ 2 * J * J * J * E := by
          have hpow : 2 * 2 ^ (e - b) ≤ 2 ^ e := by
            have h1 : 2 ^ (e - b) * 2 ^ b = 2 ^ e := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            have h2 : 2 ≤ 2 ^ b := by
              rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]
              have := Nat.pow_pos (a := 2) (n := b - 1) (by decide); omega
            have h3 := Nat.mul_le_mul_left (2 ^ (e - b)) h2
            rw [Nat.mul_comm] at h3; omega
          have hJ3 : 2 * J * J * J * 2 ^ (e - b) = J * J * J * (2 * 2 ^ (e - b)) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
          have hJ3' : 2 * J * J * J * E = J * J * J * E + J * J * J * E := by
            rw [show 2 * J * J * J * E = 2 * (J * J * J * E) by simp only [Nat.mul_assoc], Nat.two_mul]
          dsimp only [winLen, E] at *
          rw [hJ3, hJ3']
          exact Nat.add_le_add_left (Nat.mul_le_mul_left (J * J * J) hpow) _
        have hsum : M + (p' * N + 2 * J * J * J * 2 ^ (e - b)) ≤ (p' + 1) * N + 2 * J * J * J * E := by
          have hsuc : (p' + 1) * N = p' * N + N := Nat.succ_mul p' N
          omega
        calc rate_den * pruned.length + rate_den * net'.length
            ≤ rate_num * M + rate_num * (p' * N + 2 * J * J * J * 2 ^ (e - b)) := Nat.add_le_add hpr_le hlen'
          _ = rate_num * (M + (p' * N + 2 * J * J * J * 2 ^ (e - b))) := (Nat.mul_add _ _ _).symm
          _ ≤ rate_num * ((p' + 1) * N + 2 * J * J * J * E) := Nat.mul_le_mul_left rate_num hsum
      · intro v hv
        rw [applyCEs_append]
        have hmid : cutError N (applyCEs pruned v) ≤ 2 ^ (e - b) := by
          rw [cutError_pruneNet_eq hNM hstep_val v]
          exact hstep_err _ (by rw [cutError_pad_high hNM]; exact hv)
        have hfin := herr' (applyCEs pruned v) hmid
        rwa [show e - b - p' * b = e - (p' + 1) * b by rw [Nat.succ_mul]; omega] at hfin

/-- **General Period-Iteration-to-Sorting Theorem:**
    Given any single-period contraction step reducing `cutError` from `E = 2 ^ e` to `2 ^ (e - b)`
    for `e ≥ K` at per-wire cost `rate_num / rate_den`, and any rational target `c_num / c_den`
    with `rate_num / (b * rate_den) ≤ c_num / c_den`, there exists a constant `C` such that for
    every `N ≥ 1` there is a standard sorting network on `N` wires with
    `c_den * net.length ≤ c_num * N * log2Ceil N + c_den * C * N`. -/
theorem iterate_period_contractor {b K J rate_num rate_den c_num c_den : Nat}
    (hb : 1 ≤ b) (hKb : b < K) (hJ : 1 ≤ J) (hrd : 0 < rate_den)
    (hrate : c_den * rate_num ≤ c_num * (b * rate_den))
    (hstep : ∀ (e numWin : Nat), K ≤ e → 1 ≤ numWin →
      let E := 2 ^ e
      let M := numWin * (J * J * J * E)
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < M) ∧
        rate_den * net.length ≤ rate_num * M ∧
        ∀ v : Nat → Bool, cutError M v ≤ E → cutError M (applyCEs net v) ≤ 2 ^ (e - b)) :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        c_den * net.length ≤ c_num * N * log2Ceil N + c_den * C * N := by
  let A := 2 ^ K
  have hA : 1 ≤ A := Nat.pow_pos (by decide)
  obtain ⟨C_fin, hfin⟩ := exists_exact_finish A hA
  let C_pad := (4 * rate_num * J * J * J + rate_den - 1) / rate_den
  refine ⟨C_pad + C_fin, fun N hN => ?_⟩
  obtain ⟨p, perNet, hpb, hrem, hper_val, hper_len, hper_err⟩ :=
    iterate_periods hb hKb hJ hstep N hN (log2Ceil N)
  obtain ⟨finNet, hfin_val, hfin_len, hfin_sort⟩ := hfin N hN
  refine ⟨perNet ++ finNet, ?_, ?_⟩
  · refine ⟨fun g hg => ?_, fun v => ?_⟩
    · rw [List.mem_append] at hg; rcases hg with h | h
      · exact hper_val g h
      · exact hfin_val g h
    · rw [applyCEs_append]
      apply hfin_sort
      have hv0 : cutError N v ≤ 2 ^ log2Ceil N := Nat.le_trans (cutError_le N v) (log2Ceil_le_pow2 hN)
      exact Nat.le_trans (hper_err v hv0) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [List.length_append, Nat.mul_add]
    have hpow2 : 2 ^ log2Ceil N ≤ 2 * N := Nat.le_of_lt (pow2_log2Ceil_lt_two_mul hN)
    have hpad_mul : 4 * rate_num * J * J * J ≤ rate_den * C_pad := by
      have h : 4 * rate_num * J * J * J ≤ C_pad * rate_den := div_mul_ge_self (n := 4 * rate_num * J * J * J) hrd
      rwa [Nat.mul_comm C_pad rate_den] at h
    have hper_bound : c_den * perNet.length ≤ c_num * N * log2Ceil N + c_den * C_pad * N := by
      have hscaled : rate_den * (c_den * perNet.length) ≤
          rate_den * (c_num * N * log2Ceil N + c_den * C_pad * N) := by
        have h1 : rate_den * (c_den * perNet.length) = c_den * (rate_den * perNet.length) := by
          simp only [Nat.mul_left_comm]
        rw [h1]
        have h2 : c_den * (rate_den * perNet.length) ≤
            c_den * rate_num * (p * N) + c_den * rate_num * (2 * J * J * J * 2 ^ log2Ceil N) := by
          have := Nat.mul_le_mul_left c_den hper_len
          rw [Nat.mul_add, Nat.mul_add] at this
          simpa only [Nat.mul_assoc] using this
        have ht1 : c_den * rate_num * (p * N) ≤ rate_den * (c_num * N * log2Ceil N) := by
          calc c_den * rate_num * (p * N)
              ≤ (c_num * (b * rate_den)) * (p * N) := Nat.mul_le_mul_right _ hrate
            _ = rate_den * (c_num * N * (p * b)) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ rate_den * (c_num * N * log2Ceil N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpb)
        have ht2 : c_den * rate_num * (2 * J * J * J * 2 ^ log2Ceil N) ≤ rate_den * (c_den * C_pad * N) := by
          calc c_den * rate_num * (2 * J * J * J * 2 ^ log2Ceil N)
              ≤ c_den * rate_num * (2 * J * J * J * (2 * N)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
            _ = c_den * (4 * rate_num * J * J * J) * N := by
                have h4 : 2 * 2 = 4 := rfl
                calc c_den * rate_num * (2 * J * J * J * (2 * N))
                    = c_den * ((2 * 2) * rate_num * J * J * J) * N := by
                      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ = c_den * (4 * rate_num * J * J * J) * N := by rw [h4]
            _ ≤ c_den * (rate_den * C_pad) * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left c_den hpad_mul)
            _ = rate_den * (c_den * C_pad * N) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        rw [Nat.mul_add]; exact Nat.le_trans h2 (Nat.add_le_add ht1 ht2)
      exact Nat.le_of_mul_le_mul_left hscaled hrd
    have hfin_bound : c_den * finNet.length ≤ c_den * C_fin * N := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c_den hfin_len
    have hadd_C : c_den * (C_pad + C_fin) * N = c_den * C_pad * N + c_den * C_fin * N := by
      rw [Nat.mul_add, Nat.add_mul]
    rw [hadd_C]; omega

end ReserveLiftIter

end
