module

public import ReserveLiftLaneTable
public import ReserveLiftLaneCert

/-!
# `ReserveLiftLaneBridge`: Bridge from Kernel-Verified Lane Certificate to `LaneTableValid`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Bridges `ReserveLiftLaneCert.lane_row_sound` (`LaneRowSound`) into
`ReserveLiftLaneTable.LaneTableValid` for any prefix `d ∈ [1, 25]` of the 25-row lane table,
and exposes fast `O(1)` lookup tables `laneMaxB1 d` and `laneAd d` with exact equalities.
-/

@[expose] public section

namespace ReserveLiftLaneBridge

open DarbouxLog SubtreeBudgetLog ReserveLiftExpPoly ReserveLiftLaneTable
open ReserveLiftLaneCheck ReserveLiftLaneCert

/-! ### Section 1: `LaneRowSound` to `LaneRowValid` -/

private theorem nat_sub_cast_rat {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel h)
  rw [Rat.natCast_add] at this
  grind

theorem laneRowSound_to_valid {m H w : Nat} {oldRow row : Array Nat}
    (hs : LaneRowSound m H oldRow w row) : LaneRowValid m H oldRow w row := by
  rcases hs with ⟨ho, hr, hw, hdec, hpos, h6w, htrans⟩
  refine ⟨ho, hr, hw, hdec, hpos, h6w, fun i j hi1 him hji hlt => ?_⟩
  rcases htrans i hi1 him j hji hlt with ⟨a, v, e_hi, ha0, ha2, hv0, hv1, hehi, hphi⟩
  refine ⟨a, v, e_hi, ha0, ha2, hv0, hv1, hehi, ?_⟩
  unfold PhiRat fQuad
  rw [← nat_sub_cast_rat (Nat.le_of_lt hlt)]
  exact hphi

/-! ### Section 2: Prefix Construction and Fast `O(1)` `laneMaxB1` / `laneAd` -/

def lanePrefix : Nat → List (Nat × Array Nat)
  | 0 => []
  | d + 1 => lanePrefix d ++ [(laneWidths[d]!, laneRows[d]!)]

def laneHeadArr : Array Nat :=
  #[2653075758, 3243997956, 4050519699, 5151972504, 6745515763,
    8737486837, 11535996726, 15707108869, 22122948783, 32178235158,
    48144645682, 73755824809, 115178456339, 182638570763, 293143389646,
    475063709183, 775819730961, 1274803120333, 2105117579476, 3490176573375,
    5805339362950, 9681753032466, 16181351617595, 27091837368635, 45423988246441]

def laneAdArr : Array Nat :=
  #[2220073067, 2220073067, 2220073067, 2220073067, 2490983168,
    3274954429, 4638381925, 6897589099, 10617953722, 16765027280,
    26970009114, 43988972635, 72467554012, 120231250531, 200480790798,
    335405220607, 562306099684, 944042436873, 1586571647125, 2668336473184,
    4489734573102, 7556215437315, 12717736915470, 21402570160202, 36008842843285]

def laneMaxB1 (d : Nat) : Nat := laneHeadArr[d - 1]!

def laneAd (d : Nat) : Nat := laneAdArr[d - 1]!

private theorem array_append_getElem!_zero {a b : Array Nat} (ha : 0 < a.size) :
    (a ++ b)[0]! = a[0]! := by
  rw [getElem!_pos (a ++ b) 0 (by rw [Array.size_append]; omega),
      getElem!_pos a 0 ha, Array.getElem_append_left ha]

private theorem array_append_getElem!_right {a b : Array Nat} {k : Nat}
    (ha : a.size ≤ k) (hb : k - a.size < b.size) :
    (a ++ b)[k]! = b[k - a.size]! := by
  rw [getElem!_pos (a ++ b) k (by rw [Array.size_append]; omega),
      getElem!_pos b (k - a.size) hb, Array.getElem_append_right ha]

private theorem chunk6_head {c0 c1 c2 c3 c4 c5 : Array Nat} (h0 : 0 < c0.size) :
    (((((c0 ++ c1) ++ c2) ++ c3) ++ c4) ++ c5)[0]! = c0[0]! := by
  have h1 : 0 < (c0 ++ c1).size := by rw [Array.size_append]; omega
  have h2 : 0 < ((c0 ++ c1) ++ c2).size := by rw [Array.size_append]; omega
  have h3 : 0 < (((c0 ++ c1) ++ c2) ++ c3).size := by rw [Array.size_append]; omega
  have h4 : 0 < ((((c0 ++ c1) ++ c2) ++ c3) ++ c4).size := by rw [Array.size_append]; omega
  rw [array_append_getElem!_zero h4, array_append_getElem!_zero h3,
      array_append_getElem!_zero h2, array_append_getElem!_zero h1,
      array_append_getElem!_zero h0]

private theorem chunk6_last {c0 c1 c2 c3 c4 c5 : Array Nat}
    (h0 : c0.size = 55) (h1 : c1.size = 55) (h2 : c2.size = 55)
    (h3 : c3.size = 55) (h4 : c4.size = 55) (h5 : c5.size = 39) :
    (((((c0 ++ c1) ++ c2) ++ c3) ++ c4) ++ c5)[313]! = c5[38]! := by
  have hsz : ((((c0 ++ c1) ++ c2) ++ c3) ++ c4).size = 275 := by
    simp only [Array.size_append, h0, h1, h2, h3, h4]
  rw [array_append_getElem!_right (by omega) (by omega)]
  simp only [hsz]

private theorem laneRow_head_eq (r : Nat) (hr : r < 25) :
    (laneRows[r]!)[0]! = laneHeadArr[r]! := by
  match r with
  | 0 => exact (chunk6_head (by decide) : laneRow0[0]! = _).trans (by decide)
  | 1 => exact (chunk6_head (by decide) : laneRow1[0]! = _).trans (by decide)
  | 2 => exact (chunk6_head (by decide) : laneRow2[0]! = _).trans (by decide)
  | 3 => exact (chunk6_head (by decide) : laneRow3[0]! = _).trans (by decide)
  | 4 => exact (chunk6_head (by decide) : laneRow4[0]! = _).trans (by decide)
  | 5 => exact (chunk6_head (by decide) : laneRow5[0]! = _).trans (by decide)
  | 6 => exact (chunk6_head (by decide) : laneRow6[0]! = _).trans (by decide)
  | 7 => exact (chunk6_head (by decide) : laneRow7[0]! = _).trans (by decide)
  | 8 => exact (chunk6_head (by decide) : laneRow8[0]! = _).trans (by decide)
  | 9 => exact (chunk6_head (by decide) : laneRow9[0]! = _).trans (by decide)
  | 10 => exact (chunk6_head (by decide) : laneRow10[0]! = _).trans (by decide)
  | 11 => exact (chunk6_head (by decide) : laneRow11[0]! = _).trans (by decide)
  | 12 => exact (chunk6_head (by decide) : laneRow12[0]! = _).trans (by decide)
  | 13 => exact (chunk6_head (by decide) : laneRow13[0]! = _).trans (by decide)
  | 14 => exact (chunk6_head (by decide) : laneRow14[0]! = _).trans (by decide)
  | 15 => exact (chunk6_head (by decide) : laneRow15[0]! = _).trans (by decide)
  | 16 => exact (chunk6_head (by decide) : laneRow16[0]! = _).trans (by decide)
  | 17 => exact (chunk6_head (by decide) : laneRow17[0]! = _).trans (by decide)
  | 18 => exact (chunk6_head (by decide) : laneRow18[0]! = _).trans (by decide)
  | 19 => exact (chunk6_head (by decide) : laneRow19[0]! = _).trans (by decide)
  | 20 => exact (chunk6_head (by decide) : laneRow20[0]! = _).trans (by decide)
  | 21 => exact (chunk6_head (by decide) : laneRow21[0]! = _).trans (by decide)
  | 22 => exact (chunk6_head (by decide) : laneRow22[0]! = _).trans (by decide)
  | 23 => exact (chunk6_head (by decide) : laneRow23[0]! = _).trans (by decide)
  | 24 => exact (chunk6_head (by decide) : laneRow24[0]! = _).trans (by decide)
  | r + 25 => omega

private theorem laneRow_ad_eq (r : Nat) (hr : r < 25) :
    (laneRows[r]!)[313]! = laneAdArr[r]! := by
  match r with
  | 0 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow0[313]! = _).trans (by decide)
  | 1 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow1[313]! = _).trans (by decide)
  | 2 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow2[313]! = _).trans (by decide)
  | 3 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow3[313]! = _).trans (by decide)
  | 4 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow4[313]! = _).trans (by decide)
  | 5 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow5[313]! = _).trans (by decide)
  | 6 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow6[313]! = _).trans (by decide)
  | 7 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow7[313]! = _).trans (by decide)
  | 8 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow8[313]! = _).trans (by decide)
  | 9 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow9[313]! = _).trans (by decide)
  | 10 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow10[313]! = _).trans (by decide)
  | 11 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow11[313]! = _).trans (by decide)
  | 12 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow12[313]! = _).trans (by decide)
  | 13 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow13[313]! = _).trans (by decide)
  | 14 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow14[313]! = _).trans (by decide)
  | 15 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow15[313]! = _).trans (by decide)
  | 16 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow16[313]! = _).trans (by decide)
  | 17 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow17[313]! = _).trans (by decide)
  | 18 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow18[313]! = _).trans (by decide)
  | 19 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow19[313]! = _).trans (by decide)
  | 20 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow20[313]! = _).trans (by decide)
  | 21 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow21[313]! = _).trans (by decide)
  | 22 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow22[313]! = _).trans (by decide)
  | 23 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow23[313]! = _).trans (by decide)
  | 24 => exact (chunk6_last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) : laneRow24[313]! = _).trans (by decide)
  | r + 25 => omega

theorem lanePrefix_length (d : Nat) : (lanePrefix d).length = d := by
  induction d with
  | zero => rfl
  | succ k ih => simp [lanePrefix, ih]

theorem topRow_lanePrefix_reverse (d : Nat) (hd1 : 1 ≤ d) :
    topRow laneM laneT (lanePrefix d).reverse = laneRows[d - 1]! := by
  cases d with
  | zero => omega
  | succ k => simp [lanePrefix, List.reverse_append, topRow, ReserveLiftLaneStep.topRow]

theorem topRow_lanePrefix_last (d : Nat) (hd1 : 1 ≤ d) (hd25 : d ≤ 25) :
    (topRow laneM laneT (lanePrefix d).reverse)[laneM - 1]! = laneAd d := by
  rw [topRow_lanePrefix_reverse d hd1]
  exact laneRow_ad_eq (d - 1) (by omega)

private theorem laneHeadArr_step :
    ∀ r, r < 24 → laneHeadArr[r]! ≤ laneHeadArr[r + 1]! := by
  have h : (List.range 24).all (fun r => decide (laneHeadArr[r]! ≤ laneHeadArr[r + 1]!)) = true := by
    decide
  intro r hr
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))

private theorem laneHeadArr_mono :
    ∀ a b, a ≤ b → b < 25 → laneHeadArr[a]! ≤ laneHeadArr[b]! := by
  intro a b hab hb
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : a = k + 1
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (laneHeadArr_step k (by omega))

theorem laneRow_head_le_maxB1 {r d : Nat} (hr : r < d) (hd25 : d ≤ 25) :
    (laneRows[r]!)[0]! ≤ laneMaxB1 d := by
  rw [laneRow_head_eq r (by omega)]
  exact laneHeadArr_mono r (d - 1) (by omega) (by omega)

/-! ### Section 3: `LaneTableValid` for Any Prefix `d ∈ [1, 25]` -/

private theorem laneTableValidAux_snoc {m H max_b1 w : Nat} {row : Array Nat} :
    ∀ (start : Array Nat) (rows : List (Nat × Array Nat)),
      ReserveLiftLaneStep.LaneTableValidAux m H max_b1 start rows →
      LaneRowValid m H (match rows.reverse with | [] => start | (_, r) :: _ => r) w row →
      row[0]! ≤ max_b1 →
      ReserveLiftLaneStep.LaneTableValidAux m H max_b1 start (rows ++ [(w, row)])
  | _, [], _, hrow, hb1 => ⟨hrow, hb1, trivial⟩
  | start, (w0, r0) :: rest, ⟨hrow0, hb10, hrest⟩, hrow, hb1 => by
    refine ⟨hrow0, hb10, laneTableValidAux_snoc r0 rest hrest ?_ hb1⟩
    rw [List.reverse_cons] at hrow
    cases hr : rest.reverse with
    | nil => simpa [hr] using hrow
    | cons p ps => simpa [hr] using hrow

private theorem lanePrefix_valid_aux (max_b1 : Nat) :
    ∀ d, d ≤ 25 → (∀ r, r < d → (laneRows[r]!)[0]! ≤ max_b1) →
      LaneTableValid laneM laneH laneT max_b1 (lanePrefix d)
  | 0, _, _ => trivial
  | k + 1, hk25, hmax => by
    unfold LaneTableValid ReserveLiftLaneStep.LaneTableValid lanePrefix
    have hprev := lanePrefix_valid_aux max_b1 k (by omega) (fun r hr => hmax r (by omega))
    have hval : LaneRowValid laneM laneH (prevRow k) laneWidths[k]! laneRows[k]! :=
      laneRowSound_to_valid (lane_row_sound k (by omega))
    have hmatch : (match (lanePrefix k).reverse with
        | [] => Array.replicate laneM laneT
        | (_, r) :: _ => r) = prevRow k := by
      cases k with
      | zero => rfl
      | succ j => simp [lanePrefix, List.reverse_append, prevRow]
    refine laneTableValidAux_snoc (Array.replicate laneM laneT) (lanePrefix k) hprev ?_ (hmax k (by omega))
    rw [hmatch]
    exact hval

theorem lanePrefix_valid (d : Nat) (hd1 : 1 ≤ d) (hd25 : d ≤ 25) :
    LaneTableValid laneM laneH laneT (laneMaxB1 d) (lanePrefix d) := by
  let _ := hd1
  exact lanePrefix_valid_aux (laneMaxB1 d) d hd25 (fun r hr => laneRow_head_le_maxB1 hr hd25)

end ReserveLiftLaneBridge

end
