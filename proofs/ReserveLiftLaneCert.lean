module

public import ReserveLiftLane0Cert
public import ReserveLiftLane1Cert
public import ReserveLiftLane2Cert
public import ReserveLiftLane3Cert
public import ReserveLiftLane4Cert

/-!
# `ReserveLiftLaneCert`: Complete Kernel-Verified 25-Row Lane Certificate

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Combines `ReserveLiftLane0Cert`..`ReserveLiftLane4Cert` to export `lane_row_sound` for all 25 rows
of `paper/anc/reserve_lift.json` (`T = 2220073068`, `H = 10687130376`, `m = 314`).
-/

@[expose] public section

namespace ReserveLiftLaneCert

open ReserveLiftLaneCheck

theorem lane_row_sound (r : Nat) (hr : r < 25) :
    LaneRowSound 314 10687130376 (prevRow r) (laneWidths[r]!) (laneRows[r]!) := by
  match r with
  | 0 => exact row0_sound
  | 1 => exact row1_sound
  | 2 => exact row2_sound
  | 3 => exact row3_sound
  | 4 => exact row4_sound
  | 5 => exact row5_sound
  | 6 => exact row6_sound
  | 7 => exact row7_sound
  | 8 => exact row8_sound
  | 9 => exact row9_sound
  | 10 => exact row10_sound
  | 11 => exact row11_sound
  | 12 => exact row12_sound
  | 13 => exact row13_sound
  | 14 => exact row14_sound
  | 15 => exact row15_sound
  | 16 => exact row16_sound
  | 17 => exact row17_sound
  | 18 => exact row18_sound
  | 19 => exact row19_sound
  | 20 => exact row20_sound
  | 21 => exact row21_sound
  | 22 => exact row22_sound
  | 23 => exact row23_sound
  | 24 => exact row24_sound
  | r + 25 => omega

end ReserveLiftLaneCert

end
