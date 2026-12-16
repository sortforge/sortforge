module

public import ReserveLiftOpenMeanGrid

/-!
# `ReserveLiftOpenMeanCert`: Verified Rational Upper Bounds `muBound g`

Pure core Lean 4.35.0 kernel certificate for `binomDev g p ≤ muBound g` across all
`p ∈ [0, 1]` and `g ∈ {4, 8, 16, 32, 64}`, matching Section 4 of `paper/reserve_lift.tex`.
-/

@[expose] public section

namespace ReserveLiftOpenMeanCert

open ReserveLiftOpenMean ReserveLiftOpenMeanGrid

def muBoundNum : Nat → Nat
  | 4 => 103925
  | 8 => 72518
  | 16 => 50806
  | 32 => 35766
  | 64 => 25273
  | _ => 1000000

def muBound (g : Nat) : Rat := (muBoundNum g : Rat) / (1000000 : Rat)

private theorem cert_g4 : checkGridBound 4 1024 103925 1000000 = true := by decide +kernel
private theorem cert_g8 : checkGridBound 8 1024 72518 1000000 = true := by decide +kernel
private theorem cert_g16 : checkGridBound 16 1024 50806 1000000 = true := by decide +kernel
private theorem cert_g32 : checkGridBound 32 1024 35766 1000000 = true := by decide +kernel
private theorem cert_g64 : checkGridBound 64 1024 25273 1000000 = true := by decide +kernel

theorem binomDev_le_muBound_4 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomDev 4 p ≤ muBound 4 :=
  binomDev_le_of_checkGridBound (by decide) (by decide) (by decide) cert_g4 hp0 hp1

theorem binomDev_le_muBound_8 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomDev 8 p ≤ muBound 8 :=
  binomDev_le_of_checkGridBound (by decide) (by decide) (by decide) cert_g8 hp0 hp1

theorem binomDev_le_muBound_16 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomDev 16 p ≤ muBound 16 :=
  binomDev_le_of_checkGridBound (by decide) (by decide) (by decide) cert_g16 hp0 hp1

theorem binomDev_le_muBound_32 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomDev 32 p ≤ muBound 32 :=
  binomDev_le_of_checkGridBound (by decide) (by decide) (by decide) cert_g32 hp0 hp1

theorem binomDev_le_muBound_64 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomDev 64 p ≤ muBound 64 :=
  binomDev_le_of_checkGridBound (by decide) (by decide) (by decide) cert_g64 hp0 hp1

theorem binomDev_le_muBound {g : Nat} (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64)
    {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binomDev g p ≤ muBound g := by
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact binomDev_le_muBound_4 hp0 hp1
  · exact binomDev_le_muBound_8 hp0 hp1
  · exact binomDev_le_muBound_16 hp0 hp1
  · exact binomDev_le_muBound_32 hp0 hp1
  · exact binomDev_le_muBound_64 hp0 hp1

end ReserveLiftOpenMeanCert

end
