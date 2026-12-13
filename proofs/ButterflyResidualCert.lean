module

/- Fixed-point computations for the depth-18 collision witness.
All divisions here are natural-number floors. -/
@[expose] public section
namespace ButterflyResidual

def scale : Nat := 17179869184

def approxR : Nat → Nat → Nat
  | 0, n => n * (scale - n) / scale
  | d+1, n =>
    if n = 0 ∨ n = scale then 0 else
    let a := n * n / scale
    (approxR d a + approxR d (2*n - a)) / 2

set_option maxHeartbeats 0 in
theorem half_cert : approxR 18 8589934592 = 112206892 := by decide +kernel

set_option maxHeartbeats 0 in
theorem off_cert : approxR 18 8489271296 = 112190173 := by decide +kernel

end ButterflyResidual
