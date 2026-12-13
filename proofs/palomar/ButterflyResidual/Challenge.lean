module

/-!
# Palomar Challenge: `ButterflyResidual`

Trusted statement surface for the depth-18 rational counterexample to the finite
family of Conjecture 1 in Kahalé, Leighton, Ma, Plaxton, Suel, and Szemerédi (STOC 1995),
matching `proofs/ButterflyResidual.lean` verbatim.
-/

@[expose] public section

namespace ButterflyResidual

def v (x : Rat) := x * (1 - x)

def step (h : Rat → Rat) (x : Rat) := (h (x*x) + h (2*x-x*x)) / 2

def R : Nat → Rat → Rat
  | 0 => v
  | d+1 => step (R d)

def f : Nat → Rat → Rat
  | 0 => fun _ => 0
  | d+1 => fun x => v x + step (f d) x

/-- This denominator scales the midpoint drop to exactly 1/2. -/
def denom (d : Nat) : Rat := 4 * (f d (1/2) - f d (1/4))

def g (d : Nat) (p : Rat) := f d p / denom d

def Good (u : Rat → Rat) : Prop :=
  ∀ p q r : Rat, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    p*q ≤ r → r ≤ p → r ≤ q → u p + u q - u r - u (p+q-r) ≤ p+q-2*r

theorem depth18_violation :
    let p : Rat := 253/512
    2*p*(1-p) < 2*g 18 p - g 18 (p*p) - g 18 (2*p-p*p) := by
  sorry

theorem not_good_18 : ¬ Good (g 18) := by
  sorry

end ButterflyResidual

end
