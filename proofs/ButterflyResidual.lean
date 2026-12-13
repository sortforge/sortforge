module

public import ButterflyResidualCert

/-!
Counterexample to the finite family of Conjecture 1 in Kahalé et al. (1995).
The residual is the variance remaining after d independent, uniformly chosen
branches. All statements are over exact rationals.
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

theorem telescope (d : Nat) (x : Rat) :
    f d x - step (f d) x = v x - R d x := by
  induction d generalizing x with
  | zero => simp only [f, R, step]; grind
  | succ d ih =>
    have l := ih (x*x)
    have r := ih (2*x-x*x)
    simp only [R, f, step] at l r ⊢
    grind

theorem endpoints (d : Nat) : R d 0 = 0 ∧ R d 1 = 0 := by
  induction d with
  | zero => simp only [R, v]; grind
  | succ d ih => simp only [R, step]; grind

private theorem maps {x y : Rat} (h : 0 ≤ x) (h' : x ≤ y) (hy : y ≤ 1) :
    (0 ≤ x*x ∧ x*x ≤ y*y ∧ y*y ≤ 1) ∧
    (0 ≤ 2*x-x*x ∧ 2*x-x*x ≤ 2*y-y*y ∧ 2*y-y*y ≤ 1) := by
  have a := Rat.mul_le_mul_of_nonneg_left h' h
  have b := Rat.mul_le_mul_of_nonneg_left h' (show 0 ≤ y by grind)
  have c := Rat.mul_le_mul_of_nonneg_left hy (show 0 ≤ y by grind)
  have e := Rat.mul_le_mul_of_nonneg_left h' (show 0 ≤ 2-x-y by grind)
  have g := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ 1-y by grind) (show 0 ≤ 1-y by grind)
  have i := Rat.mul_le_mul_of_nonneg_left h h
  have j := Rat.mul_le_mul_of_nonneg_left (show x ≤ 1 by grind) h
  grind

theorem lip (d : Nat) {x y : Rat} (h : 0 ≤ x) (h' : x ≤ y) (hy : y ≤ 1) :
    x-y ≤ R d x - R d y ∧ R d x - R d y ≤ y-x := by
  induction d generalizing x y with
  | zero =>
    have := maps h h' hy
    simp only [R, v]; grind
  | succ d ih =>
    obtain ⟨⟨a,b,c⟩,⟨e,g,i⟩⟩ := maps h h' hy
    have l := ih a b c
    have r := ih e g i
    simp only [R, step]
    grind

def grid (n : Nat) : Rat := (n : Rat) / 17179869184

private theorem floor_grid (n : Nat) :
    grid (n*n/scale) ≤ grid n * grid n ∧
    grid n * grid n ≤ grid (n*n/scale) + 1/17179869184 := by
  have a := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (n*n) scale)
  have b := Rat.natCast_le_natCast.mpr
    (show n*n ≤ (n*n/scale)*scale + scale by unfold scale; omega)
  simp only [scale, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at a b
  unfold grid scale
  grind

private theorem grid_range {n : Nat} (hn : n ≤ scale) : 0 ≤ grid n ∧ grid n ≤ 1 := by
  have a := Rat.natCast_le_natCast.mpr hn
  have b := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  simp only [scale, Rat.natCast_ofNat] at a b
  unfold grid
  grind

private theorem base (n : Nat) (hn : n ≤ scale) :
    grid (approxR 0 n) ≤ v (grid n) ∧ v (grid n) ≤ grid (approxR 0 n) + 1/17179869184 := by
  have a := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (n*(scale-n)) scale)
  have b := Rat.natCast_le_natCast.mpr
    (show n*(scale-n) ≤ (n*(scale-n)/scale)*scale + scale by unfold scale; omega)
  have e := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel hn)
  simp only [scale, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at a b e
  have et : ((17179869184 - n : Nat) : Rat) = 17179869184 - (n : Rat) := by grind
  rw [et] at a b
  simp only [grid, v, approxR, scale]
  grind

private theorem branches (n : Nat) (hn : n ≤ scale) :
    let a := n*n/scale
    a ≤ scale ∧ 2*n-a ≤ scale ∧ grid (2*n-a) = 2*grid n-grid a := by
  have x := Nat.mul_le_mul_left n hn
  have z : 2*n*scale ≤ scale*scale + n*n := by
    have t := Nat.sub_add_cancel hn
    have t' : (scale-n)*(scale-n) + 2*n*scale = scale*scale + n*n := by
      grind
    omega
  have h : n*n/scale ≤ n := by unfold scale at *; omega
  have j : 2*n-n*n/scale ≤ scale := by unfold scale at *; omega
  have e := congrArg (fun z : Nat => (z : Rat))
    (Nat.sub_add_cancel (show n*n/scale ≤ 2*n by omega))
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at e
  unfold grid
  exact ⟨Nat.le_trans h hn, j, by grind⟩

private theorem round_avg (a b : Nat) :
    grid ((a+b)/2) ≤ (grid a + grid b)/2 ∧
    (grid a + grid b)/2 ≤ grid ((a+b)/2) + 1/17179869184 := by
  have x := Rat.natCast_le_natCast.mpr (show 2*((a+b)/2) ≤ a+b by omega)
  have y := Rat.natCast_le_natCast.mpr (show a+b ≤ 2*((a+b)/2)+1 by omega)
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at x y
  unfold grid
  grind

def err (d : Nat) : Rat := (2*(d : Rat)+1)/17179869184

theorem enclosure (d n : Nat) (hn : n ≤ scale) :
    grid (approxR d n) - err d ≤ R d (grid n) ∧
    R d (grid n) ≤ grid (approxR d n) + err d := by
  induction d generalizing n with
  | zero =>
    have h := base n hn
    simp only [err, R, Rat.natCast_ofNat]
    grind
  | succ d ih =>
    have e : err (d+1) = err d + 2/17179869184 := by
      simp only [err, Rat.natCast_add, Rat.natCast_ofNat]; grind
    have he : 0 ≤ err (d+1) := by
      have hh := Rat.natCast_le_natCast.mpr (Nat.zero_le (d+1))
      simp only [Rat.natCast_ofNat] at hh
      unfold err
      grind
    by_cases hz : n = 0 ∨ n = scale
    · rw [approxR, ite_eq_left hz]
      have h := endpoints (d+1)
      have u : grid 0 = 0 := by simp only [grid, Rat.natCast_ofNat]; grind
      have w : grid scale = 1 := by simp only [grid, scale, Rat.natCast_ofNat]; grind
      grind
    obtain ⟨ha,hb,hg⟩ := branches n hn
    obtain ⟨hx,hy⟩ := grid_range hn
    have hm := maps hx Rat.le_refl hy
    have hfl := floor_grid n
    have l := lip d (grid_range ha).1 hfl.1 hm.1.2.2
    have r := lip d hm.2.1 (show 2*grid n-grid n*grid n ≤ grid (2*n-n*n/scale) by grind)
      (grid_range hb).2
    have il := ih _ ha
    have ir := ih _ hb
    have av := round_avg (approxR d (n*n/scale)) (approxR d (2*n-n*n/scale))
    rw [approxR, ite_eq_right hz, R, step]
    grind

theorem f_symm (d : Nat) (p : Rat) : f d (1-p) = f d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have a := ih (p*p)
    have b := ih (2*p-p*p)
    simp only [f, step, v]
    grind

/-- This denominator scales the midpoint drop to exactly 1/2. -/
def denom (d : Nat) : Rat := 4 * (f d (1/2) - f d (1/4))

def g (d : Nat) (p : Rat) := f d p / denom d

theorem bounds (d : Nat) (he : err d ≤ 37/17179869184)
    (hm : approxR d 8589934592 = 112206892)
    (hn : approxR d 8489271296 = 112190173) :
    0 < denom d ∧
    (2 * (253/512 : Rat) * (1-253/512)) * denom d <
        2 * f d (253/512) - f d ((253/512)*(253/512)) -
          f d (2*(253/512)-(253/512)*(253/512)) := by
  have m := enclosure d 8589934592 (by decide)
  have n := enclosure d 8489271296 (by decide)
  rw [hm] at m
  rw [hn] at n
  have h₀ : grid 8589934592 = 1/2 := by simp only [grid, Rat.natCast_ofNat]; grind
  have h₁ : grid 8489271296 = 253/512 := by simp only [grid, Rat.natCast_ofNat]; grind
  rw [h₀] at m
  rw [h₁] at n
  simp only [grid, Rat.natCast_ofNat] at m n
  have a := telescope d (1/2)
  have b := telescope d (253/512)
  have c := f_symm d (1/4)
  simp only [step, v] at a b
  unfold denom
  grind

private theorem cancel (a b c t z : Rat) (h : 0 < z)
    (hh : t*z < 2*a-b-c) : t < 2*(a/z) - b/z - c/z := by
  have hi := Rat.mul_inv_cancel z (by grind)
  have e : z*(2*(a/z) - b/z - c/z) = 2*a-b-c := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt h)
  rw [e]
  grind

theorem depth18_violation :
    let p : Rat := 253/512
    2*p*(1-p) < 2*g 18 p - g 18 (p*p) - g 18 (2*p-p*p) := by
  let p : Rat := 253/512
  have depth18_bounds := bounds 18 (by simp only [err, Rat.natCast_ofNat]; grind) half_cert off_cert
  exact cancel (f 18 p) (f 18 (p*p)) (f 18 (2*p-p*p)) (2*p*(1-p))
    (denom 18) depth18_bounds.1 depth18_bounds.2

def Good (u : Rat → Rat) : Prop :=
  ∀ p q r : Rat, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    p*q ≤ r → r ≤ p → r ≤ q → u p + u q - u r - u (p+q-r) ≤ p+q-2*r

private theorem violate (u : Rat → Rat)
    (w : let p : Rat := 253/512
         2*p*(1-p) < 2*u p - u (p*p) - u (2*p-p*p)) : ¬ Good u := by
  intro good
  have h := good (253/512) (253/512) ((253/512)*(253/512))
    (by grind) (by grind) (by grind) (by grind) Rat.le_refl (by grind) (by grind)
  grind

theorem not_good_18 : ¬ Good (g 18) := violate _ depth18_violation

#print axioms not_good_18
end ButterflyResidual
