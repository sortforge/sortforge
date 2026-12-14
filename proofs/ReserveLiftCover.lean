module

public import ReserveLiftWindow

/-!
# `ReserveLiftCover`: `HasPrescribedFamilyContractor`, `log2Ceil`, Wire Remapping & Product Covers

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides:
1. `HasPrescribedFamilyContractor` (verbatim formalization of `paper/polar_sweep.tex` Theorem 1).
2. `log2Ceil` with exact power-of-2 bounds (`N ≤ 2 ^ log2Ceil N < 2 * N`).
3. `remapNet`: strictly-increasing wire remapping preserving length, standardness, and semantics.
4. `tileNet` & `prodCover`: dyadic tiling of a compressor and its `Δ`-cover, plus cover pushforward
   and disjoint-coordinate cover product (`combineCovers`).
-/

@[expose] public section

namespace ReserveLiftCover

open DarbouxLog SubtreeBudget SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow

/-! ### Section 1: Prescribed-Family Contractor Hypothesis & `log2Ceil` -/

/-- **Theorem 1 of `paper/polar_sweep.tex` (Prescribed-Family Contraction):**
    For every `R ≥ 2^208`, `n ≥ 1`, `T ≥ 1` with `n ≤ 2^R * T`, and any nonempty prescribed
    family `F` of binary words on `n` wires with `ln |F| ≤ 8 * T` and `cutError n x ≤ 2^R * T`
    for all `x ∈ F`, there exists a standard comparator network on `n` wires of size
    `≤ 1.794350 * R * n` reducing `cutError n` to at most `T` on every `x ∈ F`. -/
def HasPrescribedFamilyContractor : Prop :=
  ∀ (R n T : Nat), 2 ^ 208 ≤ R → 1 ≤ n → 1 ≤ T → n ≤ 2 ^ R * T →
    ∀ F : List (Nat → Bool), 0 < F.length →
      ln (F.length : Rat) ≤ QReal.ofRat ((8 * T : Nat) : Rat) →
      (∀ x ∈ F, cutError n x ≤ 2 ^ R * T) →
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) ∧
        100000 * net.length ≤ 179435 * R * n ∧
        ∀ x ∈ F, cutError n (applyCEs net x) ≤ T

def log2CeilAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2CeilAux fuel ((n + 1) / 2)

def log2Ceil (n : Nat) : Nat := log2CeilAux n n

theorem log2Ceil_one : log2Ceil 1 = 0 := rfl

private theorem log2CeilAux_spec : ∀ fuel n, 1 ≤ n → n ≤ fuel →
    n ≤ 2 ^ log2CeilAux fuel n ∧ (2 ≤ n → 2 ^ (log2CeilAux fuel n - 1) < n)
  | 0, _, hn, hnf => by omega
  | fuel + 1, n, hn, hnf => by
    by_cases h1 : n ≤ 1
    · simp only [log2CeilAux, h1, ↓reduceIte, Nat.pow_zero]; exact ⟨trivial, fun h2 => by omega⟩
    · simp only [log2CeilAux, h1, ↓reduceIte]
      have ⟨hlo, hhi⟩ := log2CeilAux_spec fuel ((n + 1) / 2) (by omega) (by omega)
      have hk : 1 + log2CeilAux fuel ((n + 1) / 2) - 1 = log2CeilAux fuel ((n + 1) / 2) := by omega
      constructor
      · rw [show 1 + log2CeilAux fuel ((n + 1) / 2) = log2CeilAux fuel ((n + 1) / 2) + 1 by omega, Nat.pow_succ]; omega
      · intro _; rw [hk]
        by_cases h2 : (n + 1) / 2 = 1
        · rw [h2]; cases fuel with | zero => omega | succ f' => simp [log2CeilAux]; omega
        · have hprev := hhi (by omega)
          let k := log2CeilAux fuel ((n + 1) / 2)
          have hpos : 1 ≤ k := by
            by_cases hz : k = 0
            · have : (n + 1) / 2 ≤ 2 ^ k := hlo; rw [hz] at this; simp at this; omega
            · omega
          have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv => lhs; rw [show k = (k - 1) + 1 by omega]
            rw [Nat.pow_succ, Nat.mul_comm]
          change 2 ^ k < n; change 2 ^ (k - 1) < (n + 1) / 2 at hprev; omega

theorem log2Ceil_le_pow2 {n : Nat} (hn : 1 ≤ n) : n ≤ 2 ^ log2Ceil n :=
  (log2CeilAux_spec n n hn (Nat.le_refl n)).1

theorem pow2_log2Ceil_lt_two_mul {n : Nat} (hn : 1 ≤ n) : 2 ^ log2Ceil n < 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp [log2Ceil, log2CeilAux]
  · have h : 2 ^ (log2Ceil n - 1) < n := (log2CeilAux_spec n n hn (Nat.le_refl n)).2 (by omega)
    have hpos : 1 ≤ log2Ceil n := by
      have hle := log2Ceil_le_pow2 hn
      by_cases hz : log2Ceil n = 0
      · rw [hz] at hle; simp at hle; omega
      · omega
    conv => lhs; rw [show log2Ceil n = (log2Ceil n - 1) + 1 by omega]
    rw [Nat.pow_succ]; omega

/-! ### Section 2: Strictly-Increasing Wire Remapping -/

def remapNet (emb : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (emb g.1, emb g.2)

theorem remapNet_length (emb : Nat → Nat) (net : List (Nat × Nat)) :
    (remapNet emb net).length = net.length := by simp [remapNet]

theorem remapNet_valid {n M : Nat} {emb : Nat → Nat}
    (hmono : ∀ i j, i < j → j < n → emb i < emb j) (hbd : ∀ i, i < n → emb i < M)
    {net : List (Nat × Nat)} (hnet : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < n) :
    ∀ g ∈ remapNet emb net, g.1 < g.2 ∧ g.2 < M := by
  intro g hg; rw [remapNet, List.mem_map] at hg; rcases hg with ⟨⟨a, b⟩, hab, rfl⟩
  have := hnet (a, b) hab; exact ⟨hmono a b this.1 this.2, hbd b this.2⟩

theorem applyCEs_remapNet {n : Nat} {emb : Nat → Nat}
    (hinj : ∀ i j, i < n → j < n → emb i = emb j → i = j)
    {net : List (Nat × Nat)} (hin : ∀ g ∈ net, g.1 < n ∧ g.2 < n) (v : Nat → Bool) :
    (∀ i, i < n → applyCEs (remapNet emb net) v (emb i) = applyCEs net (fun j => v (emb j)) i) ∧
    (∀ w, (∀ i, i < n → emb i ≠ w) → applyCEs (remapNet emb net) v w = v w) := by
  induction net generalizing v with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hg := hin (a, b) (List.Mem.head _)
    have hrest := fun g' hg' => hin g' (List.Mem.tail _ hg')
    have hcons : remapNet emb ((a, b) :: rest) = (emb a, emb b) :: remapNet emb rest := rfl
    have ⟨hI, hO⟩ := ih hrest (applyCE (emb a) (emb b) v)
    have hstep : ∀ j, j < n → applyCE (emb a) (emb b) v (emb j) = applyCE a b (fun k => v (emb k)) j := by
      intro j hj; unfold applyCE
      by_cases hja : j = a
      · subst hja; simp
      · by_cases hjb : j = b
        · subst hjb; have hne : emb j ≠ emb a := fun h => hja (hinj j a hj hg.1 h)
          simp [hja, hne]
        · have h1 : emb j ≠ emb a := fun h => hja (hinj j a hj hg.1 h)
          have h2 : emb j ≠ emb b := fun h => hjb (hinj j b hj hg.2 h)
          simp [hja, hjb, h1, h2]
    have hcongr : ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
        (∀ g ∈ gs, g.1 < n ∧ g.2 < n) → (∀ j, j < n → u1 j = u2 j) →
        ∀ j, j < n → applyCEs gs u1 j = applyCEs gs u2 j := by
      intro gs; induction gs with
      | nil => intro _ _ _ h; exact h
      | cons g' rs ihr =>
        intro u1 u2 hr h; have hg' := hr g' (List.Mem.head _)
        exact ihr _ _ (fun x hx => hr x (List.Mem.tail _ hx)) fun j hj => by
          unfold applyCE; rw [h g'.1 hg'.1, h g'.2 hg'.2, h j hj]
    refine ⟨fun i hi => ?_, fun w hw => ?_⟩
    · rw [hcons, applyCEs, hI i hi, applyCEs]
      exact hcongr rest _ _ hrest hstep i hi
    · rw [hcons, applyCEs, hO w hw]; unfold applyCE
      simp [Ne.symm (hw a hg.1), Ne.symm (hw b hg.2)]

/-! ### Section 3: Tiled Compressor & Product `Δ`-Covers -/

theorem ln_nat_pow (a : Nat) (ha : 0 < a) (q : Nat) :
    ln (((a ^ q : Nat) : Rat)) = (q : Rat) • ln (a : Rat) := by
  induction q with
  | zero => simp [ln_one, QReal.zero_smul]
  | succ k ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, ln_mul (rat_natCast_pos (Nat.pow_pos ha)) (rat_natCast_pos ha),
        ih, Rat.natCast_add, QReal.add_smul, show ((1 : Nat) : Rat) = 1 from rfl, QReal.one_smul]

def tileNet (r : Nat) (comp : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | q + 1 => tileNet r comp q ++ shiftNet (q * r) comp

theorem tileNet_length (r : Nat) (comp : List (Nat × Nat)) (q : Nat) :
    (tileNet r comp q).length = q * comp.length := by
  induction q with
  | zero => simp [tileNet]
  | succ k ih => simp only [tileNet, List.length_append, shiftNet_length, ih, Nat.succ_mul]

theorem tileNet_valid {r : Nat} {comp : List (Nat × Nat)}
    (hcomp : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < r) :
    ∀ q, ∀ g ∈ tileNet r comp q, g.1 < g.2 ∧ g.2 < q * r
  | 0, _, hg => by cases hg
  | q + 1, g, hg => by
    rw [tileNet, List.mem_append] at hg; rcases hg with h | h
    · have := tileNet_valid hcomp q g h
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.mul_le_mul_right r (by omega))⟩
    · rw [shiftNet, List.mem_map] at h; rcases h with ⟨g', hg', rfl⟩
      have := hcomp g' hg'; rw [Nat.succ_mul]; exact ⟨by omega, by omega⟩

theorem applyCEs_tileNet (r : Nat) (comp : List (Nat × Nat))
    (hcomp : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < r) :
    ∀ q (v : Nat → Bool) (j i : Nat), j < q → i < r →
      applyCEs (tileNet r comp q) v (j * r + i) = applyCEs comp (fun u => v (j * r + u)) i := by
  intro q; induction q with
  | zero => intro _ _ _ hj; omega
  | succ k ih =>
    intro v j i hj hi
    rw [tileNet, applyCEs_append]
    by_cases hjk : j < k
    · have hfr : applyCEs (shiftNet (k * r) comp) (applyCEs (tileNet r comp k) v) (j * r + i) =
          applyCEs (tileNet r comp k) v (j * r + i) := by
        apply applyCEs_frame; intro g hg; rw [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', _, rfl⟩
        have hle : (j + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
        rw [Nat.succ_mul] at hle; exact ⟨by omega, by omega⟩
      rw [hfr]; exact ih v j i hjk hi
    · have hjeq : j = k := by omega
      subst hjeq; rw [applyCEs_shiftNet]
      have hcongr : ∀ (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
          (∀ g ∈ gs, g.1 < r ∧ g.2 < r) → (∀ u, u < r → u1 u = u2 u) →
          ∀ u, u < r → applyCEs gs u1 u = applyCEs gs u2 u := by
        intro gs; induction gs with
        | nil => intro _ _ _ h; exact h
        | cons g' rs ihr =>
          intro u1 u2 hr h; have hg' := hr g' (List.Mem.head _)
          exact ihr _ _ (fun x hx => hr x (List.Mem.tail _ hx)) fun u hu => by
            unfold applyCE; rw [h g'.1 hg'.1, h g'.2 hg'.2, h u hu]
      refine hcongr comp _ _ (fun g hg => by have := hcomp g hg; omega) (fun u hu => ?_) i hi
      exact applyCEs_frame (tileNet r comp j) v (j * r + u) fun g hg => by
        have := tileNet_valid hcomp j g hg; omega

def prodCover (r : Nat) (C : List (Nat → Bool)) : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | q + 1 =>
    (prodCover r C q).flatMap fun w1 =>
      C.map fun w2 => fun idx => if idx < q * r then w1 idx else w2 (idx - q * r)

theorem prodCover_length (r : Nat) (C : List (Nat → Bool)) (q : Nat) :
    (prodCover r C q).length = C.length ^ q := by
  induction q with
  | zero => rfl
  | succ k ih =>
    simp only [prodCover, List.length_flatMap]
    have hmap : ((prodCover r C k).map fun w1 => (C.map fun w2 => fun idx => if idx < k * r then w1 idx else w2 (idx - k * r)).length) =
        List.replicate (C.length ^ k) C.length := by apply List.ext_getElem <;> simp [ih]
    have hrep : ∀ m v : Nat, (List.replicate m v).sum = m * v := fun m v => by
      induction m with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega
    rw [hmap, hrep, Nat.pow_succ]

theorem deltaDisagree_split (a b : Nat) (u w : Nat → Bool) :
    deltaDisagree (a + b) u w ≤ deltaDisagree a u w + deltaDisagree b (fun i => u (a + i)) (fun i => w (a + i)) := by
  have h1 : (List.range (a + b)).countP (fun i => u i && !w i) =
      (List.range a).countP (fun i => u i && !w i) +
      (List.range b).countP (fun i => u (a + i) && !w (a + i)) := by
    rw [range_split_eq (z := a) (by omega), show a + b - a = b by omega, List.countP_append, List.countP_map]; rfl
  have h2 : (List.range (a + b)).countP (fun i => !u i && w i) =
      (List.range a).countP (fun i => !u i && w i) +
      (List.range b).countP (fun i => !u (a + i) && w (a + i)) := by
    rw [range_split_eq (z := a) (by omega), show a + b - a = b by omega, List.countP_append, List.countP_map]; rfl
  unfold deltaDisagree; dsimp only; rw [h1, h2]
  have := Nat.le_max_left ((List.range a).countP fun i => u i && !w i) ((List.range a).countP fun i => !u i && w i)
  have := Nat.le_max_right ((List.range a).countP fun i => u i && !w i) ((List.range a).countP fun i => !u i && w i)
  have := Nat.le_max_left ((List.range b).countP fun i => u (a + i) && !w (a + i)) ((List.range b).countP fun i => !u (a + i) && w (a + i))
  have := Nat.le_max_right ((List.range b).countP fun i => u (a + i) && !w (a + i)) ((List.range b).countP fun i => !u (a + i) && w (a + i))
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem prodCover_covers {r rad : Nat} {comp : List (Nat × Nat)} {C : List (Nat → Bool)}
    (hcomp : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < r)
    (hC : ∀ v : Nat → Bool, ∃ w ∈ C, deltaDisagree r (applyCEs comp v) w ≤ rad) :
    ∀ q (v : Nat → Bool), ∃ w ∈ prodCover r C q,
      deltaDisagree (q * r) (applyCEs (tileNet r comp q) v) w ≤ q * rad := by
  intro q; induction q with
  | zero => intro v; exact ⟨fun _ => false, List.Mem.head _, by simp [deltaDisagree]⟩
  | succ k ih =>
    intro v
    obtain ⟨w1, hw1, hd1⟩ := ih v
    obtain ⟨w2, hw2, hd2⟩ := hC (fun u => v (k * r + u))
    let w : Nat → Bool := fun idx => if idx < k * r then w1 idx else w2 (idx - k * r)
    refine ⟨w, ?_, ?_⟩
    · unfold prodCover; rw [List.mem_flatMap]
      exact ⟨w1, hw1, List.mem_map.mpr ⟨w2, hw2, rfl⟩⟩
    · rw [Nat.succ_mul]
      have hsp := deltaDisagree_split (k * r) r (applyCEs (tileNet r comp (k + 1)) v) w
      have hL : deltaDisagree (k * r) (applyCEs (tileNet r comp (k + 1)) v) w =
          deltaDisagree (k * r) (applyCEs (tileNet r comp k) v) w1 := by
        have hagree : ∀ idx, idx < k * r →
            applyCEs (tileNet r comp (k + 1)) v idx = applyCEs (tileNet r comp k) v idx ∧ w idx = w1 idx := fun idx hidx => by
          refine ⟨?_, by simp [w, hidx]⟩
          rw [tileNet, applyCEs_append]
          exact applyCEs_frame _ _ idx fun g hg => by
            rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact ⟨by omega, by omega⟩
        unfold deltaDisagree; congr 1
        · exact List.countP_congr fun i hi => by have := hagree i (List.mem_range.mp hi); rw [this.1, this.2]
        · exact List.countP_congr fun i hi => by have := hagree i (List.mem_range.mp hi); rw [this.1, this.2]
      have hR : deltaDisagree r (fun i => applyCEs (tileNet r comp (k + 1)) v (k * r + i)) (fun i => w (k * r + i)) =
          deltaDisagree r (applyCEs comp (fun u => v (k * r + u))) w2 := by
        have hagree : ∀ i, i < r →
            applyCEs (tileNet r comp (k + 1)) v (k * r + i) = applyCEs comp (fun u => v (k * r + u)) i ∧
            w (k * r + i) = w2 i := fun i hi => by
          refine ⟨applyCEs_tileNet r comp hcomp (k + 1) v k i (by omega) hi, ?_⟩
          simp [w, show ¬(k * r + i < k * r) by omega, Nat.add_sub_cancel_left]
        unfold deltaDisagree; congr 1
        · exact List.countP_congr fun i hi => by have := hagree i (List.mem_range.mp hi); dsimp only; rw [this.1, this.2]
        · exact List.countP_congr fun i hi => by have := hagree i (List.mem_range.mp hi); dsimp only; rw [this.1, this.2]
      rw [hL, hR] at hsp; rw [Nat.succ_mul]; omega

/-! ### Section 4: Combining Covers on Disjoint Coordinates -/

def combineCovers (isRes : Nat → Bool) (C1 C2 : List (Nat → Bool)) : List (Nat → Bool) :=
  C1.flatMap fun w1 => C2.map fun w2 => fun i => if isRes i then w2 i else w1 i

theorem combineCovers_length (isRes : Nat → Bool) (C1 C2 : List (Nat → Bool)) :
    (combineCovers isRes C1 C2).length = C1.length * C2.length := by
  unfold combineCovers; rw [List.length_flatMap]
  have hmap : (C1.map fun w1 => (C2.map fun w2 => fun i => if isRes i then w2 i else w1 i).length) =
      List.replicate C1.length C2.length := by apply List.ext_getElem <;> simp
  have hrep : ∀ m v : Nat, (List.replicate m v).sum = m * v := fun m v => by
    induction m with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega
  rw [hmap, hrep]

theorem combineCovers_delta {n : Nat} (isRes : Nat → Bool) (u w1 w2 : Nat → Bool) :
    deltaDisagree n u (fun i => if isRes i then w2 i else w1 i) ≤
      max ((List.range n).countP fun i => !isRes i && u i && !w1 i)
          ((List.range n).countP fun i => !isRes i && !u i && w1 i) +
      max ((List.range n).countP fun i => isRes i && u i && !w2 i)
          ((List.range n).countP fun i => isRes i && !u i && w2 i) := by
  have hsplit : ∀ (p q1 q2 : Nat → Bool),
      (∀ i, p i = true → (q1 i = true ∨ q2 i = true)) →
      (List.range n).countP p ≤ (List.range n).countP q1 + (List.range n).countP q2 := by
    intro p q1 q2 h; suffices ∀ l : List Nat, l.countP p ≤ l.countP q1 + l.countP q2 from this (List.range n)
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      simp only [List.countP_cons]; cases hp : p a
      · simp; omega
      · rcases h a hp with hq | hr
        · simp [hq]; omega
        · simp [hr]; omega
  have h1 := hsplit (fun i => u i && !(if isRes i then w2 i else w1 i))
    (fun i => !isRes i && u i && !w1 i) (fun i => isRes i && u i && !w2 i) fun i h => by
      cases hr : isRes i <;> simp [hr] at h ⊢ <;> exact h
  have h2 := hsplit (fun i => !u i && (if isRes i then w2 i else w1 i))
    (fun i => !isRes i && !u i && w1 i) (fun i => isRes i && !u i && w2 i) fun i h => by
      cases hr : isRes i <;> simp [hr] at h ⊢ <;> exact h
  unfold deltaDisagree; dsimp only
  have := Nat.le_max_left ((List.range n).countP fun i => !isRes i && u i && !w1 i) ((List.range n).countP fun i => !isRes i && !u i && w1 i)
  have := Nat.le_max_right ((List.range n).countP fun i => !isRes i && u i && !w1 i) ((List.range n).countP fun i => !isRes i && !u i && w1 i)
  have := Nat.le_max_left ((List.range n).countP fun i => isRes i && u i && !w2 i) ((List.range n).countP fun i => isRes i && !u i && w2 i)
  have := Nat.le_max_right ((List.range n).countP fun i => isRes i && u i && !w2 i) ((List.range n).countP fun i => isRes i && !u i && w2 i)
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

end ReserveLiftCover

end
