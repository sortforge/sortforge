module

public import PolarSweepTreeBound
public import ReserveLiftWindow

/-!
# `PolarSweepBaseNet`: Tiled Tree Network & Sorting-Permutation Wire Remapping

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Tiles `q = n / 2^d` disjoint copies of `buildTreeNet`, constructs a sorting permutation `σ`
of the predicted bins, and proves `exists_sorted_baseNet`: an arbitrary-port network `baseNet`
on `n` wires of size `≤ (treePrice / 2) * n` whose expected `cutError` on `Bern(p)^n` is
`≤ 4 * n / K` for every `p ∈ [0, 1]`.
-/

@[expose] public section

namespace PolarSweepBaseNet

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetNet SubtreeBudget SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow
open PolarSweepProdConc PolarSweepBern PolarSweepTreeVar PolarSweepTreeScore PolarSweepTreeNet PolarSweepTreeBound

/-! ### Section 1: Disjoint Tiling of `buildTreeNet` -/

def tileNet (B : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | q + 1, net0 => tileNet B q net0 ++ shiftNet (q * B) net0
theorem tileNet_length (B : Nat) (net0 : List (Nat × Nat)) :
    ∀ q, (tileNet B q net0).length = q * net0.length
  | 0 => by simp [tileNet]
  | q + 1 => by simp only [tileNet, List.length_append, shiftNet_length, tileNet_length B net0 q, Nat.succ_mul]
theorem tileNet_valid {B : Nat} {net0 : List (Nat × Nat)} (hv : ∀ g ∈ net0, g.1 < g.2 ∧ g.2 < B) :
    ∀ q g, g ∈ tileNet B q net0 → g.1 < g.2 ∧ g.2 < q * B
  | 0, _, h => by cases h
  | q + 1, g, hg => by
    unfold tileNet at hg; rw [List.mem_append] at hg
    rcases hg with hg | hg
    · have := tileNet_valid hv q g hg; rw [Nat.succ_mul]; omega
    · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩; have := hv g' hg'; rw [Nat.succ_mul]; omega

theorem applyCEs_tileNet_block {B : Nat} {net0 : List (Nat × Nat)} (hv : ∀ g ∈ net0, g.1 < g.2 ∧ g.2 < B) :
    ∀ (q b w : Nat) (u : Nat → Bool), b < q → w < B →
      applyCEs (tileNet B q net0) u (b * B + w) = applyCEs net0 (fun i => u (b * B + i)) w
  | 0, _, _, _, hb, _ => by omega
  | q + 1, b, w, u, hb, hw => by
    unfold tileNet; rw [applyCEs_append]
    by_cases hbq : b < q
    · rw [applyCEs_outside (fun g hg => by
        rcases List.mem_map.mp hg with ⟨g', _, rfl⟩
        have hle : b * B + B ≤ q * B := by
          have := Nat.mul_le_mul_right B (show b + 1 ≤ q by omega); rwa [Nat.succ_mul] at this
        omega)]
      exact applyCEs_tileNet_block hv q b w u hbq hw
    · have hbe : b = q := by omega
      subst hbe; rw [applyCEs_shiftNet]
      refine applyCEs_congr_on (fun g hg => by have := hv g hg; omega) (fun i hi => ?_) w hw
      exact applyCEs_outside (fun g hg => by have := tileNet_valid hv b g hg; omega) u

private theorem bernExpect_cast' {a b : Nat} (h : a = b) (p : Rat) (g : (Fin a → Bool) → Rat) :
    bernExpect a p g = bernExpect b p (fun z => g (fun i => z ⟨i.val, h ▸ i.isLt⟩)) := by subst h; rfl

theorem tileNet_bern_sum {B : Nat} (hB : 0 < B) {net0 : List (Nat × Nat)}
    (hv : ∀ g ∈ net0, g.1 < g.2 ∧ g.2 < B) (pred0 : Nat → Nat) (j : Nat) (p : Rat) :
    ∀ q : Nat,
      bernExpect (q * B) p (fun x =>
        sumRange (q * B) (fun w => if applyCEs (tileNet B q net0) (extWord x) w != decide (j ≤ pred0 (w % B)) then (1 : Rat) else 0)) =
      (q : Rat) * bernExpect B p (fun x =>
        sumRange B (fun w => if applyCEs net0 (extWord x) w != decide (j ≤ pred0 w) then (1 : Rat) else 0))
  | 0 => by simp only [Nat.zero_mul, sumRange]; rw [bernExpect_const]; grind
  | q + 1 => by
    have hmul : (q + 1) * B = q * B + B := Nat.succ_mul q B
    rw [bernExpect_cast' hmul p, bernExpect_split]
    have hsplit : ∀ (x : Fin (q * B) → Bool) (y : Fin B → Bool),
        sumRange ((q + 1) * B) (fun w =>
          if applyCEs (tileNet B (q + 1) net0) (extWord (fun i : Fin ((q + 1) * B) => concatWord x y ⟨i.val, hmul ▸ i.isLt⟩)) w !=
            decide (j ≤ pred0 (w % B)) then (1 : Rat) else 0) =
        sumRange (q * B) (fun w => if applyCEs (tileNet B q net0) (extWord x) w != decide (j ≤ pred0 (w % B)) then (1 : Rat) else 0) +
        sumRange B (fun w => if applyCEs net0 (extWord y) w != decide (j ≤ pred0 w) then (1 : Rat) else 0) := fun x y => by
      rw [show sumRange ((q + 1) * B) _ = sumRange (q * B + B) _ from congrArg (fun N => sumRange N _) hmul, sumRange_split]
      congr 1
      · refine sumRange_congr (q * B) _ _ fun w hw => ?_
        have hstep : applyCEs (tileNet B (q + 1) net0) (extWord (fun i : Fin ((q + 1) * B) => concatWord x y ⟨i.val, hmul ▸ i.isLt⟩)) w =
            applyCEs (tileNet B q net0) (extWord x) w := by
          change applyCEs (tileNet B q net0 ++ shiftNet (q * B) net0) _ w = _
          rw [applyCEs_append, applyCEs_outside (fun g hg => by rcases List.mem_map.mp hg with ⟨g', _, rfl⟩; omega)]
          refine applyCEs_congr_on (fun g hg => by have := tileNet_valid hv q g hg; omega) (fun i hi => ?_) w hw
          unfold extWord concatWord; simp only [hi, show i < (q + 1) * B by omega, ↓reduceDIte]
        rw [hstep]
      · refine sumRange_congr B _ _ fun w hw => ?_
        have hmod : (q * B + w) % B = w := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
        have hstep : applyCEs (tileNet B (q + 1) net0) (extWord (fun i : Fin ((q + 1) * B) => concatWord x y ⟨i.val, hmul ▸ i.isLt⟩)) (q * B + w) =
            applyCEs net0 (extWord y) w := by
          rw [applyCEs_tileNet_block hv (q + 1) q w _ (Nat.lt_succ_self q) hw]
          refine applyCEs_congr_on (fun g hg => by have := hv g hg; omega) (fun i hi => ?_) w hw
          unfold extWord concatWord
          simp only [hi, show q * B + i < (q + 1) * B by omega, show ¬(q * B + i < q * B) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hmod, hstep]
    rw [bernExpect_congr fun x => (bernExpect_congr fun y => hsplit x y).trans (by rw [bernExpect_add, bernExpect_const])]
    rw [bernExpect_add, tileNet_bern_sum hB hv pred0 j p q, bernExpect_const, Rat.natCast_add]; grind

/-! ### Section 2: Sorting Permutation & Wire Remapping -/

private theorem exists_max_range (key : Nat → Nat) :
    ∀ n, 0 < n → ∃ idx < n, ∀ i, i < n → key i ≤ key idx
  | 0, h => by omega
  | 1, _ => ⟨0, by omega, fun i hi => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
  | n + 2, _ => by
    obtain ⟨idx, hidx, hmax⟩ := exists_max_range key (n + 1) (by omega)
    by_cases h : key idx ≤ key (n + 1)
    · exact ⟨n + 1, by omega, fun i hi => by
        by_cases hin : i = n + 1
        · subst hin; exact Nat.le_refl _
        · exact Nat.le_trans (hmax i (by omega)) h⟩
    · exact ⟨idx, by omega, fun i hi => by
        by_cases hin : i = n + 1
        · subst hin; omega
        · exact hmax i (by omega)⟩

theorem exists_sortPerm (key : Nat → Nat) :
    ∀ n, ∃ σ : Nat → Nat, IsPerm n σ ∧ ∀ i j, i ≤ j → j < n → key (σ i) ≤ key (σ j)
  | 0 => ⟨id, ⟨fun _ h => by omega, fun _ _ h => by omega, fun _ h => by omega⟩, fun _ _ _ h => by omega⟩
  | n + 1 => by
    obtain ⟨idx, hidx, hmax⟩ := exists_max_range key (n + 1) (Nat.succ_pos n)
    obtain ⟨τ, hτ, hτmono⟩ := exists_sortPerm (fun i => key (swapAt idx n i)) n
    let σ : Nat → Nat := fun i => swapAt idx n (if i < n then τ i else i)
    have hsw_lt : ∀ k, k < n + 1 → swapAt idx n k < n + 1 := fun k hk => by
      unfold swapAt; by_cases h1 : k = idx
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : k = n
        · simp only [h2, show n ≠ idx by omega, ↓reduceIte]; exact hidx
        · simp only [h1, h2, ↓reduceIte]; exact hk
    have hsw_inv : ∀ k, swapAt idx n (swapAt idx n k) = k := fun k => by
      unfold swapAt; by_cases h1 : k = idx
      · subst h1; by_cases h2 : n = k <;> simp [h2]
      · by_cases h2 : k = n
        · subst h2; simp [show k ≠ idx by omega]
        · simp [h1, h2]
    have hperm : IsPerm (n + 1) σ := by
      refine ⟨fun i hi => hsw_lt _ (by
          by_cases h : i < n
          · simp [h]; have := hτ.1 i h; omega
          · simp [h, hi]),
        fun i j hi hj hij => ?_, fun y hy => ?_⟩
      · have h1 := congrArg (swapAt idx n) hij; dsimp only [σ] at h1; rw [hsw_inv, hsw_inv] at h1
        by_cases hi' : i < n <;> by_cases hj' : j < n
        · simp only [hi', hj', ↓reduceIte] at h1; exact hτ.2.1 i j hi' hj' h1
        · simp only [hi', hj', ↓reduceIte] at h1; have := hτ.1 i hi'; omega
        · simp only [hi', hj', ↓reduceIte] at h1; have := hτ.1 j hj'; omega
        · omega
      · let z := swapAt idx n y
        have hz : z < n + 1 := hsw_lt y hy
        by_cases hzn : z < n
        · obtain ⟨k, hk, hkz⟩ := hτ.2.2 z hzn
          exact ⟨k, by omega, by dsimp only [σ]; simp only [hk, ↓reduceIte, hkz]; exact hsw_inv y⟩
        · have hze : z = n := by omega
          exact ⟨n, by omega, by dsimp only [σ]; simp only [Nat.lt_irrefl, ↓reduceIte]; rw [show swapAt idx n n = swapAt idx n z from congrArg (swapAt idx n) hze.symm]; exact hsw_inv y⟩
    refine ⟨σ, hperm, fun i j hij hj => ?_⟩
    by_cases hjn : j < n
    · have hin : i < n := by omega
      dsimp only [σ]; simp only [hin, hjn, ↓reduceIte]; exact hτmono i j hij hjn
    · have hje : j = n := by omega
      rw [hje]; dsimp only [σ]; simp only [Nat.lt_irrefl, ↓reduceIte]
      have hsn : swapAt idx n n = idx := by unfold swapAt; by_cases h : n = idx <;> simp [h]
      rw [hsn]; exact hmax _ (hperm.1 i (by omega))

def remapNet (f : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (f g.1, f g.2)

theorem applyCEs_remapNet {n : Nat} {f : Nat → Nat} (hf : IsPerm n f)
    {net : List (Nat × Nat)} (hnet : ∀ g ∈ net, g.1 < n ∧ g.2 < n)
    (u : Nat → Bool) : ∀ i, i < n →
      applyCEs (remapNet f net) u (f i) = applyCEs net (fun j => u (f j)) i := by
  induction net generalizing u with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hnet (a, b) (List.Mem.head _)
    have hrest := fun g' hg' => hnet g' (List.Mem.tail _ hg')
    intro i hi
    have hcons : remapNet f ((a, b) :: rest) = (f a, f b) :: remapNet f rest := rfl
    rw [hcons, applyCEs, ih hrest (applyCE (f a) (f b) u) i hi, applyCEs]
    refine applyCEs_congr_on hrest (fun j hj => ?_) i hi
    unfold applyCE
    by_cases hja : j = a
    · subst hja; simp
    · have hnea : f j ≠ f a := fun h => hja (hf.2.1 j a hj hg.1 h)
      by_cases hjb : j = b
      · subst hjb; simp [hja, hnea]
      · have hneb : f j ≠ f b := fun h => hjb (hf.2.1 j b hj hg.2 h)
        simp [hja, hjb, hnea, hneb]

private theorem bernExpect_perm {n : Nat} {π : Nat → Nat} (hπ : IsPerm n π) (p : Rat)
    (g : (Fin n → Bool) → Rat) :
    bernExpect n p (fun x => g (fun i => x ⟨π i.val, hπ.1 i.val i.isLt⟩)) = bernExpect n p g := by
  let πF : Fin n → Fin n := fun i => ⟨π i.val, hπ.1 i.val i.isLt⟩
  have hndA : ∀ m, (allWords m).Nodup := fun m => by
    induction m with | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩ | succ t ih =>
      unfold allWords; rw [List.nodup_append]
      have hsn : ∀ b (x y : Fin t → Bool), snocWord x b = snocWord y b → x = y := fun b x y h =>
        funext fun i => by simpa [snocWord, i.isLt] using congrFun h ⟨i.val, by omega⟩
      have hmap : ∀ b, ((allWords t).map (fun x => snocWord x b)).Nodup := fun b => by
        suffices ∀ l : List (Fin t → Bool), l.Nodup → (l.map (fun x => snocWord x b)).Nodup from this _ ih
        intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ihl =>
          intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩; rw [hsn b y a hyx] at hy; exact h.1 hy, ihl h.2⟩
      exact ⟨hmap false, hmap true, fun a ha b hb heq => by
        subst heq; rcases List.mem_map.mp ha with ⟨x, _, rfl⟩; rcases List.mem_map.mp hb with ⟨y, _, hxy⟩
        have := congrFun hxy (Fin.last t); simp [snocWord, Fin.last] at this⟩
  have hwt : ∀ x : Fin n → Bool, weight (fun i => x (πF i)) = weight x := fun x => by
    have hcp : ∀ u : Fin n → Bool, weight u = (List.range n).countP (fun i => if h : i < n then u ⟨i, h⟩ else false) := fun u => by
      unfold weight; rw [show List.finRange n = (List.range n).pmap (fun i h => ⟨i, h⟩) (fun _ h => List.mem_range.mp h) by apply List.ext_getElem <;> simp]
      suffices ∀ (l : List Nat) (hl : ∀ a ∈ l, a < n), (l.pmap (fun i h => (⟨i, h⟩ : Fin n)) hl).countP u = l.countP (fun i => if h : i < n then u ⟨i, h⟩ else false) from this _ _
      intro l; induction l with | nil => intros; rfl | cons a as ih => intro hl; simp only [List.pmap, List.countP_cons, hl a (List.Mem.head _), ↓reduceDIte, ih (fun z hz => hl z (List.Mem.tail _ hz))]
    rw [hcp, hcp]; conv => rhs; rw [← countP_perm hπ]
    exact List.countP_congr fun i hi => by have hin := List.mem_range.mp hi; simp only [hin, hπ.1 i hin, ↓reduceDIte, πF]
  rw [bernExpect_eq_sum_weights, bernExpect_eq_sum_weights]
  refine sumRange_congr (n + 1) _ _ fun k _ => ?_
  congr 1; rw [← sumListRat_map (fun x : Fin n → Bool => fun i => x (πF i)) g]
  have hbij : ∀ x y : Fin n → Bool, (fun i => x (πF i)) = (fun i => y (πF i)) → x = y := fun x y h => by
    funext i; obtain ⟨j, hj, hji⟩ := hπ.2.2 i.val i.isLt
    have := congrFun h ⟨j, hj⟩; dsimp only [πF] at this; rwa [show (⟨π j, hπ.1 j hj⟩ : Fin n) = i from Fin.ext hji] at this
  have hnd1 : ((wordsOfWeight n k).map (fun x i => x (πF i))).Nodup := by
    suffices ∀ l : List (Fin n → Bool), l.Nodup → (l.map (fun x i => x (πF i))).Nodup from this _ ((hndA n).filter _)
    intro l; induction l with | nil => intros; exact List.nodup_nil | cons a as ih =>
      intro h; rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; rw [hbij b a hba] at hb; exact h.1 hb, ih h.2⟩
  have hmem : ∀ y, y ∈ (wordsOfWeight n k).map (fun x i => x (πF i)) ↔ y ∈ wordsOfWeight n k := fun y => by
    rw [List.mem_map]; constructor
    · rintro ⟨x, hx, rfl⟩; exact mem_wordsOfWeight ((hwt x).trans (beq_iff_eq.mp (List.mem_filter.mp hx).2))
    · intro hy
      let x : Fin n → Bool := fun i => y ⟨(Classical.choose (hπ.2.2 i.val i.isLt)), (Classical.choose_spec (hπ.2.2 i.val i.isLt)).1⟩
      have hxy : (fun i => x (πF i)) = y := funext fun i => by
        dsimp only [x, πF]; congr 1; apply Fin.ext
        have hspec := Classical.choose_spec (hπ.2.2 (π i.val) (hπ.1 i.val i.isLt))
        exact hπ.2.1 _ i.val hspec.1 i.isLt hspec.2
      have hwx : weight x = k := by rw [← hwt x, hxy]; exact beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact ⟨x, mem_wordsOfWeight hwx, hxy⟩
  classical
  exact sumListRat_nodup_eq hnd1 ((hndA n).filter _) hmem g

/-! ### Section 3: Sorted-Template Base Network Existence -/

private theorem sumRange_ind_eq_countP (N : Nat) (f : Nat → Bool) :
    sumRange N (fun k => if f k then (1 : Rat) else 0) = ((List.range N).countP f : Rat) := by
  induction N with | zero => rfl | succ r ih => rw [sumRange, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih]; cases f r <;> simp [Rat.natCast_add] <;> grind

theorem exists_sorted_baseNet
    {m h K d n : Nat} (hm : 64 ≤ m) (hb : h = 2 ^ m + 2 * m) (hK : K = 2 ^ h)
    (hd : d = 8 * 2 ^ m * (h + 1)) (hdvd : 2 ^ d ∣ n)
    {ln2Lo : Rat} (hln2_gt : 1 / 2 < ln2Lo) (hln2_le : QReal.ofRat ln2Lo ≤ ln 2)
    (hp_lt : ((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288) < 4 * ((2 ^ m : Nat) : Rat)) :
    ∃ baseNet : List (Nat × Nat),
      (∀ g ∈ baseNet, g.1 < n ∧ g.2 < n ∧ g.1 ≠ g.2) ∧
      (baseNet.length : Rat) ≤ ((((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288)) / 2) * (n : Rat) ∧
      ∀ p : Rat, 0 ≤ p → p ≤ 1 →
        bernExpect n p (fun x => (cutError n (applyCEs baseNet (extWord x)) : Rat)) ≤ 4 * (n : Rat) / (K : Rat) := by
  have hh4 : 4 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; have : 4 ≤ 2 ^ 64 := by decide
    omega
  have hhm : h ≤ 2 ^ (m + 1) := by
    have h2m : 2 * m ≤ 2 ^ m := by
      suffices ∀ k, 4 ≤ k → 2 * k ≤ 2 ^ k from this m (by omega)
      intro k hk; induction k with
      | zero => omega
      | succ r ih =>
        by_cases hr : r < 4
        · have : r = 3 := by omega
          subst this; decide
        · have := ih (by omega); rw [Nat.pow_succ]; omega
    rw [Nat.pow_succ]; omega
  let B := 2 ^ d; have hBpos : 0 < B := Nat.pow_pos (by decide)
  obtain ⟨q, hnq⟩ := hdvd; have hqn : q * B = n := by rw [Nat.mul_comm]; exact hnq.symm
  let F0 := unifCDF K; let net0 := buildTreeNet K d F0
  let pred0 : Nat → Nat := fun w => stopBin K (leafCDF K d F0 w); let tNet := tileNet B q net0
  have hv0 : ∀ g ∈ net0, g.1 < g.2 ∧ g.2 < B := buildTreeNet_valid K d F0
  have hvt : ∀ g ∈ tNet, g.1 < g.2 ∧ g.2 < n := fun g hg => hqn ▸ tileNet_valid hv0 q g hg
  obtain ⟨σ, hσ, hσmono⟩ := exists_sortPerm (fun w => pred0 (w % B)) n
  let σInv : Nat → Nat := fun i => if h : i < n then Classical.choose (hσ.2.2 i h) else i
  have hσInv_spec : ∀ i, i < n → σInv i < n ∧ σ (σInv i) = i := fun i hi => by dsimp only [σInv]; simp only [hi, ↓reduceDIte]; exact Classical.choose_spec (hσ.2.2 i hi)
  have hσInv_perm : IsPerm n σInv :=
    ⟨fun i hi => (hσInv_spec i hi).1,
     fun i j hi hj hij => by have := congrArg σ hij; rwa [(hσInv_spec i hi).2, (hσInv_spec j hj).2] at this,
     fun y hy => ⟨σ y, hσ.1 y hy, hσ.2.1 _ y (hσInv_spec (σ y) (hσ.1 y hy)).1 hy (hσInv_spec (σ y) (hσ.1 y hy)).2⟩⟩
  let baseNet := remapNet σInv tNet
  refine ⟨baseNet, ?_, ?_, ?_⟩
  · intro g hg; rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩; have h1 := hvt g' hg'
    exact ⟨hσInv_perm.1 g'.1 (by omega), hσInv_perm.1 g'.2 h1.2, fun heq => by have := hσInv_perm.2.1 g'.1 g'.2 (by omega) h1.2 heq; omega⟩
  · have hlen : baseNet.length = q * net0.length := by dsimp only [baseNet, remapNet]; rw [List.length_map, tileNet_length]
    rw [hlen, Rat.natCast_mul, buildTreeNet_length]
    have hact := expected_active_steps_le hh4 hhm hK (isCDF_unifCDF (hK ▸ Nat.pow_pos (by decide))) hln2_gt hln2_le d
    have hnq_rat : (q : Rat) * (B : Rat) = (n : Rat) := by rw [← Rat.natCast_mul, hqn]
    have h1 := rat_mul_le_mul_of_nonneg_right (show sumRange d (fun t => treeExpectStopped K t false F0 (fun st _ => if st then (0 : Rat) else 1)) / 2 ≤
        ((((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288)) / 2) by grind) (rat_natCast_nonneg n)
    have hrew : (q : Rat) * ((B : Rat) * (sumRange d (fun t => treeExpectStopped K t false F0 (fun st _ => if st then (0 : Rat) else 1)) / 2)) =
        (sumRange d (fun t => treeExpectStopped K t false F0 (fun st _ => if st then (0 : Rat) else 1)) / 2) * (n : Rat) := by rw [← Rat.mul_assoc, hnq_rat, Rat.mul_comm]
    dsimp only [B] at hrew; rw [hrew]; exact h1
  · intro p hp0 hp1
    obtain ⟨j, _, hbern0⟩ := treeNet_bern_disagree_le hh4 hhm hK hd hln2_gt hln2_le hp_lt hp0 hp1
    let Tj : Nat → Bool := fun k => decide (j ≤ pred0 (σ k % B))
    have hTj_sorted : IsSorted n Tj := fun a b hab hb ha => by
      dsimp only [Tj] at ha ⊢; rw [decide_eq_true_eq] at ha ⊢; exact Nat.le_trans ha (hσmono a b (by omega) hb)
    have hce_le : ∀ x : Fin n → Bool, (cutError n (applyCEs baseNet (extWord x)) : Rat) ≤
        sumRange n (fun k => if applyCEs baseNet (extWord x) k != Tj k then (1 : Rat) else 0) := fun x => by
      have h1 := cutError_diff_le_deltaDisagree n (applyCEs baseNet (extWord x)) Tj
      rw [(cutError_zero_iff_sorted n Tj).mpr hTj_sorted, Nat.zero_add] at h1
      have hham : deltaDisagree n (applyCEs baseNet (extWord x)) Tj ≤ (List.range n).countP (fun k => applyCEs baseNet (extWord x) k != Tj k) := by
        unfold deltaDisagree
        refine Nat.max_le.mpr ⟨countP_mono _ fun k _ hk => ?_, countP_mono _ fun k _ hk => ?_⟩
        · cases hu : applyCEs baseNet (extWord x) k <;> cases ht : Tj k <;> simp [hu, ht] at hk ⊢
        · cases hu : applyCEs baseNet (extWord x) k <;> cases ht : Tj k <;> simp [hu, ht] at hk ⊢
      rw [sumRange_ind_eq_countP]; exact Rat.natCast_le_natCast.mpr (Nat.le_trans h1 hham)
    have hperm_sum : ∀ x : Fin n → Bool,
        sumRange n (fun k => if applyCEs baseNet (extWord x) k != Tj k then (1 : Rat) else 0) =
        sumRange n (fun w => if applyCEs tNet (extWord (fun i : Fin n => x ⟨σInv i.val, hσInv_perm.1 i.val i.isLt⟩)) w !=
          decide (j ≤ pred0 (w % B)) then (1 : Rat) else 0) := fun x => by
      rw [sumRange_ind_eq_countP, sumRange_ind_eq_countP]; congr 1; rw [← countP_perm hσInv_perm]
      refine List.countP_congr fun w hw => ?_
      have hwn := List.mem_range.mp hw
      have hconj := applyCEs_remapNet hσInv_perm (fun g hg => by have := hvt g hg; omega) (extWord x) w hwn
      have hcongr := applyCEs_congr_on (fun g hg => by have := hvt g hg; omega)
        (u1 := fun i => extWord x (σInv i)) (u2 := extWord (fun i : Fin n => x ⟨σInv i.val, hσInv_perm.1 i.val i.isLt⟩))
        (fun i hi => by unfold extWord; simp only [hi, hσInv_perm.1 i hi, ↓reduceDIte]) w hwn
      dsimp only [baseNet, Tj]; rw [hconj, hcongr, (hσInv_spec w hwn).2]
    refine Rat.le_trans (bernExpect_mono hp0 hp1 hce_le) ?_
    rw [bernExpect_congr hperm_sum, bernExpect_perm hσInv_perm p (fun x => sumRange n (fun w => if applyCEs tNet (extWord x) w != decide (j ≤ pred0 (w % B)) then (1 : Rat) else 0))]
    have hq_eq : bernExpect n p (fun x => sumRange n (fun w => if applyCEs tNet (extWord x) w != decide (j ≤ pred0 (w % B)) then (1 : Rat) else 0)) =
        (q : Rat) * bernExpect B p (fun x => sumRange B (fun w => if applyCEs net0 (extWord x) w != decide (j ≤ pred0 w) then (1 : Rat) else 0)) := by
      subst hqn; exact tileNet_bern_sum hBpos hv0 pred0 j p q
    rw [hq_eq]
    have hmul := Rat.mul_le_mul_of_nonneg_left hbern0 (rat_natCast_nonneg q)
    have hrhs : (q : Rat) * (4 * (B : Rat) / (K : Rat)) = 4 * (n : Rat) / (K : Rat) := by
      have hnq_rat : (q : Rat) * (B : Rat) = (n : Rat) := by rw [← Rat.natCast_mul, hqn]
      rw [Rat.div_def, Rat.div_def]; calc (q : Rat) * (4 * (B : Rat) * (K : Rat)⁻¹) = 4 * ((q : Rat) * (B : Rat)) * (K : Rat)⁻¹ := by grind
        _ = 4 * (n : Rat) * (K : Rat)⁻¹ := by rw [hnq_rat]
    rwa [hrhs] at hmul

end PolarSweepBaseNet

end
