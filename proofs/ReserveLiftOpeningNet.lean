module

public import ReserveLiftOpeningWords

/-!
# `ReserveLiftOpeningNet`: Opening Comparator Network, Cost & Standard-Form Composition

Pure core Lean 4.35.0.
Builds the explicit directed opening network `openingDirNet m g sg π` of length `m * sg.length`
(`≤ (P / g) * C_g`), proves exact composition with arbitrary subsequent comparator networks
(`opening_compose_post`), and standard-form conversion via `routeIndexLabels` (`opening_compose_std`).
-/

@[expose] public section

namespace ReserveLiftOpeningNet

open SubtreeBudgetPerm SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftWindow ReserveLiftOpeningWords

def groupSortNet (m g : Nat) (sg : List (Nat × Nat)) : List (Nat × Nat) :=
  (List.range m).flatMap fun b => sg.map fun e => (b * g + e.1, b * g + e.2)

def permNet (σ : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun e => (σ e.1, σ e.2)

def transpInv (m g idx : Nat) : Nat :=
  if idx < m * g then (idx % m) * g + idx / m else idx

def openingDirNet (m g : Nat) (sg : List (Nat × Nat)) (π : Fin (m * g) → Fin (m * g)) : List (Nat × Nat) :=
  permNet (fun i => if h : i < m * g then (π ⟨i, h⟩).val else i) (groupSortNet m g sg)

theorem groupSortNet_length (m g : Nat) (sg : List (Nat × Nat)) :
    (groupSortNet m g sg).length = m * sg.length := by
  unfold groupSortNet; rw [List.length_flatMap]
  have hmap : ((List.range m).map fun b => (sg.map fun e => (b * g + e.1, b * g + e.2)).length) =
      List.replicate m sg.length := by apply List.ext_getElem <;> simp
  have hrep : ∀ a b : Nat, (List.replicate a b).sum = a * b := fun a b => by
    induction a with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega
  rw [hmap, hrep]

theorem permNet_length (σ : Nat → Nat) (net : List (Nat × Nat)) :
    (permNet σ net).length = net.length := by unfold permNet; simp

theorem openingDirNet_length (m g : Nat) (sg : List (Nat × Nat)) (π : Fin (m * g) → Fin (m * g)) :
    (openingDirNet m g sg π).length = m * sg.length := by
  unfold openingDirNet; rw [permNet_length, groupSortNet_length]

theorem applyCEs_congr_in {P : Nat} (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool)
    (hin : ∀ e ∈ gs, e.1 < P ∧ e.2 < P) (h : ∀ j, j < P → u1 j = u2 j) :
    ∀ j, j < P → applyCEs gs u1 j = applyCEs gs u2 j := by
  induction gs generalizing u1 u2 with
  | nil => exact h
  | cons g' rs ih =>
    have hg' := hin g' (List.Mem.head _)
    exact ih _ _ (fun x hx => hin x (List.Mem.tail _ hx)) fun j hj => by
      unfold applyCE; rw [h g'.1 hg'.1, h g'.2 hg'.2, h j hj]

theorem applyCEs_permNet {P : Nat} {σ : Nat → Nat} (hσ : IsPerm P σ)
    {net : List (Nat × Nat)} (hnet : ∀ e ∈ net, e.1 < P ∧ e.2 < P) (v : Nat → Bool) :
    ∀ i, i < P → applyCEs (permNet σ net) v (σ i) = applyCEs net (fun j => v (σ j)) i := by
  induction net generalizing v with
  | nil => intro _ _; rfl
  | cons e rest ih =>
    intro i hi; rcases e with ⟨a, b⟩
    have he := hnet (a, b) (List.Mem.head _)
    have hrest := fun e' he' => hnet e' (List.Mem.tail _ he')
    simp only [permNet, List.map_cons, applyCEs]
    change applyCEs (permNet σ rest) (applyCE (σ a) (σ b) v) (σ i) = _
    rw [ih hrest (applyCE (σ a) (σ b) v) i hi]
    refine applyCEs_congr_in rest _ _ hrest (fun j hj => ?_) i hi
    unfold applyCE
    by_cases hja : j = a
    · subst hja; simp
    · have hsja : σ j ≠ σ a := fun h => hja (hσ.2.1 j a hj he.1 h)
      by_cases hjb : j = b
      · subst hjb; simp [hja, hsja]
      · have hsjb : σ j ≠ σ b := fun h => hjb (hσ.2.1 j b hj he.2 h)
        simp [hja, hjb, hsja, hsjb]

theorem applyCEs_groupSortNet {m g : Nat} {sg : List (Nat × Nat)}
    (hsg_val : ∀ e ∈ sg, e.1 < e.2 ∧ e.2 < g)
    (hsg_sort : ∀ u : Nat → Bool, IsSorted g (applyCEs sg u))
    (v : Nat → Bool) {b r : Nat} (hb : b < m) (hr : r < g) :
    applyCEs (groupSortNet m g sg) v (b * g + r) =
      decide (g - groupWeight m g (fun i => v i.val) b ≤ r) := by
  have hshift : ∀ (gs : List (Nat × Nat)) (u : Nat → Bool) (k : Nat),
      applyCEs (gs.map fun e => (b * g + e.1, b * g + e.2)) u (b * g + k) =
      applyCEs gs (fun j => u (b * g + j)) k := fun gs => by
    induction gs with
    | nil => intros; rfl
    | cons e rs ih =>
      intro u k; rcases e with ⟨a, c⟩; simp only [List.map_cons, applyCEs, ih]
      congr 1; funext j; unfold applyCE
      by_cases hja : j = a
      · subst hja; simp
      · by_cases hjc : j = c
        · subst hjc; simp [hja]
        · simp [hja, hjc]
  have hdisj : ∀ (l : List Nat) (u : Nat → Bool), l.Nodup → b ∈ l →
      applyCEs (l.flatMap fun b' => sg.map fun e => (b' * g + e.1, b' * g + e.2)) u (b * g + r) =
      applyCEs (sg.map fun e => (b * g + e.1, b * g + e.2)) u (b * g + r) := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro u hnd hbm; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, applyCEs_append]
      by_cases hab : a = b
      · subst hab; apply applyCEs_frame; intro e he
        rw [List.mem_flatMap] at he; rcases he with ⟨b', hb', he'⟩; rw [List.mem_map] at he'
        rcases he' with ⟨e0, he0, rfl⟩; have hv := hsg_val e0 he0
        have hne : b' ≠ a := fun h => hnd.1 (h ▸ hb')
        have hq2 : (a * g + r) / g = a := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
        exact ⟨fun h => hne (by dsimp only at h; have hq : (b' * g + e0.1) / g = b' := (by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]); rw [← hq, h, hq2]),
               fun h => hne (by dsimp only at h; have hq : (b' * g + e0.2) / g = b' := (by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv.2, Nat.add_zero]); rw [← hq, h, hq2])⟩
      · have hbas : b ∈ as := by cases hbm with | head => exact absurd rfl hab | tail _ h => exact h
        rw [ih _ hnd.2 hbas, hshift, hshift]
        refine applyCEs_congr_in sg _ _ (fun e he => by have := hsg_val e he; omega) (fun j hj => ?_) r hr
        apply applyCEs_frame; intro e he; rw [List.mem_map] at he
        rcases he with ⟨e0, he0, rfl⟩; have hv := hsg_val e0 he0
        have hq2 : (b * g + j) / g = b := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
        exact ⟨fun h => hab (by dsimp only at h; have hq : (a * g + e0.1) / g = a := (by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]); rw [← hq, h, hq2]),
               fun h => hab (by dsimp only at h; have hq : (a * g + e0.2) / g = a := (by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv.2, Nat.add_zero]); rw [← hq, h, hq2])⟩
  unfold groupSortNet
  rw [hdisj (List.range m) v List.nodup_range (List.mem_range.mpr hb), hshift]
  have hdec := isSorted_eq_decide (hsg_sort (fun j => v (b * g + j))) r hr
  have hcons := countOnesRange_applyCEs_conserved (start := 0) (len := g)
    (fun e he => by have := hsg_val e he; omega) (fun j => v (b * g + j))
  have hadd := countOnesRange_add_zeros 0 g (applyCEs sg (fun j => v (b * g + j)))
  have hgw : countOnesRange 0 g (fun j => v (b * g + j)) = groupWeight m g (fun i => v i.val) b := by
    rw [countOnesRange_zero_eq_countP]; unfold groupWeight
    refine List.countP_congr fun j hj => ?_; rw [List.mem_range] at hj
    have hlt : b * g + j < m * g := by
      have h1 : (b + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simp [hlt]
  have hz : countZerosRange 0 g (applyCEs sg (fun j => v (b * g + j))) = g - groupWeight m g (fun i => v i.val) b := by
    have := groupWeight_le m g (fun i => v i.val) b; omega
  rwa [hz] at hdec

private theorem isPerm_transpInv {m g : Nat} (hm : 0 < m) (hg : 0 < g) : IsPerm (m * g) (transpInv m g) := by
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_, fun y hy => ?_⟩
  · simp only [transpInv, hi, ↓reduceIte]
    have h1 : (i % m + 1) * g ≤ m * g := Nat.mul_le_mul_right g (Nat.mod_lt i hm)
    have h2 : i / m < g := Nat.div_lt_of_lt_mul (Nat.mul_comm m g ▸ hi)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · simp only [transpInv, hi, hj, ↓reduceIte] at hij
    have hd1 : i / m < g := Nat.div_lt_of_lt_mul (Nat.mul_comm m g ▸ hi)
    have hd2 : j / m < g := Nat.div_lt_of_lt_mul (Nat.mul_comm m g ▸ hj)
    have hq1 : ((i % m) * g + i / m) / g = i % m := by rw [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt hd1, Nat.add_zero]
    have hq2 : ((j % m) * g + j / m) / g = j % m := by rw [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt hd2, Nat.add_zero]
    have hmod : i % m = j % m := by rw [← hq1, hij, hq2]
    have hdiv : i / m = j / m := by rw [hmod] at hij; omega
    have h1 := Nat.div_add_mod i m; have h2 := Nat.div_add_mod j m; rw [hdiv, hmod] at h1; omega
  · let r := y % g; let b := y / g
    have hr : r < g := Nat.mod_lt y hg
    have hb : b < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hlt : r * m + b < m * g := by
      have h1 : (r + 1) * m ≤ g * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm g m] at h1; omega
    refine ⟨r * m + b, hlt, ?_⟩
    simp only [transpInv, hlt, ↓reduceIte]
    have h1 : (r * m + b) % m = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have h2 : (r * m + b) / m = r := by rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [h1, h2]; have := Nat.div_add_mod y g; rw [Nat.mul_comm] at this; dsimp only [b, r]; omega

theorem opening_compose_post {m g : Nat} (hm : 0 < m) (hg : 0 < g)
    {sg : List (Nat × Nat)} (hsg_val : ∀ e ∈ sg, e.1 < e.2 ∧ e.2 < g)
    (hsg_sort : ∀ u : Nat → Bool, IsSorted g (applyCEs sg u))
    {π : Fin (m * g) → Fin (m * g)} (hπ : π ∈ perms (m * g))
    (postNet : List (Nat × Nat)) (hpost : ∀ e ∈ postNet, e.1 < m * g ∧ e.2 < m * g ∧ e.1 ≠ e.2) :
    let πNat : Nat → Nat := fun i => if h : i < m * g then (π ⟨i, h⟩).val else i
    let ψ : Nat → Nat := fun idx => πNat (transpInv m g idx)
    let dirNet := openingDirNet m g sg π ++ permNet ψ postNet
    IsPerm (m * g) ψ ∧ dirNet.length = m * sg.length + postNet.length ∧
    (∀ e ∈ dirNet, e.1 < m * g ∧ e.2 < m * g ∧ e.1 ≠ e.2) ∧
    ∀ (v : Nat → Bool) (j : Nat), j < m * g →
      applyCEs dirNet v (ψ j) = applyCEs postNet (openingApply m g π v) j := by
  intro πNat ψ dirNet
  have ⟨hinj, hsurj⟩ := perms_bijective hπ
  have hπPerm : IsPerm (m * g) πNat := ⟨
    fun i hi => by simp only [πNat, hi, ↓reduceDIte]; exact (π ⟨i, hi⟩).isLt,
    fun i j hi hj hij => by
      simp only [πNat, hi, hj, ↓reduceDIte] at hij
      exact congrArg Fin.val (hinj ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hij)),
    fun y hy => by
      obtain ⟨i, hi⟩ := hsurj ⟨y, hy⟩
      exact ⟨i.val, i.isLt, by simp only [πNat, i.isLt, ↓reduceDIte, Fin.eta, hi]⟩⟩
  have htrPerm := isPerm_transpInv hm hg
  have hψPerm : IsPerm (m * g) ψ := ⟨
    fun i hi => hπPerm.1 _ (htrPerm.1 i hi),
    fun i j hi hj hij => htrPerm.2.1 i j hi hj (hπPerm.2.1 _ _ (htrPerm.1 i hi) (htrPerm.1 j hj) hij),
    fun y hy => by
      obtain ⟨k, hk, hky⟩ := hπPerm.2.2 y hy
      obtain ⟨i, hi, hik⟩ := htrPerm.2.2 k hk
      exact ⟨i, hi, by dsimp only [ψ]; rw [hik, hky]⟩⟩
  have hgs_val : ∀ e ∈ groupSortNet m g sg, e.1 < m * g ∧ e.2 < m * g ∧ e.1 ≠ e.2 := fun e he => by
    unfold groupSortNet at he; rw [List.mem_flatMap] at he; rcases he with ⟨b, hb, he'⟩
    rw [List.mem_map] at he'; rcases he' with ⟨e0, he0, rfl⟩; rw [List.mem_range] at hb
    have hv := hsg_val e0 he0
    have h1 : (b + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; exact ⟨by omega, by omega, by omega⟩
  have hdir_val : ∀ e ∈ dirNet, e.1 < m * g ∧ e.2 < m * g ∧ e.1 ≠ e.2 := fun e he => by
    dsimp only [dirNet] at he; rw [List.mem_append] at he; rcases he with h1 | h2
    · unfold openingDirNet permNet at h1; rw [List.mem_map] at h1; rcases h1 with ⟨e0, he0, rfl⟩
      have hv := hgs_val e0 he0
      exact ⟨hπPerm.1 _ hv.1, hπPerm.1 _ hv.2.1, fun h => hv.2.2 (hπPerm.2.1 _ _ hv.1 hv.2.1 h)⟩
    · unfold permNet at h2; rw [List.mem_map] at h2; rcases h2 with ⟨e0, he0, rfl⟩
      have hv := hpost e0 he0
      exact ⟨hψPerm.1 _ hv.1, hψPerm.1 _ hv.2.1, fun h => hv.2.2 (hψPerm.2.1 _ _ hv.1 hv.2.1 h)⟩
  refine ⟨hψPerm, by dsimp only [dirNet]; rw [List.length_append, openingDirNet_length, permNet_length], hdir_val, fun v j hj => ?_⟩
  dsimp only [dirNet]
  rw [applyCEs_append, applyCEs_permNet hψPerm (fun e he => ⟨(hpost e he).1, (hpost e he).2.1⟩) _ j hj]
  refine applyCEs_congr_in postNet _ _ (fun e he => ⟨(hpost e he).1, (hpost e he).2.1⟩) (fun k hk => ?_) j hj
  dsimp only [ψ]
  rw [openingDirNet, applyCEs_permNet hπPerm (fun e he => ⟨(hgs_val e he).1, (hgs_val e he).2.1⟩) v _ (htrPerm.1 k hk)]
  simp only [transpInv, hk, ↓reduceIte]
  rw [applyCEs_groupSortNet hsg_val hsg_sort (fun idx => v (πNat idx)) (Nat.mod_lt k hm) (Nat.div_lt_of_lt_mul (Nat.mul_comm m g ▸ hk))]
  unfold openingApply openingWord; simp only [hk, ↓reduceIte]
  congr 3; unfold groupWeight; refine List.countP_congr fun r hr => ?_
  by_cases hlt : k % m * g + r < m * g
  · simp [hlt, πNat]
  · simp [hlt]

theorem opening_compose_std {P eps : Nat} {dirNet : List (Nat × Nat)}
    (hdir : ∀ e ∈ dirNet, e.1 < P ∧ e.2 < P ∧ e.1 ≠ e.2)
    (herr : ∀ x : Nat → Bool, cutError P (applyCEs dirNet x) ≤ eps) :
    let stdNet := (routeIndexLabels dirNet).1
    stdNet.length = dirNet.length ∧ (∀ e ∈ stdNet, e.1 < e.2 ∧ e.2 < P) ∧
    ∀ v : Nat → Bool, cutError P (applyCEs stdNet v) ≤ 2 * eps :=
  routeIndexLabels_cutError_le_two_mul hdir herr

end ReserveLiftOpeningNet

end
