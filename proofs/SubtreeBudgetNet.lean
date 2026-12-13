module

public import SubtreeBudgetDecay
public import SubQuadraticSort

/-!
# `SubtreeBudgetNet`: Compiling Pairing Trees into Standard Comparator Networks

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Compiles any valid `Tree d m` on an injective wire assignment `W : Fin (width d m) → Nat`
into a standard increasing-index comparator network `compileTree T W : List (Nat × Nat)`
(reusing `SubQuadraticSort.applyCE` and `SubQuadraticSort.applyCEs`), proves its exact
gate count, disjoint `2 ^ d` leaf wire blocks partitioning `range W`, and the exact
identity between output block minorities and `totalLeafMinority`.
-/

@[expose] public section

namespace SubtreeBudgetNet

open SubtreeBudgetWords SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetTree SubtreeBudgetDecay SubQuadraticSort

theorem applyCEs_append (g1 g2 : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs (g1 ++ g2) v = applyCEs g2 (applyCEs g1 v) := by
  induction g1 generalizing v with
  | nil => rfl
  | cons g gs ih => rcases g with ⟨a, b⟩; exact ih (applyCE a b v)

theorem applyCEs_frame (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat)
    (h : ∀ g ∈ net, g.1 ≠ w ∧ g.2 ≠ w) : applyCEs net v w = v w := by
  induction net generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨a, b⟩
    have hg := h (a, b) (List.Mem.head _)
    have hrest := ih (applyCE a b v) (fun g' hg' => h g' (List.Mem.tail _ hg'))
    rw [applyCEs, hrest]; unfold applyCE
    have h1 : w ≠ a := hg.1.symm
    have h2 : w ≠ b := hg.2.symm
    simp [h1, h2]

def pairGates {h : Nat} (W' : Fin (2 * h) → Nat) : List (Nat × Nat) :=
  (List.finRange h).map fun i =>
    let u := W' ⟨2 * i.val, by omega⟩
    let v := W' ⟨2 * i.val + 1, by omega⟩
    (min u v, max u v)

def leftWires {h : Nat} (W' : Fin (2 * h) → Nat) : Fin h → Nat :=
  fun i => min (W' ⟨2 * i.val, by omega⟩) (W' ⟨2 * i.val + 1, by omega⟩)

def rightWires {h : Nat} (W' : Fin (2 * h) → Nat) : Fin h → Nat :=
  fun i => max (W' ⟨2 * i.val, by omega⟩) (W' ⟨2 * i.val + 1, by omega⟩)

theorem pairGates_length {h : Nat} (W' : Fin (2 * h) → Nat) : (pairGates W').length = h := by
  unfold pairGates; simp [List.length_finRange]

theorem leftWires_inj {h : Nat} {W' : Fin (2 * h) → Nat} (hinj : ∀ i j, W' i = W' j → i = j) :
    ∀ i j : Fin h, leftWires W' i = leftWires W' j → i = j := fun i j heq => by
  unfold leftWires at heq; change (if _ ≤ _ then _ else _) = (if _ ≤ _ then _ else _) at heq
  split at heq <;> split at heq <;> (have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; exact Fin.ext (by omega))

theorem rightWires_inj {h : Nat} {W' : Fin (2 * h) → Nat} (hinj : ∀ i j, W' i = W' j → i = j) :
    ∀ i j : Fin h, rightWires W' i = rightWires W' j → i = j := fun i j heq => by
  unfold rightWires at heq; change (if _ ≤ _ then _ else _) = (if _ ≤ _ then _ else _) at heq
  split at heq <;> split at heq <;> (have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; exact Fin.ext (by omega))

theorem leftWires_disjoint_rightWires {h : Nat} {W' : Fin (2 * h) → Nat}
    (hinj : ∀ i j, W' i = W' j → i = j) (i j : Fin h) : leftWires W' i ≠ rightWires W' j := by
  intro heq
  unfold leftWires rightWires at heq
  have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
  have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  rw [hmin, hmax] at heq
  split at heq <;> split at heq
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; omega
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h
    have hij : i = j := Fin.ext (by omega); subst hij; omega
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h
    have hij : i = j := Fin.ext (by omega); subst hij; omega
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; omega

theorem applyCEs_pairGates {h : Nat} {W' : Fin (2 * h) → Nat}
    (hinj : ∀ i j, W' i = W' j → i = j) (val : Nat → Bool) (i : Fin h) :
    applyCEs (pairGates W') val (leftWires W' i) =
      (val (W' ⟨2 * i.val, by omega⟩) && val (W' ⟨2 * i.val + 1, by omega⟩)) ∧
    applyCEs (pairGates W') val (rightWires W' i) =
      (val (W' ⟨2 * i.val, by omega⟩) || val (W' ⟨2 * i.val + 1, by omega⟩)) := by
  have hsplit : ∀ (l : List (Fin h)) (v : Nat → Bool),
      i ∈ l → l.Nodup →
      applyCEs (l.map fun j => (leftWires W' j, rightWires W' j)) v (leftWires W' i) =
        (v (W' ⟨2 * i.val, by omega⟩) && v (W' ⟨2 * i.val + 1, by omega⟩)) ∧
      applyCEs (l.map fun j => (leftWires W' j, rightWires W' j)) v (rightWires W' i) =
        (v (W' ⟨2 * i.val, by omega⟩) || v (W' ⟨2 * i.val + 1, by omega⟩)) := by
    intro l; induction l with
    | nil => intro _ hmem; cases hmem
    | cons j js ih =>
      intro v hmem hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, applyCEs]
      by_cases hij : j = i
      · subst hij
        have hdisj_l : ∀ g ∈ js.map (fun k => (leftWires W' k, rightWires W' k)),
            g.1 ≠ leftWires W' j ∧ g.2 ≠ leftWires W' j := by
          intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨k, hk, rfl⟩
          exact ⟨fun h => hnd.1 (by rwa [leftWires_inj hinj k j h] at hk),
                 (leftWires_disjoint_rightWires hinj j k).symm⟩
        have hdisj_r : ∀ g ∈ js.map (fun k => (leftWires W' k, rightWires W' k)),
            g.1 ≠ rightWires W' j ∧ g.2 ≠ rightWires W' j := by
          intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨k, hk, rfl⟩
          exact ⟨leftWires_disjoint_rightWires hinj k j,
                 fun h => hnd.1 (by rwa [rightWires_inj hinj k j h] at hk)⟩
        rw [applyCEs_frame _ _ _ hdisj_l, applyCEs_frame _ _ _ hdisj_r]
        unfold applyCE
        have hne : rightWires W' j ≠ leftWires W' j := (leftWires_disjoint_rightWires hinj j j).symm
        simp only [↓reduceIte, hne]
        unfold leftWires rightWires
        have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
        have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
        rw [hmin, hmax]; split
        · exact ⟨rfl, rfl⟩
        · exact ⟨Bool.and_comm _ _, Bool.or_comm _ _⟩
      · have hmem_js : i ∈ js := by cases hmem with | head => exact absurd rfl hij | tail _ h => exact h
        have ⟨hl, hr⟩ := ih (applyCE (leftWires W' j) (rightWires W' j) v) hmem_js hnd.2
        have hne_pair : ∀ (k : Fin (2 * h)), k.val / 2 ≠ j.val →
            W' k ≠ leftWires W' j ∧ W' k ≠ rightWires W' j := fun k hk => by
          have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
          have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
          refine ⟨fun heq => ?_, fun heq => ?_⟩
          · unfold leftWires at heq; rw [hmin] at heq
            split at heq <;> (have := congrArg Fin.val (hinj _ _ heq); dsimp at this; omega)
          · unfold rightWires at heq; rw [hmax] at heq
            split at heq <;> (have := congrArg Fin.val (hinj _ _ heq); dsimp at this; omega)
        have hne_i : i.val ≠ j.val := fun h => hij (Fin.ext h.symm)
        have ⟨hne_u1, hne_u2⟩ := hne_pair ⟨2 * i.val, by omega⟩ (by dsimp; omega)
        have ⟨hne_v1, hne_v2⟩ := hne_pair ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega)
        have hu : applyCE (leftWires W' j) (rightWires W' j) v (W' ⟨2 * i.val, by omega⟩) = v (W' ⟨2 * i.val, by omega⟩) := by
          unfold applyCE; simp [hne_u1, hne_u2]
        have hv : applyCE (leftWires W' j) (rightWires W' j) v (W' ⟨2 * i.val + 1, by omega⟩) = v (W' ⟨2 * i.val + 1, by omega⟩) := by
          unfold applyCE; simp [hne_v1, hne_v2]
        rw [hu, hv] at hl hr; exact ⟨hl, hr⟩
  exact hsplit (List.finRange h) val (List.mem_finRange i) (List.nodup_finRange h)

def compileTree : {d m : Nat} → Tree d m → (Fin (width d m) → Nat) → List (Nat × Nat)
  | 0, _, .leaf _, _ => []
  | d + 1, m, .node π t0 t1, W =>
      let W' : Fin (2 * width d m) → Nat := fun i => W (π i)
      pairGates W' ++ compileTree t0 (leftWires W') ++ compileTree t1 (rightWires W')

def leafBlocks : {d m : Nat} → Tree d m → (Fin (width d m) → Nat) → List (Fin m → Nat)
  | 0, _, .leaf _, W => [W]
  | d + 1, m, .node π t0 t1, W =>
      let W' : Fin (2 * width d m) → Nat := fun i => W (π i)
      leafBlocks t0 (leftWires W') ++ leafBlocks t1 (rightWires W')

theorem compileTree_length_mul2 {d m : Nat} (T : Tree d m) (W : Fin (width d m) → Nat) :
    2 * (compileTree T W).length = d * width d m := by
  induction T with
  | leaf _ => simp [compileTree]
  | @node k m π t0 t1 ih0 ih1 =>
    simp only [compileTree, List.length_append, pairGates_length]
    have h0 := ih0 (leftWires (fun i => W (π i)))
    have h1 := ih1 (rightWires (fun i => W (π i)))
    change 2 * (width k m + (compileTree t0 (leftWires (fun i => W (π i)))).length +
      (compileTree t1 (rightWires (fun i => W (π i)))).length) = (k + 1) * (2 * width k m)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, h0, h1]
    have hmul : k * (2 * width k m) = 2 * (k * width k m) := by simp only [Nat.mul_left_comm]
    omega

theorem leafBlocks_length {d m : Nat} (T : Tree d m) (W : Fin (width d m) → Nat) :
    (leafBlocks T W).length = 2 ^ d := by
  induction T with
  | leaf _ => rfl
  | @node k m π t0 t1 ih0 ih1 =>
    simp only [leafBlocks, List.length_append, ih0, ih1, Nat.pow_succ]; omega

private theorem leftWires_in_range {h : Nat} (W' : Fin (2 * h) → Nat) (i : Fin h) :
    ∃ j : Fin (2 * h), W' j = leftWires W' i := by
  unfold leftWires; by_cases hle : W' ⟨2 * i.val, by omega⟩ ≤ W' ⟨2 * i.val + 1, by omega⟩
  · exact ⟨⟨2 * i.val, by omega⟩, by simp [min, hle]⟩
  · exact ⟨⟨2 * i.val + 1, by omega⟩, by simp [min, hle]⟩

private theorem rightWires_in_range {h : Nat} (W' : Fin (2 * h) → Nat) (i : Fin h) :
    ∃ j : Fin (2 * h), W' j = rightWires W' i := by
  unfold rightWires; by_cases hle : W' ⟨2 * i.val, by omega⟩ ≤ W' ⟨2 * i.val + 1, by omega⟩
  · exact ⟨⟨2 * i.val + 1, by omega⟩, by simp [max, hle]⟩
  · exact ⟨⟨2 * i.val, by omega⟩, by simp [max, hle]⟩

theorem compileTree_gates_valid {d m : Nat} {T : Tree d m} (hT : ValidTree T)
    {W : Fin (width d m) → Nat} (hinj : ∀ i j, W i = W j → i = j) :
    ∀ g ∈ compileTree T W, g.1 < g.2 ∧ (∃ i, W i = g.1) ∧ (∃ j, W j = g.2) := by
  induction T with
  | leaf _ => intro g hg; cases hg
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    have ⟨hπ_inj, _⟩ := perms_bijective hπ
    let W' : Fin (2 * width k m) → Nat := fun i => W (π i)
    have hW'_inj : ∀ i j, W' i = W' j → i = j := fun i j h => hπ_inj _ _ (hinj _ _ h)
    have hL_range : ∀ i : Fin (width k m), ∃ j : Fin (width (k + 1) m), W j = leftWires W' i := fun i =>
      let ⟨q, hq⟩ := leftWires_in_range W' i; ⟨π q, hq⟩
    have hR_range : ∀ i : Fin (width k m), ∃ j : Fin (width (k + 1) m), W j = rightWires W' i := fun i =>
      let ⟨q, hq⟩ := rightWires_in_range W' i; ⟨π q, hq⟩
    intro g hg; simp only [compileTree, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · unfold pairGates at hg; rw [List.mem_map] at hg
      rcases hg with ⟨i, _, rfl⟩
      have hne : W' ⟨2 * i.val, by omega⟩ ≠ W' ⟨2 * i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hW'_inj _ _ h); dsimp at this; omega
      have hlt : min (W' ⟨2 * i.val, by omega⟩) (W' ⟨2 * i.val + 1, by omega⟩) <
          max (W' ⟨2 * i.val, by omega⟩) (W' ⟨2 * i.val + 1, by omega⟩) := by
        have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
        have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
        rw [hmin, hmax]; split <;> omega
      exact ⟨hlt, hL_range i, hR_range i⟩
    · obtain ⟨hlt, ⟨i, hi⟩, ⟨j, hj⟩⟩ := ih0 ht0 (leftWires_inj hW'_inj) g hg
      obtain ⟨i', hi'⟩ := hL_range i; obtain ⟨j', hj'⟩ := hL_range j
      exact ⟨hlt, ⟨i', by rw [hi', hi]⟩, ⟨j', by rw [hj', hj]⟩⟩
    · obtain ⟨hlt, ⟨i, hi⟩, ⟨j, hj⟩⟩ := ih1 ht1 (rightWires_inj hW'_inj) g hg
      obtain ⟨i', hi'⟩ := hR_range i; obtain ⟨j', hj'⟩ := hR_range j
      exact ⟨hlt, ⟨i', by rw [hi', hi]⟩, ⟨j', by rw [hj', hj]⟩⟩

theorem leafBlocks_wires_in_range {d m : Nat} {T : Tree d m} (hT : ValidTree T)
    (W : Fin (width d m) → Nat) :
    ∀ B ∈ leafBlocks T W, ∀ i : Fin m, ∃ j : Fin (width d m), W j = B i := by
  induction T with
  | leaf _ =>
    intro B hB i; cases hB with | head => exact ⟨i, rfl⟩ | tail _ h => cases h
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨_, ht0, ht1⟩
    let W' : Fin (2 * width k m) → Nat := fun i => W (π i)
    intro B hB i; simp only [leafBlocks, List.mem_append] at hB
    rcases hB with hB | hB
    · obtain ⟨j, hj⟩ := ih0 ht0 (leftWires W') B hB i
      obtain ⟨q, hq⟩ := leftWires_in_range W' j; exact ⟨π q, by rw [← hj]; exact hq⟩
    · obtain ⟨j, hj⟩ := ih1 ht1 (rightWires W') B hB i
      obtain ⟨q, hq⟩ := rightWires_in_range W' j; exact ⟨π q, by rw [← hj]; exact hq⟩

theorem leafBlocks_partition {d m : Nat} {T : Tree d m} (hT : ValidTree T)
    {W : Fin (width d m) → Nat} (hinj : ∀ i j, W i = W j → i = j) :
    (∀ B ∈ leafBlocks T W, ∀ i j : Fin m, B i = B j → i = j) ∧
    (leafBlocks T W).Pairwise (fun B1 B2 => ∀ i j : Fin m, B1 i ≠ B2 j) ∧
    (∀ i : Fin (width d m), ∃ B ∈ leafBlocks T W, ∃ j : Fin m, B j = W i) := by
  induction T with
  | leaf _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro B hB; cases hB with | head => exact hinj | tail _ h => cases h
    · exact List.pairwise_singleton _ _
    · intro i; exact ⟨W, List.Mem.head _, i, rfl⟩
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    have ⟨hπ_inj, hπ_surj⟩ := perms_bijective hπ
    let W' : Fin (2 * width k m) → Nat := fun i => W (π i)
    have hW'_inj : ∀ i j, W' i = W' j → i = j := fun i j h => hπ_inj _ _ (hinj _ _ h)
    have ⟨h0_inj, h0_pw, h0_cov⟩ := ih0 ht0 (leftWires_inj hW'_inj)
    have ⟨h1_inj, h1_pw, h1_cov⟩ := ih1 ht1 (rightWires_inj hW'_inj)
    refine ⟨?_, ?_, ?_⟩
    · intro B hB; simp only [leafBlocks, List.mem_append] at hB
      rcases hB with hB | hB
      · exact h0_inj B hB
      · exact h1_inj B hB
    · simp only [leafBlocks, List.pairwise_append]
      refine ⟨h0_pw, h1_pw, fun B1 hB1 B2 hB2 i j heq => ?_⟩
      obtain ⟨u, hu⟩ := leafBlocks_wires_in_range ht0 (leftWires W') B1 hB1 i
      obtain ⟨v, hv⟩ := leafBlocks_wires_in_range ht1 (rightWires W') B2 hB2 j
      exact leftWires_disjoint_rightWires hW'_inj u v (by rw [hu, hv, heq])
    · intro i
      obtain ⟨q, hq⟩ := hπ_surj i
      let idx : Fin (width k m) := ⟨q.val / 2, by have := q.isLt; change q.val < 2 * width k m at this; omega⟩
      have hpair : W' q = leftWires W' idx ∨ W' q = rightWires W' idx := by
        unfold leftWires rightWires
        by_cases hmod : q.val % 2 = 0
        · have hq_eq : q = ⟨2 * idx.val, by change 2 * idx.val < 2 * width k m; omega⟩ := Fin.ext (by dsimp [idx]; omega)
          rw [hq_eq]; by_cases hle : W' ⟨2 * idx.val, by omega⟩ ≤ W' ⟨2 * idx.val + 1, by omega⟩
          · exact Or.inl (by simp [min, hle]; rfl)
          · exact Or.inr (by simp [max, hle]; rfl)
        · have hq_eq : q = ⟨2 * idx.val + 1, by change 2 * idx.val + 1 < 2 * width k m; omega⟩ := Fin.ext (by dsimp [idx]; omega)
          rw [hq_eq]; by_cases hle : W' ⟨2 * idx.val, by omega⟩ ≤ W' ⟨2 * idx.val + 1, by omega⟩
          · exact Or.inr (by simp [max, hle]; rfl)
          · exact Or.inl (by simp [min, hle]; rfl)
      rcases hpair with hL | hR
      · obtain ⟨B, hB, j, hj⟩ := h0_cov idx
        exact ⟨B, List.mem_append_left _ hB, j, by rw [hj, ← hL]; exact congrArg W hq⟩
      · obtain ⟨B, hB, j, hj⟩ := h1_cov idx
        exact ⟨B, List.mem_append_right _ hB, j, by rw [hj, ← hR]; exact congrArg W hq⟩

def blockOnes (m : Nat) (B : Fin m → Nat) (v : Nat → Bool) : Nat :=
  weight (fun i => v (B i))

def sumBlockMinority (m : Nat) (bs : List (Fin m → Nat)) (v : Nat → Bool) : Nat :=
  (bs.map fun B => min (blockOnes m B v) (m - blockOnes m B v)).sum

theorem compileTree_minority {d m : Nat} {T : Tree d m} (hT : ValidTree T)
    {W : Fin (width d m) → Nat} (hinj : ∀ i j, W i = W j → i = j) (val : Nat → Bool) :
    sumBlockMinority m (leafBlocks T W) (applyCEs (compileTree T W) val) =
      totalLeafMinority T (val ∘ W) := by
  induction T generalizing val with
  | leaf _ =>
    simp [compileTree, leafBlocks, sumBlockMinority, blockOnes, totalLeafMinority, applyCEs]; rfl
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    have ⟨hπ_inj, _⟩ := perms_bijective hπ
    let W' : Fin (2 * width k m) → Nat := fun i => W (π i)
    have hW'_inj : ∀ i j, W' i = W' j → i = j := fun i j h => hπ_inj _ _ (hinj _ _ h)
    let v1 := applyCEs (pairGates W') val
    let v2 := applyCEs (compileTree t0 (leftWires W')) v1
    let v3 := applyCEs (compileTree t1 (rightWires W')) v2
    have hnet : applyCEs (compileTree (.node π t0 t1) W) val = v3 := by
      simp only [compileTree, applyCEs_append]; rfl
    rw [hnet]
    simp only [leafBlocks, sumBlockMinority, List.map_append, List.sum_append]
    have hleft_eq : (leafBlocks t0 (leftWires W')).map (fun B => min (blockOnes m B v3) (m - blockOnes m B v3)) =
        (leafBlocks t0 (leftWires W')).map (fun B => min (blockOnes m B v2) (m - blockOnes m B v2)) := by
      apply List.map_congr_left; intro B hB
      have hbo : blockOnes m B v3 = blockOnes m B v2 := by
        unfold blockOnes; congr 1; funext i
        obtain ⟨u, hu⟩ := leafBlocks_wires_in_range ht0 (leftWires W') B hB i
        refine applyCEs_frame _ v2 (B i) fun g hg => ?_
        obtain ⟨_, ⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := compileTree_gates_valid ht1 (rightWires_inj hW'_inj) g hg
        exact ⟨fun heq => leftWires_disjoint_rightWires hW'_inj u j1 (by rw [hu, ← heq, hj1]),
               fun heq => leftWires_disjoint_rightWires hW'_inj u j2 (by rw [hu, ← heq, hj2])⟩
      rw [hbo]
    rw [hleft_eq]
    have hleft_val := ih0 ht0 (leftWires_inj hW'_inj) v1
    have hright_val := ih1 ht1 (rightWires_inj hW'_inj) v2
    unfold sumBlockMinority at hleft_val hright_val
    rw [hleft_val, hright_val]
    have hv1_L : v1 ∘ leftWires W' = leftHalf ((val ∘ W) ∘ π) := by
      funext i; exact (applyCEs_pairGates hW'_inj val i).1
    have hv2_R : v2 ∘ rightWires W' = rightHalf ((val ∘ W) ∘ π) := by
      funext i
      have hframe : v2 (rightWires W' i) = v1 (rightWires W' i) := by
        refine applyCEs_frame _ v1 (rightWires W' i) fun g hg => ?_
        obtain ⟨_, ⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := compileTree_gates_valid ht0 (leftWires_inj hW'_inj) g hg
        exact ⟨fun heq => leftWires_disjoint_rightWires hW'_inj j1 i (by rw [hj1, heq]),
               fun heq => leftWires_disjoint_rightWires hW'_inj j2 i (by rw [hj2, heq])⟩
      change v2 (rightWires W' i) = _; rw [hframe]
      exact (applyCEs_pairGates hW'_inj val i).2
    rw [hv1_L, hv2_R]; rfl

end SubtreeBudgetNet

end