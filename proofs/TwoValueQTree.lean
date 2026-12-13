module

/-!
# `TwoValueQTree`: Non-Dependent 4-Way Complete Tree (`QTree`)

A fast non-dependent 4-way tree used by `TwoValue93` for `O(n · |net| · log₄ n)`
kernel verification of two-value comparator networks.
-/

@[expose] public section

namespace TwoValue

inductive QTree (α : Type) where
  | leaf (v : α) : QTree α
  | node (a b c d : QTree α) : QTree α

def QTree.get {α : Type} : QTree α → Nat → α
  | .leaf v, _ => v
  | .node a b c d, k =>
    match k % 4 with
    | 0 => a.get (k / 4)
    | 1 => b.get (k / 4)
    | 2 => c.get (k / 4)
    | _ => d.get (k / 4)

def QTree.set {α : Type} : QTree α → Nat → α → QTree α
  | .leaf _, _, v => .leaf v
  | .node a b c d, k, v =>
    match k % 4 with
    | 0 => .node (a.set (k / 4) v) b c d
    | 1 => .node a (b.set (k / 4) v) c d
    | 2 => .node a b (c.set (k / 4) v) d
    | _ => .node a b c (d.set (k / 4) v)

def QTree.ofFn {α : Type} : Nat → (Nat → α) → QTree α
  | 0, f => .leaf (f 0)
  | d + 1, f => .node
      (QTree.ofFn d (fun k => f (4 * k)))
      (QTree.ofFn d (fun k => f (4 * k + 1)))
      (QTree.ofFn d (fun k => f (4 * k + 2)))
      (QTree.ofFn d (fun k => f (4 * k + 3)))

def QTree.Full {α : Type} : Nat → QTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node a b c e => a.Full d ∧ b.Full d ∧ c.Full d ∧ e.Full d
  | _, _ => False

theorem QTree.ofFn_full {α : Type} (d : Nat) (f : Nat → α) : (QTree.ofFn d f).Full d := by
  induction d generalizing f with
  | zero => trivial
  | succ d ih => exact ⟨ih _, ih _, ih _, ih _⟩

theorem QTree.set_full {α : Type} : ∀ {d : Nat} {t : QTree α}, t.Full d → ∀ k v, (t.set k v).Full d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node a b c e, ⟨ha, hb, hc, he⟩, k, v => by
    simp only [QTree.set]
    split
    · exact ⟨set_full ha _ _, hb, hc, he⟩
    · exact ⟨ha, set_full hb _ _, hc, he⟩
    · exact ⟨ha, hb, set_full hc _ _, he⟩
    · exact ⟨ha, hb, hc, set_full he _ _⟩

theorem QTree.get_ofFn {α : Type} (d : Nat) (f : Nat → α) :
    ∀ k, k < 4 ^ d → (QTree.ofFn d f).get k = f k := by
  induction d generalizing f with
  | zero => intro k hk; simp at hk; subst hk; rfl
  | succ d ih =>
    intro k hk; simp only [QTree.ofFn, QTree.get]
    have hdiv : k / 4 < 4 ^ d := by rw [Nat.pow_succ] at hk; omega
    have hmod : k % 4 < 4 := Nat.mod_lt _ (by omega)
    match h : k % 4 with
    | 0 => simp only; rw [ih _ (k / 4) hdiv]; congr 1; omega
    | 1 => simp only; rw [ih _ (k / 4) hdiv]; congr 1; omega
    | 2 => simp only; rw [ih _ (k / 4) hdiv]; congr 1; omega
    | 3 => simp only; rw [ih _ (k / 4) hdiv]; congr 1; omega
    | _ + 4 => omega

theorem QTree.get_set {α : Type} : ∀ {d : Nat} {t : QTree α}, t.Full d →
    ∀ {k j : Nat} (v : α), k < 4 ^ d → j < 4 ^ d →
      (t.set k v).get j = if j = k then v else t.get j
  | 0, .leaf _, _, k, j, _, hk, hj => by
    simp at hk hj; subst hk; subst hj; rfl
  | d + 1, .node a b c e, ⟨ha, hb, hc, he⟩, k, j, v, hk, hj => by
    have hkd : k / 4 < 4 ^ d := by rw [Nat.pow_succ] at hk; omega
    have hjd : j / 4 < 4 ^ d := by rw [Nat.pow_succ] at hj; omega
    have hkm : k % 4 < 4 := Nat.mod_lt _ (by omega)
    have hjm : j % 4 < 4 := Nat.mod_lt _ (by omega)
    have hstep : ∀ (x : QTree α), x.Full d → k % 4 = j % 4 →
        (x.set (k / 4) v).get (j / 4) = if j = k then v else x.get (j / 4) := fun x hx hm => by
      rw [QTree.get_set hx v hkd hjd]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j / 4 ≠ k / 4 := by omega
        simp [hjk, hne]
    simp only [QTree.set]
    match hm1 : k % 4, hm2 : j % 4 with
    | 0, 0 => simp only [QTree.get, hm2]; exact hstep a ha (by omega)
    | 1, 1 => simp only [QTree.get, hm2]; exact hstep b hb (by omega)
    | 2, 2 => simp only [QTree.get, hm2]; exact hstep c hc (by omega)
    | 3, 3 => simp only [QTree.get, hm2]; exact hstep e he (by omega)
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      have hne : j ≠ k := by omega
      simp [QTree.get, hm2, hne]
    | _ + 4, _ | _, _ + 4 => omega

end TwoValue
