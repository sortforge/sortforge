module

public import ReserveLiftLaneAlg

/-!
# `ReserveLiftLaneCheck`: Sound Executable Checker for Reserve-Lift Lane Transitions

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Defines `LaneRowSound` (matching the lane transition specification of `paper/reserve_lift.tex`),
an executable 44-bit greedy-tilt verifier `checkRowWithTilts`, and proves
`checkRowWithTilts_sound : checkRowWithTilts m H oldRow w row tilts = true → LaneRowSound m H oldRow w row`.
-/

@[expose] public section

namespace ReserveLiftLaneCheck

open DarbouxLog SubtreeBudgetLog ReserveLiftAtanh44 ReserveLiftLog44

/-- Soundness predicate for a single lane-table row transition `oldRow → row` at width `w`. -/
def LaneRowSound (m H : Nat) (oldRow : Array Nat) (w : Nat) (row : Array Nat) : Prop :=
  oldRow.size = m ∧ row.size = m ∧ 0 < w ∧
  (∀ k, k + 1 < m → row[k + 1]! ≤ row[k]!) ∧
  (∀ k, k < m → 0 < row[k]!) ∧
  row[0]! < 6 * w ∧
  ∀ i, 1 ≤ i → i ≤ m → ∀ j, j < i → oldRow[j]! < row[i - 1]! →
    ∃ a v e_hi : Rat,
      0 < a ∧ a ≤ 2 ∧ 0 < v ∧ v < 1 ∧
      QReal.ofRat (a * (row[i - 1]! : Rat) / (w : Rat)) ≤ ln e_hi ∧
      ((2 * (row[i - 1]! : Rat)) • (QReal.ofRat 1 + ln a) -
        (w : Rat) • ln (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) +
        (((row[i - 1]! - oldRow[j]! : Nat) : Rat)) • ln v) ≥
        QReal.ofRat ((((i - j) * H : Nat) : Rat) / (m : Rat))

/-- Try reusing `active` tilt; otherwise pop, validate, evaluate, and test the next tilt from `ts`. -/
def stepTilt (m HU w b rem oj : Nat) (ts : List (Nat × Nat))
    (active : Option (Int × Int)) : Option ((Int × Int) × List (Nat × Nat)) :=
  match active with
  | some p =>
    if tiltCovers m HU rem b oj p.1 p.2 then some (p, ts)
    else
      match ts with
      | [] => none
      | (aNum, vNum) :: ts' =>
        if tiltValid aNum vNum then
          let q := evalTilt w b aNum vNum
          if tiltCovers m HU rem b oj q.1 q.2 then some (q, ts') else none
        else none
  | none =>
    match ts with
    | [] => none
    | (aNum, vNum) :: ts' =>
      if tiltValid aNum vNum then
        let q := evalTilt w b aNum vNum
        if tiltCovers m HU rem b oj q.1 q.2 then some (q, ts') else none
      else none

/-- Two-pointer linear pass checking that `ts` covers all active `j < i` for row entry `b`. -/
def checkEntry (m HU w b : Nat) :
    Nat → List Nat → List (Nat × Nat) → Option (Int × Int) → Bool
  | 0, _, _, _ => true
  | _, [], _, _ => false
  | rem + 1, oj :: os, ts, active =>
    if oj < b then
      match stepTilt m HU w b (rem + 1) oj ts active with
      | some (p, ts') => checkEntry m HU w b rem os ts' (some p)
      | none => false
    else
      checkEntry m HU w b rem os ts active

/-- Verify strict positivity and non-increasing monotonicity of a row tail. -/
def checkDecrPos : Nat → List Nat → Bool
  | _, [] => true
  | prev, x :: xs => decide (0 < x) && decide (x ≤ prev) && checkDecrPos x xs

/-- Verify row sizes, positivity, monotonicity, and `row[0]! < 6 * w`. -/
def checkRowMeta (m w : Nat) (oldRow row : Array Nat) : Bool :=
  decide (0 < m) && decide (0 < w) &&
  decide (oldRow.size = m) && decide (row.size = m) &&
  match row.toList with
  | [] => false
  | r0 :: rs => decide (0 < r0) && decide (r0 < 6 * w) && checkDecrPos r0 rs

/-- Walk `row.toList` and `tilts.toList` in lockstep, verifying every entry `i = 1..m`. -/
def checkRowsLoop (m HU w : Nat) (oldList : List Nat) :
    Nat → List Nat → List (List (Nat × Nat)) → Bool
  | _, [], [] => true
  | i, b :: bs, ts :: tss =>
    checkEntry m HU w b i oldList ts none && checkRowsLoop m HU w oldList (i + 1) bs tss
  | _, _, _ => false

/-- Executable verifier for a full lane row transition `oldRow → row` given greedy tilts. -/
def checkRowWithTilts (m H : Nat) (oldRow : Array Nat) (w : Nat)
    (row : Array Nat) (tilts : Array (List (Nat × Nat))) : Bool :=
  checkRowMeta m w oldRow row &&
  decide (tilts.size = m) &&
  checkRowsLoop m (H * U44) w oldRow.toList 1 row.toList tilts.toList

private theorem stepTilt_sound {m H w b rem oj : Nat} {ts ts' : List (Nat × Nat)}
    {active : Option (Int × Int)} {p : Int × Int}
    (hw : 0 < w) (hb : 0 < b) (hb6 : b < 6 * w)
    (hact : ∀ q, active = some q → TiltWitness w b q)
    (hstep : stepTilt m (H * U44) w b rem oj ts active = some (p, ts')) :
    TiltWitness w b p ∧ tiltCovers m (H * U44) rem b oj p.1 p.2 = true := by
  unfold stepTilt at hstep
  cases active with
  | some q =>
    dsimp only at hstep
    split at hstep
    · rename_i hcov
      have hpair := Option.some.inj hstep
      have hqp : q = p := congrArg Prod.fst hpair
      exact ⟨hqp ▸ hact q rfl, hqp ▸ hcov⟩
    · cases ts with
      | nil => cases hstep
      | cons t rest =>
        rcases t with ⟨aNum, vNum⟩
        dsimp only at hstep
        split at hstep
        · rename_i htv
          split at hstep
          · rename_i hcov
            have hqp : evalTilt w b aNum vNum = p := congrArg Prod.fst (Option.some.inj hstep)
            exact ⟨hqp ▸ evalTilt_sound hw hb hb6 htv, hqp ▸ hcov⟩
          · cases hstep
        · cases hstep
  | none =>
    cases ts with
    | nil => cases hstep
    | cons t rest =>
      rcases t with ⟨aNum, vNum⟩
      dsimp only at hstep
      split at hstep
      · rename_i htv
        split at hstep
        · rename_i hcov
          have hqp : evalTilt w b aNum vNum = p := congrArg Prod.fst (Option.some.inj hstep)
          exact ⟨hqp ▸ evalTilt_sound hw hb hb6 htv, hqp ▸ hcov⟩
        · cases hstep
      · cases hstep

private theorem checkEntry_sound {m H w b : Nat} (hm : 0 < m) (hw : 0 < w)
    (hb : 0 < b) (hb6 : b < 6 * w) :
    ∀ rem os ts active,
      (∀ p, active = some p → TiltWitness w b p) →
      checkEntry m (H * U44) w b rem os ts active = true →
      ∀ k, k < rem → os[k]! < b →
        ∃ a v e_hi : Rat,
          0 < a ∧ a ≤ 2 ∧ 0 < v ∧ v < 1 ∧
          QReal.ofRat (a * (b : Rat) / (w : Rat)) ≤ ln e_hi ∧
          ((2 * (b : Rat)) • (QReal.ofRat 1 + ln a) -
            (w : Rat) • ln (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) +
            (((b - os[k]! : Nat) : Rat)) • ln v) ≥
            QReal.ofRat ((((rem - k) * H : Nat) : Rat) / (m : Rat))
  | 0, _, _, _, _, _, k, hk, _ => by omega
  | _ + 1, [], _, _, _, hck, _, _, _ => by simp [checkEntry] at hck
  | rem + 1, oj :: os, ts, active, hact, hck, k, hk, hlt => by
    unfold checkEntry at hck
    by_cases hoj : oj < b
    · simp only [hoj, ↓reduceIte] at hck
      cases hst : stepTilt m (H * U44) w b (rem + 1) oj ts active with
      | none => rw [hst] at hck; cases hck
      | some res =>
        rcases res with ⟨p, ts'⟩
        rw [hst] at hck
        have ⟨htw, hcov⟩ := stepTilt_sound hw hb hb6 hact hst
        cases k with
        | zero => simpa using tiltCovers_sound hm htw hcov
        | succ k' =>
          have ih := checkEntry_sound hm hw hb hb6 rem os ts' (some p)
            (fun _ heq => Option.some.inj heq ▸ htw) hck k' (by omega) hlt
          simpa [Nat.succ_sub_succ] using ih
    · simp only [hoj, ↓reduceIte] at hck
      cases k with
      | zero => simp at hlt; omega
      | succ k' =>
        have ih := checkEntry_sound hm hw hb hb6 rem os ts active hact hck k' (by omega) hlt
        simpa [Nat.succ_sub_succ] using ih

private theorem checkDecrPos_sound : ∀ prev l, checkDecrPos prev l = true →
    (∀ k, k < l.length → 0 < l[k]!) ∧
    (∀ k, k < l.length → l[k]! ≤ prev) ∧
    (∀ k, k + 1 < l.length → l[k + 1]! ≤ l[k]!)
  | _, [], _ => ⟨fun _ hk => by simp at hk, fun _ hk => by simp at hk, fun _ hk => by simp at hk⟩
  | prev, x :: xs, h => by
    unfold checkDecrPos at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hx0, hxle⟩, hrest⟩
    rcases checkDecrPos_sound x xs hrest with ⟨hpos, hle, hdec⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · cases k with | zero => simpa | succ k' => exact hpos k' (by simp at hk; omega)
    · cases k with
      | zero => simpa
      | succ k' => exact Nat.le_trans (hle k' (by simp at hk; omega)) hxle
    · cases k with
      | zero => exact hle 0 (by simp at hk; omega)
      | succ k' => exact hdec k' (by simp at hk; omega)

private theorem checkRowsLoop_sound {m H w : Nat} {oldList : List Nat}
    (hm : 0 < m) (hw : 0 < w) :
    ∀ idx bs tss,
      checkRowsLoop m (H * U44) w oldList idx bs tss = true →
      (∀ k, k < bs.length → 0 < bs[k]! ∧ bs[k]! < 6 * w) →
      ∀ k, k < bs.length → ∀ j, j < idx + k → oldList[j]! < bs[k]! →
        ∃ a v e_hi : Rat,
          0 < a ∧ a ≤ 2 ∧ 0 < v ∧ v < 1 ∧
          QReal.ofRat (a * (bs[k]! : Rat) / (w : Rat)) ≤ ln e_hi ∧
          ((2 * (bs[k]! : Rat)) • (QReal.ofRat 1 + ln a) -
            (w : Rat) • ln (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) +
            (((bs[k]! - oldList[j]! : Nat) : Rat)) • ln v) ≥
            QReal.ofRat ((((idx + k - j) * H : Nat) : Rat) / (m : Rat))
  | _, [], [], _, _, _, hk, _, _, _ => by simp at hk
  | _, [], _ :: _, h, _, _, _, _, _, _ => by simp [checkRowsLoop] at h
  | _, _ :: _, [], h, _, _, _, _, _, _ => by simp [checkRowsLoop] at h
  | idx, b :: bs, ts :: tss, h, hbnd, k, hk, j, hj, hlt => by
    unfold checkRowsLoop at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero =>
      have hb0 := hbnd 0 (by simp)
      simp only [List.getElem!_cons_zero] at hb0 hlt ⊢
      have hce := checkEntry_sound hm hw hb0.1 hb0.2 idx oldList ts none (fun _ hc => by cases hc) h.1 j (by omega) hlt
      simpa using hce
    | succ k' =>
      have hbnd' : ∀ t, t < bs.length → 0 < bs[t]! ∧ bs[t]! < 6 * w :=
        fun t ht => hbnd (t + 1) (by simp; omega)
      have ih := checkRowsLoop_sound hm hw (idx + 1) bs tss h.2 hbnd' k' (by simp at hk; omega) j (by omega) hlt
      simpa [show idx + 1 + k' = idx + (k' + 1) by omega] using ih

private theorem array_getElem!_eq_toList (a : Array Nat) (k : Nat) : a[k]! = a.toList[k]! := by
  by_cases h : k < a.size
  · have hl : k < a.toList.length := by simpa [Array.length_toList] using h
    rw [getElem!_pos a k h, getElem!_pos a.toList k hl]; rfl
  · have hl : ¬ k < a.toList.length := by simpa [Array.length_toList] using h
    rw [getElem!_neg a k h, getElem!_neg a.toList k hl]

/-- Master soundness theorem: `checkRowWithTilts` returning `true` implies `LaneRowSound`. -/
theorem checkRowWithTilts_sound (m H : Nat) (oldRow : Array Nat) (w : Nat)
    (row : Array Nat) (tilts : Array (List (Nat × Nat)))
    (h : checkRowWithTilts m H oldRow w row tilts = true) :
    LaneRowSound m H oldRow w row := by
  unfold checkRowWithTilts checkRowMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm, hw⟩, hold⟩, hrow⟩, hmeta⟩, _⟩, hloop⟩
  cases hrl : row.toList with
  | nil => rw [hrl] at hmeta; cases hmeta
  | cons r0 rs =>
    rw [hrl] at hmeta
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
    rcases hmeta with ⟨⟨hr0pos, hr0lt⟩, hdp⟩
    rcases checkDecrPos_sound r0 rs hdp with ⟨hpos_rs, hle_rs, hdec_rs⟩
    have hlen : (r0 :: rs).length = m := by rw [← hrl, Array.length_toList, hrow]
    have hpos : ∀ k, k < m → 0 < row[k]! := fun k hk => by
      rw [array_getElem!_eq_toList, hrl]
      cases k with | zero => simpa | succ k' => exact hpos_rs k' (by simp at hlen; omega)
    have hle0 : ∀ k, k < m → row[k]! ≤ r0 := fun k hk => by
      rw [array_getElem!_eq_toList, hrl]
      cases k with | zero => simp | succ k' => exact hle_rs k' (by simp at hlen; omega)
    have hdec : ∀ k, k + 1 < m → row[k + 1]! ≤ row[k]! := fun k hk => by
      rw [array_getElem!_eq_toList, array_getElem!_eq_toList, hrl]
      cases k with
      | zero => exact hle_rs 0 (by simp at hlen; omega)
      | succ k' => exact hdec_rs k' (by simp at hlen; omega)
    have hr0_eq : row[0]! = r0 := by rw [array_getElem!_eq_toList, hrl]; rfl
    refine ⟨hold, hrow, hw, hdec, hpos, by omega, fun i hi1 him j hj hlt => ?_⟩
    have hbnd : ∀ k, k < row.toList.length → 0 < row.toList[k]! ∧ row.toList[k]! < 6 * w := by
      intro k hk
      have hkm : k < m := by rw [Array.length_toList, hrow] at hk; exact hk
      have h1 := hpos k hkm
      have h2 := hle0 k hkm
      rw [array_getElem!_eq_toList] at h1 h2
      exact ⟨h1, by omega⟩
    have hres := checkRowsLoop_sound hm hw 1 row.toList tilts.toList hloop hbnd (i - 1)
      (by rw [Array.length_toList, hrow]; omega) j (by omega)
      (by simpa [array_getElem!_eq_toList] using hlt)
    simpa [array_getElem!_eq_toList, show 1 + (i - 1) = i by omega] using hres

end ReserveLiftLaneCheck

end
