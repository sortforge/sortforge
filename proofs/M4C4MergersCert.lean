module

public import YoungCornerSort

/-!
# Generated Certificates for Symmetric `M4_C4` Young Mergers & `Sort_52/56/60/64`

Auto-generated pure-core Lean 4.35 kernel certificates (`decide +kernel`, zero `sorry`,
zero `native_decide`) verifying:
1. All 4 mirror-symmetric `M4_C4` mergers (`r ∈ {13, 14, 15, 16}`) over all
   `C(r + 4, 4) ∈ {2380, 3060, 3876, 4845}` `r × 4` Young diagrams via bit-parallel SWAR.
2. Exact standardness, size, depth, and layer-wise mirror symmetry of each `M4_C4` merger.
3. Exact bit-parallel SWAR sorting certificates for `Sort_4`, `Sort_13`, `Sort_14`,
   `Sort_15`, and `Sort_16` over all `2^r` Boolean inputs.
4. Exact parallel depths `(21, 20, 22, 21)` of the assembled `Sort_52/56/60/64` networks.
-/

@[expose] public section

namespace M4C4Mergers

/-! ### Bit-Parallel SWAR Tree Engine -/

inductive NTree where
  | leaf (v : Nat)
  | node (l r : NTree)

def NTree.get : Nat → NTree → Nat → Nat
  | _, .leaf v, _ => v
  | 0, .node l _, _ => l.get 0 0
  | d + 1, .node l r, i =>
    let half := Nat.shiftLeft 1 d
    if Nat.blt i half then l.get d i else r.get d (i - half)

def NTree.set : Nat → NTree → Nat → Nat → NTree
  | _, .leaf _, _, v => .leaf v
  | 0, .node l r, _, v => .node (l.set 0 0 v) r
  | d + 1, .node l r, i, v =>
    let half := Nat.shiftLeft 1 d
    if Nat.blt i half then .node (l.set d i v) r
    else .node l (r.set d (i - half) v)

def NTree.build (f : Nat → Nat) : Nat → Nat → NTree
  | 0, base => .leaf (eagerReduce (f base))
  | d + 1, base => .node (NTree.build f d base) (NTree.build f d (base + Nat.shiftLeft 1 d))

def NTree.stepGate (d : Nat) (t : NTree) (g : Nat × Nat) : NTree :=
  let va := t.get d g.1
  let vb := t.get d g.2
  let mn := eagerReduce (Nat.land va vb)
  let mx := eagerReduce (Nat.lor va vb)
  let t1 := eagerReduce (t.set d g.1 mn)
  eagerReduce (t1.set d g.2 mx)

def NTree.applyGates (d : Nat) : List (Nat × Nat) → NTree → NTree
  | [], t => t
  | g :: rest, t => NTree.applyGates d rest (t.stepGate d g)

def NTree.checkSorted (d : Nat) (t : NTree) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let va := t.get d k
    let vb := t.get d (k + 1)
    if Nat.beq (eagerReduce (Nat.land va vb)) va then NTree.checkSorted d t k else false

/-! ### Bit-Parallel Input Builders (`2^r` Sorter & `C(r+4, 4)` Young Diagrams) -/

def ones (w : Nat) : Nat := eagerReduce (Nat.shiftLeft 1 w - 1)

def repPow2 : Nat → Nat → Nat → Nat
  | 0, _, pat => pat
  | k + 1, len, pat =>
    let p := repPow2 k len pat
    eagerReduce (Nat.lor p (Nat.shiftLeft p (len * Nat.shiftLeft 1 k)))

def initSortMask (r w : Nat) : Nat :=
  let half := Nat.shiftLeft 1 w
  let pat := eagerReduce (Nat.shiftLeft (ones half) half)
  repPow2 (r - 1 - w) (2 * half) pat

def checkSortNet (r : Nat) (net : List (Nat × Nat)) : Bool :=
  let t0 := eagerReduce (NTree.build (fun w => if Nat.blt w r then initSortMask r w else 0) 4 0)
  let t1 := NTree.applyGates 4 net t0
  t1.checkSorted 4 (r - 1)

def yCntLoop (sub : Nat → Nat) : Nat → Nat
  | 0 => sub 0
  | m + 1 => yCntLoop sub m + sub (m + 1)

def yCnt : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, m => yCntLoop (yCnt k) m

def yMaskLoop (k : Nat) (sub : Nat → Nat → Nat → Nat) (j i : Nat) : Nat → Nat
  | 0 =>
    match j with
    | 0 => ones (yCnt k 0)
    | j' + 1 => sub 0 j' i
  | m + 1 =>
    let lo := eagerReduce (yMaskLoop k sub j i m)
    let wlo := yCnt (k + 1) m
    let hi := match j with
      | 0 => if Nat.ble (m + 1) i then ones (yCnt k (m + 1)) else 0
      | j' + 1 => eagerReduce (sub (m + 1) j' i)
    eagerReduce (Nat.lor lo (Nat.shiftLeft hi wlo))

def yMask : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, m, j, i => yMaskLoop k (yMask k) j i m

def checkYoungM4 (r : Nat) (net : List (Nat × Nat)) : Bool :=
  let t0 := eagerReduce (NTree.build (fun w => if Nat.blt w (4 * r) then yMask 4 r (w % 4) (w / 4) else 0) 6 0)
  let t1 := NTree.applyGates 6 net t0
  t1.checkSorted 6 (4 * r - 1)

/-! ### Parallel Depth, Standardness, Mirror Symmetry & Network Assembly -/

def maxWire : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => max (max a b + 1) (maxWire rest)

def listGetD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n

def listSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

def depthAux : List (Nat × Nat) → List Nat → List Nat
  | [], ds => ds
  | (a, b) :: rest, ds =>
    let nd := eagerReduce (max (listGetD ds a) (listGetD ds b) + 1)
    let ds1 := eagerReduce (listSet ds a nd)
    let ds2 := eagerReduce (listSet ds1 b nd)
    depthAux rest ds2

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Exact parallel depth of a comparator network: every gate `(a, b)` executes at layer
    `max(t(a), t(b)) + 1`, returning `max_w t(w)`. -/
def depth (net : List (Nat × Nat)) : Nat :=
  listMax (depthAux net (List.replicate (maxWire net) 0))

def isStandardBool (N : Nat) (net : List (Nat × Nat)) : Bool :=
  net.all fun g => Nat.blt g.1 g.2 && Nat.blt g.2 N

def mirrorGate (N : Nat) (g : Nat × Nat) : Nat × Nat :=
  (N - 1 - g.2, N - 1 - g.1)

def gatesDisjointBool (g1 g2 : Nat × Nat) : Bool :=
  !Nat.beq g1.1 g2.1 && !Nat.beq g1.1 g2.2 && !Nat.beq g1.2 g2.1 && !Nat.beq g1.2 g2.2

def disjointLayerBool : List (Nat × Nat) → Bool
  | [] => true
  | g :: rest => rest.all (gatesDisjointBool g) && disjointLayerBool rest

def layerMirrorBool (N : Nat) (L : List (Nat × Nat)) : Bool :=
  L.all fun g => L.any fun h => Nat.beq h.1 (mirrorGate N g).1 && Nat.beq h.2 (mirrorGate N g).2

def layersValidBool (N : Nat) (layers : List (List (Nat × Nat))) : Bool :=
  layers.all fun L => disjointLayerBool L && layerMirrorBool N L

/-! ### Explicit Gate Lists -/

def sort4Gates : List (Nat × Nat) :=
  [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]

def sort13Gates : List (Nat × Nat) := [
  (0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8), (1, 6), (2, 3), (4, 11), (7, 9),
  (8, 10), (0, 4), (1, 2), (3, 6), (7, 8), (9, 10), (11, 12), (4, 6), (5, 9), (8, 11),
  (10, 12), (0, 5), (3, 8), (4, 7), (6, 11), (9, 10), (0, 1), (2, 5), (6, 9), (7, 8),
  (10, 11), (1, 3), (2, 4), (5, 6), (9, 10), (1, 2), (3, 4), (5, 7), (6, 8), (2, 3),
  (4, 5), (6, 7), (8, 9), (3, 4), (5, 6)
]

def sort14Gates : List (Nat × Nat) := [
  (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (0, 2), (1, 3), (4, 8),
  (5, 9), (10, 12), (11, 13), (0, 4), (1, 2), (3, 7), (5, 8), (6, 10), (9, 13), (11, 12),
  (0, 6), (1, 5), (3, 9), (4, 10), (7, 13), (8, 12), (2, 10), (3, 11), (4, 6), (7, 9),
  (1, 3), (2, 8), (5, 11), (6, 7), (10, 12), (1, 4), (2, 6), (3, 5), (7, 11), (8, 10),
  (9, 12), (2, 4), (3, 6), (5, 8), (7, 10), (9, 11), (3, 4), (5, 6), (7, 8), (9, 10),
  (6, 7)
]

def sort15Gates : List (Nat × Nat) := [
  (1, 2), (3, 10), (4, 14), (5, 8), (6, 13), (7, 12), (9, 11), (0, 14), (1, 5), (2, 8),
  (3, 7), (6, 9), (10, 12), (11, 13), (0, 7), (1, 6), (2, 9), (4, 10), (5, 11), (8, 13),
  (12, 14), (0, 6), (2, 4), (3, 5), (7, 11), (8, 10), (9, 12), (13, 14), (0, 3), (1, 2),
  (4, 7), (5, 9), (6, 8), (10, 11), (12, 13), (0, 1), (2, 3), (4, 6), (7, 9), (10, 12),
  (11, 13), (1, 2), (3, 5), (8, 10), (11, 12), (3, 4), (5, 6), (7, 8), (9, 10), (2, 3),
  (4, 5), (6, 7), (8, 9), (10, 11), (5, 6), (7, 8)
]

def sort16Gates : List (Nat × Nat) := [
  (0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10), (0, 5), (1, 7),
  (2, 9), (3, 4), (6, 13), (8, 14), (10, 15), (11, 12), (0, 1), (2, 3), (4, 5), (6, 8),
  (7, 9), (10, 11), (12, 13), (14, 15), (0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9),
  (12, 14), (13, 15), (1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14), (1, 4),
  (2, 6), (5, 8), (7, 10), (9, 13), (11, 14), (2, 4), (3, 6), (9, 12), (11, 13), (3, 5),
  (6, 8), (7, 9), (10, 12), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (6, 7), (8, 9)
]

def m4c4_13Gates : List (Nat × Nat) := [
  (1, 16), (2, 32), (3, 33), (5, 12), (6, 21), (7, 36), (9, 24), (10, 40), (11, 41), (13, 28),
  (15, 44), (18, 48), (19, 49), (23, 38), (27, 42), (30, 45), (35, 50), (39, 46), (1, 4), (2, 16),
  (3, 18), (6, 20), (7, 21), (11, 40), (12, 13), (14, 15), (17, 32), (19, 34), (30, 44), (31, 45),
  (33, 48), (35, 49), (36, 37), (38, 39), (47, 50), (2, 8), (3, 24), (6, 12), (7, 20), (10, 17),
  (11, 25), (14, 28), (15, 29), (18, 32), (19, 33), (22, 36), (23, 37), (26, 40), (27, 48), (31, 44),
  (34, 41), (39, 45), (43, 49), (2, 4), (3, 16), (7, 13), (11, 24), (14, 20), (15, 22), (17, 18),
  (19, 25), (21, 28), (23, 30), (26, 32), (27, 40), (29, 36), (31, 37), (33, 34), (35, 48), (38, 44),
  (47, 49), (3, 9), (10, 16), (11, 17), (15, 21), (18, 24), (19, 26), (22, 28), (23, 29), (25, 32),
  (27, 33), (30, 36), (34, 40), (35, 41), (42, 48), (3, 8), (7, 9), (10, 12), (11, 13), (14, 16),
  (15, 17), (18, 20), (19, 22), (21, 24), (23, 25), (26, 28), (27, 30), (29, 32), (31, 33), (34, 36),
  (35, 37), (38, 40), (39, 41), (42, 44), (43, 48), (3, 5), (6, 8), (7, 10), (9, 12), (11, 14),
  (13, 16), (15, 18), (17, 20), (19, 21), (22, 24), (23, 26), (25, 28), (27, 29), (30, 32), (31, 34),
  (33, 36), (35, 38), (37, 40), (39, 42), (41, 44), (43, 45), (46, 48), (3, 4), (5, 6), (7, 8),
  (9, 10), (11, 12), (13, 14), (15, 16), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26), (27, 28),
  (29, 30), (31, 32), (33, 34), (35, 36), (37, 38), (39, 40), (41, 42), (43, 44), (45, 46), (47, 48)
]

def m4c4_14Gates : List (Nat × Nat) := [
  (1, 16), (2, 32), (3, 33), (5, 20), (6, 36), (7, 37), (9, 24), (10, 40), (11, 41), (13, 28),
  (14, 44), (15, 45), (18, 48), (19, 49), (22, 52), (23, 53), (27, 42), (31, 46), (35, 50), (39, 54),
  (1, 4), (2, 16), (3, 17), (6, 20), (7, 22), (10, 24), (11, 40), (15, 44), (18, 32), (19, 34),
  (21, 36), (23, 37), (31, 45), (33, 48), (35, 49), (38, 52), (39, 53), (51, 54), (2, 8), (3, 18),
  (6, 12), (7, 28), (11, 25), (14, 21), (15, 29), (17, 32), (19, 33), (22, 36), (23, 38), (26, 40),
  (27, 48), (30, 44), (34, 41), (37, 52), (43, 49), (47, 53), (2, 4), (3, 16), (5, 8), (7, 20),
  (11, 17), (15, 22), (18, 24), (19, 25), (21, 28), (23, 29), (26, 32), (27, 34), (30, 36), (31, 37),
  (33, 40), (35, 48), (38, 44), (39, 52), (47, 50), (51, 53), (3, 9), (6, 8), (7, 13), (10, 16),
  (11, 18), (14, 20), (15, 21), (17, 24), (19, 26), (22, 28), (23, 30), (25, 32), (27, 33), (29, 36),
  (31, 38), (34, 40), (35, 41), (37, 44), (39, 45), (42, 48), (46, 52), (47, 49), (3, 6), (7, 10),
  (9, 12), (11, 13), (14, 16), (15, 18), (17, 20), (19, 22), (21, 24), (23, 25), (26, 28), (27, 29),
  (30, 32), (31, 34), (33, 36), (35, 38), (37, 40), (39, 41), (42, 44), (43, 46), (45, 48), (49, 52),
  (3, 5), (6, 8), (7, 9), (10, 12), (11, 14), (13, 16), (15, 17), (18, 20), (19, 21), (22, 24),
  (23, 26), (25, 28), (27, 30), (29, 32), (31, 33), (34, 36), (35, 37), (38, 40), (39, 42), (41, 44),
  (43, 45), (46, 48), (47, 49), (50, 52), (3, 4), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16),
  (17, 18), (19, 20), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30), (31, 32), (33, 34), (35, 36),
  (37, 38), (39, 40), (41, 42), (43, 44), (45, 46), (47, 48), (51, 52)
]

def m4c4_15Gates : List (Nat × Nat) := [
  (1, 16), (2, 32), (3, 33), (5, 20), (6, 36), (7, 37), (9, 24), (10, 40), (11, 41), (13, 28),
  (14, 44), (15, 45), (18, 48), (19, 49), (22, 52), (23, 53), (26, 56), (27, 57), (31, 46), (35, 50),
  (39, 54), (43, 58), (1, 4), (2, 16), (3, 32), (6, 20), (7, 22), (10, 24), (11, 26), (14, 28),
  (15, 44), (17, 18), (19, 34), (21, 36), (23, 38), (25, 40), (27, 56), (31, 45), (33, 48), (35, 49),
  (37, 52), (39, 53), (41, 42), (43, 57), (55, 58), (2, 8), (3, 17), (6, 12), (7, 21), (11, 25),
  (15, 29), (18, 32), (19, 33), (22, 36), (23, 37), (26, 40), (27, 41), (30, 44), (34, 48), (38, 52),
  (42, 56), (47, 53), (51, 57), (2, 4), (3, 16), (5, 8), (7, 20), (11, 24), (15, 22), (17, 18),
  (19, 32), (21, 28), (23, 30), (25, 26), (27, 40), (29, 36), (31, 38), (33, 34), (35, 48), (37, 44),
  (39, 52), (41, 42), (43, 56), (51, 54), (55, 57), (3, 9), (7, 13), (10, 16), (11, 17), (14, 20),
  (15, 21), (18, 24), (19, 25), (22, 28), (23, 29), (26, 32), (27, 33), (30, 36), (31, 37), (34, 40),
  (35, 41), (38, 44), (39, 45), (42, 48), (43, 49), (46, 52), (50, 56), (3, 6), (7, 10), (9, 12),
  (11, 14), (13, 16), (15, 18), (17, 20), (19, 21), (22, 24), (23, 26), (25, 28), (27, 30), (29, 32),
  (31, 34), (33, 36), (35, 37), (38, 40), (39, 42), (41, 44), (43, 46), (45, 48), (47, 50), (49, 52),
  (53, 56), (3, 8), (7, 12), (11, 16), (15, 20), (19, 22), (21, 24), (23, 28), (27, 29), (30, 32),
  (31, 36), (35, 38), (37, 40), (39, 44), (43, 48), (47, 52), (51, 56), (3, 5), (6, 8), (7, 9),
  (10, 12), (11, 13), (14, 16), (15, 17), (18, 20), (21, 22), (23, 25), (26, 28), (29, 30), (31, 33),
  (34, 36), (37, 38), (39, 41), (42, 44), (43, 45), (46, 48), (47, 49), (50, 52), (51, 53), (54, 56),
  (3, 4), (7, 8), (11, 12), (15, 16), (19, 20), (23, 24), (27, 28), (31, 32), (35, 36), (39, 40),
  (43, 44), (47, 48), (51, 52), (55, 56)
]

def m4c4_16Gates : List (Nat × Nat) := [
  (1, 16), (2, 32), (3, 33), (5, 20), (6, 36), (7, 37), (9, 24), (10, 40), (11, 41), (13, 28),
  (14, 44), (15, 45), (18, 48), (19, 49), (22, 52), (23, 53), (26, 56), (27, 57), (30, 60), (31, 61),
  (35, 50), (39, 54), (43, 58), (47, 62), (1, 4), (2, 16), (3, 17), (6, 20), (7, 22), (10, 24),
  (11, 25), (15, 29), (18, 32), (19, 33), (21, 36), (23, 37), (26, 40), (27, 42), (30, 44), (31, 45),
  (34, 48), (38, 52), (39, 53), (41, 56), (43, 57), (46, 60), (47, 61), (59, 62), (2, 8), (3, 18),
  (6, 12), (7, 28), (11, 26), (14, 21), (15, 30), (17, 32), (19, 34), (22, 36), (23, 38), (25, 40),
  (27, 41), (29, 44), (31, 46), (33, 48), (35, 56), (37, 52), (42, 49), (45, 60), (51, 57), (55, 61),
  (2, 4), (3, 16), (6, 8), (7, 20), (11, 24), (15, 22), (17, 18), (19, 26), (21, 28), (23, 30),
  (25, 32), (27, 34), (29, 36), (31, 38), (33, 40), (35, 42), (37, 44), (39, 52), (41, 48), (43, 56),
  (45, 46), (47, 60), (55, 57), (59, 61), (3, 9), (7, 13), (10, 16), (11, 17), (14, 20), (15, 21),
  (18, 24), (19, 25), (22, 28), (23, 32), (26, 29), (27, 30), (31, 40), (33, 36), (34, 37), (35, 41),
  (38, 44), (39, 45), (42, 48), (43, 49), (46, 52), (47, 53), (50, 56), (54, 60), (3, 5), (7, 12),
  (9, 10), (11, 13), (14, 16), (15, 20), (17, 18), (19, 22), (21, 24), (23, 26), (25, 28), (27, 33),
  (29, 32), (30, 36), (31, 34), (35, 38), (37, 40), (39, 42), (41, 44), (43, 48), (45, 46), (47, 49),
  (50, 52), (51, 56), (53, 54), (58, 60), (3, 6), (5, 8), (7, 9), (10, 12), (11, 14), (13, 16),
  (15, 17), (18, 20), (19, 21), (22, 24), (23, 25), (26, 28), (27, 29), (30, 32), (31, 33), (34, 36),
  (35, 37), (38, 40), (39, 41), (42, 44), (43, 45), (46, 48), (47, 50), (49, 52), (51, 53), (54, 56),
  (55, 58), (57, 60), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16), (17, 18),
  (19, 20), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30), (31, 32), (33, 34), (35, 36), (37, 38),
  (39, 40), (41, 42), (43, 44), (45, 46), (47, 48), (49, 50), (51, 52), (53, 54), (55, 56), (57, 58),
  (59, 60)
]

def m4c4_13Layers : List (List (Nat × Nat)) := [
  [(1, 16), (2, 32), (3, 33), (5, 12), (6, 21), (7, 36), (9, 24), (10, 40), (11, 41), (13, 28), (15, 44), (18, 48), (19, 49), (23, 38), (27, 42), (30, 45), (35, 50), (39, 46)],
  [(1, 4), (2, 16), (3, 18), (6, 20), (7, 21), (11, 40), (12, 13), (14, 15), (17, 32), (19, 34), (30, 44), (31, 45), (33, 48), (35, 49), (36, 37), (38, 39), (47, 50)],
  [(2, 8), (3, 24), (6, 12), (7, 20), (10, 17), (11, 25), (14, 28), (15, 29), (18, 32), (19, 33), (22, 36), (23, 37), (26, 40), (27, 48), (31, 44), (34, 41), (39, 45), (43, 49)],
  [(2, 4), (3, 16), (7, 13), (11, 24), (14, 20), (15, 22), (17, 18), (19, 25), (21, 28), (23, 30), (26, 32), (27, 40), (29, 36), (31, 37), (33, 34), (35, 48), (38, 44), (47, 49)],
  [(3, 9), (10, 16), (11, 17), (15, 21), (18, 24), (19, 26), (22, 28), (23, 29), (25, 32), (27, 33), (30, 36), (34, 40), (35, 41), (42, 48)],
  [(3, 8), (7, 9), (10, 12), (11, 13), (14, 16), (15, 17), (18, 20), (19, 22), (21, 24), (23, 25), (26, 28), (27, 30), (29, 32), (31, 33), (34, 36), (35, 37), (38, 40), (39, 41), (42, 44), (43, 48)],
  [(3, 5), (6, 8), (7, 10), (9, 12), (11, 14), (13, 16), (15, 18), (17, 20), (19, 21), (22, 24), (23, 26), (25, 28), (27, 29), (30, 32), (31, 34), (33, 36), (35, 38), (37, 40), (39, 42), (41, 44), (43, 45), (46, 48)],
  [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30), (31, 32), (33, 34), (35, 36), (37, 38), (39, 40), (41, 42), (43, 44), (45, 46), (47, 48)]
]

def m4c4_14Layers : List (List (Nat × Nat)) := [
  [(1, 16), (2, 32), (3, 33), (5, 20), (6, 36), (7, 37), (9, 24), (10, 40), (11, 41), (13, 28), (14, 44), (15, 45), (18, 48), (19, 49), (22, 52), (23, 53), (27, 42), (31, 46), (35, 50), (39, 54)],
  [(1, 4), (2, 16), (3, 17), (6, 20), (7, 22), (10, 24), (11, 40), (15, 44), (18, 32), (19, 34), (21, 36), (23, 37), (31, 45), (33, 48), (35, 49), (38, 52), (39, 53), (51, 54)],
  [(2, 8), (3, 18), (6, 12), (7, 28), (11, 25), (14, 21), (15, 29), (17, 32), (19, 33), (22, 36), (23, 38), (26, 40), (27, 48), (30, 44), (34, 41), (37, 52), (43, 49), (47, 53)],
  [(2, 4), (3, 16), (5, 8), (7, 20), (11, 17), (15, 22), (18, 24), (19, 25), (21, 28), (23, 29), (26, 32), (27, 34), (30, 36), (31, 37), (33, 40), (35, 48), (38, 44), (39, 52), (47, 50), (51, 53)],
  [(3, 9), (6, 8), (7, 13), (10, 16), (11, 18), (14, 20), (15, 21), (17, 24), (19, 26), (22, 28), (23, 30), (25, 32), (27, 33), (29, 36), (31, 38), (34, 40), (35, 41), (37, 44), (39, 45), (42, 48), (46, 52), (47, 49)],
  [(3, 6), (7, 10), (9, 12), (11, 13), (14, 16), (15, 18), (17, 20), (19, 22), (21, 24), (23, 25), (26, 28), (27, 29), (30, 32), (31, 34), (33, 36), (35, 38), (37, 40), (39, 41), (42, 44), (43, 46), (45, 48), (49, 52)],
  [(3, 5), (6, 8), (7, 9), (10, 12), (11, 14), (13, 16), (15, 17), (18, 20), (19, 21), (22, 24), (23, 26), (25, 28), (27, 30), (29, 32), (31, 33), (34, 36), (35, 37), (38, 40), (39, 42), (41, 44), (43, 45), (46, 48), (47, 49), (50, 52)],
  [(3, 4), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30), (31, 32), (33, 34), (35, 36), (37, 38), (39, 40), (41, 42), (43, 44), (45, 46), (47, 48), (51, 52)]
]

def m4c4_15Layers : List (List (Nat × Nat)) := [
  [(1, 16), (2, 32), (3, 33), (5, 20), (6, 36), (7, 37), (9, 24), (10, 40), (11, 41), (13, 28), (14, 44), (15, 45), (18, 48), (19, 49), (22, 52), (23, 53), (26, 56), (27, 57), (31, 46), (35, 50), (39, 54), (43, 58)],
  [(1, 4), (2, 16), (3, 32), (6, 20), (7, 22), (10, 24), (11, 26), (14, 28), (15, 44), (17, 18), (19, 34), (21, 36), (23, 38), (25, 40), (27, 56), (31, 45), (33, 48), (35, 49), (37, 52), (39, 53), (41, 42), (43, 57), (55, 58)],
  [(2, 8), (3, 17), (6, 12), (7, 21), (11, 25), (15, 29), (18, 32), (19, 33), (22, 36), (23, 37), (26, 40), (27, 41), (30, 44), (34, 48), (38, 52), (42, 56), (47, 53), (51, 57)],
  [(2, 4), (3, 16), (5, 8), (7, 20), (11, 24), (15, 22), (17, 18), (19, 32), (21, 28), (23, 30), (25, 26), (27, 40), (29, 36), (31, 38), (33, 34), (35, 48), (37, 44), (39, 52), (41, 42), (43, 56), (51, 54), (55, 57)],
  [(3, 9), (7, 13), (10, 16), (11, 17), (14, 20), (15, 21), (18, 24), (19, 25), (22, 28), (23, 29), (26, 32), (27, 33), (30, 36), (31, 37), (34, 40), (35, 41), (38, 44), (39, 45), (42, 48), (43, 49), (46, 52), (50, 56)],
  [(3, 6), (7, 10), (9, 12), (11, 14), (13, 16), (15, 18), (17, 20), (19, 21), (22, 24), (23, 26), (25, 28), (27, 30), (29, 32), (31, 34), (33, 36), (35, 37), (38, 40), (39, 42), (41, 44), (43, 46), (45, 48), (47, 50), (49, 52), (53, 56)],
  [(3, 8), (7, 12), (11, 16), (15, 20), (19, 22), (21, 24), (23, 28), (27, 29), (30, 32), (31, 36), (35, 38), (37, 40), (39, 44), (43, 48), (47, 52), (51, 56)],
  [(3, 5), (6, 8), (7, 9), (10, 12), (11, 13), (14, 16), (15, 17), (18, 20), (21, 22), (23, 25), (26, 28), (29, 30), (31, 33), (34, 36), (37, 38), (39, 41), (42, 44), (43, 45), (46, 48), (47, 49), (50, 52), (51, 53), (54, 56)],
  [(3, 4), (7, 8), (11, 12), (15, 16), (19, 20), (23, 24), (27, 28), (31, 32), (35, 36), (39, 40), (43, 44), (47, 48), (51, 52), (55, 56)]
]

def m4c4_16Layers : List (List (Nat × Nat)) := [
  [(1, 16), (2, 32), (3, 33), (5, 20), (6, 36), (7, 37), (9, 24), (10, 40), (11, 41), (13, 28), (14, 44), (15, 45), (18, 48), (19, 49), (22, 52), (23, 53), (26, 56), (27, 57), (30, 60), (31, 61), (35, 50), (39, 54), (43, 58), (47, 62)],
  [(1, 4), (2, 16), (3, 17), (6, 20), (7, 22), (10, 24), (11, 25), (15, 29), (18, 32), (19, 33), (21, 36), (23, 37), (26, 40), (27, 42), (30, 44), (31, 45), (34, 48), (38, 52), (39, 53), (41, 56), (43, 57), (46, 60), (47, 61), (59, 62)],
  [(2, 8), (3, 18), (6, 12), (7, 28), (11, 26), (14, 21), (15, 30), (17, 32), (19, 34), (22, 36), (23, 38), (25, 40), (27, 41), (29, 44), (31, 46), (33, 48), (35, 56), (37, 52), (42, 49), (45, 60), (51, 57), (55, 61)],
  [(2, 4), (3, 16), (6, 8), (7, 20), (11, 24), (15, 22), (17, 18), (19, 26), (21, 28), (23, 30), (25, 32), (27, 34), (29, 36), (31, 38), (33, 40), (35, 42), (37, 44), (39, 52), (41, 48), (43, 56), (45, 46), (47, 60), (55, 57), (59, 61)],
  [(3, 9), (7, 13), (10, 16), (11, 17), (14, 20), (15, 21), (18, 24), (19, 25), (22, 28), (23, 32), (26, 29), (27, 30), (31, 40), (33, 36), (34, 37), (35, 41), (38, 44), (39, 45), (42, 48), (43, 49), (46, 52), (47, 53), (50, 56), (54, 60)],
  [(3, 5), (7, 12), (9, 10), (11, 13), (14, 16), (15, 20), (17, 18), (19, 22), (21, 24), (23, 26), (25, 28), (27, 33), (29, 32), (30, 36), (31, 34), (35, 38), (37, 40), (39, 42), (41, 44), (43, 48), (45, 46), (47, 49), (50, 52), (51, 56), (53, 54), (58, 60)],
  [(3, 6), (5, 8), (7, 9), (10, 12), (11, 14), (13, 16), (15, 17), (18, 20), (19, 21), (22, 24), (23, 25), (26, 28), (27, 29), (30, 32), (31, 33), (34, 36), (35, 37), (38, 40), (39, 41), (42, 44), (43, 45), (46, 48), (47, 50), (49, 52), (51, 53), (54, 56), (55, 58), (57, 60)],
  [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30), (31, 32), (33, 34), (35, 36), (37, 38), (39, 40), (41, 42), (43, 44), (45, 46), (47, 48), (49, 50), (51, 52), (53, 54), (55, 56), (57, 58), (59, 60)]
]

def assembleNet (r : Nat) (sortR m4 : List (Nat × Nat)) : List (Nat × Nat) :=
  YoungCornerSort.mapCopies r (fun i j => 4 * i + j) sort4Gates ++
  YoungCornerSort.mapCopies 4 (fun j i => 4 * i + j) sortR ++
  m4

/-! ### Kernel-Checked Certificates (`decide +kernel`) -/

theorem yCnt_13_cert : yCnt 4 13 = 2380 := by decide +kernel
theorem yCnt_14_cert : yCnt 4 14 = 3060 := by decide +kernel
theorem yCnt_15_cert : yCnt 4 15 = 3876 := by decide +kernel
theorem yCnt_16_cert : yCnt 4 16 = 4845 := by decide +kernel

-- Small sorters: standardness, length, depth, and full 2^r verification
set_option maxRecDepth 20000 in
theorem sort4_std_cert : isStandardBool 4 sort4Gates = true := by decide +kernel
theorem sort4_len_cert : sort4Gates.length = 5 := by decide +kernel
theorem sort4_depth_cert : depth sort4Gates = 3 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort4_swar_cert : checkSortNet 4 sort4Gates = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem sort13_std_cert : isStandardBool 13 sort13Gates = true := by decide +kernel
theorem sort13_len_cert : sort13Gates.length = 45 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort13_depth_cert : depth sort13Gates = 10 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort13_swar_cert : checkSortNet 13 sort13Gates = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem sort14_std_cert : isStandardBool 14 sort14Gates = true := by decide +kernel
theorem sort14_len_cert : sort14Gates.length = 51 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort14_depth_cert : depth sort14Gates = 10 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort14_swar_cert : checkSortNet 14 sort14Gates = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem sort15_std_cert : isStandardBool 15 sort15Gates = true := by decide +kernel
theorem sort15_len_cert : sort15Gates.length = 56 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort15_depth_cert : depth sort15Gates = 10 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort15_swar_cert : checkSortNet 15 sort15Gates = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem sort16_std_cert : isStandardBool 16 sort16Gates = true := by decide +kernel
theorem sort16_len_cert : sort16Gates.length = 60 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort16_depth_cert : depth sort16Gates = 10 := by decide +kernel
set_option maxRecDepth 20000 in
theorem sort16_swar_cert : checkSortNet 16 sort16Gates = true := by decide +kernel

-- M4_C4_13 (N=52, L=150, D=8, symmetric, 2380 Young diagrams)
set_option maxRecDepth 20000 in
theorem m4c4_13_std_cert : isStandardBool 52 m4c4_13Gates = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_13_len_cert : m4c4_13Gates.length = 150 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_13_depth_cert : depth m4c4_13Gates = 8 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_13_layers_flat_cert : m4c4_13Layers.flatten = m4c4_13Gates := by decide +kernel
theorem m4c4_13_layers_len_cert : m4c4_13Layers.length = 8 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_13_layers_sym_cert : layersValidBool 52 m4c4_13Layers = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_13_swar_cert : checkYoungM4 13 m4c4_13Gates = true := by decide +kernel

-- M4_C4_14 (N=56, L=167, D=8, symmetric, 3060 Young diagrams)
set_option maxRecDepth 20000 in
theorem m4c4_14_std_cert : isStandardBool 56 m4c4_14Gates = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_14_len_cert : m4c4_14Gates.length = 167 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_14_depth_cert : depth m4c4_14Gates = 8 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_14_layers_flat_cert : m4c4_14Layers.flatten = m4c4_14Gates := by decide +kernel
theorem m4c4_14_layers_len_cert : m4c4_14Layers.length = 8 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_14_layers_sym_cert : layersValidBool 56 m4c4_14Layers = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_14_swar_cert : checkYoungM4 14 m4c4_14Gates = true := by decide +kernel

-- M4_C4_15 (N=60, L=184, D=9, symmetric, 3876 Young diagrams)
set_option maxRecDepth 20000 in
theorem m4c4_15_std_cert : isStandardBool 60 m4c4_15Gates = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_15_len_cert : m4c4_15Gates.length = 184 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_15_depth_cert : depth m4c4_15Gates = 9 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_15_layers_flat_cert : m4c4_15Layers.flatten = m4c4_15Gates := by decide +kernel
theorem m4c4_15_layers_len_cert : m4c4_15Layers.length = 9 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_15_layers_sym_cert : layersValidBool 60 m4c4_15Layers = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_15_swar_cert : checkYoungM4 15 m4c4_15Gates = true := by decide +kernel

-- M4_C4_16 (N=64, L=201, D=8, symmetric, 4845 Young diagrams)
set_option maxRecDepth 20000 in
theorem m4c4_16_std_cert : isStandardBool 64 m4c4_16Gates = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_16_len_cert : m4c4_16Gates.length = 201 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_16_depth_cert : depth m4c4_16Gates = 8 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_16_layers_flat_cert : m4c4_16Layers.flatten = m4c4_16Gates := by decide +kernel
theorem m4c4_16_layers_len_cert : m4c4_16Layers.length = 8 := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_16_layers_sym_cert : layersValidBool 64 m4c4_16Layers = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem m4c4_16_swar_cert : checkYoungM4 16 m4c4_16Gates = true := by decide +kernel

-- Assembled Sort_52/56/60/64 exact parallel depths
set_option maxRecDepth 50000 in
theorem sort52_depth_cert : depth (assembleNet 13 sort13Gates m4c4_13Gates) = 21 := by decide +kernel
set_option maxRecDepth 50000 in
theorem sort56_depth_cert : depth (assembleNet 14 sort14Gates m4c4_14Gates) = 20 := by decide +kernel
set_option maxRecDepth 50000 in
theorem sort60_depth_cert : depth (assembleNet 15 sort15Gates m4c4_15Gates) = 22 := by decide +kernel
set_option maxRecDepth 50000 in
theorem sort64_depth_cert : depth (assembleNet 16 sort16Gates m4c4_16Gates) = 21 := by decide +kernel

end M4C4Mergers
