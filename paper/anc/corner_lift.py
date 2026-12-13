"""Exact certificates for corner_lift.tex. Optionally compare an emitted JSON sorter."""

import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def require(ok, context):
    if not ok:
        raise ValueError(context)


def read(name):
    return [tuple(g) for g in json.loads((ROOT / (name + ".json")).read_text())["nw"]]


S16 = read("data/optimal_sort/Sort_16_60_10")
Y8 = read("records/sorting/M8_C8_8_221_13")
SEED = read("records/sorting/Young4_16x16_835_10")
S256 = read("records/sorting/Sort_256_3639_41")
B2 = [(2, 2), (3, 2), (1, 1), (3, 1)]
B4 = [(2, 6), (3, 6), (1, 3), (3, 3), (3, 5), (2, 2), (3, 2), (3, 1)]


def exhaustive(n, net, words):
    # Bit j on each wire holds that wire's value on input j.
    wires = [0] * n
    for j, word in enumerate(words):
        for i in range(n):
            if word >> i & 1:
                wires[i] |= 1 << j
    for a, b in net:
        wires[a], wires[b] = wires[a] & wires[b], wires[a] | wires[b]
    require(all(x & ~y == 0 for x, y in zip(wires, wires[1:])), n)


def bases():
    exhaustive(16, S16, range(1 << 16))
    # Increasing row one-counts are combinations with repetition.
    words = (
        sum(((1 << (x - i)) - 1) << (8 * i + 8 - (x - i)) for i, x in enumerate(xs))
        for xs in combinations(range(16), 8)
    )
    exhaustive(64, Y8, words)

    def wire(r, c):
        return 32 * (r // 2) + 4 * (c // 2) + 2 * (c % 2) + r % 2

    net = [(wire(a, c), wire(b, c)) for c in range(16) for a, b in S16]
    net += [(wire(r, a), wire(r, b)) for r in range(16) for a, b in S16]
    net += [(4 * a + q, 4 * b + q) for q in (0, 2, 1, 3) for a, b in Y8]
    require(net + SEED == S256, "256-wire base")


def splice(rows):
    if rows == 64:
        return SEED
    layers = [[] for _ in range(10)]
    dep = [0] * 256
    for a, b in SEED:
        k = max(dep[a], dep[b])
        dep[a] = dep[b] = k + 1
        layers[k].append((a, b))
    out = []
    for layer in layers:
        out.extend((a, b) for a, b in layer if a < 64)
        out.extend(
            (a + 4 * j, b + 4 * j)
            for j in range(-4, rows - 40)
            for a, b in layer
            if 80 <= a < 84
        )
        out.extend(
            (a + 4 * rows - 256, b + 4 * rows - 256) for a, b in layer if a >= 176
        )
    require(len(out) == 14 * rows - 61, rows)
    return out


def certificates(rows):
    net = splice(rows)
    require(all(0 <= a < b < 4 * rows for a, b in net), rows)
    total = 0
    defects = set()
    for b in range(9):
        for c in range(9):
            for a in range(max(b, c), min(b, c) + 9):
                shape = a, b, c, 0
                h = abs(a - b - c)
                t = h * (h - 1) // 2
                # Admit the extra negative low corner and its positive dual.
                lo = 0 if a - b - c == -2 else t
                hi = rows - a - (0 if a - b - c == 2 else t)
                total += hi - lo + 1
                # Wire bit = [D < threshold]. A single evaluation treats ALL
                # common translations D of this shape in [lo,hi] at once.
                w = [j + 1 - v for j in range(rows) for v in shape]
                for u, v in net:
                    if w[u] > w[v]:
                        w[u], w[v] = w[v], w[u]
                for j, x in enumerate(w):
                    y = (j - sum(shape)) // 4 + 1
                    for d in range(max(lo, min(x, y)), min(hi + 1, max(x, y))):
                        z = tuple(p + d for p in shape)
                        dual = tuple(rows - p for p in z[::-1])
                        defects.add((z, j))
                        require(
                            (z == (2, 2, 2, 0) and j in (5, 6))
                            or (dual == (2, 2, 2, 0) and 4 * rows - 1 - j in (5, 6)),
                            (rows, z, j),
                        )
    require(len(defects) == 4, (rows, defects))
    print(f"{rows} rows verified on {total:,} profiles")


def template(s):
    if s == 1:
        return []
    k = 4 if s.bit_length() % 2 else 2
    return lift(template(s // k), k) + (B4 if k == 4 else B2)


def lift(t, k):
    return [(u, 4 * k * ((u + w) // 4) + (u + w) % 4 - u) for u, w in t]


def inst(t, rows):
    return [(i, i + w) for u, w in t for i in range(u, 4 * rows - w, 4)]


def local():
    for s, t in [(2, B2), (4, B4)]:
        words = (
            sum(1 << j for j in range(4 * s) if j // 4 >= p[j % 4])
            for xs in combinations(range(s + 4), 4)
            for p in [tuple(x - i for i, x in enumerate(xs))[::-1]]
        )
        exhaustive(4 * s, inst(t, s), words)
    # The two residues of even j modulo four, with either partner.
    # Check every possible faulty word, including those outside the model.
    for j in (6, 8):
        for bad in (0, 1):
            counts = (j + 2 * bad, j - 2 + 2 * bad)
            targets = {tuple(range(j)), (*range(j - 1), j)}
            accepted = set()
            gates = inst(B2, 8)
            for zeros in combinations(range(16), j):
                w = [
                    int(4 * (i // 8) + i % 4 >= counts[(i // 4) % 2]) for i in range(32)
                ]
                for i in range(16):
                    w[8 * (i // 4) + 4 * bad + i % 4] = int(i not in zeros)
                for a, b in gates:
                    if w[a] > w[b]:
                        w[a], w[b] = 0, 1
                if w == sorted(w):
                    accepted.add(zeros)
            require(accepted == targets, (counts, bad))


def joins(s):
    t = splice(64 * s)
    for i in range(s):

        def place(j):
            return 4 * (i + s * (j // 4)) + j % 4

        for a, b in t:
            yield place(a), place(b)
    if s > 1:
        yield from inst(lift(B2, s // 2) + template(s // 2), 64 * s * s)


def raw():
    # Build the physical grid by expanding each cell into a 2x2 square.
    loc = [list(range(8 * i, 8 * i + 8)) for i in range(8)]
    for _ in range(5):
        loc = [
            [4 * x + 2 * i + j for x in line for j in range(2)]
            for line in loc
            for i in range(2)
        ]
    for line in loc + list(zip(*loc)):
        for a, b in S256:
            yield line[a], line[b]
    for s in (0, 1, 2, 4, 8, 16):
        block = Y8 if not s else list(joins(s))
        stride = 1024 if not s else 256 // (s * s)
        for q in range(stride):
            for a, b in block:
                yield stride * a + q, stride * b + q


def artifact(path):
    obj = json.loads(Path(path).read_text())
    perm = list(range(65536))
    dep = [0] * 65536

    # Interleaving disjoint quadrants can change list order. Compare
    # each wire's ordered interactions instead, via a canonical layer.
    def canonical(gates):
        layers = {}
        for a, b in gates:
            require(0 <= a < b < 65536, (a, b))
            k = max(dep[a], dep[b]) + 1
            dep[a] = dep[b] = k
            layers.setdefault(k, []).append(a * 65536 + b)
        return [sorted(layers[k]) for k in sorted(layers)]

    def standard():
        for a, b in raw():
            if perm[a] > perm[b]:
                perm[a], perm[b] = perm[b], perm[a]
            yield perm[a], perm[b]

    expected = canonical(standard())
    require(perm == list(range(65536)), "terminal permutation")
    dep[:] = [0] * 65536
    require(canonical(obj["nw"]) == expected, "gate or dependency mismatch")
    require(
        (obj["n"], obj["size"], obj["depth"])
        == (65536, len(obj["nw"]), len(expected))
        == (65536, 3860979, 164),
        "metadata",
    )
    print("All 3,860,979 comparators and their dependencies match")


def costs():
    f = 1719
    c = Fraction(-1, 16)
    for r in range(4, 65):
        if r > 4:
            s = 2 ** (r - 4)
            half = s // 2
            sig = 11 * (half - 1) // 3 if (r - 5) % 2 == 0 else 11 * (half - 2) // 3 + 3
            saving = 61 * s + 3 * half + sig
            f = 4 * f + (4 * r - 2) * 4 ** (r - 1) - saving
            if r <= 8:
                require(
                    sum(1 for _ in joins(s)) == (4 * r - 2) * 4 ** (r - 1) - saving, r
                )
        if r == 8:
            require(512 * len(S256) + f == 3860979, f)
        a = Fraction(f, 4**r) - Fraction(r * r, 2)
        if r & (r - 1) == 0:
            c += a / (2 * r)
    upper = c + a / 128
    lower = upper - Fraction(5, 128 * 2**64)
    require(
        Fraction("-0.413600975270") < lower < upper < Fraction("-0.413600975269"), c
    )
    print("Dense coefficient strictly between -0.413600975270 and -0.413600975269")


if __name__ == "__main__":
    bases()
    local()
    for rows in [64, 128, 256, 512, 1024]:
        certificates(rows)
    costs()
    if len(sys.argv) > 1:
        artifact(sys.argv[1])
