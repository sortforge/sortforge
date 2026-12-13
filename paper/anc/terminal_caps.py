"""Exact terminal-cap certificates, generator and streaming gate-list checker.
Run python3 -O paper/anc/terminal_caps.py [--emit] [512 65536 131072 ...].
Only the seven named input networks are read from the repository.
"""

import argparse
import gzip
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, pairwise, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "experimental/records/terminal_caps"


def check(ok, where):
    if not ok:
        raise ValueError(where)


def load(path, n, size):
    net = [tuple(g) for g in json.loads((ROOT / (path + ".json")).read_text())["nw"]]
    check(len(net) == size and all(0 <= a < b < n for a, b in net), path)
    return net


S8 = load("data/optimal_sort/Sort_8_19_6", 8, 19)
Y128 = load("records/sorting/Y8_16_625_18", 128, 625)
S16 = load("data/optimal_sort/Sort_16_60_10", 16, 60)
S32 = load("data/optimal_sort/Sort_32_185_14", 32, 185)
S64 = load("data/optimal_sort/Sort_64_521_20", 64, 521)
Y8 = load("records/sorting/M8_C8_8_221_13", 64, 221)
SEED = load("records/sorting/Young4_16x16_835_10", 256, 835)
B2 = [(2, 4), (3, 5), (1, 2), (3, 4)]
B4 = [(2, 8), (3, 9), (1, 4), (3, 6), (3, 8), (2, 4), (3, 5), (3, 4)]


def simulate(w, net):
    for a, b in net:
        w[a], w[b] = w[a] & w[b], w[a] | w[b]
    return w


def exhaustive(n, net, words):
    rows = [x.to_bytes((n + 7) // 8, "little") for x in words]
    # One bit per input in a bit slice, separated by seven unused bits.
    cols = [int.from_bytes(bytes(c), "little") for c in zip(*rows)]
    mask = int.from_bytes(b"\1" * len(rows), "little")
    w = simulate([(cols[i // 8] >> (i % 8)) & mask for i in range(n)], net)
    check(all(x & ~y == 0 for x, y in pairwise(w)), ("poset", n))
    return len(rows)


def leaf64():
    # The first two layers order the four lanes as a diamond.
    first = [(i, i + d) for d in (1, 2) for i in range(64) if not i & d]
    lane = [(a // 4, b // 4) for a, b in S64[64:192:4]]
    check(
        first + [(4 * a + j, 4 * b + j) for a, b in lane for j in range(4)]
        == S64[:192],
        "lane decomposition",
    )
    vals = set()
    for x in range(65536):
        for a, b in lane:
            if x >> a & 1 and not x >> b & 1:
                x ^= (1 << a) | (1 << b)
        vals.add(x)
    check(len(vals) == 185, "lane image")
    # For each pair of middle lanes, pack every compatible pair of outer
    # lanes into a block of bits. Concatenate blocks before simulating.
    total = 0
    buffers = [bytearray() for _ in range(64)]
    for b, c in product(vals, repeat=2):
        lows = [x for x in vals if x & ~(b & c) == 0]
        highs = [x for x in vals if (b | c) & ~x == 0]
        u, v = len(lows), len(highs)
        total += u * v
        mask = (1 << (u * v)) - 1
        repeat = mask // ((1 << v) - 1)
        size = (u * v + 7) // 8
        for i in range(16):
            left = sum(((x >> i) & 1) << (j * v) for j, x in enumerate(lows)) * (
                (1 << v) - 1
            )
            h = sum(((x >> i) & 1) << j for j, x in enumerate(highs)) * repeat
            for q, y in enumerate(
                (left, mask * ((b >> i) & 1), mask * ((c >> i) & 1), h)
            ):
                buffers[4 * i + q].extend(y.to_bytes(size, "little"))
    w = simulate([int.from_bytes(b, "little") for b in buffers], S64[192:])
    check(total == 9780875 and all(x & ~y == 0 for x, y in pairwise(w)), "64-wire leaf")


def leaf128():
    for j in range(16):
        for a, b in S8:
            yield 16 * a + j, 16 * b + j
    for i in range(8):
        for a, b in S16:
            yield 16 * i + a, 16 * i + b
    yield from Y128


def leaves():
    check(exhaustive(8, S8, range(256)) == 256, "eight wires")
    wide = (
        sum(((1 << (x - i)) - 1) << (16 * i + 16 - (x - i)) for i, x in enumerate(xs))
        for xs in combinations(range(24), 8)
    )
    check(exhaustive(128, Y128, wide) == 735471, "wide Young base")
    leaf64()
    check(exhaustive(16, S16, range(1 << 16)) == 65536, 16)
    cube = [(a, a + d) for d in (1, 2, 4, 8) for a in range(32) if not a & d]
    check(S32[:64] == cube, "two 16-wire cubes")
    states = set()
    for x in range(65536):
        bits = simulate(
            [(x >> i) & 1 for i in range(16)], [(a, b) for a, b in cube if b < 16]
        )
        states.add(sum(v << i for i, v in enumerate(bits)))
    check(len(states) == 168, "cube outputs")
    check(
        exhaustive(32, S32[64:], (x | (y << 16) for x, y in product(states, repeat=2)))
        == 168**2,
        32,
    )
    words = (
        sum(((1 << (x - i)) - 1) << (8 * i + 8 - (x - i)) for i, x in enumerate(xs))
        for xs in combinations(range(16), 8)
    )
    check(exhaustive(64, Y8, words) == 12870, "Young base")
    words = (
        sum(1 << j for j in range(8) if j // 4 >= p[j % 4])
        for p in product(range(3), repeat=4)
        if list(p) == sorted(p, reverse=True)
    )
    words4 = (
        sum(1 << j for j in range(16) if j // 4 >= p[j % 4])
        for p in product(range(5), repeat=4)
        if list(p) == sorted(p, reverse=True)
    )
    check(exhaustive(16, list(four(4)), words4) == 70, "radix four")
    check(exhaustive(8, [(2, 4), (3, 5), (1, 2), (5, 6), (3, 4)], words) == 15, "fold")


@lru_cache(None)
def splice(rows):
    if rows == 64:
        return SEED
    check(rows >= 128, rows)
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
    check(
        len(out) == 14 * rows - 61 and all(0 <= a < b < 4 * rows for a, b in out), rows
    )
    return out


def profiles(rows):
    # For a fixed shape, [D < x] thresholds cover all common translations.
    faults = {}
    total = 0
    for b, c in product(range(9), repeat=2):
        for a in range(max(b, c), min(b, c) + 9):
            h = a - b - c
            t = abs(h) * (abs(h) - 1) // 2
            lo, hi = (0 if h == -2 else t), rows - a - (0 if h == 2 else t)
            total += hi - lo + 1
            shape = a, b, c, 0
            w = [j + 1 - v for j in range(rows) for v in shape]
            for u, v in splice(rows):
                if w[u] > w[v]:
                    w[u], w[v] = w[v], w[u]
            for j, x in enumerate(w):
                y = (j - sum(shape)) // 4 + 1
                for d in range(max(lo, min(x, y)), min(hi + 1, max(x, y))):
                    z = tuple(p + d for p in shape)
                    faults.setdefault(z, []).append(j)
    check(
        faults
        == {
            (2, 2, 2, 0): [5, 6],
            (rows, rows - 2, rows - 2, rows - 2): [4 * rows - 7, 4 * rows - 6],
        },
        (rows, faults),
    )
    print(rows, "rows,", total, "profiles, exactly the two predicted exceptions")


def fold(rows, stride):
    # Apply the same two-column-of-rows fold to every pair of classes.
    for u, v in B2:
        for i in range(rows - (v // 4) * stride):
            if u == 1 and (i < stride or i >= rows - stride):
                continue
            yield 4 * i + u, 4 * (i + (v // 4) * stride) + v % 4


def fold_check():
    for length in (16, 20, 24):
        gates = list(fold(length // 2, 1))
        check(len(gates) == 2 * length - 5, "boundary saving")
        for a in range(length + 1):
            for b in range(max(0, a - 4), a + 1):
                if a == b and a in (1, length - 1):
                    continue  # excluded by the two triangular corners
                for bad in (None, 0, 1):
                    if bad is not None and (a, b)[bad] != 6:
                        continue
                    if bad is not None and a - b != 2:
                        continue
                    w = []
                    for i in range(2 * length):
                        q, j = (i // 4) % 2, 4 * (i // 8) + i % 4
                        w.append(int(j >= (a, b)[q]) ^ int(q == bad and j in (5, 6)))
                    for dual in (False, True):
                        v = [1 - x for x in w[::-1]] if dual else w[:]
                        check(simulate(v, gates) == sorted(v), (a, b, bad, dual))


def join(r):
    s = 1 << (r - 4)
    for i in range(s):
        for a, b in splice(64 * s):
            yield 4 * (i + s * (a // 4)) + a % 4, 4 * (i + s * (b // 4)) + b % 4
    while s > 1:
        s //= 2
        yield from fold(4 ** (r - 1), s)


def young(r):
    if r == 3:
        yield from Y8
        return
    for q in range(4):
        for a, b in young(r - 1):
            yield 4 * a + q, 4 * b + q
    yield from join(r)


def cell(r, i, j):
    if r == 3:
        return 8 * i + j
    return 4 * cell(r - 1, i // 2, j // 2) + 2 * (j % 2) + i % 2


def binary(rows, d):
    while d > 1:
        d //= 2
        for i in range(rows - d):
            yield 2 * i + 1, 2 * (i + d)


def four(rows):
    for stride in (4, 1):
        for u, v in B4:
            for i in range(rows - stride * (v // 4)):
                yield 4 * i + u, 4 * (i + stride * (v // 4)) + v % 4


def cut(net, width):
    live = set(range(width))
    body, tail = [], []
    for a, b in reversed(net):
        if a in live and b in live:
            tail.append((a, b))
        else:
            live.difference_update((a, b))
            body.append((a, b))
    return body[::-1], tail[::-1]


def partitions(budget, width=16):
    yield ()
    for i in range(1, min(width, budget) + 1):
        for rest in partitions(budget - i, i):
            yield (i,) + rest


def advance(tail, k):
    # The middle residue's minimum looks at rank 8 before the insertion
    # chain, so it can skip rank 4. In radix four also advance residue 1.
    out = tail[:]
    if k == 4:
        out.remove((1, 16))
        out.insert(0, (1, 16))
    out.remove((k // 2, 8 * k))
    out.insert(out.index((4 * k, 8 * k)), (k // 2, 8 * k))
    out.remove((k // 2, 4 * k))
    return out


@lru_cache(None)
def rectangle(k):
    check(k in (2, 4), k)
    net = [(k * a + i, k * b + i) for i in range(k) for a, b in young(4)]
    net += list(binary(256, 16) if k == 2 else four(256))
    width = 8 * k + 1
    shapes = list(partitions(width - 1))
    w = [bytearray((len(shapes) + 7) // 8) for _ in range(256 * k)]
    for t, shape in enumerate(shapes):
        for i, count in enumerate(shape):
            for j in range(count):
                w[k * cell(4, i // k, j) + i % k][t // 8] |= 1 << (t % 8)
    mask = (1 << len(shapes)) - 1
    words = [mask ^ int.from_bytes(x, "little") for x in w]
    for end in range(2):
        body, tail = cut(net, width)
        cap = advance(tail, k)
        check(
            len(tail) == (28 if k == 2 else 87)
            and len(cap) == len(tail) - 1
            and all(0 <= a < b < width for a, b in cap),
            "cap",
        )
        v = simulate(words[:], body)
        states = {0}  # larger ideals
        slices = [x.to_bytes((len(shapes) + 7) // 8, "little") for x in v[:width]]
        states.update(
            sum(((x[t // 8] >> (t % 8)) & 1) << i for i, x in enumerate(slices))
            for t in range(len(shapes))
        )
        check(
            (len(shapes), len(states)) == ((915, 150) if k == 2 else (41365, 1773)),
            (end, len(shapes), len(states)),
        )
        exhaustive(width, cap, states)
        check(simulate(v[:], cap) == simulate(v[:], tail), ("corner", k, end))
        net = [(256 * k - 1 - b, 256 * k - 1 - a) for a, b in body + cap]
    check(len(net) == (4445 if k == 2 else 10915), "new rectangle")
    print(
        k, "classes, both caps checked,", len(shapes), "ideals,", len(states), "states"
    )
    return net


def small(n):
    # Adjacent insertion is used only for fixed sizes in the binary tail.
    for i in range(1, n):
        for j in range(i, 0, -1):
            yield j - 1, j


def cleanup(k, rows, d):
    if k == 1:
        return
    for i in range(2):
        for a, b in cleanup(k // 2, rows, d):
            yield 2 * a + i, 2 * b + i
    yield from binary(rows * k // 2, d)


def split(m):
    if 9 <= m <= 15:
        return 4, m - 4
    if m == 17:
        return 8, 9
    p = m & -m
    if p == m:
        p //= 2
    return p, m - p


def sorter(m):
    if m == 7:
        yield from leaf128()
        return
    if m == 3:
        yield from S8
        return
    if m < 3:
        yield from small(1 << m)
        return
    if m in (4, 5, 6):
        yield from {4: S16, 5: S32, 6: S64}[m]
        return
    p, q = split(m)
    d, h, k = 1 << p, 1 << q, 1 << (q - p)

    def wire(i, j):
        if p < 3:
            return k * ((i // k) * d + j) + i % k
        return k * cell(p, i // k, j) + i % k

    # Both line maps are increasing. No terminal permutation is required.
    for j in range(d):
        for a, b in sorter(q):
            yield wire(a, j), wire(b, j)
    for i in range(h):
        for a, b in sorter(p):
            yield wire(i, a), wire(i, b)
    if p == 4 and k > 1:
        yield from long_rectangle(k)
        return
    for i in range(k):
        for a, b in young(p) if p >= 3 else small(d * d):
            yield k * a + i, k * b + i
    yield from cleanup(k, d * d, d)


def advance_minimum(k, net):
    n = 256 * k
    if k == 8:
        expected = [(1, 16), (1, 8), (1, 4), (1, 2)]
        anchor = (4, 64)
    else:
        expected = [(1, 16), (1, 4)]
        anchor = (k, 2 * k)
    for end in range(2):
        check([g for g in net if 1 in g] == expected, "outer minimum")
        gates = [g for g in net if g not in expected[:2]]
        gates.insert(gates.index(anchor), (1, anchor[1]))
        words = [((1 << 17) - 1)] * n
        for j in range(16):
            words[k * cell(4, 0, j)] = (1 << (j + 1)) - 1
        check(simulate(words[:], gates) == simulate(words[:], net), ("outer", k, end))
        net = [(n - 1 - b, n - 1 - a) for a, b in gates]
    return net


@lru_cache(None)
def checked_outer(k):
    return advance_minimum(k, list(combine(k)))


def long_rectangle(k):
    if k in (8, 16, 32):
        yield from checked_outer(k)
    else:
        yield from combine(k)


def combine(k):
    if k <= 4:
        yield from rectangle(k)
        return
    if k == 8:
        for i in range(2):
            for a, b in rectangle(4):
                yield 2 * a + i, 2 * b + i
        yield from binary(1024, 16)
        return
    for i in range(4):
        for a, b in long_rectangle(k // 4):
            yield 4 * a + i, 4 * b + i
    yield from four(64 * k)


def long_cost(k):
    if k <= 4:
        return k * 1719 + (1009 if k == 2 else 4041) - 2
    if k == 8:
        return 2 * long_cost(4) + 4 * 1024 - 15 - 2
    return 4 * long_cost(k // 4) + 1024 * k - 55 - 2 * int(k in (16, 32))


def f(r):
    if r < 3:
        n = 4**r
        return n * (n - 1) // 2
    v = 221
    for j in range(4, r + 1):
        v = 4 * v + (4 * j - 2) * 4 ** (j - 1) - 66 * 2 ** (j - 4) + 5
    return v


@lru_cache(None)
def cost(m):
    if m in (3, 7):
        return 19 if m == 3 else 1409
    if m < 3:
        return (1 << m) * ((1 << m) - 1) // 2
    if m in (4, 5, 6):
        return {4: 60, 5: 185, 6: 521}[m]
    p, q = split(m)
    d, h, k = 1 << p, 1 << q, 1 << (q - p)
    if p == 4 and k > 1:
        return d * cost(q) + h * cost(p) + long_cost(k)
    return (
        d * cost(q)
        + h * cost(p)
        + k * f(p)
        + (q - p) * p * (1 << (m - 1))
        - (k - 1) * (d - 1)
    )


def arithmetic():
    c = Fraction(-1, 16)
    for r in range(4, 65):
        if r <= 8:
            check(sum(1 for _ in join(r)) == f(r) - 4 * f(r - 1), r)
        a = Fraction(f(r), 4**r) - Fraction(r * r, 2)
        if r & (r - 1) == 0:
            c += a / (2 * r)
    upper = c + a / 128
    lower = upper - Fraction(5, 128 * 2**64)
    check(
        Fraction("-0.414194365340") < lower < upper < Fraction("-0.414194365339"),
        (lower, upper),
    )
    check([cost(m) for m in (8, 9, 16, 17)] == [3639, 9325, 3860681, 8769427], "sizes")
    for m in range(9):
        check(sum(1 for _ in sorter(m)) == cost(m), ("base size", m))


def chunks(m):
    n = 1 << m
    depth = [0] * n
    size = 0
    yield f'{{"n":{n},"size":{cost(m)},"nw":[\n'.encode()
    block = []
    for a, b in sorter(m):
        check(0 <= a < b < n, ("comparator", size, a, b))
        depth[a] = depth[b] = max(depth[a], depth[b]) + 1
        block.append(f"{',' if size else ''}[{a},{b}]")
        size += 1
        if len(block) == 4096:
            yield ("".join(block) + "\n").encode()
            block.clear()
    check(size == cost(m), ("length", n, size, cost(m)))
    yield ("".join(block) + f'],"depth":{max(depth)}}}\n').encode()


def artifact(n, emit):
    check(n > 0 and n & (n - 1) == 0, "power of two required")
    m = n.bit_length() - 1
    path = OUT / f"Sort_{n}_{cost(m)}.json"
    compressed = n >= 131072
    if compressed:
        path = path.with_suffix(".json.gz")
    if emit:
        OUT.mkdir(exist_ok=True, parents=True)
        with (
            gzip.GzipFile(path, "wb", compresslevel=5, mtime=0)
            if compressed
            else path.open("wb")
        ) as stream:
            stream.writelines(chunks(m))
    if path.exists():
        with gzip.open(path, "rb") if compressed else path.open("rb") as stream:
            for chunk in chunks(m):
                check(
                    stream.read(len(chunk)) == chunk,
                    ("gate list mismatch", n, stream.tell()),
                )
            check(not stream.read(1), ("extra data", n))
    else:
        for chunk in chunks(m):
            pass
    print(
        n,
        "wires,",
        cost(m),
        "comparators checked, depth",
        int(chunk.split(b'"depth":')[-1].split(b"}")[0]),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    parser.add_argument(
        "widths",
        type=int,
        nargs="*",
        default=[512, 1024, 2048, 4096, 8192, 65536, 131072],
    )
    args = parser.parse_args()
    leaves()
    rectangle(2)
    rectangle(4)
    for k in (8, 16, 32):
        checked_outer(k)
    fold_check()
    for length in (64, 128, 256, 512, 1024):
        profiles(length)
    arithmetic()
    check(
        [cost(10), cost(11), cost(12), cost(13)] == [23091, 56133, 133571, 316267],
        "long sizes",
    )
    for width in args.widths:
        artifact(width, args.emit)
