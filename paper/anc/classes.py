"""Classify complete 16-input networks modulo directed circuit isomorphism."""

import json
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import sys


def require(test):
    if not test:
        raise ValueError("failed consistency check")


def decode(xs):
    return tuple(divmod(x, 16) for x in xs)


def dual(net):
    return tuple((15 - j, 15 - i) for i, j in net)


@cache
def orders(tree):
    if isinstance(tree, int):
        return [(tree,)]
    x, y = tree
    if isinstance(x, int):
        require(isinstance(y, int))
        return [(x, y)]  # The first comparator forgets its input order.
    return [v for a, b in product(orders(x), orders(y)) for v in (a + b, b + a)]


def groups(net):
    wires = list(range(16))
    levels = [0] * 16
    layers = []
    for a, b in net:
        d = max(levels[a], levels[b])
        if len(layers) == d:
            layers.append([])
        layers[d].append((a, b))
        levels[a] = levels[b] = d + 1
        wires[b] = (wires[a], wires[b])
        wires[a] = None
    return wires[15], layers


def canon(net):
    tree, layers = groups(net)
    require(len(orders(tree)) == 128)
    best = None
    for order in orders(tree):
        ids = [0] * 16
        for i, j in enumerate(order):
            ids[j] = i
        code = []
        for layer in layers:
            keys = []
            for a, b in layer:
                x, y = ids[a], ids[b]
                keys.append((min(x, y), max(x, y), a, b))
            sig = tuple((x, y) for x, y, a, b in sorted(keys))
            if (
                best is not None
                and sig > best[len(code)]
                and tuple(code) == best[: len(code)]
            ):
                break
            code.append(sig)
            out = 16 + 2 * sum(map(len, code[:-1]))
            for _, _, a, b in sorted(keys):
                ids[a], ids[b] = out, out + 1
                out += 2
        else:
            code = tuple(code)
            if best is None or code < best:
                best = code
    return best


full = (1 << 65536) - 1
inputs = [
    (full // ((1 << (2 << i)) - 1)) * ((1 << (1 << i)) - 1) << (1 << i)
    for i in range(16)
]


def verify(net):
    require(len(net) == 60)
    w = inputs[:]
    for i, j in net:
        require(0 <= i < j < 16)
        w[i], w[j] = w[i] & w[j], w[i] | w[j]
    require(all(x & ~y == 0 for x, y in zip(w, w[1:])))


def main(middle, prefix, suffix, export=None):
    rows = [
        tuple(map(int, row.split())) for row in Path(middle).read_text().splitlines()
    ]
    keys = [row[3:] for row in rows]
    require(len(set(keys)) == len(keys) == 648)
    tails = defaultdict(list)
    for line in Path(suffix).read_text().splitlines():
        idx, *gates = map(int, line.split())
        tails[keys[idx]].append(decode(gates))
    require(
        len(tails) == 6 and all(len(set(v)) == len(v) == 36 for v in tails.values())
    )
    seen = Counter()
    classes = {}
    count = active = 0
    for line in Path(prefix).read_text().splitlines():
        values = list(map(int, line.split()))
        i = values.index(-1)
        head = decode(values[:i])
        key = tuple(values[i + 1 :])
        seen[len(head), key] += 1
        if key not in tails:
            continue
        require(len(head) == 42)
        active += 1
        for tail in tails[key]:
            net = head + tail
            verify(net)
            count += 1
            sig = canon(net)
            classes.setdefault(sig, net)
    require(
        seen
        == Counter(
            {(42 + i, row[3:]): c for row in rows for i, c in enumerate(row[:3]) if c}
        )
    )
    require((active, count, len(classes)) == (576, 20736, 7000))
    print(
        "supports",
        len(tails),
        "prefixes",
        active,
        "networks",
        count,
        "classes",
        len(classes),
    )
    lab = Path(__file__).resolve().parents[2] / "data/optimal_sort/Sort_16_60_10.json"
    reference = canon(tuple(map(tuple, json.loads(lab.read_text())["nw"])))
    require(reference in classes)
    ids = {key: i for i, key in enumerate(classes)}
    summary = Counter()
    if export:
        Path(export).write_text(
            "".join(
                " ".join(str(16 * i + j) for i, j in net) + "\n"
                for net in classes.values()
            )
        )
    for sig, net in classes.items():
        inverse = canon(dual(net))
        require(inverse in ids)
        summary[len(sig), sig == inverse] += 1
    print("counts by depth and self-duality", sorted(summary.items()))
    require(
        summary
        == {
            (10, False): 1588,
            (10, True): 162,
            (11, False): 1588,
            (11, True): 162,
            (12, False): 3500,
        }
    )
    print("reference class", ids[reference])
    return list(classes.values())


if __name__ == "__main__":
    main(*sys.argv[1:])
