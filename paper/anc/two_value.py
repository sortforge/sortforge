"""Exact integer dynamic program for two_value.tex and the 93-wire witness.

Run with Python 3.10+ and no dependencies. Use --emit to export the partial
network. Its outputs 91 and 92 give the two largest inputs in sorted order.
"""

from collections import Counter
from functools import cache
from heapq import heapify, heappop, heappush
from itertools import permutations
import json
from pathlib import Path
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def lg(n):
    return (n - 1).bit_length()


@cache
def vv(n):
    # height -> least value of Van Voorhis's tree sum at this height.
    # A tree of minimum height gives an upper bound. Any larger height
    # with no smaller sum can be dropped, by monotonicity at its parent.
    if n == 1:
        return {0: 0}
    best = {}
    for a in range(1, n // 2 + 1):
        for hl, left in vv(a).items():
            for hr, right in vv(n - a).items():
                h = 1 + max(hl, hr)
                val = 2 * (left + right + (1 << (hl + hr)))
                best[h] = min(best.get(h, val), val)
    return {h: val for h, val in best.items() if h == lg(n) or val < best[lg(n)]}


def lower(n, limit):
    """Minimum relaxed cut bound over all permitted decorated trees."""
    height = limit - lg(n - 1)
    if height < lg(n):
        return []

    @cache
    def dp(n, h, d, price):
        # Exact height h, root at depth d, inherited price in units of
        # 2^-limit. None denotes an infeasible subtree. Zero is a valid bound.
        if h == 0:
            return 0
        require(1 <= n <= (1 << h) and price % (1 << h) == 0, (n, h, d, price))
        best = None
        if n <= 1 << (h - 1):
            below = dp(n, h - 1, d + 1, price // 2)
            if below is not None:
                best = below - price
        # Children are unordered. One of them has height h-1.
        for a in range(max(1, n - (1 << (h - 1))), n // 2 + 1):
            b = n - a
            for hl in range(lg(a), h):
                for hr in range(lg(b) if hl == h - 1 else h - 1, h):
                    for j in range(d + 1 + hl + hr, limit + 1):
                        own = 1 << j
                        child = max(price, own) // 2
                        left = dp(a, hl, d + 1, child)
                        right = dp(b, hr, d + 1, child)
                        if left is None or right is None:
                            continue
                        continuation = own + left + right
                        stop = own - 2 * (price // (1 << h)) * ((1 << h) - n)
                        val = max(continuation, stop)
                        if best is None or val < best:
                            best = val
        return best

    result = [dp(n, h, 0, 0) for h in range(lg(n), height + 1)]
    dp.cache_clear()
    return result


def witness():
    gates = []
    losers = []

    def compare(i, j):
        a, b = sorted((i, j))
        gates.append((a, b))
        return a, b

    def branch(left, right, depth):
        i, h = left
        j, k = right
        a, b = compare(i, j)
        losers.append((depth + 1 + h + k, a))
        return b, 1 + max(h, k)

    def tree(start, n, depth):
        if n == 1:
            return start, 0
        if n == 13:
            # First build the 8-side. Borrow the low output from the
            # second four-leaf subtree to compare with the singleton.
            left = tree(start + 5, 4, depth + 2)
            right = tree(start + 9, 4, depth + 2)
            weight, borrowed = losers.pop()
            require(weight == 8 and borrowed == 42, (weight, borrowed))
            eight = branch(left, right, depth + 1)
            _, single = compare(start, borrowed)
            four = tree(start + 1, 4, depth + 2)
            five = branch((single, 1), four, depth + 1)
            return branch(five, eight, depth)
        k = {93: 32, 61: 29, 29: 13}.get(n, n // 2)
        return branch(
            tree(start, k, depth + 1), tree(start + k, n - k, depth + 1), depth
        )

    require(tree(0, 93, 0) == (92, 7), "maximum tree")
    require(sum(1 << w for w, _ in losers) == 32768, "runner-up budget")
    heapify(losers)
    while len(losers) > 1:
        wl, i = heappop(losers)
        wr, j = heappop(losers)
        _, k = compare(i, j)
        heappush(losers, (max(wl, wr) + 1, k))
    require(losers == [(15, 91)], "runner-up tree")
    return gates


def check(gates):
    # Independent of the tree and all path-cost recurrences.
    require(len(gates) == 183 and all(0 <= a < b < 93 for a, b in gates), "gates")
    hist = Counter()
    for x, y in permutations(range(93), 2):
        v = [0] * 93
        v[x], v[y] = 2, 1
        cost = 0
        for a, b in gates:
            if v[a] or v[b]:
                cost += 1
                if v[a] > v[b]:
                    v[a], v[b] = v[b], v[a]
        require(v[91:] == [1, 2], (x, y))
        hist[cost] += 1
    require(hist == {14: 176, 15: 8380}, hist)
    return hist


def solve(max_n):
    gates = witness()
    print("93-wire ordered-pair histogram", dict(check(gates)))
    require(min(vv(93).values()) == 32832, "F(93)")
    # P(2,n) is nondecreasing. Only test the first n with a new upper bound.
    p = {2: 1}
    for n in range(3, max_n + 1):
        upper = lg(min(vv(n).values()))
        p[n] = min(upper, 15) if n == 93 else upper
        require(p[n] >= p[n - 1], n)
        if p[n] == p[n - 1]:
            continue
        limit = p[n] - 1
        costs = lower(n, limit)
        print(
            f"n={n:3}  exclude {limit:2}  capacity={1 << limit:6}  minima={costs}",
            flush=True,
        )
        require(all(c is None or c > 1 << limit for c in costs), n)
    # Tomar, Table 19, or equivalently start at 19 and 20.
    bounds = {19: 76, 20: 81}
    for n in range(21, max_n + 1):
        bounds[n] = max(bounds[n - 1] + lg(n), bounds[n - 2] + p[n])
    for n in range(21, max_n + 1, 12):
        print(
            f"S({n}..{min(n + 11, max_n)}) >=",
            *[bounds[i] for i in range(n, min(n + 12, max_n + 1))],
        )
    return gates


if __name__ == "__main__":
    gates = solve(512)
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        Path(sys.argv[2]).write_text(
            json.dumps(dict(n=93, outputs=[91, 92], size=len(gates), nw=gates)) + "\n"
        )
