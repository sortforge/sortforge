"""Verify tree closure independently of the search in tree_price.py.

python3 tree_price.py --export /tmp/trees.json
python3 replay_tree.py /tmp/trees.json

Only the polygon certificate is shared. The witness contains undirected
tree shapes with arrow directions and the proposed pool seed thresholds.
"""
import json
import sys
from bisect import bisect_left
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement

from butterfly_price import certificate, require


def replay(witness, D, x, y, Y, loss):
    # All payments use one common denominator. Even the intermediate
    # affine interpolations below are exact integers in these units.
    q = 1000
    scale = 10**13
    den = q * Y * (scale + loss) * 10**10
    require(den % (q*D) == den % 10**10 == 0)
    target = (den // 10**10) * 13800000001
    tick = den // q
    knot = [q*p for p in x]
    height = [q*v*scale*10**10 for v in y]
    slope = []
    for j in range(len(x)-1):
        s, rem = divmod(height[j+1]-height[j], knot[j+1]-knot[j])
        require(rem == 0)
        slope.append(s)

    def value(t):
        if t == 0:
            return height[0]
        i = bisect_left(knot, t)
        return height[i] - (knot[i]-t)*slope[i-1]

    @lru_cache(None)
    def line(a, b):
        return [value(a*(D-p) + b*p) for p in x]

    def pool(edges, i, a, b):
        n = len(edges)+1
        require(len(a) == len(b) == n)
        require(all(type(l) is type(r) is int and 0 <= l <= r <= q
                    for l, r in zip(a, b)))
        for w in (a, b):
            require(all(w[u] <= w[v] for u, v in edges))
        # Sum the number of disagreeing seed outcomes edge by edge.
        c0 = sum(a[v]-a[u] for u, v in edges) + a[i]
        c1 = sum(b[v]-b[u] for u, v in edges) + q-b[i]
        lo, hi = a[:], b[:]
        lo.append(0)
        hi.append(b[i])
        hi[i] = q
        terms = [line(l, r) for l, r in zip(lo, hi)]
        return min(sum(col) - v + ((D-p)*c0 + p*c1)*(tick//D)
                   for p, v, col in zip(x, height, zip(*terms))) - n*target

    unary = [value(z*D)-target for z in range(q+1)]
    shifts = [z*tick for z in range(q+1)]

    @lru_cache(None)
    def dp(root):
        """Optimal surplus conditional on each of the 1001 root thresholds.

        A child contributes its subtree score plus its absolute difference
        from the root, subject to the given arrow. Prefix/suffix maxima
        implement this optimization. Marks add a signed linear term.
        """
        mark, children = root
        out = [u+mark*z for u, z in zip(unary, shifts)]
        for sign, child in children:
            sub = dp(child)
            if sign == 1:  # root <= child
                tmp = [u+z for u, z in zip(sub, shifts)]
                best = list(accumulate(reversed(tmp), max))
                out = [u+w-z for u, w, z in zip(out, reversed(best), shifts)]
            else:
                tmp = [u-z for u, z in zip(sub, shifts)]
                best = accumulate(tmp, max)
                out = [u+w+z for u, w, z in zip(out, best, shifts)]
        return out

    # A pending join is legal exactly when the two rooted halves appear
    # on the opposite sides of a directed edge of some listed tree.
    cuts = set()
    ports = {}
    widths = {}
    inside = outside = den
    internal = pools = 0
    spare = None
    require(any(not edges for edges, rows in witness))
    for edges, rows in witness:
        n = len(edges)+1
        require(n <= 17 and len(rows) == n)
        adj = [[] for _ in range(n)]
        for u, v in edges:
            require(0 <= u < n and 0 <= v < n and u != v)
            adj[u].append((1, v))
            adj[v].append((-1, u))
        reached = {0}
        for _ in range(n):
            reached |= {v for u in reached for _, v in adj[u]}
        require(len(reached) == n)  # connected with n-1 edges
        for i, (a, b) in enumerate(rows):
            diff = pool(edges, i, a, b)
            require(diff >= 0, "pool", edges, i)
            spare = diff//n if spare is None else min(spare, diff//n)
            pools += 1

        def encode(i, parent=-1, direction=1, plus=-1, minus=-1):
            kids = [(s*direction, encode(j, i, direction, plus, minus))
                    for s, j in adj[i] if j != parent]
            return (i == plus)-(i == minus), tuple(sorted(kids))

        for direction in (1, -1):
            for u, v in edges:
                left, right = encode(u, v, direction), encode(v, u, direction)
                cuts.add((left, right) if direction == 1 else (right, left))
            for i in range(n):
                root = encode(i, direction=direction)
                if root not in ports:
                    widths[root] = n
                    ports[root] = tuple(max(u+s*z for u, z in zip(dp(root), shifts))
                                        for s in (-1, 1))

        def comparable(i, j):
            todo = [(i, 0)]
            while todo:
                u, sense = todo.pop()
                if u == j:
                    return True
                todo.extend((v, s) for s, v in adj[u] if sense in (0, s))
            return False

        for i in range(n):
            for j in range(i):
                if not comparable(i, j):
                    internal += 1
                    best = max(max(dp(encode(0, plus=u, minus=v)))
                               for u, v in ((i, j), (j, i)))
                    require(best >= 0, "internal", edges, i, j)
                    inside = min(inside, best//n)
        dp.cache_clear()

    # For nested thresholds the last contact pays |a-b|. Maximizing
    # either signed difference is sufficient, without first fixing a route.
    paid = deferred = 0
    for a, b in combinations_with_replacement(ports, 2):
        la, ha = ports[a]
        lb, hb = ports[b]
        best = max(la+hb, lb+ha)
        if best >= 0:
            outside = min(outside, best//(widths[a]+widths[b]))
            paid += 1
        else:
            require((a, b) in cuts or (b, a) in cuts, "missing cut", a, b)
            deferred += 1
    print("pool checks", pools, "minimum extra per input in 10^-12", spare*10**12//den)
    print("internal", internal, "distinct rooted types", len(ports),
          "paid pairs", paid, "deferred pairs", deferred)
    floor = (target + min(spare, inside, outside))*10**12//den
    require(floor >= 1380002128930, "minimum payment", floor)
    print("minimum payment per input in 10^-12", floor)


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as source:
        data = json.load(source)
    certificate(7, 30, 110, check_polygon=lambda *args: replay(data, *args))
