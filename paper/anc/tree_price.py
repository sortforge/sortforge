"""Exact certificate for the pending-tree argument in pinned_price.tex.

Run python3 tree_price.py. Add --audit for an unpruned polygon check.
No external data or packages are used.
"""
from bisect import bisect_right
from functools import lru_cache

from butterfly_price import certificate, require


Q = 1000                     # seed alphabet
U = 10**10                   # accounting units per bit of potential
V = 138 * U // 100 + 1       # deliberately strict
PHI = (500, 628, 741, 832, 901, 945, 970, 990, 995)


def phi(z):
    return PHI[z] if z >= 0 else Q - PHI[-z]


def dual(t):
    d, e = t
    return tuple(-x for x in d), tuple((b, a) for a, b in e)


def key(t):
    """Canonical code of a directed tree, allowing simultaneous reversal."""
    def root(t, i, parent):
        d, e = t
        out = [(1, root(t, b, i)) for a, b in e if a == i and b != parent]
        inc = [(-1, root(t, a, i)) for a, b in e if b == i and a != parent]
        return d[i], tuple(sorted(out + inc))
    return min(root(r, i, -1) for r in (t, dual(t)) for i in range(len(t[0])))


def closure(t):
    d, e = t
    s = set(e)
    for k in range(len(d)):
        s.update([(i, j) for i, l in s if l == k for m, j in s if m == k])
    require(all(i != j for i, j in s))
    return s


def join(t, r):
    d, e = t
    return d + r[0], e + tuple((a+len(d), b+len(d)) for a, b in r[1])


def compare(t, i, j):
    d, e = t
    z = list(d)
    z[i] -= 1
    z[j] += 1
    return tuple(z), e + ((i, j),)


def certify(D, x, y, Y, loss):
    # h(x_i/D) = y_i * scale / denom.
    scale = 10**13
    denom = Y * (scale + loss)
    require(y[1] * scale * D <= 64 * x[1] * denom)
    require(all(0 <= z < Q for z in PHI) and PHI[0]*2 == Q)
    grid = [Q*a for a in x]
    top = D*Q

    def h(t):
        """Floor U*h(t/(DQ))."""
        require(0 <= t <= top)
        if t == top:
            return 0
        i = bisect_right(grid, t)-1
        w = grid[i+1]-grid[i]
        return ((y[i]*w + (y[i+1]-y[i])*(t-grid[i])) * (U*scale)) // (w*denom)

    unit = U//Q
    require(unit*Q == U)
    price = [h(i*D) for i in range(Q+1)]

    @lru_cache(None)
    def merged(z, n):
        return max(range(Q+1), key=lambda a: n*price[a] + z*a*unit)

    def score(t):
        d, e = t
        p = list(map(phi, d))
        # A proposed payment needs only a feasible ordered assignment.
        groups = None
        while True:
            for i, j in e:
                if p[i] > p[j]:
                    if groups is None:
                        groups = [{k} for k in range(len(d))]
                    g = groups[i] | groups[j]
                    a = merged(sum(d[k] for k in g), len(g))
                    for k in g:
                        groups[k], p[k] = g, a
                    break
            else:
                return sum(price[a]+v*a*unit-V for a, v in zip(p, d))

    trees = [((0,), ())]
    seen = {key(trees[0])}
    contacts = 0
    for a, t in enumerate(trees):  # List iteration includes newly appended trees.
        n = len(t[0])
        reach = closure(t)
        d, edges = t
        require(len(edges) == n-1 and n <= 17, "pending width", a)
        require(all(d[i] == sum((v == i) - (u == i) for u, v in edges)
                    for i in range(n)), "degree", a)
        # Internal contacts. Comparable pairs need only deterministic routing.
        for i in range(n):
            for j in range(i):
                if (i, j) in reach or (j, i) in reach:
                    continue
                contacts += 1
                require(max(score(compare(t, i, j)), score(compare(t, j, i))) >= 0,
                        "internal", a, i, j)
        # Entire Cartesian product, including two distinct copies of t.
        for r0 in trees[:a+1]:
            for r in (r0, dual(r0)):
                m = join(t, r)
                for i in range(n):
                    for j in range(n, len(m[0])):
                        contacts += 1
                        left = compare(m, i, j)
                        u = score(left)
                        if u >= 0:
                            continue
                        right = compare(m, j, i)
                        v = score(right)
                        if v >= 0 or key(left) in seen or key(right) in seen:
                            continue
                        def rank(z, gain):
                            d, e = z
                            return gain, min(d[b]-d[a] for a, b in e)
                        new = left if rank(left, u) >= rank(right, v) else right
                        seen.add(key(new))
                        trees.append(new)
                        require(len(trees) <= 500, "state budget", a)
    print("trees", len(trees), "max width", max(len(t[0]) for t in trees),
          "nontrivial internal and external contacts", contacts, flush=True)

    def kernels(t, i):
        d, e = t
        s = closure(t)
        z = d[i]
        lo, hi = [(322, 678), (392, 745), (464, 807), (535, 855), (616, 907)][abs(z)]
        if z < 0:
            lo, hi = Q-hi, Q-lo
        def clamp(u):
            return [u if j == i else min(phi(v), u) if (j, i) in s else
                    max(phi(v), u) if (i, j) in s else phi(v) for j, v in enumerate(d)]
        yield clamp(lo), clamp(hi)
        for shrink in (0, 20, 40, 60):
            l, r = lo+shrink, hi-shrink
            for strength in (2, 1, 0):
                a, b = clamp(l), clamp(r)
                for j, v in enumerate(d):
                    if (i, j) in s:
                        a[j] = max(l, a[j] - strength*(b[j]-phi(v))//2)
                    if (j, i) in s:
                        b[j] = min(r, b[j] + strength*(phi(v)-a[j])//2)
                if all(w[u] <= w[v] for u, v in e for w in (a, b)):
                    yield a, b

    # For p=x_k/D the output terms have arguments t/(DQ).
    # Cache shared affine terms. The subtracted h(p) is rounded up.
    @lru_cache(None)
    def curve(a, b):
        return [h(a*(D-p)+b*p) for p in x]

    def pool(t, i, a, b):
        d, e = t
        require(len(d) == len(a) == len(b))
        require(all(0 <= l <= r <= Q for l, r in zip(a, b)))
        require(all(z[u] <= z[v] for u, v in e for z in (a, b)))
        terms = [curve(l, r) for j, (l, r) in enumerate(zip(a, b)) if j != i]
        terms.extend((curve(0, b[i]), curve(a[i], Q)))
        c0 = sum(k*l for k, l in zip(d, a)) + a[i]
        c1 = sum(k*r for k, r in zip(d, b)) + Q - b[i]
        return min(sum(col) + unit*(c0*(D-p)+c1*p)//D - (U*scale*v+denom-1)//denom
                   for col, p, v in zip(zip(*terms), x, y)) - len(d)*V

    failures = []
    checked = 0
    witness = []
    for k, t in enumerate(trees):
        rows = []
        for i in range(len(t[0])):
            for a, b in kernels(t, i):
                if pool(t, i, a, b) >= 0:
                    rows.append((a, b))
                    checked += 1
                    break
            else:
                failures.append((k, i, t))
        witness.append((t[1], rows))
    require(not failures, "pool", len(failures), failures[:3])
    require((len(trees), contacts, checked) == (96, 974350, 980))
    print(checked, "pool kernels verified at", V, "/", U)
    return witness


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--export", help="write the trees and pool thresholds for independent replay")
    args = parser.parse_args()
    def run(*polygon):
        witness = certify(*polygon)
        if args.export:
            import json
            with open(args.export, "w", encoding="utf-8") as out:
                json.dump(witness, out, separators=(",", ":"))
                out.write("\n")
    certificate(7, 30, 110, verbose=True, audit=args.audit, check_polygon=run)
