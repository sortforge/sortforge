"""Exact diagnostics for covariance_geometry.tex, Python 3.10+ standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import comb, factorial


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def gate(x, i, j):
    """Bit i gets the larger value."""
    return x ^ ((1 << i) | (1 << j)) if (x >> j & 1) and not (x >> i & 1) else x


def sort_group(x, g):
    for k in range(1, len(g)):
        for j in range(k, 0, -1):
            x = gate(x, g[j-1], g[j])
    return x


def tester(n, s, x):
    left = [i for i in range(n) if s >> i & 1]
    right = [i for i in range(n) if not (s >> i & 1)]
    x = sort_group(sort_group(x, left), right)
    lo, hi = left[-1], right[0]
    rest = left[:-1]+right[1:]
    x = sort_group(x, rest)
    a, b = rest[:len(left)-1]+[hi], [lo]+rest[len(left)-1:]
    x = sort_group(sort_group(x, a), b)
    return sum((x >> j & 1) << i for i, j in enumerate(a+b))


@lru_cache(None)
def integral(n, k):
    # Integral of t^(k-1) (1-t)^(2n-k-1). The constant terms cancel.
    if k in (0, 2*n):
        return Q(0)
    return Q(factorial(k-1)*factorial(2*n-k-1), factorial(2*n-1))


def beta(n, j):
    return comb(n, j)**2*integral(n, 2*j)


def stats(n, table, full=True):
    # Direct integration over two independent copies using the Gram
    # representation Cov(Y) = E[(Y-Y')(Y-Y')^T]/2.
    count = [comb(n, k) for k in range(n+1)]
    one = [[0]*(n+1) for _ in range(n)]
    both = [[[0]*(n+1) for _ in range(n)] for _ in range(n)]
    for x, y in enumerate(table):
        k = x.bit_count()
        check(y.bit_count() == k)
        hit = [i for i in range(n) if y >> i & 1]
        for i in hit:
            one[i][k] += 1
            for j in hit if full else [i]:
                both[i][j][k] += 1

    def entry(i, j):
        totals = [0]*(2*n+1)
        for s in range(n+1):
            for t in range(n+1):
                totals[s+t] += both[i][j][s]*count[t]-one[i][s]*one[j][t]
        check(totals[0] == totals[-1] == 0)
        return sum(v*integral(n, k) for k, v in enumerate(totals))
    if not full:
        return sum(entry(i, i) for i in range(n))
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def mv(A, b):
    return [sum(x*y for x, y in zip(row, b)) for row in A]


def det(A):
    B = [row[:] for row in A]
    d = Q(1)
    for i, row in enumerate(B):
        check(row[i] > 0, "positive pivot", i)
        d *= row[i]
        for other in B[i+1:]:
            t = other[i]/row[i]
            for k in range(i, len(B)):
                other[k] -= t*row[k]
    return d


@lru_cache(None)
def endpoint(n):
    return stats(n, [(1 << x.bit_count())-1 for x in range(1 << n)])


def trace(M):
    return sum(row[i] for i, row in enumerate(M))


def spectrum(n):
    A = endpoint(n)
    rho = expected = Q(1)
    basis = []
    for l in range(n):
        b = [Q(i**l) for i in range(n)]
        for a in basis:
            t = sum(x*y for x, y in zip(a, b))/sum(x*x for x in a)
            b = [y-t*x for x, y in zip(a, b)]
        basis.append(b)
        rho *= Q(n-l, n+l)
        lam = Q(n, l*(l+1))*(1-rho) if l else Q(1)
        check(mv(A, b) == [lam*x for x in b], "eigenvector", n, l)
        expected *= lam
    check(det(A) == expected, n)


def check_fourier(n, table):
    # Check the whole Laplacian at a noncentral bias using unnormalized
    # characters prod (X_j-p). Their squared norms are v^|S|.
    p = Q(2, 5)
    v = p*(1-p)
    weights = [p**k*(1-p)**(n-k) for k in range(n+1)]
    hit = [[(y >> i) & 1 for y in table] for i in range(n)]
    def mean(bits):
        return sum(weights[x.bit_count()]*b for x, b in enumerate(bits))
    means = list(map(mean, hit))
    lap = [[(means[i]*means[j]-mean([a*b for a,b in zip(hit[i],hit[j])]))/v
            for j in range(n)] for i in range(n)]
    for i, row in enumerate(lap):
        row[i] -= sum(row)
    rhs = [[Q(0)]*n for _ in range(n)]
    for s in range(1,1 << n):
        d = s.bit_count()
        if d < 2:
            continue
        char = [(1-p)**k*(-p)**(d-k) for k in range(d+1)]
        m = [mean([a*char[(s & x).bit_count()] for x, a in enumerate(bits)]) for bits in hit]
        for i in range(n):
            for j in range(n):
                rhs[i][j] += (d-1)*m[i]*m[j]/v**(d+1)
    check(lap == rhs, "Fourier decomposition")


def audit_cut(n, table, classes):
    check_fourier(n, table)
    M = stats(n, table)
    check(all(sum(row) == 1 for row in M))
    for i in range(n):
        reached = {i}
        for _ in range(n):
            reached |= {b for a in reached for b in range(n) if M[a][b]}
        check(reached == {j for j in range(n) if classes[i] == classes[j]})

    # Independent chain computation of the two terms in the rank law.
    L = endpoint(n)
    D = [[Q(0)]*n for _ in range(n)]
    R = [[0]*n for _ in range(n)]
    for perm in permutations(range(n)):
        x = 0
        rank = [None]*n
        for k, j in enumerate(perm):
            old = table[x]
            x |= 1 << j
            i = (table[x]^old).bit_length()-1
            R[i][k] += 1
            rank[i] = k
        for i in range(n):
            for j in range(n):
                D[i][j] += L[rank[i]][rank[j]]
    for i in range(n):
        for j in range(n):
            # Conditional covariance given the count, and then the
            # positive rank dispersion term of the theorem.
            raw = sum(Q(n, k*(n-k)) *
                      (sum(1 for y in table if y.bit_count() == k and y >> i & 1 and y >> j & 1)
                       / Q(comb(n, k)) - Q(sum(R[i][:k])*sum(R[j][:k]), factorial(n)**2))
                      for k in range(1, n))
            mixed = sum(R[i][a]*R[j][b]*L[a][b] for a in range(n) for b in range(n))
            check(M[i][j] == raw + mixed/factorial(n)**2, "rank law")
    dispersion = [[M[i][j]-D[i][j]/factorial(n) for j in range(n)] for i in range(n)]
    for i in range(n):
        check(dispersion[i][i] >= 0 and sum(dispersion[i]) == 0)
    check(det(M) >= det(L) and trace(M) >= trace(L))
    check(sum(D[i][i] for i in range(n)) == factorial(n)*trace(L))


def experiments(n):
    table = list(range(1 << n))
    classes = list(range(n))
    gates = [(i, i+1) for i in range(0,n-1,2)] + [(0, n-1), (0, 1)]
    for i, j in gates:
        table = [gate(x, i, j) for x in table]
        classes = [classes[i] if c == classes[j] else c for c in classes]
        audit_cut(n, table, classes)
    for s in range(1, (1 << n)-1):
        j = s.bit_count()
        target = [(1 << x.bit_count())-1 for x in range(1 << n)]
        target[s] ^= 3 << (j-1)
        test = [tester(n, s, x) for x in range(1 << n)]
        check(test == target, "exception", n, s)
        c = comb(n, j)
        gap = stats(n, test, False)-trace(endpoint(n))
        check(gap == 2*beta(n, j)*Q(c-1, c*c))
        m = n//2
        cm = comb(n, m)
        check(gap >= 2*beta(n, m)*Q(cm-1, cm*cm))

        def probe(k, inputs):
            out = [tester(k, s, y) for y in inputs]
            return (stats(k, out, False)-trace(endpoint(k)))/(2*beta(k, j))
        d = probe(n, table)
        e = probe(n+1, table+[x+(1 << n) for x in table])
        a = Q(n+1-j, n+1)
        check((e-a*a*d)/(a*(1-a)) == Q(table.count(s), c), "probe", n, s)


if __name__ == "__main__":
    for n in range(1, 13):
        spectrum(n)
    for n in range(2, 7):
        experiments(n)
    print("Exact spectra through 12 and cut, gap and reconstruction checks through 6 passed.")
