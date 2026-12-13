"""Integer certificate for guard_price.tex. Run with Python 3.10+."""
from bisect import bisect_right
from fractions import Fraction


def require(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def polygon():
    # This iteration just generates the proposed polygon. Only its explicit
    # properties checked below and in verify() are used.
    D, Z = 2**23, 2**90
    x = [0]
    for k in range(16, 1, -1):
        a = D >> k
        x.extend(range(a, 2*a, a >> max(5, 7-(k-2)//4)))
    x.append(D//2)
    m = len(x)-1
    x.extend(D-t for t in x[-2::-1])
    require(len(x) == 1987 and x[0] == 0 and x[-1] == D)
    require(all(i < j and D % (j-i) == 0 for i, j in zip(x, x[1:])))
    grid = [p*D for p in x]
    y = [0]*len(x)

    def at(t):
        i = min(len(x)-2, bisect_right(grid, t)-1)
        return y[i] + (y[i+1]-y[i])*(t-grid[i])//(grid[i+1]-grid[i])

    for _ in range(110):
        left = [Z*p*(D-p)//(D*D) + (at(p*p)+at(2*p*D-p*p))//2
                for p in x[:m+1]]
        y = left + left[-2::-1]

    # Scale the heights by 100000/100001. Multiplication by D^2 makes
    # interpolation on the product grid exact.
    Y = Z*D**2*100001
    y = [t*D**2*100000 for t in y]
    require(y[0] == y[-1] == 0 and y == y[::-1])
    require(all(x[i]+x[-1-i] == D for i in range(len(x))))
    require(all((y[i]-y[i-1])*(x[i+1]-x[i]) >= (y[i+1]-y[i])*(x[i]-x[i-1])
                for i in range(1, len(x)-1)))
    for i, p in enumerate(x[:m+1]):
        for j in range(i, len(x)-i):
            r = x[j]
            require(y[i]+y[j] <= at(p*r)+at(D*(p+r)-p*r)
                    + (Y//D**2)*(D*(p+r)-2*p*r), "pool", i, j)
    return D, x, y, Y


def verify(D, x, y, Y):
    # A lookup index t stands for probability t/N. Using a common
    # denominator W makes interpolation and the gate checks exact.
    N = 2000*D
    W = 10**7 * 2000 * Y
    require(W % N == 0 and D % 8 == 0)
    step = W//N
    knots = [2000*p for p in x]
    heights = [10**7 * 2000 * v for v in y]
    slopes = []
    for i in range(len(x)-1):
        s, r = divmod(heights[i+1]-heights[i], knots[i+1]-knots[i])
        require(r == 0)
        slopes.append(s)
    require(slopes[0] <= 64*step)

    def h(t):
        require(0 <= t <= N)
        i = min(len(slopes)-1, bisect_right(knots, t)-1)
        return heights[i]+(t-knots[i])*slopes[i]

    half, q, e = N//2, N//4, 3*N//8
    require(half*2 == q*4 == N and 8*e == 3*N and half in knots)
    guard = 1882*W//1000
    fresh = 138521*W//100000
    require(guard*1000 == 1882*W and fresh*100000 == 138521*W)

    def check(label, payment, need):
        print(label, "surplus in 10^-12", (payment-need)*10**12//W)
        require(payment >= need, label, Fraction(payment-need, W))

    # All biases are expressed as probabilities of one. H is the
    # deferred high member of an ordered pair, L its reflected version.
    check("pair + fresh", 3*W//4 + h(q)+2*h(e), 3*fresh)
    check("pair + pair opposite", 5*W//4 + 2*h(q)+2*h(e), 4*fresh)
    check("pair + pair same", h(q)+h(half)-W//2+2*guard, 4*fresh)
    check("H + fresh", 9*W//8 + h(q)+h(e), guard+fresh)
    check("H + pair low", 13*W//8 + 2*h(q)+h(e), guard+2*fresh)
    check("H + pair high", W//2 + h(q)+h(half), 2*fresh)
    check("H + H", 3*W//2 + h(q)+h(half), 2*guard)
    check("H + L", 2*W + 2*h(q), 2*guard)

    fmin = pmin = gmin = 10*W
    for p in knots:
        def part(t, k):
            z, r = divmod(t*k, 1000)
            require(r == 0)
            return z

        # Fresh and pool. The min and max have biases w, v.
        w, v = part(p, 678), p+part(N-p, 322)
        fmin = min(fmin, (v-w)*step+h(w)+h(v)-h(p))
        # Pair low and pool, spare high marginal 5/8.
        w, v = part(p, 608), p+part(N-p, 255)
        pmin = min(pmin, (N-e+p-2*w)*step+h(e)+h(w)+h(v)-h(p))
        # Guarded high and pool. Check both endpoints of the
        # association interval for Pr[guard = pool = 1].
        for r in (p//2, min(p, half)):
            require(p % 2 == 0)
            w = r+part(p-r, 415)
            v = p+half-r+part(half-p+r, 135)
            gmin = min(gmin, (2*v-p)*step+h(w)+h(v)-h(p))
    check("fresh + pool", fmin, fresh)
    check("pair + pool", pmin, 2*fresh)
    check("H + pool", gmin, guard)


if __name__ == "__main__":
    verify(*polygon())
