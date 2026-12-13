"""Exact certificate for subtree_budget.tex. Run with python3 -O.

With no argument print JSON. With one argument verify that JSON file.
No optimization software or external data are used.
"""

import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Densities are integers divided by S. Log endpoints are divided by U.
S = 1 << 56
U = 1 << 72
M = 1000000
RHO = Q(587, 625)


def log_unit(n, d):
    """Bounds for U log(n/d) on [1,2], with outward rounding."""
    require(d <= n <= 2*d and d > 0, "log range")
    # 2 atanh(y), y <= 1/3. Keep the powers as scaled intervals.
    a, b = n-d, n+d
    lo, hi = U*a//b, -(-U*a//b)
    aa, bb = a*a, b*b
    low = high = 0
    for j in range(1, 50, 2):
        low += (2*lo)//j
        high -= (-2*hi)//j
        lo, hi = lo*aa//bb, -(-hi*aa//bb)
    # tail <= (2/(51*(1-1/9))) y^51 <= y^51
    return low, high+hi


LN2 = log_unit(2, 1)


@lru_cache(maxsize=100000)
def neglog(x):
    """Bounds for -U log(x/S)."""
    require(0 < x <= S, "log domain")
    k = S.bit_length() - x.bit_length()
    a, b = log_unit(x << k, S)
    return k*LN2[0]-b, k*LN2[1]-a


def entropy_lower(x):
    return x*neglog(x)[0] + (S-x)*neglog(S-x)[0]


def tangent(x, center):
    # Upper bound on S U h(x/S), h(t) = -t ln(t).
    return x*(neglog(center)[1]-U) + center*U


def entropy_upper(x, center):
    return tangent(x, center) + tangent(S-x, S-center)


def weights_ok(a, b):
    # a,b in millionths. Clear all denominators.
    x, y = (M+a)**9, (M+b)**9
    return (M**9*(x+y)*RHO.denominator**10
            <= 2*RHO.numerator**10*x*y)


def make_weights():
    # Lower convex hull of a convenient finite sample. Its optimality
    # has no role in the certificate. Every selected pair is valid.
    hull = []
    for a in range(0, 350001, 250):
        lo, hi = -1, 350000
        while hi-lo > 1:
            b = (hi+lo)//2
            if weights_ok(a, b):
                hi = b
            else:
                lo = b
        b = hi
        require(weights_ok(a, b), "dual inequality")
        while len(hull) >= 2:
            (x, y), (v, w) = hull[-2:]
            if (v-x)*(b-w) > (w-y)*(a-v):
                break
            hull.pop()
        hull.append((a, b))
    return hull


def choose(hull, left, right):
    i, j = 0, len(hull)-1
    while i < j:
        k = (i+j)//2
        a, b = hull[k]
        c, d = hull[k+1]
        if (c-a)*left + (d-b)*right >= 0:
            j = k
        else:
            i = k+1
    return hull[i]


def capacity(x):
    # Proxy 5*S^2*U*(G+lambda*H), only used to pick a tangent.
    return 12*S*entropy_lower(x) + 10*x*(S-x)*U


def square(x, center):
    return center*(2*x-center)


def margin(p, d, pc, dc, a, b):
    # Lower bound for 5*M*S^2*U times L-a*A-b*B (a,b in millionths).
    l, r = p-d, p+d
    lc, rc = pc-dc, pc+dc
    joint = tangent(l, lc)+tangent(S-r, S-rc)+2*tangent(d, dc)
    ent = (24*M*entropy_lower(p) - 7*M*joint
           - (5*M+12*a)*entropy_upper(l, lc)
           - (5*M+12*b)*entropy_upper(r, rc))
    poly = (20*M*square(d, dc) + 10*a*(square(l, lc)-S*l)
            + 10*b*(square(r, rc)-S*r))
    return ent*S + poly*U


def continuum():
    hull = make_weights()
    used = set()
    counts = Counter()
    smallest = None
    tight = None

    def cover(p0, p1, z0, z1, depth):
        nonlocal smallest, tight
        pc, zc = (p0+p1)//2, (z0+z1)//2
        dc = pc*zc//S
        require(pc*zc == S*dc, "midpoint grid")
        a, b = choose(hull, capacity(pc-dc), capacity(pc+dc))
        slack = None
        for p, z in product((p0, p1), (z0, z1)):
            d, rem = divmod(p*z, S)
            require(rem == 0, "vertex grid")
            delta = margin(p, d, pc, dc, a, b)
            if delta <= 0:
                require(depth < 17, ("unproved cell", p0, p1, z0, z1))
                for u, v in ((p0, pc), (pc, p1)):
                    for w, x in ((z0, zc), (zc, z1)):
                        cover(u, v, w, x, depth+1)
                return
            normalized = (delta*10**12)//(5*M*S*U*p)
            if slack is None or normalized < slack:
                slack = normalized
        if smallest is None or slack < smallest:
            smallest = slack
            tight = [p0, p1, z0, z1, a, b]
        counts[depth] += 1
        used.add((a, b))

    for i in range(2, 17):
        cover(S >> i, S >> (i-1), 0, S, 0)
    require(sum(Q(n, 4**j) for j, n in counts.items()) == 15, "area")
    require(smallest > 10**8 and counts == {1: 25, 2: 92, 3: 140,
                                          4: 148, 5: 214, 6: 104}, "cell table")
    return dict(cells=sum(counts.values()), depths=sorted(counts.items()),
                slopes=len(used), min_margin_per_p_trillionths=smallest,
                tight_cell_grid_and_weights=tight, grid=S, weight_scale=M)


def sparse():
    require(3*LN2[0] > 2*U and LN2[1] < U, "ln 2")
    require(sum(Q(1, factorial(i)) for i in range(5)) > Q(8, 3), "Euler")
    a, lam = Q(7, 20), Q(7, 5)
    require(1+(1+a)**-9 <= 2*RHO**10, "sparse tangent")
    # Expand the residual after putting e=1-z, t=2-e.
    left = 1+(1+lam)*a
    require(2*(1+lam)-2-2*lam == 0, "constant log term")
    log_slope = 1+lam-left
    linear_loss = 2*a-log_slope
    require((log_slope, left+lam, linear_loss) == (Q(14, 25), Q(81, 25),
                                                   Q(7, 50)), "sparse expansion")
    # e = 1-z. Bound the coefficient of e and the constant separately.
    slope = Q(14, 25)*16*Q(2, 3)-2-Q(14, 5)-Q(7, 50)
    base = Q(4, 3)-Q(24, 5*2**16)-Q(81, 25)*Q(3, 8)
    require(min(slope, base) > 0, "sparse bound")
    return dict(slope=str(slope), constant=str(base))


def size_check():
    R = 1 << 208
    D = (553*(R+32)+49)//50
    require(RHO**553 * 2**50 < 1 and 50*D >= 553*(R+32), "depth")
    require(R+18 <= D+4*R < 16*R and D < 12*R, "width")
    require(4*R >= R+14 and (68*R).bit_length() <= 2*R, "union")
    # 4*2^(-R-32) + 32*2^(-9R/5) <= 2^(-R-18).
    require(Q(4, 2**32) < Q(1, 2**19) and 4*R >= 5*24, "rounding")
    require(1+Q(1, 2)+Q(7, 5)*Q(3, 2) < 4, "root")
    require(Q(7, 5)*Q(1, 1-RHO) < 32, "summed excess")
    require(Q(D, 2*R) < Q(5531, 1000) < Q(31, 5), "cover price")
    return dict(R=R, levels=D, log2_width=D+4*R, log2_leaf=4*R,
                gates_per_wire=str(Q(D, 2)), contraction=str(RHO))


def lift(R, D):
    # Numerical specialization of the two prior theorems used here.
    h = (1 << 64)+128
    b0 = 1 << 64
    cutoff = 8*b0*(h+1)
    gamma = 1-Q(U, 2*LN2[0])
    p = (h+3*2**17)/(2*gamma)+6*65*(1+2**19)
    step = 132+Q(2+264*((b0+6)//4), 2**32)+(1+Q(8, 2**32))*p
    price = Q(179435, 100000)
    require(step/b0 < Q(179434975, 10**8) and step < 2*b0, "family step")
    require(step*(R+1)/b0+2**15*cutoff+4*2**108*step < price*R, "family")
    J, g, b = 1 << 20, 1 << 32, R-80
    require(J >= 8 and 2**210 >= b+10 and 420*J <= g//2, "reserve")
    require(2*12*8*g <= J*J and Q(420*J, g)+Q(2, 64*J) < 1, "gather")
    require(Q(2, 3*128) > Q(1, 2**34)+Q(9, 2**20) and 420 < 2**9,
            "gather probability")
    require(b+60-R-14 == -34 and b+60-R-18 == -38, "tile cover")
    require(Q(1, 128)+Q(2, 2**38) < Q(1, 64), "promotion")
    require(b+66 <= R and Q(1, 2**33) <= Q(8, 64), "family hypothesis")
    require(Q(1, 64)+Q(1, 2**37) < Q(1, 32), "local error")
    t = (b+9)//4
    require(4*(t-1) < b+6 <= 4*t, "sweeps")
    c = ((1+Q(9, J))*Q(D, 2)+(1+Q(8, J))*price*R+420+Q(2+264*t, J))/b
    require(c < Q(7324475, 10**6) < 8, "sorting coefficient")
    return dict(coefficient=str(c), upper_millionths=-(-10**6*c//1))


def exp_entropy(n, k):
    return Q(n**n, k**k * (n-k)**(n-k))


def transition(n, k, a):
    # exp(n I) and number of words with a double-one pairs.
    half, b, c = n//2, k-2*a, n//2-k+a
    ways = comb(half, a)*comb(half-a, b)*2**b
    exp_joint = Q(half**half * 2**b, a**a*b**b*c**c)
    cost = exp_entropy(n, k)/exp_joint
    require(cost >= 1 and ways*cost <= (n+1)*comb(n, k), "type law")
    return cost, ways


def stress():
    # Exhaust binary words before pairing, including both polarities.
    words = 0
    for n in range(2, 17, 2):
        counts = Counter()
        for mask in range(1 << n):
            low = (mask & (mask >> 1) & ((1 << n)-1)//3).bit_count()
            high = ((mask | (mask >> 1)) & ((1 << n)-1)//3).bit_count()
            require(low+high == mask.bit_count(), "pairing")
            counts[low+high, low] += 1
            words += 1
        for (k, a), count in counts.items():
            require(transition(n, k, a)[1] == count, "type multiplicity")

    # For each weight and leaf impurity keep the least exp(n*C).
    # Zero slack here is a diagnostic only, never assumed in the proof.
    rows = []
    prev = [{min(k, 2-k): Q(1)} for k in range(3)]
    for n in (4, 8, 16, 32, 64, 128):
        states = []
        tried = rejected = 0
        for k in range(n+1):
            cap = exp_entropy(n, k)
            pool = {}
            for a in range(max(0, k-n//2), k//2+1):
                ratio, _ = transition(n, k, a)
                for i, x in prev[a].items():
                    for j, y in prev[k-a].items():
                        tried += 1
                        cost = ratio*x*y
                        if cost > cap:
                            rejected += 1
                        elif i+j not in pool or cost < pool[i+j]:
                            pool[i+j] = cost
            states.append(pool)
        require(states == states[::-1], "dual profiles")
        worst = max(max(s, default=0) for s in states)
        require(worst == n//2 if n <= 8 else worst < n//2, "flat profile")
        rows.append(dict(width=n, worst=worst, joins=tried, rejected=rejected))
        prev = states
    require([row["worst"] for row in rows] == [2, 4, 7, 13, 24, 44],
            "profile table")
    return dict(words=words, zero_slack=rows)


def report():
    size = size_check()
    return dict(size=size, transfer=lift(size["R"], size["levels"]),
                sparse=sparse(), continuum=continuum(), stress=stress())


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "usage: subtree_budget.py [certificate.json]")
    data = json.dumps(report(), indent=2, sort_keys=True) + "\n"
    if len(sys.argv) == 2:
        require(Path(sys.argv[1]).read_text() == data, "saved certificate differs")
        print("Verified subtree budget and sorting coefficient below 7.324475")
    else:
        sys.stdout.write(data)
