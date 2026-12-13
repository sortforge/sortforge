"""Exact checks for the EXCH-IMG note. Run python3 -O exch_sort.py."""
import json
from fractions import Fraction as F
from functools import cache
from pathlib import Path


def check(ok, what):
    if not ok:
        raise RuntimeError(what)


def ceil(x):
    return -(-x.numerator // x.denominator)


# Fixed-point enclosures for log2, by repeated squaring with downward
# rounding for the argument. Use a separate upper enclosure for the test.
@cache
def log_interval(x):
    check(x > 0, "positive log argument")
    n, d = x.numerator, x.denominator
    e = n.bit_length() - d.bit_length()
    if x < F(2) ** e:
        e -= 1
    x /= F(2) ** e
    scale = 1 << 224
    lo = int(x * scale)
    hi = ceil(x * scale)
    k = e
    for _ in range(70):
        lo = lo * lo // scale
        hi = (hi * hi + scale - 1) // scale
        k *= 2
        if lo >= 2 * scale:
            lo //= 2
            hi = (hi + 1) // 2
            k += 1
        else:
            check(hi < 2 * scale, "increase fixed-point precision")
    return F(k, 1 << 70), F(k + 1, 1 << 70)


def h(x, upper=False):
    check(0 <= x <= 1, "entropy domain")
    return sum(-p * log_interval(p)[not upper] for p in (x, 1-x) if p)


def loss(x, y):
    check(0 <= x <= y <= 1 and y > 0, "pair order")
    return h(x, True) - y * h(x/y)


def seam(t, rounds):
    check(0 < t <= (F(6,25) if rounds == 6 else F(1,5)) and rounds <= 10, "seam range")
    return rounds * loss(t, 1-t)


def path(rows):
    # Each row specifies a_i, b_i (after E) and c_i (after O).
    rows = [tuple(F(x, 100000) for x in r) for r in rows]
    n = len(rows)
    a, b, _ = rows[0]
    t = (a+b)/2
    v = 2*seam(t, n)
    last_a = last_c = t
    margin = F(10)
    for a, b, c in rows:
        check(0 < a <= c <= b < F(1, 2), "ordered outputs")
        check(a+b == last_a+last_c and a <= last_a <= b, "E preimage")
        v = 2*loss(a, b) + max(0, v-2*(b-a)*h((last_a-a)/(b-a)))
        margin = min(margin, 2*h(a)+2*h(b)-v)
        v = loss(c, 1-c) + max(0, v-(1-2*c)*h((b-c)/(1-2*c)))
        margin = min(margin, 2*h(a)+2*h(c)-v)
        last_a, last_c = a, c
    check(margin > F(1, 10), "path incorrectly pruned")
    return [n, str(last_a), int(1000*margin)]


def obstruction():
    a = F(1, 16)
    check(seam(a, 10) < a, "E steering")
    gap = h(a/2)-h(a, True)/2
    check(gap > F(319, 10000), "convexity gap")
    # D(t,1-t)/t increases, so the endpoint check controls t <= 1/10.
    check(seam(F(1, 10), 10) < F(1, 5), "seam recurrence")
    check(seam(F(3, 25), 6) < F(6, 25), "six rounds")
    data = [
        [(4919,27354,23266),(3428,24757,21910),(3087,22251,20250),
         (3016,20321,18789),(3002,18803,17525),(3000,17527,16377),
         (3000,16377,15262),(3000,15262,14101),(3000,14101,12790),
         (3000,12790,11154)],
        [(6736,30322,25633),(5025,27344,24155),(4610,24570,22313),
         (4520,22403,20609),(4503,20626,19020),(4500,19023,17410),
         (4500,17410,15579),(4500,15579,13152)],
        [(10008,34236,28895),(8098,30805,27219),(7621,27696,25011),
         (7519,25113,22684),(7502,22701,19982),(7500,19984,15991)]]
    return {"gap_lower_millionths": int(gap*10**6),
            "rounds_tail_margin_thousandths": [path(r) for r in data]}


def witness(mode, layers, depth, extra):
    costs = [1, 0]
    for _ in range(depth):
        left = [x for x in costs for _ in range(2)]
        right = left.copy()
        for layer in range(layers):
            for i in range(layer % 2, len(left)-1, 2):
                j = i+1
                a, b, c, d = left[i], right[i], left[j], right[j]
                if mode == "EO":
                    left[i] = right[i] = a+c
                    left[j] = right[j] = min(a, c)
                else:
                    left[i], right[i] = a+b, min(a,b)+c+d
                    left[j], right[j] = min(a,b,c+d), min(c,d)
                    if mode == "BF-free":
                        for k in (i, j):
                            left[k] = right[k] = max(left[k], right[k])
        costs = [max(a,b) for a,b in zip(left, right)]
    size = 1 << depth
    j = size-layers-extra
    check(0 <= j < size and 0 < 5*extra <= size, "witness location")
    check(costs[j] > 0, "positive witness cost")
    factor = max(F(size*costs[j], extra), size)
    r = int(factor).bit_length()
    check(2**r > factor and r > depth and j+layers == size-extra, "horizon")
    if mode == "BF-fixed" and layers == 3:
        check(4*costs[j] <= 4096//16 and (4096 >> 9) == 8, "BF root example")
    if mode == "EO" and layers == 20:
        check(costs[j]*size <= extra*2**33 and (2**33 >> 30) == 8, "EO root example")
    return [mode, layers, depth, j, extra, costs[j], r]


def collector():
    check(4**10 < 5**9, "opening graph")
    check(2**5 * 4**3 < 15**3, "drain graph")
    u = F(1, 680)
    check((9/(4*u))*(3/(64*u))**16*(64*u)**32 < F(1, 4), "peel")
    check(F(1,17)+F(16,17)*F(1,16)**2 == F(1,16), "recursion")
    check(36+24+6+2*F(132,4) == 132, "core size")
    check(F(1,40)+F(1,40) <= F(1,20), "joint load")
    # Check d^2 <= 2^(d/2) for d >= 22 and 2d^2 2^-d <= 2^(-2L-1).
    check(22**2 < 2**11 and 23**4 < 2*22**4, "reserve fraction")
    check(3**100000 > 2**158496, "log3 lower bound")
    low, high = log_interval(F(3))
    check(F(248428,100000) < F(63,16)/high <= F(63,16)/low < F(248429,100000),
          "limiting coefficient")
    rows = []
    for r in [16, 32, 2**20, 2**28, 2**36]:
        ell = (r+1).bit_length()
        d = 6*ell+10
        a = 8*d+20
        t = min(r+1, ceil((r+1+2*a*(ell+2))/low))
        check(t == r+1 or t*low >= r+1+2*a*(ell+2), "tree depth")
        check(t*(2*(1+d+d*(d-1)//2)*F(1,2**d)+F(1,2**(2*ell+2))) <= F(1,2**ell),
              "reserve budget")
        first = 2*(1+132*((a+1)//2))
        tree = F(63*t,16)
        last = F(2*(1+132*((r+4)//4)), 2**ell)
        rows.append([r,ell,d,t,str(first),str(tree),str(last),
                     ceil((first+tree+last)*10**6/r)])
    return rows


def finite_ranges():
    check(4**12 < 2**5 * 3**12, "last partial interval")
    rows = []
    for c in (10, 12, 13):
        bound = c-F(1,100)
        for k in range(2, 4*c+1):
            if k < 10:
                check(F(k*(k+1),4) <= bound*(k-1), "small width")
            else:
                b = F(k-1,4)+F(5,4*k)
                check(F(2*k-5,4) >= F(3,2)*b and b <= bound, "whole interval")
        k = 4*c+1
        slope = F(2*k-5,4)
        check(F(k*(k+1),4)-slope*F(4,3) < bound*(k-F(5,12)), "last endpoint")
        check(slope >= F(3,2)*bound, "last slope")
        rows.append([str(bound), 3 << (4*c-1)])
    return rows


def results():
    return {"scope": "partial results only, no sorting coefficient",
            "finite_batcher_rate_and_max_N": finite_ranges(),
            "full_layer": obstruction(),
            "witness_mode_layers_depth_index_extra_cost_horizon":
                [witness("EO", l, d, 2) for l,d in [(8,4),(12,4),(16,5),(20,5)]]
                + [witness("BF-fixed", l, 4, 2) for l in [3,4,6]]
                + [witness(m, l, 4, 2) for m in ["BF-fixed","BF-free"] for l in [8,10,12]],
            "collector_R_L_d_T_front_tree_reserve_rate_upper_millionths": collector()}


if __name__ == "__main__":
    result = results()
    expected = json.loads(Path(__file__).with_suffix(".json").read_text())
    check(result == expected, "certificate mismatch")
    print("Verified EXCH-IMG obstructions and two-sided tail collector. No full sorting bound.")
