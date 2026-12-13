"""An existential two-sided 1/5-halver at 2897/504 per wire plus five gates.

Run python3 -O paired_halver.py to print the certificate. Pass its JSON
as the only argument to check parity. This is a splitter, not a sorter.

Let m >= 2^40. On 2m inputs sort disjoint quartets and pool their lower
and upper halves separately. For odd m sort the last pair on its own. For each
b = 3, 4, 6, 7, 9 independently permute each pool uniformly, then group
consecutive wires in floor(m/b) tuples per pool. Give the first m mod b
tuples size b+1, the rest size b. Compare the maximum of each left tuple
with the minimum of the matching right tuple, sending the smaller bit
left. A pair of size d costs 2d-1 gates. Each round therefore
costs 2m-floor(m/b). The opening costs at most 5m/2. All permutations
are fixed after proving existence.

Take k<=m ones and put t=k/m. At the start of a round let L=pm be
the number on the left and qm=k-L the number on the right. Initially
L<=k/2, and it never increases. Write L' for the next L. We bound
the probability of any final L>k/5, unioning over possible words
AFTER the opening sorts. Reversal and complementation exchange pool
roles in law at the count level, so twice the bound covers both tails.
Thresholding at the largest or smallest k keys gives the rank statement.

Assign positive weights A,B to left and right ones, and put r=A/B.
The sum of r^L over opening words of weight k is bounded by C^(m/2)
B^(-k) times 4, where C=1+B+B^2*(1+A+A^2), by taking all weights.
The extra factor covers the optional last pair, since 1+B+AB <= 4
for the parameters used below.

Small k, 0<k<2^16. Here t<=2^-24. No failure for k<=1. With B=t
and A=1/sqrt(t), C<=1+2.02t. On paths with L>k/5 the opening count
is at most 4 exp(1.01k) t^(-7k/10). Write D for L minus the number
of nonempty left tuples. Let J count nonempty left tuples seeing a
full right tuple. Exactly L'=D+J. Given the left permutation, any j
prescribed right tuples are full with probability <= q^(bj). Expanding
products of 1+(z-1)I over indicators shows E[z^J | left] <= exp(zLq^b)
for z>=1. Exposing positions of the L left ones without replacement,
one after i previous ones hits an occupied tuple with conditional
probability <= bi/(m-L). Iterating conditional expectations gives
E z^D <= exp(zbL^2/(2(m-L))). Set z=1/(4t). Thus in each round

  E z^L' <= exp(k*(b/(32*(1-t/2)) + t^(b-1)/8)).

Failure requires L'>k/5 each time. Multiply the five conditional
Markov bounds and the opening count. The total exponent coefficient
is below 2, so the union bound is at most 4 (4 exp(2) t^(3/10))^k.

Large k, k>=2^16. In each round take positive u,v and update s=r*u/v.
Give a left one weight u, a right one v, and a correcting tuple pair
weight 1/s. For independent bits of biases p,q the expected product
on a tuple pair is F below. Conditioning on the two pool totals gives
the two uniform permutations. Each total has probability >=1/(4k+2)
since the integer mean is a mode and at least half the mass lies in
[0,2k] by Markov. Since L-L' counts corrections,

  E[s^L' | input] <= (4k+2)^2 * r^L * v^(-k) * product F_d,

with one factor per tuple pair of actual size d. To extend b to b+1,
the correction indicator cannot decrease, so for s>=1 the moment grows
by at most (1-p+up)(1-q+vq). Also F_b^(1/b)>=(1-p)(1-q+vq), by
counting just empty left tuples. Thus F_(b+1)/F_b^(1+1/b) is at most
(1-p+up)/(1-p) <= 1+u since p<=1/2. For t<=1/64 use p<=t/2 and
u=1/t to bound the ratio by 3. Otherwise 1+u<=2^20. At most 24
extra positions occur per pool over all five rounds.

Use uniform upper bounds M_i for p in [t/5,t/2], set r=s each time
and drop paths with L<=k/5. Final r>1, hence division by r^(k/5)
bounds failure at this k by 2^482 (4k+2)^10 times the m-th power of

  C^(1/2) * X^(-t/5) * product M_i^(1/b_i),   X=r*(B*product v_i)^5.

We bound the log of this base by -t/100. When t<=1/64 choose B=t,
A=1/sqrt(t), u=1/t and v=1 throughout, so X=t^(-3/2). At round i
starting from 1, 1/s=t^(3/2+i). In the moment formula below P<=1,
H<= (3/2)^b, G=1, D<=t^b. Use log(1+y)<=y and bound log(base)/t
by the expression checked in check_tails. For larger t the interval
checks cover the remaining compact domain. Sum both k ranges and
both polarities. The result is strictly below one.

Why this cannot just be recursed in disjoint halves. Any one output
can be forced to one by at most 4*5*6*8*9*11=95040 initial ones.
The opening needs at most four. Within a tournament any output before
the cross comparison uses at most b+1 prior wires. The cross maximum
needs only one left input. To force the cross minimum, force one
left input and all the right inputs, at most b+1 of them. Take
floor(m/95040) distinct left outputs, unite their witnesses and fill
to m ones arbitrarily. Monotonicity preserves those ones. All later
within-half gates preserve the left population, which for m>=2^40
exceeds (m/2^15)/5. Any further refinement to that error must include
some communication across the old cut.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import pairwise
from math import comb
from pathlib import Path

GROUPS = (3, 4, 6, 7, 9)
MIN_M = 1 << 40
K = 1 << 16
OPENING = ((0, 1), (2, 3), (0, 2), (1, 3), (1, 2))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_gates():
    for mask in range(16):
        bits = [(mask >> i) & 1 for i in range(4)]
        for i, j in OPENING:
            bits[i], bits[j] = bits[i] & bits[j], bits[i] | bits[j]
        require(bits == sorted(bits), "opening")
    for b in GROUPS:
        # Enumerate both tuple populations. An extremum tournament
        # depends only on whether each tuple contains the desired bit.
        for i in range(b + 1):
            for j in range(b + 1):
                high, low = int(i > 0), int(j == b)
                remaining = i - high + min(high, low)
                require(remaining == i - int(i > 0 and j < b), "correction")


def series(x):
    # For 1<=x<=2, log x = 2 atanh(y). Twelve terms, followed by
    # a geometric tail. Outward rounding keeps large inputs cheap.
    scale = 1 << 72
    y = (x - 1) / (x + 1)
    n = y * scale // 1
    a, b = Q(n, scale), Q(n + 1, scale)
    require(0 <= a <= y <= b < 1, "log range")

    def partial(z):
        return 2 * sum(z**i / i for i in range(1, 24, 2))

    return partial(a), partial(b) + 2 * b**25 / (25 * (1 - b * b))


LOG2 = series(Q(2))


def log_bounds(x):
    require(x > 0, "log argument")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2) ** e:
        e -= 1
    y = x / Q(2) ** e
    require(1 <= y < 2, "normalization")
    lo, hi = series(y)
    return lo + e * LOG2[e < 0], hi + e * LOG2[e >= 0]


def check_tails():
    t = Q(K, MIN_M)
    require(t == Q(1, 1 << 24) and 2 + Q(1, 4096) + t <= Q(101, 50), "opening")
    small = Q(101, 100) + sum(b / (32 * (1 - t / 2)) + t ** (b - 1) / 8 for b in GROUPS)
    require(small < 2 and 3 * LOG2[0] > 2, "exp(2) < 8")
    require(32**10 * t**3 < Q(1, 4) ** 10, "small weights")
    h = Q(1, 64)
    medium = (2 + Q(1, 8) + h) / 2 - Q(3, 10) * 6 * LOG2[0]
    for i, b in enumerate(GROUPS, 1):
        medium += Q(3, 2) ** b * (Q(1, 8) * h**i + h ** (b - 1)) / b
    require(medium < -Q(1, 100), "medium weights")
    # Sum 2^482 (4k+2)^10 exp(-k/100), first term < 1/10000. Successive
    # ratios are below 199/200 by exp(-1/100) <= 100/101.
    require(
        482 * LOG2[1] + 10 * log_bounds(Q(4 * K + 2))[1] - Q(K, 100)
        < -log_bounds(Q(10000))[1],
        "first term",
    )
    require(Q(4 * K + 6, 4 * K + 2) ** 10 * Q(100, 101) < Q(199, 200), "ratio")
    bound = 2 * (4 * Q(1, 4) ** 2 / (1 - Q(1, 4)) + Q(200, 10000))
    require(bound < 1, "union")
    return str(bound)


def coefficients(lo, hi, t, u, v, s, b):
    # F = P*G + (H-P)*(G/s + (1-1/s)*D), where P=(1-p)^b,
    # H=(1-p+u*p)^b, G=(1-q+v*q)^b, D=(v*q)^b and q=t-p.
    # Condition on an empty left tuple, then on a full right tuple.
    # On a p interval, an affine function with endpoints a,c raised
    # to b has Bernstein coefficients a^(b-j)c^j. Multiply two such
    # polynomials using the Bernstein binomial factors.
    def power(f):
        a, c = f(lo), f(hi)
        return [comb(b, j) * a ** (b - j) * c**j for j in range(b + 1)]

    P = power(lambda p: 1 - p)
    H = power(lambda p: 1 - p + u * p)
    G = power(lambda p: 1 - (1 - v) * (t - p))
    D = power(lambda p: v * (t - p))
    out = [Q(0)] * (2 * b + 1)
    for i in range(b + 1):
        for j in range(b + 1):
            out[i + j] += P[i] * G[j] + (H[i] - P[i]) * (G[j] / s + (1 - 1 / s) * D[j])
    return [c / comb(2 * b, j) for j, c in enumerate(out)]


def upper(coeff, depth):
    # Bernstein basis is nonnegative with sum one. Bisect at the
    # midpoint by de Casteljau when the maximum is not at an endpoint.
    cap = max(coeff)
    if not depth or cap in (coeff[0], coeff[-1]):
        return cap
    left, right = [], []
    while coeff:
        left.append(coeff[0])
        right.append(coeff[-1])
        coeff = [(a + b) / 2 for a, b in pairwise(coeff)]
    return max(upper(left, depth - 1), upper(right[::-1], depth - 1))


def interval(lo, hi, params):
    A, B, *weights = [Q(z, 1000) for z in params]
    require(len(weights) == 2 * len(GROUPS) and min(params) > 0, "parameters")
    require(1 + B + A * B <= 4 and 1 + max(weights[::2]) <= 2**20, "padding")
    r, V = A / B, B
    total = log_bounds(1 + B + B**2 * (1 + A + A**2))[1] / 2
    for b, u, v in zip(GROUPS, weights[::2], weights[1::2]):
        r *= u / v
        V *= v
        # Enlarge p to [lo/5,hi/2] independently of t. For fixed p,
        # F is convex in q on [0,1] since it combines G and D with
        # nonnegative coefficients. Both t endpoints therefore suffice.
        require(r > 1 and hi / 2 <= lo, "convexity domain")
        cap = max(
            upper(coefficients(lo / 5, hi / 2, t, u, v, r, b), 6) for t in (lo, hi)
        )
        total += log_bounds(cap)[1] / b
    slope = Q(1, 100) - log_bounds(r * V**5)[0] / 5
    return total + max(lo * slope, hi * slope) <= 0


TABLE = [
    (
        Q(1, 16),
        [2000, 60, 160000, 900, 500000, 800, 630000, 870, 750000, 930, 800000, 960],
    ),
    (Q(9, 32), [1650, 175, 17000, 800, 40000, 730, 46000, 810, 49000, 870, 50000, 910]),
    (Q(25, 32), [1350, 450, 2800, 620, 4500, 660, 4700, 740, 4600, 800, 4600, 860]),
    (Q(1), [1632, 613, 1822, 549, 2198, 455, 2203, 454, 2475, 404, 2413, 414]),
]


def certify(lo, hi, params):
    if hi <= 2 * lo and interval(lo, hi, params):
        return [str(hi)]
    require(hi - lo > Q(1, 16384), "insufficient margin at " + str(lo))
    mid = (lo + hi) / 2
    return certify(lo, mid, params) + certify(mid, hi, params)


def main():
    check_gates()
    bound = check_tails()
    rows = []
    lo = Q(1, 64)
    for hi, params in TABLE:
        require(hi > lo, "coverage")
        rows.append(
            {"start": str(lo), "ends": certify(lo, hi, params), "thousandths": params}
        )
        lo = hi
    require(lo == 1, "missing weights")
    price = Q(len(OPENING), 4) + sum(Q(2 * b - 1, 2 * b) for b in GROUPS)
    require(
        price == Q(2897, 504) and sum(b - 1 for b in GROUPS) == 24, "price or width"
    )
    result = {
        "half_width_min": MIN_M,
        "extra_gates": 5,
        "epsilon": "1/5",
        "price": str(price),
        "group_sizes": GROUPS,
        "large_k_min": K,
        "probability_upper": bound,
        "intervals": rows,
    }
    output = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if len(sys.argv) == 2:
        require(Path(sys.argv[1]).read_text() == output, "certificate mismatch")
        print("Verified the 1/5-halver at 2897/504 per wire plus five gates.")
    else:
        require(len(sys.argv) == 1, "expected zero or one argument")
        print(output, end="")


if __name__ == "__main__":
    main()
