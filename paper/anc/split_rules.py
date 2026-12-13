"""Exhaust the binary choices behind the formulas in split_price.tex.

This checks local feasibility, the deferred costs, and monotonicity of
observable bits. The separate integer certificate verifies the credits.
"""
from itertools import product


def check(condition, *where):
    if not condition:
        raise ArithmeticError(where)


def decisions(seed, x, z):
    # x,z are the previously determined guard/pool bits. The order of
    # seeds is reversed here: smaller indices produce larger bits.
    def t(k):
        return int(seed < k)

    def emit(name, a, b, booked, earlier=0, later=0, other=(),
             unresolved=(), guards=()):
        lo, hi = min(a, b), max(a, b)
        check(earlier+hi-lo-later == booked, name, seed, x, z, a, b)
        observable = tuple(y for i, y in enumerate((lo, hi))
                           if i not in unresolved) + other + guards
        data[name] = observable

    data = {}
    f = t(500)
    # Every permitted completion of the fresh-pool split.
    for l in range(x+1):
        for u in range(x, 2):
            fresh = l+u-x
            check(fresh in (0, 1) and sorted((fresh, x)) == [l, u])
            emit("F pool", fresh, x, -1, later=u+1-l,
                 unresolved=(0, 1), guards=(x, x))

    for l in range(f+1):
        for u in range(f, 2):
            emit("PF", l, f, f-2, u-l, u+2*(1-l), unresolved=(0,), guards=(f, f))
            for v in range(f, 2):
                emit("PP same", l, f, -2, u-l+v-f, 2*(1-l)+u+v,
                     unresolved=(0,), guards=(f, f, f))
    a, b, c, d = t(250), t(625), t(375), t(750)
    check(a <= b and c <= d)
    emit("PP opposite", a, d, b-c+2*(d-a), b-a+d-c, other=(b, c))
    l = t(581 if x else 265)
    for u in range(l, 2):
        emit("P pool", l, x, x-2*min(l, x), u-l, u, guards=(l,))

    # Retain two bits in the high-pair transition. The old promise is
    # met by every completion, even when the new high is decided later.
    for high in range(x, 2):
        for low in range(x+1):
            emit("H1P high", high, x, -1, high+x-low, 2*high+1-low,
                 unresolved=(1,), guards=(x, x))

    for role, degree, rate in [("A", 1, 595), ("H1", 1, 500), ("H2", 2, 664)]:
        y = x | t(rate)
        check(y >= x and y >= f)
        emit(role+"F", y, c, (degree+1)*y-c, degree*y)
        emit(role+"P low", y, a, (degree+1)*y+b-2*a, degree*y+b-a, other=(b,))
        # For H1 this is the discounted variant.
        for low in range(f+1):
            emit(role+"P high reset", y, f, (degree+1)*y-1,
                 degree*y+f-low, 1-low, guards=(f,))
        for j, r in [(1, 500), (2, 336), (1, 405)]:
            low = z & t(r)
            check(low <= z and low <= y)
            emit((role, "L", r), y, low, (degree+1)*y+j-(j+1)*low,
                 degree*y+j*(1-low))
        p, q = {"A": (260, 470), "H1": (134, 413), "H2": (243, 575)}[role]
        y = x | t(q if z else p)
        check(y >= x)
        emit(role+" pool", y, z, (degree+1)*max(y, z)+(degree-1)*min(y, z)-degree*z,
             degree*y)

    for i, j in [(1, 1), (2, 1), (2, 2)]:
        for shared in (False, True):
            guard = x if shared else z
            r = (500 if i == 1 else 664) if shared else (0 if i == 1 else 328)
            low, high = x | t(250 if j == 2 else 0), x | guard | t(r)
            check(x <= low <= high and guard <= high)
            emit(("HH", i, j, shared), low, high, (i+1)*high+(j-1)*low, i*high+j*low)
    for tag, j, thresholds in [("AA", 1, (487, 286, 403, 403)),
                               ("AH1", 1, (348, 16, 49, 942)),
                               ("AH2", 2, (448, 181, 662, 337))]:
        r, s, l, k = thresholds
        lo, hi = {(0, 0): (t(s), t(r)), (1, 0): (t(l), 1),
                  (0, 1): (t(k), 1), (1, 1): (1, 1)}[x, z]
        first, second = (hi, lo) if x and not z else (lo, hi)
        check(lo <= hi and first >= x and second >= z)
        emit(tag, first, second, 2*hi+(j-1)*second, first+j*second)
    return data


def dominates(a, b):
    check(a.keys() == b.keys())
    for name in a:
        check(len(a[name]) == len(b[name]) and all(u >= v for u, v in zip(a[name], b[name])),
              name, a[name], b[name])


if __name__ == "__main__":
    prev = None
    for seed in range(1000):
        cur = {bits: decisions(seed, *bits) for bits in product(range(2), repeat=2)}
        for bits in cur:
            if prev is not None:
                dominates(prev[bits], cur[bits])
            dominates(cur[1, 1], cur[bits])
            dominates(cur[bits], cur[0, 0])
        prev = cur
    print("All local completions, charges and observable orders verified.")
