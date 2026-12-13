"""Finite checks for the streaming appendix of kernel_information.tex."""
from itertools import combinations_with_replacement


BASE = [(2, 6), (3, 6), (1, 3), (3, 3), (3, 5), (2, 2), (3, 2), (3, 1)]
LAGS = [-1, 0, -2, 0, 0, -1, 0, 0]


def require(cond, msg="check failed"):
    if not cond:
        raise ValueError(msg)


def frontier(g, d, r):
    # Translate the proof's A to d+2 so every row used is nonnegative.
    w = g * (d + 1) + r
    reads = [d + (r + 2 + (g - 1 - j) * d + g - 1) // g for j in range(g)]
    return w, reads


def check_frontiers():
    cases = 0
    for g in range(2, 8):
        for d in range(2, 10):
            costs = []
            for r in range(g):
                w, reads = frontier(g, d, r)
                costs.append(sum(reads) - w - 1)
                for j, b in enumerate(reads):
                    low = g * b + g - 1 - (g - 1 - j) * d
                    require(low - g <= w < low, "frontier window")
                # Translate every normalized profile until it first needs
                # an all-zero committed prefix. Higher translates only add zeros.
                for tail in combinations_with_replacement(range(d + 1), g - 1):
                    shape = (*reversed(tail), 0)
                    offset = (w + g - sum(shape)) // g
                    for t in (offset - 1, offset):
                        loaded = sum(min(b, z + t) for b, z in zip(reads, shape))
                        require(min(w + 1, t * g + sum(shape)) == min(w + 1, loaded), "loaded count")
                        cases += 1
            require(min(costs) >= 0, "nonnegative cost")
            if d % g == 0:
                require(min(costs) == (g - 1) * (d - 2) // 2, "divisible cost")
    print(f"{cases} translated frontier checks passed")


def check_schedule(k):
    d = 4**k
    times = [[] for _ in range(4)]
    sigma = 0
    for j in reversed(range(k)):
        h = 4**j
        for (u, s), lag in zip(BASE, LAGS, strict=True):
            shift, v = divmod(u + s, 4)
            times[u].append(h * lag)
            times[v].append(h * (lag - shift))
            sigma += h * shift
    require(all(line == sorted(line) for line in times), "schedule monotonicity")
    carry = sum(line[-1] - line[0] for line in times)
    require(carry == 3 * (d - 2) // 2, "carry count")
    require(3 * sigma == 11 * (d - 1), "shift sum")


def check_profiles(k):
    d = 4**k
    for tail in combinations_with_replacement(range(d + 1), 3):
        z = [*reversed(tail), 0]
        for j in reversed(range(k)):
            for u, s in BASE:
                shift, v = divmod(u + s, 4)
                # Simultaneously compare every valid pair of rows.
                move = max(0, z[v] - z[u] - shift * 4**j)
                z[u] += move
                z[v] -= move
        require(z == [(sum(tail) + 3 - i) // 4 for i in range(4)], "profile sort")


if __name__ == "__main__":
    check_frontiers()
    for exponent in range(1, 33):
        check_schedule(exponent)
    for exponent in range(1, 4):
        check_profiles(exponent)
    print("Dependency, carry, shift-sum and normalized profile checks passed")
