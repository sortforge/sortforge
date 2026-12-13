"""Screen comparator gates for excess information. Run with NumPy and SciPy.

Counts are exact over the Boolean cube. Integrals use Gauss-Legendre
quadrature and are diagnostic only. Run from any directory.
"""
import json
from fractions import Fraction
from functools import lru_cache
from math import comb, log
from pathlib import Path

import numpy as np
from scipy.special import roots_legendre, xlogy

LIMIT = 2 - 1 / log(2)
ARCHIVE = Path(__file__).resolve().parents[2] / "data" / "optimal_sort"


def require(cond, msg="check failed"):
    if not cond:
        raise ValueError(msg)


def reversal_example(t):
    """Exact maximum routing probability in the 51-input example."""
    p = sum(comb(41, j) * t**j * (1 - t)**(41 - j) for j in range(21, 42))
    dp = 41 * comb(40, 20) * (t * (1 - t))**20
    cdf = 1 - (1 - t)**2 * (1 - p)
    f = 2 * (1 - t) * (1 - p) + (1 - t)**2 * dp
    g = 2 * t * (1 - t**8) + (1 - t**2) * 8 * t**7
    both = 2 * t + (f - 2 * t) * t**8 + (cdf - t**2) * 8 * t**7
    return both / (f + g)


@lru_cache(None)
def quadrature(n, order):
    x, w = roots_legendre(order)
    t = (1 + x) / 2
    basis = np.array([n * comb(n - 1, j) * t**j * (1 - t)**(n - 1 - j)
                      for j in range(n)])
    return basis, w / (2 * log(2))


def audit(n, gates, order):
    # Bit i marks input i <= t. Min is OR and max is AND.
    masks = np.arange(2**n, dtype=np.int64)
    inputs = ((masks >> np.arange(n)[:, None]) & 1).astype(np.uint8)
    weight = inputs.sum(axis=0, dtype=np.int64)
    counts = np.array([comb(n, j) for j in range(n + 1)])
    basis, w = quadrature(n, order)

    def profile(bits):
        hits = np.bincount(weight, weights=bits, minlength=n + 1)
        return hits / counts

    def info(cdf):
        coeff = np.diff(cdf)
        require(coeff.min() >= -1e-14 and abs(coeff.sum() - 1) < 1e-14, "invalid cdf")
        density = np.maximum(0, coeff) @ basis
        return xlogy(density, density) @ w

    laws = [np.arange(n + 1) / n] * n
    scores = np.zeros(n)
    results = []
    for step, (i, j) in enumerate(gates, 1):
        a, b = inputs[i], inputs[j]
        low, high = a | b, a & b
        # A nonconstant monotone Boolean function depends on a coordinate
        # precisely when the two restrictions there differ.
        def support(bits):
            return {r for r in range(n)
                    if np.any(np.diff(bits.reshape(-1, 2, 1 << r), axis=1))}

        shared = bool(support(a) & support(b))
        p, q = profile(low), profile(high)
        require(np.allclose(laws[i] + laws[j], p + q, atol=1e-14, rtol=0), "marginal conservation")
        ip, iq = info(p), info(q)
        gain = ip + iq - scores[i] - scores[j]
        # Is the conditional probability of exiting through max increasing?
        dp, dq = np.diff(p) @ basis, np.diff(q) @ basis
        route = dq / (dp + dq)
        reversal = (np.maximum.accumulate(route) - route).max()
        inputs[i], inputs[j] = low, high
        laws[i], laws[j] = p, q
        scores[i], scores[j] = ip, iq
        results.append((gain, step, shared, scores.sum() / step, reversal))
    return results


def main():
    require(reversal_example(Fraction(1, 3)) > Fraction(303, 1000), "reversal 1/3")
    require(reversal_example(Fraction(2, 5)) < Fraction(298, 1000), "reversal 2/5")
    paths = sorted(p for p in ARCHIVE.glob("Sort_*.json")
                   if int(p.stem.split("_")[1]) <= 16)
    rows = []
    for path in paths:
        net = json.loads(path.read_text())
        n, gates = net["N"], net["nw"]
        rows.extend((*row, path.stem) for row in audit(n, gates, 512))
    print(f"{len(paths)} networks, {len(rows)} gates. Benchmark {LIMIT:.10f}")
    for shared in (False, True):
        group = [r for r in rows if r[2] == shared]
        gain, step, _, _, _, name = max(group)
        print(f"shared={shared}: {len(group)} gates, max {gain:.10f} at {name} #{step}")
        rev = [r for r in group if r[4] > 1e-6]
        if rev:
            best = max(rev, key=lambda r: r[4])
            print(f"  {len(rev)} reversals, largest {best[4]:.6g} at {best[5]} #{best[1]}")
    print(f"largest prefix average {max(r[3] for r in rows):.10f}")
    require(abs(audit(2, [(0, 1)], 512)[0][0] - LIMIT) < 1e-9, "2-wire limit")
    require(max(r[0] for r in rows if not r[2]) < LIMIT + 1e-8, "independent bound")


if __name__ == "__main__":
    main()
