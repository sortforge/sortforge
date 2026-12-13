"""Unbiased two-copy estimate for the prefix mismatch in butterfly_price.tex.

Usage: python3 prefix_mismatch.py [trials]  (requires NumPy)
"""
import json
from pathlib import Path
import sys

import numpy as np


ROOT = Path(__file__).resolve().parents[2]


def require(cond, msg="check failed"):
    if not cond:
        raise ValueError(msg)


def score(n, gates, samples):
    # Packed as 4*prefix + 2*x + y. With unequal prefixes both copies
    # route the same way. On a tie use bitwise AND and OR independently.
    total = np.zeros(samples.shape[1], dtype=np.int64)
    for i, j in gates:
        a, b = samples[i], samples[j]
        same = (a >> 2) == (b >> 2)
        both = same & (((a ^ b) & 3) == 3)
        sign = ((a ^ (a >> 1)) & 1).astype(np.int32)
        total += both * (1 - 2*sign)
        lo = np.where(same, a & b, np.minimum(a, b))
        hi = np.where(same, a | b, np.maximum(a, b))
        a[:], b[:] = lo, hi
    # Both single-copy sorts must succeed.
    require(np.all((samples[:-1] >> 1) <= (samples[1:] >> 1)), "copy 1 unsorted")
    require(np.all((samples[:-1] & ~2) <= (samples[1:] & ~2)), "copy 2 unsorted")
    return total


def experiment(path, trials):
    raw = json.loads(path.read_text())
    gates = raw["nw"]
    n = raw.get("n", raw.get("N"))
    m = n.bit_length() - 1
    rng = np.random.default_rng(20261212 + n)
    totals = np.zeros(trials, dtype=np.int64)
    for j in range(m):
        values = rng.integers(0, 4 << j, (n, trials), dtype=np.int16)
        totals += score(n, gates, values)
    ratios = totals / (n*m)
    print(path.stem, f"{ratios.mean():.7f}", f"SE {ratios.std(ddof=1)/np.sqrt(trials):.7f}",
          flush=True)


if __name__ == "__main__":
    # On a single equal-prefix fair gate the opposite signs cancel.
    data = np.indices((4, 4), dtype=np.int16).reshape(2, -1)
    require(score(2, [(0, 1)], data).sum() == 0, "2-wire cancellation")
    # The first four gates of the standard 4-sorter have zero mismatch,
    # and its last two incoming marginals differ by 1/8.
    data = np.indices((4,)*4, dtype=np.int16).reshape(4, -1)
    require(score(4, [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)], data).sum() == 4, "4-wire mismatch")
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 4096
    for n in (4, 8, 16, 32, 64, 128, 256, 512, 1024):
        folder = ROOT / ("data/optimal_sort" if n <= 64 else "records/sorting")
        path = min(folder.glob(f"Sort_{n}_*.json"), key=lambda f: int(f.stem.split("_")[2]))
        experiment(path, trials)
