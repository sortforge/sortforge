#!/usr/bin/env python3
"""Clean-room independent Tseitin SAT verifier for sorting and median networks (N <= 32).

Encodes the network + negation of correctness into DIMACS CNF and invokes CaDiCaL.
UNSAT is a complete mathematical proof across all 2^N binary inputs (zero-one principle).
"""
import argparse, json, os, shutil, subprocess, sys, tempfile, time


def find_cadical(user_path: str | None) -> str:
    if user_path:
        return user_path
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    for cand in [
        os.path.join(root, "third_party/cadical/build/cadical"),
        os.path.join(root, "../deps/cadical/build/cadical"),
        shutil.which("cadical"),
    ]:
        if cand and os.path.isfile(cand):
            return cand
    sys.exit("cadical binary not found; run ./scripts/build-cadical.sh or pass --cadical")


class Cnf:
    def __init__(self, n_inputs: int):
        self.nvars = n_inputs
        self.clauses: list[tuple[int, ...]] = []

    def var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(lits)

    def ce(self, a: int, b: int) -> tuple[int, int]:
        lo, hi = self.var(), self.var()
        self.add(-lo, a)
        self.add(-lo, b)
        self.add(-a, -b, lo)
        self.add(-a, hi)
        self.add(-b, hi)
        self.add(-hi, a, b)
        return lo, hi


def encode_network(n: int, nw: list[list[int]]) -> tuple[Cnf, list[int], list[int]]:
    cnf = Cnf(n)
    inputs = list(range(1, n + 1))
    wires = inputs[:]
    for a, b in nw:
        if not (0 <= a < n and 0 <= b < n) or a == b:
            raise ValueError(f"invalid comparator [{a}, {b}] for N={n}")
        # Preserve comparator direction [a, b]: min -> wire a, max -> wire b.
        wires[a], wires[b] = cnf.ce(wires[a], wires[b])
    return cnf, inputs, wires


def encode_sort_counterexample(n: int, nw: list[list[int]]) -> Cnf:
    cnf, _, wires = encode_network(n, nw)
    bad = []
    for k in range(n - 1):
        b = cnf.var()
        # b -> (wires[k] == 1 and wires[k+1] == 0)
        cnf.add(-b, wires[k])
        cnf.add(-b, -wires[k + 1])
        bad.append(b)
    cnf.add(*bad)
    return cnf


def encode_exact_weight(cnf: Cnf, bits: list[int], target: int) -> None:
    """Exact cardinality DP: sum(bits) == target."""
    n = len(bits)
    # dp[i][s] = sum of first i bits == s
    prev: dict[int, int] = {}
    for i, x in enumerate(bits, 1):
        cur: dict[int, int] = {}
        lo = max(0, target - (n - i))
        hi = min(i, target)
        for s in range(lo, hi + 1):
            v = cnf.var()
            cur[s] = v
            if i == 1:
                if s == 0:
                    cnf.add(-v, -x)
                    cnf.add(v, x)
                else:
                    cnf.add(-v, x)
                    cnf.add(v, -x)
            else:
                p0 = prev.get(s)
                p1 = prev.get(s - 1)
                if p0 is not None and p1 is not None:
                    # v <-> ((~x & p0) | (x & p1))
                    cnf.add(x, -p0, v)
                    cnf.add(x, p0, -v)
                    cnf.add(-x, -p1, v)
                    cnf.add(-x, p1, -v)
                elif p0 is not None:
                    cnf.add(-v, -x)
                    cnf.add(-v, p0)
                    cnf.add(x, -p0, v)
                elif p1 is not None:
                    cnf.add(-v, x)
                    cnf.add(-v, p1)
                    cnf.add(-x, -p1, v)
                else:
                    cnf.add(-v)
        prev = cur
    cnf.add(prev[target])


def solve_cnf(cadical: str, cnf: Cnf, drat: str | None = None) -> tuple[int, float]:
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        cnf_path = f.name
        f.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
        for cl in cnf.clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    try:
        cmd = [cadical, "-q", cnf_path]
        if drat:
            cmd.append(drat)
        t0 = time.perf_counter()
        proc = subprocess.run(cmd, capture_output=True, text=True)
        return proc.returncode, time.perf_counter() - t0
    finally:
        os.unlink(cnf_path)


def verify_sort(cadical: str, n: int, nw: list[list[int]], drat: str | None) -> bool:
    cnf = encode_sort_counterexample(n, nw)
    rc, dt = solve_cnf(cadical, cnf, drat)
    if rc == 20:
        print(f"PROVEN UNSAT (valid sort N={n} L={len(nw)}, {len(cnf.clauses)} clauses, {dt:.3f}s)")
        return True
    print(f"SAT COUNTEREXAMPLE FOUND (rc={rc}, {dt:.3f}s)")
    return False


def verify_median(
    cadical: str,
    n: int,
    nw: list[list[int]],
    check_mid: bool = False,
    drat: str | None = None,
) -> bool:
    """Exact Tseitin SAT verification for median networks across all 2^N binary inputs.

    For even N = 2m, comparator networks are monotone and Hamming-weight preserving (1-Lipschitz),
    so (wt=m-1 => wires[m-1]=wires[m]=0) AND (wt=m+1 => wires[m-1]=wires[m]=1) mathematically
    implies (wt=m => {wires[m-1], wires[m]} == {0, 1}). Pass --check-mid-slice to also check wt=m directly.
    """
    m = n // 2
    if n % 2 == 1:
        checks = [(m, "odd_lo"), (m + 1, "odd_hi")]
    elif check_mid:
        checks = [(m - 1, "even_lo"), (m, "even_mid"), (m + 1, "even_hi")]
    else:
        checks = [(m - 1, "even_lo"), (m + 1, "even_hi")]
    t_sum = 0.0
    for wt, kind in checks:
        cnf, inputs, wires = encode_network(n, nw)
        encode_exact_weight(cnf, inputs, wt)
        if kind == "odd_lo":
            cnf.add(wires[m])
        elif kind == "odd_hi":
            cnf.add(-wires[m])
        elif kind == "even_lo":
            cnf.add(wires[m - 1], wires[m])
        elif kind == "even_hi":
            cnf.add(-wires[m - 1], -wires[m])
        else:
            # Fail iff wires[m-1] == wires[m] (neither 0,1 nor 1,0)
            b0, b1 = cnf.var(), cnf.var()
            cnf.add(-b0, -wires[m - 1])
            cnf.add(-b0, -wires[m])
            cnf.add(-b1, wires[m - 1])
            cnf.add(-b1, wires[m])
            cnf.add(b0, b1)
        slice_drat = f"{drat}.{kind}" if drat else None
        rc, dt = solve_cnf(cadical, cnf, slice_drat)
        t_sum += dt
        if rc != 20:
            print(f"FAIL on median slice w={wt} ({kind}, rc={rc}, {dt:.3f}s)")
            return False
    print(f"PROVEN UNSAT (valid median N={n} L={len(nw)}, {len(checks)} slices, {t_sum:.3f}s)")
    return True


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["sort", "median"])
    ap.add_argument("network_json")
    ap.add_argument("--cadical", default=None)
    ap.add_argument("--drat", default=None)
    ap.add_argument("--check-mid-slice", action="store_true")
    args = ap.parse_args()

    cadical = find_cadical(args.cadical)
    with open(args.network_json, encoding="utf-8") as fh:
        data = json.load(fh)
    n = data.get("N", data.get("n"))
    if n is None:
        sys.exit("missing 'N' or 'n' key in network JSON")
    ok = (
        verify_sort(cadical, n, data["nw"], args.drat)
        if args.mode == "sort"
        else verify_median(cadical, n, data["nw"], args.check_mid_slice, args.drat)
    )
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
