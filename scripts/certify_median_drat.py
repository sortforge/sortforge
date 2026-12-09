#!/usr/bin/env python3
"""Independent DRAT + LRAT certification harness for Paper 3 (MedianOptimality).

Invokes `sortforge prove-depth median N D [--max-ce L] --drat-dir <tmp>` to emit
one DIMACS `.cnf` + ASCII `.drat` proof per UNSAT prefix/cube, then checks every
single pair in parallel with both Marijn Heule's `drat-trim` (converting DRAT ->
LRAT and asserting `s VERIFIED`) and `lrat-check` (asserting `VERIFIED`).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_one_cube(
    cnf: Path,
    drat_trim: str,
    lrat_check: str,
    cleanup: bool,
) -> dict:
    drat = cnf.with_suffix(".drat")
    lrat = cnf.with_suffix(".lrat")
    if not drat.is_file():
        raise RuntimeError(f"Missing DRAT file for {cnf}")

    t0 = time.monotonic()
    cnf_bytes = cnf.stat().st_size
    drat_bytes = drat.stat().st_size
    cnf_sha = sha256_file(cnf)
    drat_sha = sha256_file(drat)

    r1 = subprocess.run(
        [drat_trim, str(cnf), str(drat), "-L", str(lrat)],
        capture_output=True,
        text=True,
    )
    drat_ok = (
        r1.returncode == 0
        and any(line.strip() == "s VERIFIED" for line in r1.stdout.splitlines())
        and "NOT VERIFIED" not in r1.stdout
    )
    if not drat_ok:
        raise RuntimeError(
            f"drat-trim FAILED on {cnf.name} (rc={r1.returncode}):\n{r1.stdout}\n{r1.stderr}"
        )

    lrat_bytes = lrat.stat().st_size
    lrat_sha = sha256_file(lrat)

    r2 = subprocess.run(
        [lrat_check, str(cnf), str(lrat)],
        capture_output=True,
        text=True,
    )
    lrat_ok = (
        r2.returncode == 0
        and any(
            line.strip() in ("VERIFIED", "s VERIFIED", "c VERIFIED")
            for line in r2.stdout.splitlines()
        )
        and "NOT VERIFIED" not in r2.stdout
    )
    if not lrat_ok:
        raise RuntimeError(
            f"lrat-check FAILED on {cnf.name} (rc={r2.returncode}):\n{r2.stdout}\n{r2.stderr}"
        )

    dt = time.monotonic() - t0
    if cleanup:
        for p in (cnf, drat, lrat):
            try:
                p.unlink()
            except FileNotFoundError:
                pass

    return {
        "cube": cnf.stem,
        "cnf_bytes": cnf_bytes,
        "drat_bytes": drat_bytes,
        "lrat_bytes": lrat_bytes,
        "cnf_sha256": cnf_sha,
        "drat_sha256": drat_sha,
        "lrat_sha256": lrat_sha,
        "verify_sec": round(dt, 4),
    }


def certify_case(
    sortforge_bin: str,
    drat_trim: str,
    lrat_check: str,
    n: int,
    d: int,
    max_ce: int | None,
    threads: int,
    timeout_s: int,
    work_root: Path,
    cleanup: bool,
    shard: tuple[int, int] | None = None,
) -> dict:
    tag = f"M{n}_D{d}" + (f"_L{max_ce}" if max_ce is not None else "")
    if shard is not None:
        tag += f"_s{shard[0]}of{shard[1]}"
    dd = work_root / tag
    if dd.exists():
        shutil.rmtree(dd)
    dd.mkdir(parents=True)

    cmd = [
        sortforge_bin,
        "prove-depth",
        "median",
        str(n),
        str(d),
        "--drat-dir",
        str(dd),
        "--threads",
        str(threads),
        "--timeout",
        str(timeout_s),
        "--tag",
        tag,
    ]
    if max_ce is not None:
        cmd += ["--max-ce", str(max_ce)]
    if shard is not None:
        cmd += ["--shard-mod", str(shard[0]), str(shard[1])]

    t0 = time.monotonic()
    res = subprocess.run(cmd, capture_output=True, text=True)
    solve_sec = time.monotonic() - t0
    is_sharded = shard is not None and shard[1] > 1
    banner_ok = (
        (f"SHARD {shard[0]}/{shard[1]} COMPLETE" in res.stdout)
        if is_sharded
        else ("PROVEN OPTIMAL LOWER BOUND" in res.stdout)
    )
    if res.returncode != 0 or not banner_ok:
        raise RuntimeError(
            f"Prover did not prove UNSAT for {tag} (rc={res.returncode}):\n"
            f"{res.stdout[-1500:]}\n{res.stderr[-1500:]}"
        )

    m_hash = re.search(r"frontier_hash=([0-9a-f]+)", res.stdout)
    frontier_hash = m_hash.group(1) if m_hash else ""
    m_cubes = re.search(r"ALL (\d+)/(\d+) exact prefixes/cubes PROVEN UNSAT", res.stdout)
    if not m_cubes:
        raise RuntimeError(f"{tag}: could not parse proven UNSAT cube count from prover stdout")
    expected_cubes = int(m_cubes.group(1))
    total_cubes = int(m_cubes.group(2))
    if expected_cubes <= 0 or expected_cubes != total_cubes:
        raise RuntimeError(
            f"{tag}: invalid prover cube count {expected_cubes}/{total_cubes}"
        )

    cnfs = sorted(dd.glob("*.cnf"))
    if len(cnfs) == 0 or len(cnfs) != expected_cubes:
        raise RuntimeError(
            f"{tag}: prover reported {expected_cubes} UNSAT cubes, found {len(cnfs)} .cnf files"
        )

    t1 = time.monotonic()
    records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=threads) as ex:
        futs = [
            ex.submit(verify_one_cube, cnf, drat_trim, lrat_check, cleanup)
            for cnf in cnfs
        ]
        for f in concurrent.futures.as_completed(futs):
            records.append(f.result())
    verify_wall_sec = time.monotonic() - t1

    records.sort(key=lambda r: r["cube"])
    manifest_hasher = hashlib.sha256()
    for r in records:
        manifest_hasher.update(
            f"{r['cube']}:{r['cnf_sha256']}:{r['drat_sha256']}:{r['lrat_sha256']}\n".encode()
        )

    if cleanup:
        shutil.rmtree(dd, ignore_errors=True)

    return {
        "tag": tag,
        "n": n,
        "d_refuted": d,
        "max_ce": max_ce,
        "shard": list(shard) if shard is not None else None,
        "frontier_hash": frontier_hash,
        "cubes_verified": len(records),
        "drat_verified": len(records),
        "lrat_verified": len(records),
        "total_cnf_bytes": sum(r["cnf_bytes"] for r in records),
        "total_drat_bytes": sum(r["drat_bytes"] for r in records),
        "total_lrat_bytes": sum(r["lrat_bytes"] for r in records),
        "solve_sec": round(solve_sec, 2),
        "verify_wall_sec": round(verify_wall_sec, 2),
        "verify_cpu_sec": round(sum(r["verify_sec"] for r in records), 2),
        "manifest_sha256": manifest_hasher.hexdigest(),
    }


def parse_case_spec(spec: str) -> tuple[int, int, int | None, tuple[int, int] | None]:
    parts = spec.split(":")
    if len(parts) not in (2, 3, 5):
        raise ValueError(
            f"Malformed case spec '{spec}': expected N:D, N:D:MAX_CE, or N:D:MAX_CE:SHARD:NSHARDS"
        )
    n = int(parts[0])
    d = int(parts[1])
    max_ce = None if len(parts) < 3 or parts[2] in ("", "-") else int(parts[2])
    shard: tuple[int, int] | None = None
    if len(parts) == 5:
        sh, nsh = int(parts[3]), int(parts[4])
        if nsh < 1 or sh < 0 or sh >= nsh:
            raise ValueError(f"Invalid shard {sh}/{nsh} in case spec '{spec}'")
        shard = (sh, nsh)
    return n, d, max_ce, shard


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sortforge", default="./target/release/sortforge")
    ap.add_argument("--drat-trim", default=shutil.which("drat-trim"))
    ap.add_argument("--lrat-check", default=shutil.which("lrat-check"))
    ap.add_argument("--threads", type=int, default=os.cpu_count() or 8)
    ap.add_argument("--timeout", type=int, default=30)
    ap.add_argument("--work-dir", default=None)
    ap.add_argument("--keep-files", action="store_true")
    ap.add_argument("--out", required=True)
    ap.add_argument(
        "cases",
        nargs="+",
        help="Cases formatted as N:D or N:D:MAX_CE or N:D:MAX_CE:SHARD:NSHARDS (use - for no MAX_CE)",
    )
    args = ap.parse_args()

    if not args.drat_trim or not os.path.isfile(args.drat_trim):
        sys.exit("drat-trim binary not found; install it on PATH or pass --drat-trim")
    if not args.lrat_check or not os.path.isfile(args.lrat_check):
        sys.exit("lrat-check binary not found; install it on PATH or pass --lrat-check")

    parsed_cases = [parse_case_spec(spec) for spec in args.cases]
    temp_ctx = (
        tempfile.TemporaryDirectory(prefix="median_drat_cert_")
        if args.work_dir is None
        else None
    )
    work_root = Path(temp_ctx.name) if temp_ctx is not None else Path(args.work_dir)
    work_root.mkdir(parents=True, exist_ok=True)
    results = []
    try:
        for n, d, max_ce, shard in parsed_cases:
            r = certify_case(
                args.sortforge,
                args.drat_trim,
                args.lrat_check,
                n,
                d,
                max_ce,
                args.threads,
                args.timeout,
                work_root,
                not args.keep_files,
                shard,
            )
            results.append(r)
            print(
                f"CERTIFIED {r['tag']:14s}: cubes={r['cubes_verified']:4d} "
                f"(DRAT+LRAT 100%) solve={r['solve_sec']:6.2f}s check={r['verify_wall_sec']:6.2f}s "
                f"drat={r['total_drat_bytes']/1e6:7.2f}MB lrat={r['total_lrat_bytes']/1e6:7.2f}MB "
                f"sha256={r['manifest_sha256'][:16]}",
                flush=True,
            )
    finally:
        if temp_ctx is not None:
            temp_ctx.cleanup()

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
