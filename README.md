# sortforge

Fast comparator network synthesis, formal optimality proving, and hardware codegen in Rust, CUDA, and CaDiCaL.

Data-oblivious comparator networks run the exact same compare-and-swap schedule on every input. That makes them ideal anywhere branches are expensive or forbidden: GPU warp kernels, homomorphic encryption, multi-party computation, and branchless SIMD filters. `sortforge` finds smaller and shallower networks than classical textbook constructions, proves lower bounds with machine-checkable certificates, and compiles verified circuits straight into production targets.

## Core capabilities

**Network discovery** — Evolves and SAT-synthesizes `Sort`, `Median`, `Top-k`, `Halver`, and `TrimmedMean` networks up to `N = 64` across CPU and CUDA. Includes dozens of new verified world records in `records/world_records/`.

**Certified optimality proofs** — Proves exact depth and size-at-depth lower bounds for median networks, including the first new median optimality results since Smith 1996: `DM(10) = 6`, `DM(11) = 8`, `DM(12) = 7`, and `M_6(10) = 24`. Every SAT refutation emits paired CNF and DRAT proofs checked by an independent verifier, while the general reduction theorems are formalized in Lean 4 with zero `sorry`.

**GPU and FHE circuit compilation** — Synthesizes hardware-native Pure-XOR schedules for CUDA warp shuffles and CKKS SIMD rotations, plus half-gate pruned circuits for Zama `TFHE-rs` and `MP-SPDZ`. Real encrypted `TFHE-rs` benchmarks in `benches/tfhe_bench/` run **1.33× to 3.60× faster** than Bitonic Sort on `N = 16`, and generated code ships with built-in 0-1 Principle proof tests.

## Quick start

```bash
./scripts/build-cadical.sh
cargo build --release

./target/release/sortforge verify median records/world_records/Median_61_323_20.json
./target/release/sortforge prove-depth median 10 5 --drat-dir /tmp/dm10
./target/release/sortforge fhe-gpu-suite records/gpu_fhe
./target/release/sortforge codegen topk:8 records/oblivious/Top8_64_249_16.json --target tfhe
```

## Layout

- `src/` and `cuda/` — Core Rust synthesizer, SAT prover, Pure-XOR solver, codegen, and CUDA surfer.
- `proofs/` and `tools/` — Lean 4 formalization and standalone C++17 DRAT proof checker.
- `records/` — Verified world records, optimal small-`N` sorters, oblivious selection networks, and GPU/FHE kernels.
- `benches/` and `scripts/` — Real `TFHE-rs` benchmark harness, build scripts, and independent verifiers.
