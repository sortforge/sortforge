# sortforge

Comparator network synthesis, formal optimality proving, and code generation in zero-dependency Rust, CUDA, and CaDiCaL.

`sortforge` searches for minimal-size and minimal-depth data-oblivious networks up to `N = 64`, proves exact lower bounds with independently verifiable DRAT and Lean 4 certificates, and exports verified circuits for branchless SIMD, GPU warps, and encrypted computation.

## Build

```bash
./scripts/build-cadical.sh
cargo build --release
```

Pure Rust builds with `cargo build --release --no-default-features`.

## Usage

```bash
# Verify any network across all 2^N inputs
./target/release/sortforge verify median records/world_records/Median_61_323_20.json

# Prove exact lower bounds with CNF + DRAT certificates
./target/release/sortforge prove-depth median 10 5 --drat-dir /tmp/dm10

# Synthesize hardware-topology Pure-XOR circuits
./target/release/sortforge xor-forge topk:8 32 11 --pow2

# Export pruned circuits with built-in 0-1 Principle tests
./target/release/sortforge codegen sort records/optimal_sort/Sort_16_61_9.json --target cuda-sort
```

## Layout

- `src/`, `cuda/` — Synthesizer, SAT prover, Pure-XOR solver, verifier, and codegen.
- `proofs/`, `tools/` — Lean 4 reduction theorems and standalone DRAT proof checker.
- `records/` — Verified world records, optimal small-`N` networks, and generated circuits.
- `scripts/` — Build helpers and independent clean-room verifiers.
