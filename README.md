# sortforge

Find, prove, and compile small comparator networks.

`sortforge` hunts smaller and shallower sorting, median, and top-k networks up to `N = 64`, proves lower bounds with checkable SAT and Lean 4 proofs, and outputs ready-to-use code for SIMD, GPUs, and FHE. Written in Rust and CUDA with CaDiCaL.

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

# Prove median depth lower bounds with CNF + DRAT proofs
./target/release/sortforge prove-depth median 10 5 --drat-dir /tmp/dm10

# Find Pure-XOR circuits for GPU warps and CKKS SIMD
./target/release/sortforge xor-forge topk:8 32 11 --pow2

# Export pruned code with built-in 0-1 Principle tests
./target/release/sortforge codegen sort records/optimal_sort/Sort_16_61_9.json --target cuda-sort
```

## Layout

- `src/`, `cuda/` — Search engine, SAT prover, Pure-XOR solver, verifier, and codegen.
- `proofs/`, `tools/` — Lean 4 theorems and standalone DRAT proof checker.
- `records/` — Verified world records, optimal small-`N` networks, and generated circuits.
- `scripts/` — Build scripts and independent verifiers.
