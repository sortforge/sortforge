# sortforge

Find, prove, and verify small comparator networks.

`sortforge` hunts smaller and shallower sorting, median, and top-k networks, proves lower bounds with checkable SAT and Lean 4 proofs (including exact median depth optimality `DM(1..16)` and optimal-depth size `M_6(10) = 24`, `M_7(12) = 29`), synthesizes Pure-XOR GPU warp and constant-stride CKKS FHE networks, and verifies networks exhaustively. Written in Rust and CUDA with CaDiCaL (and optional Kissat via `--features kissat`).

## Build

```bash
./scripts/build-cadical.sh
cargo build --release
```

Pure Rust builds with `cargo build --release --no-default-features`.

## Usage

```bash
# Verify a network across all 2^N inputs
./target/release/sortforge verify median records/world_records/Median_61_323_20.json

# Prove median depth lower bounds with CNF + DRAT proofs
./target/release/sortforge prove-depth median 10 5 --drat-dir /tmp/dm10

# Synthesize Pure-XOR GPU warp networks (supports --sorted-blocks and --stream-k)
./target/release/sortforge xor-forge topk:8 32 5 --sorted-blocks 8 --pow2

# Synthesize constant-stride CKKS SIMD FHE networks
./target/release/sortforge stride-forge trimmed:2 12 6 --prefix sorted4
```

## Layout

- `src/`, `cuda/` — Search engine, SAT prover, Pure-XOR / constant-stride synthesizers, and exact verifier.
- `proofs/` — Machine-checked Lean 4 theorems for median optimality (`0 sorry`).
- `records/` — Verified world records, optimal small-`N` networks, oblivious TFHE/MPC selection networks, CKKS SIMD networks, and baselines.
- `scripts/` — Build scripts and standalone C++/Python proof and network verifiers.
