# sortforge

Find, prove, and verify small comparator networks.

`sortforge` hunts smaller and shallower sorting, median, and top-k networks, proves lower bounds with checkable SAT and Lean 4 proofs, and verifies networks exhaustively. Written in Rust and CUDA with CaDiCaL.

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

# Synthesize Pure-XOR butterfly networks
./target/release/sortforge xor-forge topk:8 32 11 --pow2
```

## Layout

- `src/`, `cuda/` — Search engine, SAT prover, Pure-XOR synthesizer, and exact verifier.
- `proofs/` — Lean 4 theorems for median optimality.
- `records/` — Verified world records, optimal small-`N` networks, oblivious selection networks, and baselines.
- `scripts/` — Build scripts and standalone C++/Python proof and network verifiers.
