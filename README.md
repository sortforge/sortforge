# sortforge

Find, prove, and verify comparator networks — both classical optimal/record networks and hardware-constrained networks for GPU warps, Hopper/Blackwell DPX, CKKS SIMD FHE, and TFHE/MPC.

Written in pure Rust and CUDA with CaDiCaL (and optional Kissat via `--features kissat`), plus machine-checked Lean 4 proofs (`0 sorry`) sealing exact median depth optimality `DM(1..16)` and optimal-depth size `M_6(10) = 24`, `M_7(12) = 29`.

## Build

```bash
./scripts/build-cadical.sh
cargo build --release
```

Pure Rust (no SAT FFI) builds with `cargo build --release --no-default-features`.

## Usage

```bash
# Verify a classical or 3-input DPX network across all 2^N inputs
./target/release/sortforge verify median records/world_records/Median_61_323_20.json
./target/release/sortforge verify dpx    records/dpx/Sort_8_D4_I32.json

# Prove median depth lower bounds with CNF + DRAT proofs
./target/release/sortforge prove-depth median 10 5 --drat-dir /tmp/dm10

# Synthesize Pure-XOR GPU warp networks (--sorted-blocks, --stream-k, --pow2)
./target/release/sortforge xor-forge topk:8 32 5 --sorted-blocks 8 --pow2

# Synthesize constant-stride CKKS SIMD FHE networks
./target/release/sortforge stride-forge trimmed:2 12 6 --prefix sorted4

# Synthesize Hopper/Blackwell 3-input DPX sorting and merging networks
./target/release/sortforge dpx-forge sort 6 3 --max-insns 20 --out /tmp/dpx_sort6.json
```

## Layout

- `src/` — Core model (`network.rs`, `sat.rs`) organized into four pillars:
  - `verify/` — Exact `ClusterGroup64` and bit-parallel `surf64` verifiers.
  - `search/` — Evolutionary, CEGIS, and SAT local-search optimizers (`cegis_surf`, `super_sat`, `xpollinate`).
  - `prove/` — Exact lower-bound SAT/DRAT prover (`median.rs`).
  - `forge/` — Hardware-constrained SAT synthesizers (`xor.rs`, `stride.rs`, `dpx.rs`).
- `cuda/` — GPU bit-parallel evaluator (`sortforge_surf64.cu`).
- `proofs/` — Machine-checked Lean 4 median optimality theorems (`0 sorry`) and audited sharded proof certificates.
- `records/` — Verified classical and hardware-constrained network catalog ([index](records/README.md)).
- `scripts/` — Build scripts and standalone C++/Python proof and network verifiers.
