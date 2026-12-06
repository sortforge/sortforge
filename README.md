# sortforge

A fast Rust + CUDA + CaDiCaL tool for synthesizing, optimizing, and verifying sorting and median comparator networks up to `N = 64`.

## How it works

By the 0-1 principle, a comparator network works on all inputs iff it works on all $2^N$ binary vectors. Directly testing $2^N$ is impossible past `N ~ 26`, so `sortforge` combines four complementary techniques:

- **Prefix compression (`cluster.rs`):** Freezes the first part of a network and computes the exact set of binary states that survive it via connected-component merging. For median networks, it prunes unreachable Hamming weights during every merge, keeping exact state sets small even at `N = 64`.
- **Valid-network surfing (`surf64.rs`, `cuda/sortforge_surf64.cu`):** Evolves the tail while staying strictly valid on every surviving state, evaluated 64-at-a-time in `u64` registers (or 1 warp per island on GPU). Failing states get promoted to the front of the test queue so invalid mutations abort immediately. Islands can temporarily cross a `+1` depth bridge to drop a comparator, then bias mutations onto the critical path to snap depth back down.
- **Exact SAT tail synthesis (`super_sat.rs`):** Hands the surviving states to an in-process CaDiCaL solver using Wang/Codish layer-parallel encodings, wire-window minimization, and incremental cardinality tightening to synthesize optimal tails.
- **Cross-pollination & verification (`xpollinate.rs`, `sat.rs`):** Squeezes extra networks from existing ones via SAT dead-gate pruning, `N -> N-1` wire-fixing, and sorter-to-median projection, and verifies full networks across all $2^N$ inputs via exact cluster enumeration or CaDiCaL UNSAT proofs.

## Build

Zero external Rust crates. CaDiCaL is optional (`--no-default-features` builds pure Rust).

```bash
# Optional: build local CaDiCaL static library for SAT synthesis and verification
./scripts/build-cadical.sh

# Build sortforge
cargo build --release

# Optional: build CUDA surfer (requires nvcc)
./scripts/build-gpu.sh
```

## Usage

```bash
# Local search on the tail of a seed network (CPU)
./target/release/sortforge surf median 48 180 \
  --seed records/world_records/Median_48_233_17.json \
  --prefix-len 119 --sym 0 --max-depth 17 --escape 4000

# Export prefix states for the CUDA surfer and run on GPU
./target/release/sortforge export median 61 /tmp/m61.bin \
  --seed records/world_records/Median_61_323_20.json --prefix-len 204 --sym 0
./target/sortforge_surf64 /tmp/m61.bin 120 ./gpu_out --max-depth 20 --escape 4000

# Exact SAT tail synthesis with incremental size minimization
./target/release/sortforge super-sat sort 28 7 120 \
  --seed Sort_28_159_13.json --prefix-len 83 --sym 1 --min-size

# Prune dead gates, reduce N -> N-1 by wire-fixing, or project Sorter -> Median
./target/release/sortforge xpollinate median records/world_records/Median_38_171_15.json

# Exact 2^N verification
./target/release/sortforge verify median records/world_records/Median_61_323_20.json
```

Independent clean-room verifiers live in `scripts/` (`verify_exact_median.cpp` and `verify_sat.py`). Verified networks discovered with `sortforge` are archived in [`records/world_records/`](records/world_records/README.md).

## Layout

```text
src/
  cluster.rs               # Exact connected-component & weight-windowed prefix enumerator
  main.rs                  # CLI (surf, super-sat, xpollinate, export, verify)
  network.rs               # CE/Op primitives, depth & critical-path analysis, JSON/bin I/O
  sat.rs                   # CaDiCaL C FFI, cardinality counters, exact Tseitin verifier
  super_sat.rs             # Wang/Codish layer-parallel SAT tail synthesizer
  surf64.rs                # Multi-threaded u64 valid-manifold surfer
  xpollinate.rs            # Dead-gate pruning, N -> N-1 wire-fixing, Sorter -> Median cone
cuda/
  sortforge_surf64.cu      # 1-warp-per-island CUDA valid-manifold surfer
scripts/
  build-cadical.sh         # Builds arminbiere/cadical locally
  build-gpu.sh             # Compiles the CUDA surfer
  verify_exact_median.cpp  # Standalone C++17 exact 2^N median verifier
  verify_sat.py            # Standalone Tseitin CNF + CaDiCaL verifier
records/
  world_records/           # Verified networks in SorterHunter JSON format
```
