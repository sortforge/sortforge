# sortforge

A zero-dependency Rust + CUDA + CaDiCaL engine for synthesizing, formally proving optimal, and compiling **data-oblivious comparator networks** (`Sort`, `Median`, `Top-k`, `Halver`, `TrimmedMean`) up to `N = 64` — targeting **combinatorial optimality proofs**, **GPU warp kernels**, and **FHE / MPC circuits**.

---

## What it does

### 1. World-Record Network Discovery (`N ≤ 64`)
Combines exact prefix-state compression, multi-core/CUDA valid-manifold surfing (`surf` / `cegis-surf`), layer-parallel SAT tail synthesis (`super-sat`), and wire-fixing cross-pollination (`xpollinate`). Verified world records (`Sort_58..61`, `Median_38..64`) and oblivious selection libraries live in [`records/`](records/).

### 2. Machine-Certified Optimality Proofs (`prove-depth`)
Proves exact depth and size-at-depth optimality for median networks via exact 2-slice prefix subsumption, one-sided monotone SAT encodings, multi-layer backward-cone pruning, and adaptive back-to-front Cube-and-Conquer.

- **First new median optimality proofs since Smith (1996):** `DM(10) = 6`, `DM(11) = 8`, `DM(12) = 7`, and `M_6(10) = 24`.
- **End-to-end verification:** Every SAT leaf exports paired `.cnf` + `.drat` proofs verified by an independent clean-room RUP/DRAT checker (`tools/check_drat.cpp`), and the universal reduction lemmas (monotonicity, `0↔1` duality, left-to-right tail standardization, sorted-vector pinning, dead-edge elimination) are formally checked in Lean 4 ([`proofs/MedianOptimality.lean`](proofs/MedianOptimality.lean), zero `sorry`).

### 3. GPU Warp & FHE / MPC Circuit Synthesis (`xor-forge`, `fhe-gpu-suite`, `codegen`)
Synthesizes and `2^N`-verifies hardware-native circuits that replace generic Bitonic Sort in production GPU and cryptographic workloads:

- **CUDA GPUs (`__shfl_xor_sync` & register sort):** Pure-XOR warp-native `Top-k` networks (cutting warp shuffles by **27–57%** for `N = 16, 32, 64` MoE routing) and straight-line optimal descending `Sort<N>` register networks (cutting **21–25%** of register swaps vs. Bitonic).
- **FHE (Zama `TFHE-rs` & OpenFHE CKKS) and MPC (`MP-SPDZ`):** Exact backward-cone Half-CE (`min`/`max`-only 1-CMUX) pruning and 2-rotation CKKS SIMD schedules. Measured on real encrypted `TFHE-rs` (`FheUint8`, `N = 16`, see [`benches/tfhe_bench/`](benches/tfhe_bench/)):
  - Optimal `Sort(16)` vs. Bitonic: **1.33× faster** (drop-in)
  - Half-CE `Median(16)`: **1.86× faster**
  - Half-CE `TopK4(16)` / `TopK2(16)`: **2.11× / 3.60× faster**
- **Self-verifying codegen:** Exported `TFHE-rs`, CUDA, C, PyTorch, OpenFHE CKKS, and MP-SPDZ outputs embed an exhaustive `2^N` Knuth 0-1 Principle proof test (`N ≤ 16`) so downstream reviewers get instant zero-trust equivalence checks in CI.

---

## Quick Start

```bash
# Optional: build local CaDiCaL static library (pure-Rust build works with --no-default-features)
./scripts/build-cadical.sh

# Build sortforge
cargo build --release

# Verify any network on all 2^N inputs (exhaustive or CaDiCaL UNSAT)
./target/release/sortforge verify median records/world_records/Median_61_323_20.json

# Reproduce a certified median depth optimality proof with paired CNF + DRAT output
./target/release/sortforge prove-depth median 10 5 --drat-dir /tmp/dm10_certs

# Generate & formally 2^N-verify the CUDA + OpenFHE CKKS + TFHE-rs Top-k suite
./target/release/sortforge fhe-gpu-suite records/gpu_fhe

# Emit production code with Half-CE pruning and built-in 0-1 Principle proof tests
./target/release/sortforge codegen sort records/optimal_sort/Sort_16_61_9.json --target cuda-sort
./target/release/sortforge codegen topk:8 records/oblivious/Top8_64_249_16.json --target tfhe
```

---

## Repository Map

```text
src/               Core Rust engine (surf, cegis-surf, super-sat, prove-depth, xor-forge, codegen, verify)
cuda/              1-warp-per-island CUDA valid-manifold surfer
proofs/            Lean 4 formalization of universal median reduction & standardization theorems
tools/             Clean-room independent C++17 RUP/DRAT proof verifier
benches/           Real encrypted Zama TFHE-rs wall-clock benchmark harness
records/
  world_records/   New verified Sort & Median world records (SorterHunter JSON)
  optimal_sort/    Verified optimal/best-known small-N sorting networks (N = 5..16, 32, 52, 64)
  oblivious/       Verified Halver, Top-k, and TrimmedMean circuits (N = 16..64)
  gpu_fhe/         2^N-verified CUDA (.cuh), OpenFHE CKKS (.hpp), and TFHE-rs (.rs) Top-k kernels
scripts/           CaDiCaL/CUDA build scripts and standalone clean-room C++/Python verifiers
```
