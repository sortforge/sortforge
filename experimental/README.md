# Experimental Hardware & Protocol Prototypes (`experimental/`)

This directory holds hardware- and protocol-constrained comparator network catalogs, GPU/SIMD/FHE/MPC prototypes, and benchmark harnesses generated with `sortforge`.

All JSON circuits in `experimental/records/` are functionally verified over their binary input or precondition state spaces. **Wall-clock performance depends heavily on target microarchitecture, compiler codegen, register pressure, and surrounding kernel bottlenecks**; treat benchmark numbers in subdirectories as micro-kernel measurements rather than guaranteed end-to-end production speedups.

## Contents

- `records/` — 9 specialized circuit catalogs:
  - [`dpx/`](experimental/records/dpx/) — 3-input `Sort3` DPX networks (`sm_90+`), `ByzTrim3`, and 3-input merges.
  - [`warp/`](experimental/records/warp/) — CUDA 32-lane Pure-XOR warp and multi-item ILP sorting/Top-K networks.
  - [`wave64/`](experimental/records/wave64/) — AMD ROCm 64-lane Pure-XOR sorting, median, and Top-K networks.
  - [`stream/`](experimental/records/stream/) — Stateful streaming Top-K and Half-Mirror multi-warp merges.
  - [`crossbar/`](experimental/records/crossbar/) — AVX-512, AVX2 Cayley, ARM64 NEON, and Half-CE scalar networks.
  - [`tier/`](experimental/records/tier/) — Two-tier shuffle-minimal CPU SIMD and multi-item GPU warp networks.
  - [`window/`](experimental/records/window/) — Precondition-aware 1D/2D/3D sliding-window and joint multi-pixel medians.
  - [`ckks/`](experimental/records/ckks/) — Constant-stride CKKS SIMD FHE networks, `map_b` decimated medians, and `PG(2,q)` Singer halvers.
  - [`oblivious/`](experimental/records/oblivious/) — Half-CE dead-output-pruned networks for TFHE-rs and MPC (`MP-SPDZ`).
- `experimental/cuda/` — GPU bit-parallel evaluators and surfers (`sortforge_surf64.cu`, `sortforge_surf64_v2.cu`, `sortforge_repair64.cu`).
- `sim/` — Compiled-C GPU-less CUDA SASS simulator (`sfsim`).
- `scripts/` — Hardware/protocol benchmark harnesses, codelet emission tests, and Google HEIR MLIR lowering prototype.
