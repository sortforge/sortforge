# Verified Two-Tier Shuffle-Minimal Networks (`tier-forge`)

Formally verified (`2^N` exhaustive) CPU SIMD and GPU multi-item warp networks synthesized under real two-tier communication cost models.

## 1. CPU SIMD — Single-Shuffle Permutation Bus (`simd-2reg`) & Cross-128b Minimal (`simd-1reg`)

Live single-core x86 benchmark (`i3-12100`, AVX2 / SSE4.1, 100k random `int32` arrays, 0 failures):

| Record / Kernel | Model | Shuffles | Blends | Baseline | Live CPU Time | Speedup |
|---|---|---:|---:|---|---:|---:|
| `simd2_2x4_sort_r7.json` | `2x4=8` Sort (SSE4.1/NEON) | **6** (**Exact: 5 UNSAT**) | 4 | Bitonic `2x4` (11 shfl) | **3.28 ns** (`304.5M/s`) | **`1.37x` vs Bitonic**, `20.3x` vs `std::sort` |
| `simd2_2x8_topk8_r8.json` (1-cross-lane `vpshufd`+`vperm2i128`) | `2x8=16 -> Top-8` (AVX2) | **7** (only **1** cross-128b!) | **0** | Bitonic `16->Top8` (13 shfl) | **5.09 ns** (`196.3M/s`) | **`2.02x` vs Bitonic**, `41.5x` vs `std::nth_element` |
| Cyclic Top-8 + `simd1_L8_sort_d6_c1.json` | `2x8=16 -> Sorted Top-8` (AVX2) | **13** (2 cross-128b) | 6 | Bitonic `16->STop8` (16 shfl) | **9.78 ns** (`102.3M/s`) | **`1.20x` vs Bitonic**, `26.7x` vs `std::partial_sort` |
| `simd1_L8_sort_d6_c1.json` | `1x8=8` Sort (AVX2) | **6** (**1** cross-128b + 5 `vpshufd`) | 6 | Bitonic `1x8` | — | Matches optimal depth 6 & 1 cross-128b |

**General Theorem (Zero-Blend Cyclic Top-L Filter):** For any vector width `L` (`8` AVX2, `16` AVX-512, `32` SVE), alternating `lo = min(r0, r1); hi = max(r0, r1); r0 = lo; r1 = cyc_step(hi)` over an `L`-cycle (using `L - L/4` 1-cycle `vpshufd`s and only `L/4 - 1` cross-128b shuffles, **0 blends**, **0 constant vector registers**) extracts the exact `Top-L` of `2L` elements in `r0`.

## 2. GPU Multi-Item Warp Two-Tier (`warp-tier`)

| Record | Layout | Task | Single-Reg Shuffles | Schedule | Live H100 Finding |
|---|---|---|---:|---|---|
| `warp_8x2_topk8_r7.json` | `8 lanes x 2 regs` | `16 -> Top-8` | **7** (vs 10 Bitonic) | `[7, 4, 2, 1, 7, 7, 4]` | `0.250 ms` vs `0.137 ms` Bitonic: **ILP lesson** — 7 serial 1-shfl stages lose to 5 dual-issue 2-shfl stages on Hopper (`sm_90`), proving stage depth beats raw shuffle count on GPU warps. |
| `warp_8x2_topk8_r8.json` | `8 lanes x 2 regs` | `16 -> Top-8` | 8 | `[1, 1, 2, 2, 1, 1, 4, 4]` | Doubled-mask two-tier baseline |
