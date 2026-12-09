# Verified Two-Tier Shuffle-Minimal Networks (`tier-forge`)

19 Pareto-optimal, formally verified (`2^N` exhaustive / CaDiCaL UNSAT) CPU SIMD and GPU multi-item warp networks synthesized under real two-tier communication cost models.

## 1. CPU SIMD — Single-Shuffle Permutation Bus (`simd-2reg`) & Cross-128b Minimal (`simd-1reg`)

Live single-core x86 benchmark (`AVX2 / SSE4.1`, 100k random `int32` arrays, 0 failures):

| Record / Kernel | Model | Shuffles | Blends | Baseline | Live CPU Time | Speedup |
|---|---|---:|---:|---|---:|---:|
| `simd2_2x4_sort_r7.json` | `2x4=8` Sort (SSE4.1/NEON) | **6** (**Exact: 5 UNSAT**) | 4 | Bitonic `2x4` (11 shfl) | **3.28 ns** (`304.5M/s`) | **`1.37x` vs Bitonic**, `20.3x` vs `std::sort` |
| `simd2_2x4_topk4_r4.json` | `2x4=8 -> Top-4` (SSE4.1/NEON) | **3** (**Exact: 2 UNSAT**) | **0** | Bitonic `8->Top4` (7 shfl) | — | Zero-blend cyclic Top-4 |
| `simd2_2x4_topk2_r4.json` | `2x4=8 -> Top-2` (SSE4.1/NEON) | **3** | 3 | Bitonic `8->Top2` | — | Verified `2^8` |
| `simd2_2x8_topk4_r8.json` | `2x8=16 -> Top-4` (AVX2) | **7** | 6 | Bitonic `16->Top4` | — | Verified `2^16` |
| `simd2_2x8_topk8_r8_1cross.json` ($\mathbb{Z}_2 \times \mathbb{Z}_4$ Cayley) | `2x8=16 -> Top-8` (AVX2) | **7** (**6** `vpshufd` + **1** `vperm2i128`!) | **0** | Bitonic `16->Top8` (13 shfl) | **5.09 ns** (`196.3M/s`) | **`2.02x` vs Bitonic**, `41.5x` vs `std::nth_element`, `2^16` UNSAT |
| `simd2_2x16_topk16_r16_3cross.json` ($\mathbb{Z}_4 \times \mathbb{Z}_4$ Cayley) | `2x16=32 -> Top-16` (AVX-512) | **15** (**12** `vpshufd` + **3** cross-128b!) | **0** | Bitonic `32->Top16` (29 shfl) | — | **Exact optimal (`R<L` impossible)**, `2^32` UNSAT |
| Cyclic Top-8 + `simd1_L8_sort_d6_c1.json` | `2x8=16 -> Sorted Top-8` (AVX2) | **13** (2 cross-128b) | 6 | Bitonic `16->STop8` (16 shfl) | **9.78 ns** (`102.3M/s`) | **`1.20x` vs Bitonic**, `26.7x` vs `std::partial_sort` |
| `simd1_L8_sort_d6_c1.json` | `1x8=8` Sort (AVX2) | **6** (**1** cross-128b + 5 `vpshufd`) | 6 | Bitonic `1x8` | — | Optimal depth 6 & 1 cross-128b |
| `simd1_L8_stopk4_d6_c1.json` | `1x8=8 -> Sorted Top-4` (AVX2) | **6** (**Exact: `D=5` UNSAT**, **1** cross-128b) | 6 | Bitonic `1x8` | — | 20 CEs, 5 `vpshufd` + 1 `vpermd` |
| `simd1_L8_stopk2_d5_c1.json` | `1x8=8 -> Sorted Top-2` (AVX2) | **5** (**Exact: `D=4` UNSAT**, **1** cross-128b) | 5 | Bitonic `1x8` | — | 17 CEs, 4 `vpshufd` + 1 `vpermd` |
| `simd1_L8_topk4_d4_c1.json` | `1x8=8 -> Top-4` (AVX2) | **4** (**Exact: `D=3` UNSAT**, **1** cross-128b) | 4 | Bitonic `1x8` | — | 15 CEs, 3 `vpshufd` + 1 `vperm2i128` |
| `simd1_L8_topk2_d4_c1.json` | `1x8=8 -> Top-2` (AVX2) | **4** (**Exact: `D=3` UNSAT**, **1** cross-128b) | 4 | Bitonic `1x8` | — | 14 CEs, 3 `vpshufd` + 1 `vpermd` |

**General Theorem (Exact-Optimal $\mathbb{Z}_{L/4} \times \mathbb{Z}_4$ Zero-Blend Cyclic Top-L Filter):** For any vector width `L` (`4` SSE/NEON, `8` AVX2, `16` AVX-512, `32` SVE), alternating `lo = min(r0, r1); hi = max(r0, r1); r0 = lo; r1 = cyc_step(hi)` over `L` rounds using `L - L/4` 1-cycle intra-lane `vpshufd`s and only `L/4 - 1` cross-128b shuffles (**0 blends**, **0 constant vector registers**) extracts the exact `Top-L` of `2L` elements. Moreover, by pigeonhole on `[1, 0, ..., 0]` vs `[1, ..., 0, ..., 1]`, `R = L` rounds (`L - 1` shuffles, `L/4 - 1` cross-128b) is **strictly exact-minimum** for any zero-blend 2-register `Top-L` filter.

## 2. GPU Multi-Item Warp Two-Tier (`warp-tier`)

| Record | Layout | Task | Single-Reg Shuffles | Schedule | Notes / Live H100 Finding |
|---|---|---|---:|---|---|
| `warp_4x2_topk4_r4.json` | `4 lanes x 2 regs` | `8 -> Top-4` | **4** | `[3, 2, 1, 3]` | Exact sub-warp Top-4 |
| `warp_4x2_stopk4_r5.json` | `4 lanes x 2 regs` | `8 -> Sorted Top-4` | **5** | `[2, 1, 2, 1, 2]` | Exact sub-warp Sorted Top-4 |
| `warp_4x2_sort_r5.json` | `4 lanes x 2 regs` | `8 -> Sort` | **5** | `[1, 2, 3, 3, 1]` | Exact sub-warp Sort |
| `warp_8x2_topk8_r7.json` | `8 lanes x 2 regs` | `16 -> Top-8` | **7** (vs 10 Bitonic) | `[7, 4, 2, 1, 7, 7, 4]` | Live H100 ILP lesson: 7 serial 1-shfl stages (`0.250 ms`) lose to 5 dual-issue 2-shfl stages (`0.137 ms`) — stage depth beats raw shuffle count on Hopper warps. |
| `warp_8x2_topk8_r8.json` | `8 lanes x 2 regs` | `16 -> Top-8` | 8 | `[1, 1, 2, 2, 1, 1, 4, 4]` | Doubled-mask two-tier baseline |
| `warp_8x2_stopk8_r11.json` | `8 lanes x 2 regs` | `16 -> Sorted Top-8` | **11** | `[7, 3, 2, 3, 1, 7, 2, 3, 4, 3, 1]` | `2^16` verified |
| `warp_8x2_sort_r12.json` | `8 lanes x 2 regs` | `16 -> Sort` | **12** | `[1, 1, 2, 2, 1, 1, 4, 4, 2, 2, 1, 1]` | `2^16` verified full two-tier warp sort |
