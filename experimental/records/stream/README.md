# Verified Stateful Streaming Top-K & Multi-Way Top-K Merge Networks (`stream-forge`)

> **FAISS `WarpSelect` & `BlockSelect` Update (+15 circuits, 47 total):** See [`FAISS_WARPSELECT.md`](FAISS_WARPSELECT.md) for verified streaming queue merges (`Q8/16/32+B32`) and multi-warp Dual-Issue ILP `BlockSelect` schedules (`4×32` & `8×16` = **`3.00×`** vs Bitonic).

32 Pareto-optimal networks exhaustively verified over 100% of their precondition 0-1 state space (`(BLK+1)^M · 2^B` for streaming invariants, `(K+1)^M` for `M`-way merges).

## 1. Half-Mirror Pure-XOR Multi-Way Top-K Merge (`M` sorted runs of `K` -> global `Top-K`)

General construction: for power-of-2 `M, K`, halving via XOR half-mirror `mask = span - 1` interleaved with `log2(K)`-stage Bitonic intra-block merges solves unordered `M×K -> Top-K` in **`(log2(M) - 1)·log2(K) + log2(M)`** shuffles (and sorted `Top-K` with `+log2(K)` shuffles).

| File | Task | `N` | Shuffles `D` | Masks | States Verified | Notes |
|---|---|---:|---:|---|---:|---|
| `mmerge_2x4_u_xor_d1.json` | `2x4 -> Top-4` | 8 | **1** | `[7]` | 25 | Exact optimal |
| `mmerge_2x4_xor_d3.json` | `2x4 -> Sorted Top-4` | 8 | **3** | `[7, 2, 1]` | 25 | Exact (`D=2` UNSAT) |
| `mmerge_2x8_u_xor_d1.json` | `2x8 -> Top-8` | 16 | **1** | `[15]` | 81 | Exact optimal |
| `mmerge_2x8_xor_d4.json` | `2x8 -> Sorted Top-8` | 16 | **4** | `[15, 4, 2, 1]` | 81 | Exact optimal |
| `mmerge_2x16_u_xor_d1.json` | `2x16 -> Top-16` | 32 | **1** | `[31]` | 289 | Exact optimal |
| `mmerge_2x16_xor_d5.json` | `2x16 -> Sorted Top-16` | 32 | **5** | `[31, 8, 4, 2, 1]` | 289 | Exact optimal |
| `mmerge_4x4_u_xor_d4.json` | `4x4 -> Top-4` | 16 | **4** | `[15, 2, 4, 7]` | 625 | Exact (`D=3` UNSAT, matches classical) |
| `mmerge_4x4_xor_d6.json` | `4x4 -> Sorted Top-4` | 16 | **6** | `[15, 2, 1, 4, 7, 1]` | 625 | Exact (`D=5` UNSAT) |
| `mmerge_4x8_u_xor_d5.json` | `4x8 -> Top-8` | 32 | **5** | `[31, 4, 2, 1, 15]` | 6,561 | vs 9 Bitonic (**1.80×** fewer shfl) |
| `mmerge_4x8_xor_d8.json` | `4x8 -> Sorted Top-8` | 32 | **8** | `[31, 4, 2, 1, 15, 4, 2, 1]` | 6,561 | Used in multi-warp GPU `TOP_K` (**3.3–8.3×** H100) |
| `mmerge_8x4_u_xor_d7.json` | `8x4 -> Top-4` | 32 | **7** | `[31, 2, 1, 15, 2, 1, 7]` | 390,625 | vs 12 Bitonic (**1.71×** fewer shfl) |
| `mmerge_8x4_xor_d9.json` | `8x4 -> Sorted Top-4` | 32 | **9** | `[31, 2, 1, 15, 2, 1, 7, 2, 1]` | 390,625 | Used in 8-warp GPU `TOP_K` |
| `mmerge_4x16_u_xor_d6.json` | `4x16 -> Top-16` | 64 | **6** | `[63, 8, 4, 2, 1, 31]` | 83,521 | vs 11 Bitonic (**1.83×** fewer shfl) |
| `mmerge_4x16_xor_d10.json` | `4x16 -> Sorted Top-16` | 64 | **10** | `[63, 8, 4, 2, 1, 31, 8, 4, 2, 1]` | 83,521 | Outer `mask=63` folds in-register from smem |

## 2. Classical & SM90 DPX Multi-Way Top-K Merge

| File | Task | Backend | Depth `D` | Optimal? | Cost |
|---|---|---|---:|---|---|
| `mmerge_2x4_u_ce_d1.json` | `2x4 -> Top-4` | Classical | **1** | **Exact optimal** | 4 CEs |
| `mmerge_2x4_ce_d3.json` | `2x4 -> Sorted Top-4` | Classical | **3** | **Exact (`D=2` UNSAT)** | 8 CEs |
| `mmerge_2x4_dpx_d2.json` | `2x4 -> Sorted Top-4` | SM90 DPX | **2** | **Exact** (beats classical `D=3`!) | `4 Sort3 + 2 Sort2` (**14 live insns**) |
| `mmerge_3x4_u_dpx_d2.json` | `3x4 -> Top-4` | SM90 DPX | **2** | **Exact** (`classical D=2` UNSAT!) | `7 Sort3` (**16 live insns** vs 30 classical) |
| `mmerge_3x4_dpx_d3.json` | `3x4 -> Sorted Top-4` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `7 Sort3 + 4 Sort2` (24 live insns) |
| `mmerge_3x4_u_ce_d3.json` | `3x4 -> Top-4` | Classical | **3** | **Exact (`D=2` UNSAT)** | 15 CEs |
| `mmerge_3x4_ce_d5.json` | `3x4 -> Sorted Top-4` | Classical | **5** | **Exact (`D=4` UNSAT)** | 15 CEs |
| `mmerge_4x4_u_dpx_d3.json` | `4x4 -> Top-4` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `13 Sort3 + 2 Sort2` (33 live insns) |
| `mmerge_4x4_u_ce_d4.json` | `4x4 -> Top-4` | Classical | **4** | **Exact (`D=3` UNSAT)** | 29 CEs |

## 3. Weaker Loop-Invariant Streaming Top-K (`K sorted` vs. `2 sorted halves`)

| File | Task | Backend | Depth `D` | Optimal? | Cost / Schedule | Live H100 (`sm_90`) |
|---|---|---|---:|---|---|---|
| `stream_4p4_xor_d6.json` | `4 sorted + 4 -> 4 sorted` | Pure-XOR | 6 | `D=4` UNSAT | `masks=[7,2,5,3,7,1]` | — |
| `stream_2x2p4_xor_d5.json` | `2x2 halves + 4 -> 2x2 halves` | Pure-XOR | **5** | **Exact (`D=4` UNSAT)** | `masks=[4,3,5,4,6]` | — |
| `stream_4p4_dpx_d3.json` | `4 sorted + 4 -> 4 sorted` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `6 Sort3 + 2 Sort2` (21 live insns) | `0.0371 ms` |
| `stream_4p4_dpx_d4.json` | `4 sorted + 4 -> 4 sorted` | SM90 DPX | 4 | Pareto insn | `4 Sort3 + 4 Sort2` (20 live insns) | — |
| `stream_2x2p4_dpx_d3.json` | `2x2 halves + 4 -> 2x2 halves` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `5 Sort3 + 2 Sort2` (**19 live insns**) | **`0.0339 ms` (+9.4% vs `4+4`)** |
| `stream_4p4_ce_d5.json` | `4 sorted + 4 -> 4 sorted` | Classical | **5** | **Exact (`D=4` UNSAT)** | 16 CEs | — |
| `stream_2x2p4_ce_d5.json` | `2x2 halves + 4 -> 2x2 halves` | Classical | **5** | **Exact (`D=4` UNSAT)** | 16 CEs | — |
| `stream_8p4_ce_d6.json` | `8 sorted + 4 -> 8 sorted` | Classical | **6** | **Exact (`D=5` UNSAT)** | 32 CEs (144 states) | — |
| `stream_8p4_dpx_d5.json` | `8 sorted + 4 -> 8 sorted` | SM90 DPX | **5** | Beats classical `D=6` | `14 Sort3 + 5 Sort2` (60 live insns) | — |
