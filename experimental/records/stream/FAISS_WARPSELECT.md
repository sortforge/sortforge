# FAISS `WarpSelect` & `BlockSelect` Exact Streaming & Multi-Warp Merge Networks (`experimental/records/stream/`)

15 formally verified (`(BLK+1)^M · 2^32` and `(K+1)^M` exact precondition CaDiCaL Tseitin UNSAT) single-warp streaming Top-K queue-update networks (`WarpSelect`) and multi-warp Top-K merge schedules (`BlockSelect`) for **FAISS** / **`cuVS CAGRA`**.

## Problem & Baseline

In every streaming iteration, a 32-lane GPU warp holds a persistent queue `Q` of `K` elements satisfying an exact loop invariant (`1` sorted run of `K`, or `M` weaker sorted blocks of size `BLK` with `M · BLK = K`) and ingests a batch `B` of **32 unsorted incoming elements**. The circuit outputs an updated `Q'` holding the **exact global Top-`K`** satisfying the exact same loop invariant.

- **FAISS `WarpSelect` Baseline (`Bitonic(B_32) + Merge(Q, B)`):**
  - `Q8 + B32 → Q8`: `15` (Bitonic-32) + `4` (merge) = **`19` stages / `19` shuffles**
  - `Q16 + B32 → Q16`: `15` + `4` = **`19` stages / `19` shuffles**
  - `Q32 + B32 → Q32`: `15` + `5` = **`20` stages / `20` shuffles**

## Verified Catalog (All 7 Required Queue Invariants — 100% Exact Precondition UNSAT)

By placing `Q` in lanes `0..(K/2 - 1)` (`2` regs/lane) and `B_32` in lanes `16..31` (`2` regs/lane), **dual-issue warp stages** reduce `B_32` in parallel with any multi-block `Q` merge (completely hiding the weaker-invariant merge latency!), cutting warp shuffle stage depth by **`1.33×–1.58×`** across all 7 configurations. For `K = 8`, we also provide a **1-reg-per-batch Pure-XOR** circuit cutting raw shuffle count from `19 → 17` via 0-shuffle in-lane antipodal folding:

| File | Invariant (`Q + B32 → Q`) | `N` | Model | Stage Depth `S` | Shfls | FAISS Baseline | Stage Speedup | Exact Proof (`(BLK+1)^M · 2^32` UNSAT) |
|---|---|---:|---|---:|---:|---:|---:|---|
| **`faiss_Q8pB32_ilp_S12.json`** | `Q8 (1×8) + B32 → Q8` | 40 | Dual-Issue Warp ILP | **12** | 24 | 19 | **1.58×** | `0.539s` (`9 · 2^32` states) |
| **`faiss_Q8pB32_xor_D17.json`** | `Q8 (1×8) + B32 → Q8` | 40 | Pure-XOR 1-reg/batch | **17** | **17** | 19 | **1.12× (shfls)** | `0.413s` (`9 · 2^32` states) |
| **`faiss_2x4pB32_ilp_S12.json`** | `2×4 + B32 → 2×4` | 40 | Dual-Issue Warp ILP | **12** | 24 | 19 | **1.58×** | `0.411s` (`25 · 2^32` states) |
| **`faiss_2x4pB32_xor_D17.json`** | `2×4 + B32 → 2×4` | 40 | Pure-XOR 1-reg/batch | **17** | **17** | 19 | **1.12× (shfls)** | `0.415s` (`25 · 2^32` states) |
| **`faiss_Q16pB32_ilp_S14.json`** | `Q16 (1×16) + B32 → Q16` | 48 | Dual-Issue Warp ILP | **14** | 28 | 19 | **1.36×** | `1.561s` (`17 · 2^32` states) |
| **`faiss_2x8pB32_ilp_S14.json`** | `2×8 + B32 → 2×8` | 48 | Dual-Issue Warp ILP | **14** | 28 | 19 | **1.36×** | `0.643s` (`81 · 2^32` states) |
| **`faiss_4x4pB32_ilp_S14.json`** | `4×4 + B32 → 4×4` | 48 | Dual-Issue Warp ILP | **14** | 28 | 19 | **1.36×** | `1.954s` (`625 · 2^32` states) |
| **`faiss_Q32pB32_ilp_S15.json`** | `Q32 (1×32) + B32 → Q32` | 64 | Dual-Issue Warp ILP | **15** | 30 | 20 | **1.33×** | `0.596s` (`33 · 2^32` states) |
| **`faiss_4x8pB32_ilp_S15.json`** | `4×8 + B32 → 4×8` | 64 | Dual-Issue Warp ILP | **15** | 30 | 20 | **1.33×** | `1.229s` (`6561 · 2^32` states) |

> **Weaker-Invariant & Optimality Finding:** In the dual-issue warp pipeline, `2×4`, `2×8`, `4×4`, and `4×8` queue merges take only `3–7` stages on lanes `0..15` — completely hidden inside `B_32`'s `9–10`-stage dual-issue reduction on lanes `16..31`. Moreover, we proved **exact stage optimality (`S=2` UNSAT in `0.039s`)** for Dual-Issue `8×2` weaker-invariant merge `(2×4 + 1×8 → 2×4)`, certifying `S=3` is exact minimum for the final queue-merge step (and probing 28 oriented `S=5` schedules on `8×2` confirmed `S=6` holds across all tested schedules).

## `BlockSelect` Multi-Warp Merge Schedules (Half-Mirror + Dual-Issue ILP — Exact `(K+1)^M` UNSAT)

When `M ∈ {4, 8}` warps each produce a sorted Top-`K` run (`K ∈ {16, 32}`) in shared memory, a single 32-lane warp loads `R ∈ {2, 4}` regs/lane and merges all `M` runs via antipodal cross-slot half-mirror + dual-issue bitonic cleanup (zero shared-memory passes after initial load!):

| File | Task (`M` Warps × `K`) | `N` | Layout | Stage Depth `S` | Shfls | Bitonic `S` | Pure-XOR `S` | vs Bitonic | Exact Proof (`(K+1)^M` UNSAT) |
|---|---|---:|---|---:|---:|---:|---:|---:|---|
| **`blockselect_4x16_utopk_ilp_S5.json`** | `4×16 → Top-16` | 64 | `32×2` ILP | **5** | 10 | 11 | 6 | **2.20×** | `0.059s` (`17^4` states) |
| **`blockselect_4x16_topk_ilp_S8.json`** | `4×16 → SortedTop-16` | 64 | `32×2` ILP | **8** | 16 | 11 | 10 | **1.38×** | `0.094s` (`17^4` states) |
| **`blockselect_4x32_utopk_ilp_S5.json`** | `4×32 → Top-32` | 128 | `32×4` ILP | **5** | 20 | 15 | 7 | **3.00×** | `0.578s` (`33^4` states) |
| **`blockselect_4x32_topk_ilp_S8.json`** | `4×32 → SortedTop-32` | 128 | `32×4` ILP | **8** | 32 | 15 | 12 | **1.88×** | `0.762s` (`33^4` states) |
| **`blockselect_8x16_utopk_ilp_S7.json`** | `8×16 → Top-16` | 128 | `32×4` ILP | **7** | 28 | 21 | 11 | **3.00×** | `10.243s` (`17^8` states) |
| **`blockselect_8x16_topk_ilp_S9.json`** | `8×16 → SortedTop-16` | 128 | `32×4` ILP | **9** | 36 | 21 | 15 | **2.33×** | `9.101s` (`17^8` states) |

Synthesized and formally verified by [`scripts/gpu_pillar1_synth.cpp`](../../scripts/gpu_pillar1_synth.cpp).
