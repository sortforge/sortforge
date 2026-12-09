# Dual-Issue ILP Multi-Item Warp-Tier Networks (`experimental/records/warp/ilp/`)

18 formally verified (`2^16`, `2^32`, `2^64`, and `2^128` exact CaDiCaL Tseitin UNSAT) **Dual-Issue / 4-Way ILP Multi-Item Warp Networks** engineered directly around the Hopper/Blackwell live-GPU latency discovery in [`experimental/records/tier/README.md`](../../tier/README.md): **5 dual-issue stages (2 independent shuffles/stage) beat 7 serial 1-shuffle stages by `1.82×` (`0.137ms` vs `0.250ms`)** because warp shuffle latency is dominated by **stage depth `S`**, not raw shuffle count.

## Dual-Issue Warp-Tier Cost Model

Each of `L` lanes holds `R ∈ {2, 4}` registers (`N = L × R` items total):
1. **Free In-Lane Local Sort (`0` shuffles):** `local_sort2(r)` (`1` min/max, optional per-lane orientation) or `local_sort4(r)` (`5` min/max) runs completely in thread registers.
2. **Parallel Shuffle Stage (Latency = `1` stage `S`):** All `R` registers execute up to `R` independent `__shfl_xor_sync(0xffffffff, r[c], m_c)` calls back-to-back with zero intra-stage data dependency:
   - **`same_slot_parallel`**: pairs `(lane i, slot c)` with `(lane i ^ m_c, slot c)` across all `c ∈ 0..R-1`.
   - **`cross_slot_antipodal`**: pairs `(lane i, slot c)` with `(lane i ^ m, slot R-1-c)` across all `c ∈ 0..R-1` — zero pre-shuffle selects, enabling single-stage half-mirror merges!

## Verified Catalog (`8×2=16`, `16×2=32`, `32×2=64`, `32×4=128`)

| File | Layout (`L×R=N`) | Task | Stage Depth `S` | Shfls | Baseline `S` | Stage Speedup | Formal Proof / Lower Bound |
|---|---|---|---:|---:|---:|---:|---|
| **`ilp_8x2_topk8_S4.json`** | `8×2 = 16` | `Top-8` | **4** | 8 | 7 (serial `r7`) / 5 (Bitonic) | **1.75× / 1.25×** | `2^16` UNSAT (`0.019s`); **`S=2` UNSAT (`0.13s`)** |
| `ilp_8x2_stopk8_S6.json` | `8×2 = 16` | `SortedTop-8` | **6** | 12 | 11 (serial `r11`) | **1.83×** | `2^16` UNSAT (`0.004s`); **`S=3` UNSAT (`1.52s`)** |
| `ilp_8x2_sort16_S6.json` | `8×2 = 16` | `Sort-16` | **6** | 12 | 12 (serial `r12`) | **2.00×** | `2^16` UNSAT (`0.001s`) |
| **`ilp_16x2_topk16_S7.json`** | `16×2 = 32` | `Top-16` | **7** | 14 | 10 (Bitonic `16×2`) | **1.43×** | `2^32` UNSAT (`0.025s`) |
| `ilp_16x2_stopk16_S10.json` | `16×2 = 32` | `SortedTop-16` | **10** | 20 | 15 (serial warp) | **1.50×** | `2^32` UNSAT (`0.039s`) |
| **`ilp_16x2_topk8_S7.json`** | `16×2 = 32` | `Top-8` | **7** | 14 | 10 (Bitonic `16×2`) | **1.43×** | `2^32` UNSAT (`0.024s`) |
| **`ilp_16x2_stopk8_S9.json`** | `16×2 = 32` | `SortedTop-8` | **9** | 18 | 10 (Bitonic) / 14 (serial) | **1.11× / 1.56×** | `2^32` UNSAT (`0.035s`) |
| `ilp_16x2_sort32_S10.json` | `16×2 = 32` | `Sort-32` | **10** | 20 | 15 (Bitonic 1-reg) | **1.50×** | `2^32` UNSAT (`0.016s`) |
| **`ilp_32x2_topk32_S11.json`** | `32×2 = 64` | `Top-32` (Triton/PyTorch) | **11** | 22 | 15 (Bitonic `32×2`) | **1.36×** | **`2^64` UNSAT (`1.01s`)** |
| **`ilp_32x2_topk16_S11.json`** | `32×2 = 64` | `Top-16` | **11** | 22 | 15 (Bitonic `32×2`) | **1.36×** | **`2^64` UNSAT (`0.53s`)** |
| **`ilp_32x2_topk8_S10.json`** | `32×2 = 64` | `Top-8` | **10** | 20 | 15 (Bitonic `32×2`) | **1.50×** | **`2^64` UNSAT (`0.56s`)** |
| **`ilp_32x2_stopk8_S12.json`** | `32×2 = 64` | `SortedTop-8` | **12** | 24 | 15 (Bitonic `32×2`) | **1.25×** | **`2^64` UNSAT (`0.63s`)** |
| **`ilp_32x4_topk8_S8.json`** | `32×4 = 128` | **Qwen3-MoE `128→8` Unord** | **8** | 32 | 13 (wave32 MoE) / 21 (Bitonic) | **1.62× / 2.62×** | **`2^128` UNSAT (`15.72s`)** |
| **`ilp_32x4_stopk8_S9.json`** | `32×4 = 128` | **Qwen3-MoE `128→8` Sorted** | **9** | 36 | 16 (wave32 MoE) / 21 (Bitonic) | **1.78× / 2.33×** | **`2^128` UNSAT (`13.32s`)** |
| **`ilp_32x4_topk16_S10.json`** | `32×4 = 128` | `Top-16` | **10** | 40 | 17 (wave32 MoE) | **1.70×** | **`2^128` UNSAT (`18.71s`)** |
| **`ilp_32x4_stopk16_S12.json`** | `32×4 = 128` | `SortedTop-16` | **12** | 48 | 17 (wave32 MoE) | **1.42×** | **`2^128` UNSAT (`16.90s`)** |
| **`ilp_32x4_topk32_S11.json`** | `32×4 = 128` | `Top-32` | **11** | 44 | 17 (wave32 MoE) | **1.55×** | **`2^128` UNSAT (`3.48s`)** |
| **`ilp_32x4_stopk32_S14.json`** | `32×4 = 128` | `SortedTop-32` | **14** | 56 | 21 (Bitonic `32×4`) | **1.50×** | **`2^128` UNSAT (`4.69s`)** |

All circuits generated and formally verified by [`scripts/gpu_pillar1_synth.cpp`](../../../scripts/gpu_pillar1_synth.cpp).
