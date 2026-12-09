# Verified Pure-XOR GPU Warp (`__shfl_xor_sync`) Networks

> **Dual-Issue ILP Update (+18 circuits):** See [`ilp/README.md`](ilp/README.md) for dual-issue multi-item warp schedules (`8×2` Top-8 in `S=4`, `32×4` Qwen3-MoE `128→8` in `S=8`). For 64-lane AMD ROCm wavefronts, see [`../wave64/README.md`](../wave64/README.md).

183 formally verified (`2^N` / `(K+1)·2^M` / `17^2·2^M` CaDiCaL Tseitin UNSAT) zero-shared-memory warp-register networks across three GPU/LLM workloads, benchmarked live on NVIDIA H200 (`sm_90`, CUDA 13.0):

## 1. `cagra/` — GPU ANN Streaming & Bounded-Slack Top-K (`cuVS CAGRA` / `FAISS`)
- 26 single-warp (`N=16, 32`) Pure-XOR JSONs + 22 multi-register (`N=64..256`) streaming merges in `multireg_cagra_summary.json`, all with **0% recall loss**.
- Non-power-of-2 half-mirror `mask = 15`: `[1,2,4,8,15,16]` solves from-scratch `Top-10-in-16(32)` in **6 shuffles** (`2.50×` vs Bitonic `15`).
- **Zero-Sort Infinite CAGRA Loop (H200 20-hop):** `Q32+B32 -> Top-10-in-32` in **9 shfls** (`1.92×` vs optimistic `Bitonic(B)+Merge(32)`, **313.8 M queries/s**); `Q32+B128` in **26 shfls** (`1.93×`); `Q32+B256` in **34 shfls** (`2.69×`); `Q8+B256` exact register-halving in **29 shfls** (`3.08×`).

## 2. `nsa_eagle/` — Block-Sparse Attention (`NSA`/`MoBA`/`Quest`) & `EAGLE-2/3`
- 98 formally verified circuits up to `2^512` UNSAT (`ssa_topk_threshold_results.json` + `bounded_slack_results.json`).
- **1-word float-only SSA `TopKThreshold` (H200):**
  - `EAGLE-3(256, 8)`: **26 float shfls** — **`10.32×` vs Bitonic KV**, **`15.77×` vs `CUB::WarpMergeSort`**
  - `NSA(256, 16)`: **38 float shfls** — **`6.64×` vs Bitonic**, **`10.15×` vs CUB**
  - `NSA(256)` Slack `Top-16-in-32`: **29 float shfls** — **`8.05×` vs Bitonic**, **`12.31×` vs CUB**
  - `NSA(512, 32)`: **72 float shfls** — **`8.27×` vs Bitonic**, **`13.35×` vs CUB**

## 3. `moe/` — Exact Register-Halving MoE Routing (`DeepSeek-V3`, `Qwen3`, `1024-Spec`)
- 37 exact circuits formally verified up to **`2^1024` UNSAT** (`ann_moe_verified_summary.json`).
- **Live H200:** `Qwen3-MoE(128, 8)` (**22 shfls**) = **`2.44×` vs Bitonic / `3.54×` vs CUB**; `DeepSeek-V3(256, 8)` (**26 shfls**) = **`4.22×` vs Bitonic / `6.73×` vs CUB**; `1024-Spec(1024, 8)` = **26 shfls** vs 480 Bitonic (`18.46×` shuffle cut).
