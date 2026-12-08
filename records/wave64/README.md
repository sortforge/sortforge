# World-First AMD ROCm `wave64` Pure-XOR Network Catalog (`__shfl_xor`)

33 formally verified (`2^64` through `2^1024` exact CaDiCaL Tseitin UNSAT) zero-shared-memory AMD CDNA (`MI300X` / `MI350X`) 64-lane wavefront Pure-XOR networks, where every cross-lane layer executes a single uniform 6-bit mask `m ∈ 1..63` (`__shfl_xor(val, m)`). Every circuit is synthesized and independently verified by [`scripts/gpu_pillar1_synth.cpp`](../../scripts/gpu_pillar1_synth.cpp).

> **Baseline:** Standard 64-lane Bitonic sort requires **`D = 21`** cross-lane shuffles (and `54 / 132 / 312 / 720` shuffles for `128 / 256 / 512 / 1024` multi-register items across a 64-lane wavefront).

## 1. Wave64 `TopK` & `SortedTopK` (`N = 64`, 1 reg/lane — `2^64` UNSAT)

| Unordered File | `K` | Shfls `D` | vs Bitonic (`21`) | Sorted File | Shfls `D` | vs Bitonic (`21`) | Proof (`2^64` UNSAT) |
|---|---:|---:|---:|---|---:|---:|---|
| `W64_TopK2_D10.json` | 2 | **10** | **2.10×** | `W64_SortedTopK2_D11.json` | **11** | **1.91×** | `0.035s` / `0.039s` |
| `W64_TopK4_D13.json` | 4 | **13** | **1.62×** | `W64_SortedTopK4_D15.json` | **15** | **1.40×** | `0.358s` / `0.383s` |
| `W64_TopK8_D15.json` | 8 | **15** | **1.40×** | `W64_SortedTopK8_D18.json` | **18** | **1.17×** | `0.505s` / `0.392s` |
| `W64_TopK16_D16.json` | 16 | **16** | **1.31×** | `W64_SortedTopK16_D20.json` | **20** | **1.05×** | `0.195s` / `0.291s` |
| `W64_TopK32_D16.json` | 32 | **16** | **1.31×** | `W64_SortedTopK32_D21.json` | 21 | 1.00× | `0.244s` / `0.509s` |

## 2. Wave64 Bounded-Slack Top-K (`NSA` / `MoBA` / `CAGRA` on MI300X/MI350X — 0% Recall Loss, `2^64` UNSAT)

Every Top-$K$ largest element is mathematically guaranteed to land inside `keep_lanes` (size $R$) across all $2^{64}$ inputs:

| File | Guarantee | Shfls `D` | vs Bitonic (`21`) | Proof (`2^64` UNSAT) | Construction |
|---|---|---:|---:|---:|---|
| **`W64_Top16_in_32_D10.json`** | `Top-16` in `32` lanes | **10** | **2.10×** | `5.65s` | SAT-forged 6-hypercube + shifted XOR `[1,2,4,8,16,32,3,6,12,63]` |
| **`W64_Top8_in_16_D12.json`** | `Top-8` in `16` lanes | **12** | **1.75×** | `0.13s` | Cascaded 2-level half-mirror `[1,2,4,8,15,16, 1,2,4,8,15,32]` |
| **`W64_Top32_in_48_D12.json`** | `Top-32` in `48` lanes | **12** | **1.75×** | `0.22s` | Exact 12-shfl theorem: `Sort16(10) + m=31 + m=32` (every discarded lane $\le 33$ others) |
| **`W64_Top24_in_32_D13.json`** | `Top-24` in `32` lanes | **13** | **1.62×** | `0.21s` | Exact 13-shfl theorem: `AltSort16(10) + [16,8] + m=63` (every discarded lane $\le 25$ others) |

## 3. Wave64 Multi-Way Top-K Merge (`M` Sorted Runs of `K` → Global `Top-K` / `SortedTop-K`)

| Unordered File | Task | Shfls `D` | Sorted File | Shfls `D` | Bitonic Merge `D` | Proof (Exact Precond UNSAT) |
|---|---|---:|---|---:|---:|---|
| `W64_MMerge_2x32_Top32_D1.json` | `2×32 → Top-32` | **1** (exact opt) | `W64_MMerge_2x32_SortedTop32_D6.json` | **6** | 6 | `0.006s` / `0.016s` |
| `W64_MMerge_4x16_Top16_D6.json` | `4×16 → Top-16` | **6** (`D=4` UNSAT) | `W64_MMerge_4x16_SortedTop16_D10.json` | **10** | 11 | `0.153s` / `0.098s` |
| `W64_MMerge_8x8_Top8_D9.json` | `8×8 → Top-8` | **9** (**1.67×**) | `W64_MMerge_8x8_SortedTop8_D12.json` | **12** (**1.25×**) | 15 | `0.368s` / `0.381s` |
| `W64_MMerge_16x4_Top4_D10.json` | `16×4 → Top-4` | **10** (**1.80×**) | `W64_MMerge_16x4_SortedTop4_D12.json` | **12** (**1.50×**) | 18 | `0.218s` / `0.244s` |

- **Wave64 Lower-Bound Certificate:** `W64_MMerge_4x16 → Top-16` at `D = 4` over all power-of-2 & half-mirror masks `{1,2,3,4,7,8,15,16,31,32,63}` is **PROVED UNSAT** (`5.453s`).

## 4. Wave64 Exact Register-Halving MoE Routing (`128→8`, `256→8`, `512→8`, `1024→8` — Up to `2^1024` UNSAT!)

Stored in [`w64_moe_reghalving_summary.json`](w64_moe_reghalving_summary.json). Uses our **Rank-Tracked Uniform-XOR Register-Halving Theorem**: each halving step cuts active registers `2m → m` across all 64 lanes using only `m` shuffles (`1` stage) with a **verified single uniform 6-bit XOR mask** at every cross-lane layer, followed by exact 1-reg/lane `8×8 → Top-8` (`9` shfls unord / `12` shfls sorted):

| Workload (`64 × R → 8`) | `R` (regs/lane) | Unord Shfls (`Stages`) | Sorted Shfls (`Stages`) | Bitonic Shfls | Shuffle Cut | Exact Formal Proof |
|---|---:|---:|---:|---:|---:|---|
| **`W64_MoE_128→8`** | 2 | **19** (`16`) | **22** (`19`) | 54 | **2.84× / 2.45×** | **`2^128` UNSAT** (`0.35s`) |
| **`W64_MoE_256→8`** | 4 | **23** (`17`) | **26** (`20`) | 132 | **5.74× / 5.08×** | **`2^256` UNSAT** (`1.15s`) |
| **`W64_MoE_512→8`** | 8 | **27** (`18`) | **30** (`21`) | 312 | **11.56× / 10.40×** | **`2^512` UNSAT** (`4.84s`) |
| **`W64_MoE_1024→8`** | 16 | **27** (`18`) | **30** (`21`) | 720 | **26.67× / 24.00×** | **`2^1024` UNSAT** (`31.1s`) |

## 5. Sub-Bitonic Wave64 `Median(64)` & Simultaneous `Trimmed8` / `Trimmed16` (`2^64` UNSAT)

| File | Task | Shfls `D` | vs Bitonic (`21`) | Proof (`2^64` UNSAT) | Notes / Theorem |
|---|---|---:|---:|---:|---|
| **`W64_Trimmed8_D15.json`** | `Trimmed(8)` (exact Bot-8 & Top-8) | **15** | **1.40×** | `0.829s` | Simultaneous Bot-8 (`0..7`) + Top-8 (`56..63`) via half-mirror symmetry |
| **`W64_Trimmed16_D16.json`** | `Trimmed(16)` (exact Bot-16 & Top-16) | **16** | **1.31×** | `0.513s` | Simultaneous Bot-16 (`0..15`) + Top-16 (`48..63`) via half-mirror symmetry |
| **`W64_Median64_D20.json`** | `Median(64)` (exact middle pair `{31,32}`) | **20** | **1.05×** | `0.333s` | **Sub-Bitonic** (`D < 21`): dropping any single early `mask=1` layer (`0, 2, 5, 9,` or `14`) preserves exact `Median(64)` across all `2^64` inputs (also discovered `Median(8) D=5` `[3,7,3,1,5]` & `Median(16) D=9` `[1,2,4,2,1,8,4,2,1]`). |

*Note on Pure-XOR `Sort(16) D=9` / `Sort(64) D=20`:* Probing 8 Green-prefix `[1,2,4,8]` schedules and 15 scanned schedules for Pure-XOR `Sort(16) D=9` returned 100% UNSAT/timeout (`Bitonic D=10` remains best Pure-XOR `Sort(16)`).
