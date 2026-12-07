# Verified Hopper/Blackwell (SM90+) DPX 3-Input Networks

21 exhaustively `2^N`-verified 3-input (`Sort3` = 4 insns via `VIMNMX3` + 2× `LOP3.LUT 0x96`) + 2-input (`Sort2` = 2 insns via `IMNMX`) sorting (`Sort_3..16` 100% contiguous) and merging (`Merge_2x2..8x8` 100% contiguous) networks for 32-bit integer keys on SM90+ GPUs.

Every file can be verified directly with:

```bash
./target/release/sortforge verify dpx records/dpx/Sort_8_D4_I32.json
```

## Sorting Catalog (`Sort_3..16`) & Live H200 (`sm_90`, CUDA 13.0) Speedups vs. `cub::UnstablePairwiseSort`

| File | `N` | Depth `D` | Insns (`4·S3+2·S2`) | Gates (`S3+S2`) | Pairwise Insns | H200 Speedup |
|---|---:|---:|---:|---|---:|---:|
| `Sort_3_D1_I4.json` | 3 | **1** | **4** | `1 + 0` | 6 | **+1.6%** |
| `Sort_4_D3_I10.json` | 4 | **3** (`D=2` UNSAT) | **10** (`I=8` UNSAT) | `2 + 1` | 10 | — |
| `Sort_5_D3_I14.json` | 5 | **3** | **14** | `2 + 3` | 18 | **+5.3%** |
| `Sort_6_D3_I20.json` | 6 | **3** | **20** | `3 + 4` | 24 | **+5.4%** |
| `Sort_7_D4_I26.json` | 7 | **4** | **26** | `5 + 3` | 32 | **+15.1%** |
| `Sort_8_D4_I32.json` | 8 | **4** | **32** | `7 + 2` | 38 | **+11.3%** |
| `Sort_9_D4_I36.json` | 9 | **4** | **36** | `8 + 2` | 52 | **+37.6%** |
| `Sort_10_D5_I58.json` | 10 | **5** | **58** | `10 + 9` | 58 | — |
| `Sort_11_D5_I64.json` | 11 | **5** | **64** | `13 + 6` | 74 | **+2.5%** |
| `Sort_12_D5_I70.json` | 12 | **5** | **70** | `16 + 3` | 82 | **+6.2%** |
| `Sort_13_D7_I86.json` | 13 | **7** | **86** | `15 + 13` | 90 | — |
| `Sort_14_D7_I94.json` | 14 | **7** | **94** | `18 + 11` | 102 | — |
| `Sort_15_D7_I102.json` | 15 | **7** | **102** | `19 + 13` | 118 | **+4.3%** |
| `Sort_16_D7_I112.json` | 16 | **7** | **112** | `22 + 12` | 126 | **+3.8%** |

## Merging Catalog (`Merge_2x2..8x8`)

| File | Task | `N` | Depth `D` | Insns | Gates (`S3+S2`) | Optimality / Notes |
|---|---|---:|---:|---:|---|---|
| `Merge_2x2_D2_I6.json` | `merge:2x2` | 4 | **2** | **6** | `1 + 1` | **Exact optimal (`I=4` UNSAT)** |
| `Merge_3x3_D2_I12.json` | `merge:3x3` | 6 | **2** | **12** | `1 + 4` | **Exact optimal (`I=10` UNSAT)** |
| `Merge_4x4_D2_I20.json` | `merge:4x4` | 8 | **2** | **20** | `4 + 2` | 24 insns Bitonic |
| `Merge_5x5_D3_I26.json` | `merge:5x5` | 10 | **3** | **26** | `3 + 7` | **Exact optimal (`I=24` UNSAT)** |
| `Merge_6x6_D3_I32.json` | `merge:6x6` | 12 | **3** | **32** | `5 + 6` | 34 insns Opt2 |
| `Merge_7x7_D3_I40.json` | `merge:7x7` | 14 | **3** | **40** | `7 + 6` | **Exact optimal (`I=38` UNSAT)** |
| `Merge_8x8_D3_I48.json` | `merge:8x8` | 16 | **3** | **48** | `8 + 8` | 64 insns Bitonic (**+3.0%** H200) |
