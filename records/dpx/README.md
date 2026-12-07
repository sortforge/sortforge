# Verified Hopper/Blackwell (SM90+) DPX 3-Input Networks

13 exhaustively `2^N`-verified 3-input (`Sort3` = 4 insns via `VIMNMX3` + 2× `LOP3.LUT 0x96`) + 2-input (`Sort2` = 2 insns via `IMNMX`) sorting and merging networks for 32-bit integer keys on SM90+ GPUs.

Every file can be verified directly with:

```bash
./target/release/sortforge verify dpx records/dpx/Sort_8_D4_I32.json
```

## Catalog & Live H200 (`sm_90`, CUDA 13.0) Speedups vs. `cub::UnstablePairwiseSort`

| File | Task | `N` | Depth `D` | Insns (`4·S3+2·S2`) | Gates (`S3+S2`) | Pairwise Insns | H200 Speedup |
|---|---|---:|---:|---:|---|---:|---:|
| `Sort_3_D1_I4.json` | `sort` | 3 | **1** | **4** | `1 + 0` | 6 | **+1.6%** |
| `Sort_5_D3_I14.json` | `sort` | 5 | **3** | **14** | `2 + 3` | 18 | **+5.3%** |
| `Sort_6_D3_I20.json` | `sort` | 6 | **3** | **20** | `3 + 4` | 24 | **+5.4%** |
| `Sort_7_D4_I26.json` | `sort` | 7 | **4** | **26** | `5 + 3` | 32 | **+15.1%** |
| `Sort_8_D4_I32.json` | `sort` | 8 | **4** | **32** | `7 + 2` | 38 | **+11.3%** |
| `Sort_9_D4_I36.json` | `sort` | 9 | **4** | **36** | `8 + 2` | 52 | **+37.6%** |
| `Sort_11_D5_I64.json` | `sort` | 11 | **5** | **64** | `13 + 6` | 74 | **+2.5%** |
| `Sort_12_D5_I70.json` | `sort` | 12 | **5** | **70** | `16 + 3` | 82 | **+6.2%** |
| `Sort_15_D7_I102.json` | `sort` | 15 | **7** | **102** | `19 + 13` | 118 | **+4.3%** |
| `Sort_16_D7_I112.json` | `sort` | 16 | **7** | **112** | `22 + 12` | 126 | **+3.8%** |
| `Merge_4x4_D2_I20.json` | `merge:4x4` | 8 | **2** | **20** | `4 + 2` | 24 (Bitonic) | — |
| `Merge_6x6_D3_I32.json` | `merge:6x6` | 12 | **3** | **32** | `5 + 6` | 34 (Opt2) | — |
| `Merge_8x8_D3_I48.json` | `merge:8x8` | 16 | **3** | **48** | `8 + 8` | 64 (Bitonic) | **+3.0%** |
