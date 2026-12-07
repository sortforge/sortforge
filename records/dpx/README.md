# Verified Hopper/Blackwell (SM90+) DPX 3-Input Networks

42 formally verified (`2^N` exhaustive SWAR for `N <= 18` and exact `2^N` CaDiCaL Tseitin UNSAT for `N = 19..81`) 3-input (`Sort3` = 4 insns via `VIMNMX3` + 2× `LOP3.LUT 0x96`) + 2-input (`Sort2` = 2 insns via `IMNMX`) sorting (`Sort_3..32` 100% contiguous + `Sort_64` + `Sort_81`), 2-way merging (`Merge_2x2..8x8` + `Merge_16x16`), and 3-way merging (`Merge3_3x3x3`, `Merge3_9x9x9`) networks for 32-bit integer keys on SM90+ GPUs.

Every file can be verified directly with:

```bash
./target/release/sortforge verify dpx records/dpx/Sort_27_D9_I228.json
./target/release/sortforge verify dpx records/dpx/Sort_81_D16_I1200.json
```

## Universal Mod-3 Decimated 3-Way Merge-Sort Theorem (`Sort_3^k`)

Lifting `Sort_9_D4_I36` (`Merge3_3x3x3` in `D=3, I=24`) yields an exact closed-form 3-way merge for every `N = 3m`: split 3 sorted length-`m` runs into residue classes mod 3, recursively merge each residue class, and finish with a universal **2-layer Mod-3 cleanup** (`2N - 6` insns: Layer 1 `[3i+2, 3i+4, 3i+6]` + `[3m-4, 3m-2]`; Layer 2 `[1, 2, 3]` + `[3i+2, 3i+3]`):
- Exact depth for all `N = 3^k`: **$D_{\text{DPX}}(3^k) = k^2 = (\log_3 N)^2 \approx 0.398\,(\log_2 N)^2$** — **-20.4% asymptotic depth vs. Batcher** (`0.500 (log_2 N)^2`), zero galactic constants (`Sort_3` `D=1`, `Sort_9` `D=4`, `Sort_27` `D=9`, `Sort_81` `D=16`).

## Sorting Catalog (`Sort_3..32`, `Sort_64`, `Sort_81`) & Live H200 (`sm_90`, CUDA 13.0) Speedups

| File | `N` | Depth `D` | Insns (`4·S3+2·S2`) | Gates (`S3+S2`) | Classical 2-In Baseline | Proof / H200 Speedup |
|---|---:|---:|---:|---|---|---|
| `Sort_3_D1_I4.json` | 3 | **1** | **4** | `1 + 0` | `D=3, I=6` | `2^3` / **+1.6%** |
| `Sort_4_D3_I10.json` | 4 | **3** (`D=2` UNSAT) | **10** (`I=8` UNSAT) | `2 + 1` | `D=3, I=10` | `2^4` exact optimal |
| `Sort_5_D3_I14.json` | 5 | **3** | **14** | `2 + 3` | `D=5, I=18` | `2^5` / **+5.3%** |
| `Sort_6_D3_I20.json` | 6 | **3** | **20** | `3 + 4` | `D=5, I=24` | `2^6` / **+5.4%** |
| `Sort_7_D4_I26.json` | 7 | **4** | **26** | `5 + 3` | `D=6, I=32` | `2^7` / **+15.1%** |
| `Sort_8_D4_I32.json` | 8 | **4** | **32** | `7 + 2` | `D=6, I=38` | `2^8` / **+11.3%** |
| `Sort_9_D4_I36.json` | 9 | **4** | **36** | `8 + 2` | `D=7, I=50` | `2^9` / **+37.6%** |
| `Sort_10_D5_I58.json` | 10 | **5** | **58** | `10 + 9` | `D=7, I=58` | `2^10` |
| `Sort_11_D5_I64.json` | 11 | **5** | **64** | `13 + 6` | `D=8, I=70` | `2^11` / **+2.5%** |
| `Sort_12_D5_I70.json` | 12 | **5** | **70** | `16 + 3` | `D=8, I=78` | `2^12` / **+6.2%** |
| `Sort_13_D7_I86.json` | 13 | **7** | **86** | `15 + 13` | `D=9, I=90` | `2^13` |
| `Sort_14_D7_I94.json` | 14 | **7** | **94** | `18 + 11` | `D=9, I=102` | `2^14` |
| `Sort_15_D7_I102.json` | 15 | **7** | **102** | `19 + 13` | `D=9, I=112` | `2^15` / **+4.3%** |
| `Sort_16_D7_I112.json` | 16 | **7** | **112** | `22 + 12` | `D=9, I=120` | `2^16` / **+3.8%** |
| `Sort_17_D8_I128.json` | 17 | **8** | **128** | `21 + 22` | `D=10, I=142` | `2^17` (**-2D, -14 insns**) |
| `Sort_18_D8_I134.json` | 18 | **8** | **134** | `23 + 21` | `D=11, I=154` | `2^18` (**-3D, -20 insns**) |
| `Sort_19_D9_I148.json` | 19 | **9** | **148** | `27 + 20` | `D=11, I=170` | `2^19` UNSAT (**-2D, -22 insns**) |
| `Sort_20_D9_I158.json` | 20 | **9** | **158** | `29 + 21` | `D=11, I=182` | `2^20` UNSAT (**-2D, -24 insns**) |
| `Sort_21_D9_I166.json` | 21 | **9** | **166** | `28 + 27` | `D=12, I=198` | `2^21` UNSAT (**-3D, -32 insns**) |
| `Sort_22_D9_I180.json` | 22 | **9** | **180** | `35 + 20` | `D=12, I=214` | `2^22` UNSAT (**-3D, -34 insns**) |
| `Sort_23_D9_I192.json` | 23 | **9** | **192** | `36 + 24` | `D=12, I=230` | `2^23` UNSAT (**-3D, -38 insns**) |
| `Sort_24_D9_I200.json` | 24 | **9** | **200** | `38 + 24` | `D=12, I=240` | `2^24` UNSAT (**-3D, -40 insns**) |
| `Sort_25_D9_I212.json` | 25 | **9** | **212** | `42 + 22` | `D=13, I=260` | `2^25` UNSAT (**-4D, -48 insns**) |
| `Sort_26_D9_I222.json` | 26 | **9** | **222** | `44 + 23` | `D=13, I=276` | `2^26` UNSAT (**-4D, -54 insns**) |
| **`Sort_27_D9_I228.json`** | **27** | **9** | **228** | `47 + 20` | `D=13, I=294` | `2^27` UNSAT (**-4D, -66 insns / -22.4%**) |
| `Sort_28_D11_I294.json` | 28 | **11** | **294** | `50 + 47` | `D=13, I=310` | `2^28` UNSAT (**-2D, -16 insns**) |
| `Sort_29_D11_I308.json` | 29 | **11** | **308** | `53 + 48` | `D=14, I=328` | `2^29` UNSAT (**-3D, -20 insns**) |
| `Sort_30_D11_I320.json` | 30 | **11** | **320** | `54 + 52` | `D=14, I=344` | `2^30` UNSAT (**-3D, -24 insns**) |
| `Sort_31_D11_I336.json` | 31 | **11** | **336** | `56 + 56` | `D=14, I=360` | `2^31` UNSAT (**-3D, -24 insns**) |
| **`Sort_32_D11_I350.json`** | **32** | **11** | **350** | `60 + 55` | `D=14, I=370` (Bitonic `D=15, I=480`) | `2^32` UNSAT (**-4D & -27.1% vs Bitonic**) |
| **`Sort_64_D16_I1014.json`** | **64** | **16** | **1014** | `152 + 203` | Bitonic `D=21, I=1344` | `2^64` UNSAT (**-5D, -330 insns / -24.6%**) |
| **`Sort_81_D16_I1200.json`** | **81** | **16** | **1200** | `236 + 128` | Bitonic-128 `D=28` | `2^81` UNSAT (**`k^2 = 4^2 = 16` theorem**) |

## Merging Catalog (`Merge_2x2..16x16` & `Merge3_3x3x3`, `Merge3_9x9x9`)

| File | Task | `N` | Depth `D` | Insns | Gates (`S3+S2`) | Optimality / Notes |
|---|---|---:|---:|---:|---|---|
| `Merge_2x2_D2_I6.json` | `merge:2x2` | 4 | **2** | **6** | `1 + 1` | **Exact optimal (`I=4` UNSAT)** |
| `Merge_3x3_D2_I12.json` | `merge:3x3` | 6 | **2** | **12** | `1 + 4` | **Exact optimal (`I=10` UNSAT)** |
| `Merge_4x4_D2_I20.json` | `merge:4x4` | 8 | **2** | **20** | `4 + 2` | 24 insns Bitonic |
| `Merge_5x5_D3_I26.json` | `merge:5x5` | 10 | **3** | **26** | `3 + 7` | **Exact optimal (`I=24` UNSAT)** |
| `Merge_6x6_D3_I32.json` | `merge:6x6` | 12 | **3** | **32** | `5 + 6` | 34 insns Opt2 |
| `Merge_7x7_D3_I40.json` | `merge:7x7` | 14 | **3** | **40** | `7 + 6` | **Exact optimal (`I=38` UNSAT)** |
| `Merge_8x8_D3_I48.json` | `merge:8x8` | 16 | **3** | **48** | `8 + 8` | 64 insns Bitonic (**+3.0%** H200) |
| `Merge_16x16_D4_I126.json` | `merge:16x16` | 32 | **4** | **126** | `16 + 31` | 160 insns Bitonic (`D=5`) |
| `Merge3_3x3x3_D3_I24.json` | `merge3:3x3x3` | 9 | **3** | **24** | `5 + 2` | Base 3-way merge (`D=2` UNSAT for `2x2x2`) |
| `Merge3_9x9x9_D5_I120.json` | `merge3:9x9x9` | 27 | **5** | **120** | `23 + 14` | Mod-3 decimated 3-way merge (`3+2=5`) |
