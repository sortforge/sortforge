# Verified Hopper/Blackwell (SM90+) DPX 3-Input Networks

> **Next-Gen Update (+24 circuits, 117 total):** See [`NEXTGEN.md`](NEXTGEN.md) for 9 exact UNSAT optimality proofs (`D_DPX(7)=4`, `D_DPX(10)=5`, `D_DPX(Median_11)=4`, exact min-insn `Sort_8`, `Merge_4x3/4x4/5x5`, `Merge3_3x3x3`), 13 strict world-record improvements (`Sort_10..256`, `Median_11..33`), new `TopK`/`Halver`/`Merge4` primitives, and the bit-exact `float`/packed-KV/`s16x2` harness.

93 formally verified (`2^N` exhaustive SWAR and exact `2^N` CaDiCaL Tseitin UNSAT all the way through `Sort_256` `2^256` UNSAT!) 3-input (`Sort3` = 4 insns via `VIMNMX3` + 2× `LOP3.LUT 0x96`) + 2-input (`Sort2` = 2 insns via `IMNMX`) sorting (`Sort_3..32` 100% contiguous + `Sort_48, 64, 81, 128, 256`), 2-way merging (`Merge_2x2..32x32`), 3-way merging (`Merge3_3x3x3`, `Merge3_9x9x9`), $AG(3,3)$/MacMahon exact `Median_9..27`, Synchronized 3-ary Tournament `SortedTop2`/`SortedTop3` (`N=9,16,27,32,54,64,81`), Antipodal `TopKMerge` (`4x4..32x32`), and Hollow-Triangle-Free 3-partite Byzantine trimmed-mean (`ByzTrim3`, `N=24, 48, 96`) networks.

Every single file in `experimental/records/dpx/` (**93/93**, including `ByzTrim3`) verifies directly with:

```bash
./target/release/sortforge verify dpx experimental/records/dpx/Sort_256_D26_I7240.json
./target/release/sortforge verify dpx experimental/records/dpx/Median_27_D7_I162.json
./target/release/sortforge verify dpx experimental/records/dpx/SortedTop3_81_D7_I356.json
./target/release/sortforge verify dpx experimental/records/dpx/TopKMerge_32x32_K32_D4_I204.json
./target/release/sortforge verify dpx experimental/records/dpx/ByzTrim3_N96_F6_D6_I768.json
```

## Three Universal DPX 3-Sorter Theorems

1. **Antipodal Mod-$k$ 2-Way Merge Theorem (Exact Information-Theoretic Depth Optimality):** Decimating sorted $A$ normally ($r = i \bmod k$) and sorted $B$ antipodally ($r = (k-1) - (j \bmod k)$) collapses post-recursion column spread from $\le 2$ to **$\le 1$**, yielding **1-layer `Sort_k` cleanup** and exact depth **$D_{\text{merge}}^{(k)}(n_1, n_2) = \lceil \log_k(n_1 + n_2) \rceil$** for all $(n_1, n_2)$ and $k \ge 2$:
   - Asymptotic DPX `Sort3` depth: **$D_{\text{DPX}}(N) = \frac{1}{2\log_2 3}(\log_2 N)^2 \approx 0.3155\,(\log_2 N)^2$** (**-36.9% vs. Batcher**, **-20.7% vs. Mod-3 3-Way**, and **$2.52\times$ better** than Parker–Parberry 1989 / Dobrokhotova-Maikova–Kozachinskiy–Podolskii 2023 `2 (log_k N)^2`!).
2. **Mod-3 Decimated 3-Way Merge-Sort Theorem (`Sort_3^k`):** Universal 2-layer Mod-3 cleanup (`2N - 6` insns for all `N = 3m`) achieves $D_{\text{DPX}}(3^k) = k^2 = (\log_3 N)^2 \approx 0.398\,(\log_2 N)^2$ with ultra-low instruction counts (`Sort_27` `D=9, I=228`; `Sort_81` `D=16, I=1200`).
3. **Hollow-Triangle-Free 3-Partite `Sort3` Byzantine Trimmed Mean (`a_j = j, b_j = j(j+3)/2`):** For any $N = 3m$, **depth $D = f$ (independent of $N$!)** of 3-partite circulant `Sort3` layers guarantees **0 Top-$f$ and 0 Bottom-$f$ Byzantine outliers** survive in the middle third $V_1$ (`ByzTrim3_N96_F6_D6_I768` proven `2^96` CaDiCaL UNSAT in 2.86s).

## Sorting Catalog (`Sort_3..32`, `Sort_48`, `Sort_64`, `Sort_81`, `Sort_128`, `Sort_256`)

| File(s) | `N` | Best Depth `(D, I)` | Min-Insn `(D, I)` | Classical 2-In Baseline | Proof / Notes |
|---|---:|---|---|---|---|
| `Sort_3_D1_I4.json` | 3 | **(1, 4)** | (1, 4) | `D=3, I=6` | `2^3` (+1.6% H200) |
| `Sort_4_D3_I10.json` | 4 | **(3, 10)** | (3, 10) | `D=3, I=10` | `2^4` exact optimal |
| `Sort_5_D3_I14.json` | 5 | **(3, 14)** | (3, 14) | `D=5, I=18` | `2^5` (+5.3% H200) |
| `Sort_6_D3_I20.json` | 6 | **(3, 20)** | (3, 20) | `D=5, I=24` | `2^6` (+5.4% H200; max `N` at `D=3`!) |
| `Sort_7_D4_I26.json` | 7 | **(4, 26)** | (4, 26) | `D=6, I=32` | `2^7` (+15.1% H200) |
| `Sort_8_D4_I32.json` | 8 | **(4, 32)** | (4, 32) | `D=6, I=38` | `2^8` (+11.3% H200) |
| `Sort_9_D4_I36.json` | 9 | **(4, 36)** | (4, 36) | `D=7, I=50` | `2^9` (+37.6% H200; $AG(2,3)$!) |
| `Sort_10_D5_I58.json` | 10 | **(5, 58)** | (5, 58) | `D=7, I=58` | `2^10` |
| `Sort_11_D5_I64.json` | 11 | **(5, 64)** | (5, 64) | `D=8, I=70` | `2^11` (+2.5% H200) |
| `Sort_12_D5_I70.json` | 12 | **(5, 70)** | (5, 70) | `D=8, I=78` | `2^12` (+6.2% H200) |
| **`Sort_13_D6_I84.json`** | **13** | **(6, 84)** | (6, 84) | `D=9, I=90` | `2^13` (**-3D, -6 insns**) |
| **`Sort_14_D6_I94.json`** | **14** | **(6, 94)** | (6, 94) | `D=9, I=102` | `2^14` (**-3D, -8 insns**) |
| **`Sort_15_D6_I104.json`** / `D7_I102` | **15** | **(6, 104)** | (7, 102) | `D=9, I=112` | `2^15` (**-3D** / +4.3% H200) |
| `Sort_16_D7_I112.json` | 16 | **(7, 112)** | (7, 112) | `D=9, I=120` | `2^16` (+3.8% H200) |
| **`Sort_17_D7_I126.json`** | **17** | **(7, 126)** | (7, 126) | `D=10, I=142` | `2^17` (**-3D, -16 insns**) |
| **`Sort_18_D7_I132.json`** | **18** | **(7, 132)** | (7, 132) | `D=11, I=154` | `2^18` (**MacMahon `[3]×[3]×[2]`, -4D, -22 insns**) |
| **`Sort_19..23`** (`D8` / `D9`) | 19–23 | **`D=8`** (`168..220`) | `D=9` (`148..192`) | `D=11–12` (`170..230`) | `2^19..2^23` UNSAT (**-3D to -4D**) |
| **`Sort_24_D8_I232.json`** / `D9_I200` | **24** | **(8, 232)** | (9, 200) | `D=12, I=240` | `2^24` UNSAT (**`2×Sort_12 + AM3(12,12)`, -4D**) |
| `Sort_25_D9_I212.json` / `Sort_26_D9_I222` | 25–26 | **(9, 212 / 222)** | (9, 212 / 222) | `D=13, I=260 / 276` | `2^25..2^26` UNSAT (**-4D, -48 to -54 insns**) |
| **`Sort_27_D9_I228.json`** | **27** | **(9, 228)** | (9, 228) | `D=13, I=294` | `2^27` UNSAT (**-4D, -66 insns / -22.4%**) |
| **`Sort_28..30`** (`D10` / `D11`) | 28–30 | **`D=10`** (`296..324`) | `D=11` (`294..320`) | `D=13–14` (`310..344`) | `2^28..2^30` UNSAT (**-3D to -4D**) |
| `Sort_31_D11_I336.json` | 31 | **(11, 336)** | (11, 336) | `D=14, I=360` | `2^31` UNSAT (**-3D, -24 insns**) |
| **`Sort_32_D11_I350.json`** | **32** | **(11, 350)** | (11, 350) | `D=14, I=370` (Bitonic `D=15, I=480`) | `2^32` UNSAT (**-4D & -27.1% vs Bitonic**) |
| **`Sort_48_D12_I690.json`** | **48** | **(12, 690)** | (12, 690) | Bitonic-64 `D=21` | `2^48` UNSAT (`2×Sort_24 + AM3(24,24)`) |
| **`Sort_64_D15_I1016.json`** / `D16_I1014` | **64** | **(15, 1016)** | (16, 1014) | Bitonic `D=21, I=1344` | `2^64` UNSAT (**-6D, -328 insns / -24.4%**) |
| **`Sort_81_D16_I1200.json`** | **81** | **(16, 1200)** | (16, 1200) | Bitonic-128 `D=28` | `2^81` UNSAT (**`k^2=16` Mod-3 3-Way**) |
| **`Sort_128_D20_I2778.json`** | **128** | **(20, 2778)** | (20, 2778) | Bitonic `D=28, I=3584` | **`2^128` UNSAT in 1.73s (-8D, -22.5%)** |
| **`Sort_256_D26_I7240.json`** | **256** | **(26, 7240)** | (26, 7240) | Bitonic `D=36, I=9216` | **`2^256` UNSAT in 14.43s (-10D, -21.4%)** |

## Merging & Byzantine Trimmed-Mean Catalog

| File | Task | `N` | Depth `D` | Insns | Gates (`S3+S2`) | Optimality / Guarantee |
|---|---|---:|---:|---:|---|---|
| `Merge_2x2_D2_I6.json` .. `Merge_8x8_D3_I48.json` | `merge:2x2..8x8` | 4–16 | **2–3** | **6–48** | `1+1..8+8` | Contiguous `2x2..8x8` (+3.0% H200 at `8x8`) |
| `Merge_9x9_D3_I66.json` | `merge:9x9` | 18 | **3** | **66** | `12 + 9` | **Exact depth-optimal $\lceil\log_3 18\rceil = 3$** (`AM3`) |
| `Merge_12x12_D3_I92.json` | `merge:12x12` | 24 | **3** | **92** | `20 + 6` | **Exact depth-optimal $\lceil\log_3 24\rceil = 3$** (`AM3`) |
| `Merge_16x16_D4_I126.json` | `merge:16x16` | 32 | **4** | **126** | `16 + 31` | **Exact depth-optimal $\lceil\log_3 32\rceil = 4$** (vs Bitonic `D=5, I=160`) |
| `Merge_32x32_D4_I316.json` | `merge:32x32` | 64 | **4** | **316** | `70 + 18` | **Exact depth-optimal $\lceil\log_3 64\rceil = 4$** (vs Bitonic `D=6, I=384`) |
| `Merge3_3x3x3_D3_I24.json` / `Merge3_9x9x9_D5_I120.json` | `merge3` | 9 / 27 | **3 / 5** | **24 / 120** | `5+2` / `23+14` | Mod-3 decimated 3-way merge |
| `ByzTrim3_N24_F4_D4_I128.json` | `byzantine_trim3:4` | 24 | **4** | 128 | `32 + 0` | `2^24` UNSAT: **0 Top-4 & 0 Bot-4 leaks in $V_1$** |
| `ByzTrim3_N48_F4_D4_I256.json` / `F5_D5_I320` | `byzantine_trim3:4,5` | 48 | **4 / 5** | 256 / 320 | `64+0` / `80+0` | `2^48` UNSAT: **0 Top-4/5 & Bot-4/5 leaks in $V_1$** |
| **`ByzTrim3_N96_F6_D6_I768.json`** | `byzantine_trim3:6` | **96** | **6** | 768 | `192 + 0` | **`2^96` UNSAT: 0 Top-6 & Bot-6 leaks in $V_1$ (4.7× shallower than Bitonic-128!)** |

## Exact `DPX Median` Frontier (`N = 9..27` Odd — Nearly 2× Shallower Than Classical!)

Built via MacMahon plane-partition collapse ($M(3,3,3) = 980$, only 83 weight-13 states on $[3]^3$), reflection-symmetric antichain layers ($AG(3,3) + L_3$ collapses `83 -> 18` states and `19 -> 11` active wires!), and exact CaDiCaL tail synthesis — every network verified across all `2^N` binary inputs:

| File | `N` | Depth `D` | Insns `I` (`S3+S2`) | `DPX Sort` `(D, I)` | Classical `Median` `D` | Construction |
|---|---:|---:|---:|---|---|---|
| `Median_9_D3_I28.json` | 9 | **3** | **28** (`7+0`) | `(4, 36)` | 6 (**2.0×**) | $AG(2,3)$ `[3]×[3]` + anti-diagonal `Sort3` |
| `Median_11_D5_I50.json` | 11 | **5** | **50** (`11+3`) | `(5, 64)` | 7 (**1.4×**) | Symmetric `[3]×[3]+pair` + SAT tail |
| `Median_13_D5_I60.json` | 13 | **5** | **60** (`12+6`) | `(6, 84)` | 8 (**1.6×**) | Symmetric `[3]×[3]+2-pairs` + SAT tail |
| **`Median_15_D5_I70.json`** | **15** | **5** | **70** (`16+3`) | `(6, 104)` | 10 (**2.0×**) | Symmetric `3+[3]×[3]+3` + SAT tail |
| **`Median_17_D6_I88.json`** | **17** | **6** | **88** (`16+12`) | `(7, 126)` | 10 (**1.7×**) | Pinned `[3]×[3]×[2]+1` `Median_19 D=6` |
| **`Median_19_D6_I100.json`** | **19** | **6** | **100** (`20+10`) | `(8, 168)` | 11 (**1.8×**) | Symmetric `[3]×[3]×[2]+1` + SAT tail |
| `Median_21_D7_I126.json` | 21 | **7** | **126** (`26+11`) | `(8, 194)` | 12 (**1.7×**) | Pinned $AG(3,3)$ `Median_27 D=7` |
| `Median_23_D7_I138.json` | 23 | **7** | **138** (`30+9`) | `(8, 220)` | 12 (**1.7×**) | Pinned $AG(3,3)$ `Median_27 D=7` |
| **`Median_25_D7_I150.json`** | **25** | **7** | **150** (`34+7`) | `(9, 212)` | 13 (**1.9×**) | Pinned $AG(3,3)$ `Median_27 D=7` (beats classical on BOTH `D` & `I`!) |
| **`Median_27_D7_I162.json`** | **27** | **7** | **162** (`40+1`) | `(9, 228)` | 13+ (**1.9×+**) | $AG(3,3)$ `[3]^3` + symmetric antichain $L_3$ + SAT tail (`D=6` UNSAT!) |

## Synchronized 3-ary Tournament `SortedTopK` & Antipodal `TopKMerge`

| File | Task | `N` | Depth `D` | Insns `I` (`S3+S2`) | Notes / Verification |
|---|---|---:|---:|---:|---|
| `SortedTop2_9_D3_I22.json` | `sorted_topk:2` | 9 | **3** | **22** (`5+1`) | `2^9` CaDiCaL UNSAT |
| **`SortedTop2_16_D4_I44.json`** | `sorted_topk:2` | **16** | **4** | **44** (`9+4`) | GPU warp-half: **-43% D & -61% insns vs `Sort_16`**, `2^16` UNSAT |
| **`SortedTop2_27_D4_I76.json`** | `sorted_topk:2` | **27** | **4** | **76** (`19+0`) | Pure `Sort3`, tight capacity `3/3`, `2^27` UNSAT |
| **`SortedTop2_32_D5_I94.json`** | `sorted_topk:2` | **32** | **5** | **94** (`21+5`) | GPU warp: **-55% D & -73% insns vs `Sort_32`**, `2^32` UNSAT |
| **`SortedTop2_54_D5_I158.json`** | `sorted_topk:2` | **54** | **5** | **158** (`39+1`) | Tight capacity `2/3+2/3+2/3+1=3`, `2^54` UNSAT |
| **`SortedTop2_64_D6_I188.json`** | `sorted_topk:2` | **64** | **6** | **188** (`46+2`) | **-60% D & -81% insns vs `Sort_64`**, `2^64` UNSAT |
| `SortedTop2_81_D6_I238.json` | `sorted_topk:2` | 81 | **6** | **238** (`59+1`) | `2^81` CaDiCaL UNSAT |
| `SortedTop3_9_D4_I32.json` | `sorted_topk:3` | 9 | **4** | **32** (`7+2`) | `2^9` CaDiCaL UNSAT |
| `SortedTop3_16_D5_I66.json` | `sorted_topk:3` | 16 | **5** | **66** (`12+9`) | GPU warp-half, `2^16` UNSAT |
| **`SortedTop3_27_D5_I112.json`** | `sorted_topk:3` | **27** | **5** | **112** (`28+0`) | Pure `Sort3`, **-4D & -51% insns vs `Sort_27`**, `2^27` UNSAT |
| `SortedTop3_32_D7_I140.json` | `sorted_topk:3` | 32 | **7** | **140** (`30+10`) | GPU warp: **-36% D & -60% insns vs `Sort_32`**, `2^32` UNSAT |
| **`SortedTop3_64_D7_I280.json`** | `sorted_topk:3` | **64** | **7** | **280** (`68+4`) | **-53% D & -72% insns vs `Sort_64`**, `2^64` UNSAT |
| **`SortedTop3_81_D7_I356.json`** | `sorted_topk:3` | **81** | **7** | **356** (`88+2`) | Pipelined 3-ary tournament, `2^81` CaDiCaL UNSAT |
| `TopKMerge_4x4_K4_D2_I18.json` | `sorted_topk_merge:4x4:4` | 8 | **2** | **18** (`4+1`) | Pruned `AM3(4,4)` |
| `TopKMerge_8x8_K8_D3_I40.json` | `sorted_topk_merge:8x8:8` | 16 | **3** | **40** (`6+8`) | Pruned `AM3(8,8)` |
| `TopKMerge_9x9_K9_D3_I42.json` | `sorted_topk_merge:9x9:9` | 18 | **3** | **42** (`6+9`) | Antipodal-`Sort2` + Mod-3 Bitonic `Sort3` (`-36%` vs `Merge_9x9`) |
| `TopKMerge_12x12_K12_D3_I64.json` | `sorted_topk_merge:12x12:12` | 24 | **3** | **64** (`13+6`) | Pruned `AM3(12,12)` (`-30%` vs `Merge_12x12`) |
| `TopKMerge_16x16_K16_D4_I96.json` | `sorted_topk_merge:16x16:16` | 32 | **4** | **96** (`12+24`) | Pruned `AM3(16,16)` (`-24%` vs `Merge_16x16`) |
| `TopKMerge_27x27_K27_D4_I162.json` | `sorted_topk_merge:27x27:27` | 54 | **4** | **162** (`27+27`) | Antipodal-`Sort2` + Mod-3 Bitonic `Sort3` (`-39%` vs full merge) |
| **`TopKMerge_32x32_K32_D4_I204.json`** | `sorted_topk_merge:32x32:32` | **64** | **4** | **204** (`42+18`) | Pruned `AM3(32,32)` (`-35%` vs `Merge_32x32`, stays at `D=4`!) |

## Sub-`0.3155 (log_2 N)^2` Periodic `Sort3` Barrier Results (Exact SAT UNSAT)

By exact column-count CaDiCaL CEGIS, we proved **UNSAT** across all periodic-$d$ multi-way `Sort3` families attempting to beat the Antipodal Mod-3 2-way constant $\frac{1}{2\log_2 3} \approx 0.3155$:
- Depth 2 (`max_o <= 2`): `d=3 p=4..6` antipodal (`0.01s`), `d=4 p=4`, `d=5 p=3`, `d=6 p=3` ordered & antipodal (`0.04–0.27s`) — **all UNSAT**.
- Depth 3: `d=3 p=8..10`, `d=4 p=6..8`, `d=5 p=5` (`0.87–3.87s`), `d=6 p=4` antipodal (both unrestricted `o<=1` in `12.24s` and reflection-symmetric `o<=2` in `0.50s`), and reflection-symmetric `d=9 p=3,4` antipodal `o<=1` (`0.45–0.90s`) — **all UNSAT** (leaving only non-antipodal/higher-offset `d>=9` open).
