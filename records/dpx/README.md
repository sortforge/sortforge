# Verified Hopper/Blackwell (SM90+) DPX 3-Input Networks

63 formally verified (`2^N` exhaustive SWAR for `N <= 18` and exact `2^N` CaDiCaL Tseitin UNSAT all the way through `Sort_256` `2^256` UNSAT!) 3-input (`Sort3` = 4 insns via `VIMNMX3` + 2× `LOP3.LUT 0x96`) + 2-input (`Sort2` = 2 insns via `IMNMX`) sorting (`Sort_3..32` 100% contiguous + `Sort_48, 64, 81, 128, 256`), 2-way merging (`Merge_2x2..32x32`), 3-way merging (`Merge3_3x3x3`, `Merge3_9x9x9`), and Hollow-Triangle-Free 3-partite Byzantine trimmed-mean (`ByzTrim3`, `N=24, 48, 96`) networks.

Every `Sort_*` and `Merge*` file verifies directly with:

```bash
./target/release/sortforge verify dpx records/dpx/Sort_24_D8_I232.json
./target/release/sortforge verify dpx records/dpx/Sort_64_D15_I1016.json
./target/release/sortforge verify dpx records/dpx/Sort_256_D26_I7240.json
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
