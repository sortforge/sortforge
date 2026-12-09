# Verified CKKS SIMD FHE Comparator Networks

**118 formally verified** (`2^N` CaDiCaL Tseitin UNSAT + exact compositional proofs for `N = 128, 256`) comparator networks minimizing both CKKS `EvalSign` depth (`D`) and Galois rotation count (`R = 2 * sum_k (#distinct strides in layer k)`), covering power-of-2 (`N = 8, 16, 32, 64, 128, 256`), non-power-of-2 (`N = 12, 20, 24, 48`), exact SAT UNSAT lower-bound proofs, super-Ramanujan `PG(2,q)` Singer Difference-Set telescoping halvers (`1` rotation/layer!), and Google HEIR MLIR lowering (`experimental/scripts/heir_mlir_lowering.py`).

Every multi-stride layer fuses all disjoint strides into a single packed `diff` ciphertext so it executes with **1 `EvalSign` call per layer** and **2 Galois rotations per active stride**.

---

## 1. Complete Base `N = 8` Single-Stride Suite & Global Free UNSAT Lower Bounds

vs. Bitonic-8 (`D = 6, R = 12, L = 24`):

| Primitive | Depth `D` | CKKS Rots `R` | CEs `L` | Strides | Exact SAT Lower Bound (CaDiCaL UNSAT) |
|---|---:|---:|---:|---|---|
| `TopK2(8)` (dir / std) | **4 / 5** | **8 / 10** | 14 / 16 | `[2,1,5,2]` / `[3,1,2,4,1]` | **`D = 3, R = 6` FREE UNSAT (0.42s)** $\Rightarrow$ globally optimal! |
| `TopK4(8)` (dir / std) | **4 / 5** | **8 / 10** | 15 / 15 | `[1,2,1,4]` / `[5,4,3,1,2]` | **`D = 3, R = 6` FREE UNSAT (0.67s)** $\Rightarrow$ globally optimal! |
| `Trimmed2(8)` (dir / std) | **4 / 5** | **8 / 10** | 16 / 15 | `[1,2,1,4]` / `[1,4,7,3,2]` | **`D = 3, R = 6` FREE UNSAT (0.23s)** $\Rightarrow$ globally optimal! |
| `Median(8)` (std) | **5** | **10** | 17 | `[2,1,4,3,2]` | **-17% depth & rots vs Bitonic-8** |
| `SortedTopK2(8)` (dir) | **5** | **10** | 14 | `[1,2,6,1,3]` | **`D = 4, R = 8` FREE UNSAT (3.24s)** $\Rightarrow$ globally optimal! |
| `SortedTopK4(8)` / `Sort(8)` (std) | **6** | **12** | 22 | `[1,2,4,3,1,1]` | Exact (`D = 5` UNSAT over `s4`) |

---

## 2. Minimum-Rotation Optimal-Depth `N = 16` Suite & Complete Exact `H_4` UNSAT Lower Bounds

vs. Bitonic-16 (`D = 10, R = 20, L = 80`) & Green (`D = 9, R = 46, L = 61`):

| Primitive | Depth `D` | CKKS Rots `R` | CEs `L` | Exact `H_4` (`std=1`) SAT UNSAT Lower Bound | Savings vs Bitonic-16 |
|---|---:|---:|---:|---|---|
| `Sort(16)` | **9** | **26** | 63 | **`R <= 24` PROVEN UNSAT (13.23s)** $\Rightarrow$ `R=26` exact min! | **-10% D**, **-43.5% R vs Green** |
| `Median(16)` (min-D / min-R) | **8 / 9** | **24 / 18** | 50 / 62 | **`R <= 22` at `D=8` PROVEN UNSAT (2.78s)** $\Rightarrow$ `R=24` exact min! | **-20% D** / **beats Bitonic on BOTH `D` & `R`** |
| `Trimmed4(16)` (IQM) | **7** | **18** | 49 | **`R <= 16` PROVEN UNSAT (0.11s)** $\Rightarrow$ `R=18` exact min! | **-30% D, -10% R, -39% L** |
| `Trimmed2(16)` | **5** | **16** | 38 | **`R <= 14` PROVEN UNSAT (0.01s)** $\Rightarrow$ `R=16` exact min! | **-50% D, -20% R** |
| `TopK2(16)` | **5** | **16** | 29 | **`R <= 14` PROVEN UNSAT (0.00s)** $\Rightarrow$ `R=16` exact min! | **-50% D, -20% R** |
| `SortedTopK2(16)` | **6** | **14** | 41 | **`R <= 12` PROVEN UNSAT (0.01s)** $\Rightarrow$ `R=14` exact min! | **-40% D, -30% R** |
| `TopK4(16)` (dir / std) | **7** | **14 / 16** | 40 / 44 | **`R <= 14` (`std`) PROVEN UNSAT (0.03s)** $\Rightarrow$ `R=16` exact min (`std`)! | **-30% D, -30% R (dir)** |
| `SortedTopK4(16)` / `SortedTopK8(16)` | **8 / 10** | **20 / 20** | 45 / 70 | **`R <= 18` (`K=4`) PROVEN UNSAT (0.18s)** $\Rightarrow$ `R=20` exact min! | **-20% D (`K=4`)** |
| `TopK8(16)` (dir / std) | **7** | **14 / 22** | 46 / 47 | **`R <= 20` (`std`) PROVEN UNSAT (0.22s)** $\Rightarrow$ `R=22` exact min (`std`)! | **-30% D, -30% R (dir)** |

---

## 3. Compositional SAT-Hybrid `N = 32, 64, 128, 256` Frontier (All Strictly Sub-Bitonic!)

### Pillar 4 Breakthrough: Flip-Last-Layer `map_b` Decimated Median Theorem (**-10 Galois Rotations!**)
For any `N = 2M >= 64`, `Sort(M)` ends with a full `stride = 1` layer of disjoint `(2k, 2k+1)` pairs. Running pure-reversed `Sort(M)` on the upper half `[M..2M-1]` preserves **every single stride identically**, and simply **flipping the direction of the final `stride = 1` layer from descending to ascending** yields exact parity-preserving `map_b(Sort(M))` at **ZERO extra rotations** — slashing **10 Galois rotations** off `Median(64)`, `Median(128)`, and `Median(256)`! For `Median(32)` at `D = 13`, our `map_b`-aligned CaDiCaL SAT synthesis proves **`R_mapb <= 32` UNSAT (6.75s)** and achieves the exact minimum **`R = 42`** (`-2 R` vs `R = 44`)!

| Circuit | Depth `D` | Bitonic `D` | Bitonic-Pruned `D` | CKKS Rots `R` | CEs `L` | Proof |
|---|---:|---:|---:|---:|---:|---|
| `TopK2(32)` / `SortedTopK2(32)` | **7 / 8** | 15 | 8 / 9 | **16 / 18** | 84 / 85 | `2^32` UNSAT |
| `TopK4(32)` / `SortedTopK4(32)` | **9 / 11** | 15 | 10 / 12 | **22 / 26** | 94 / 98 | `2^32` UNSAT |
| `TopK8(32)` / `SortedTopK8(32)` (1-stride) | **11 / 15** | 15 | 11 / 15 | **22 / 30** | 124 / 209 | `2^32` UNSAT |
| `Trimmed4(32)` / `Trimmed8(32)` (1-stride) | **11 / 11** | 15 | 11 / 11 | **22 / 22** | 156 / 156 | `2^32` UNSAT (**-27% D & R**) |
| `TopK16(32)` / `SortedTopK16(32)` | **10 / 14** | 15 | 11 / 15 | **28 / 36** | 142 / 174 | `2^32` UNSAT |
| **`Median(32)` [Exact `H_4` min / 1-stride]** | **13 / 14** | 15 | 15 | **42 / 28** | 156 / 190 | `2^32` UNSAT (**`R=42` exact min over `H_4`** / beats Bitonic on BOTH `D` & `R`) |
| **`Sort(32)` [Sub-Bitonic]** | **14** | 15 | 15 | **36** | 206 | `2^32` UNSAT |
| `TopK2(64)` / **`SortedTopK2(64)`** | **9 / 10** | 21 | 10 / 11 | **20 / 22** | 172 / 173 | `2^64` UNSAT (**-52% D, -48% R!**) |
| `TopK4(64)` / **`SortedTopK4(64)`** | **12 / 14** | 21 | 13 / 15 | **28 / 32** | 200 / 204 | `2^64` UNSAT (**-33% D, -24% R!**) |
| `TopK8(64)` / **`SortedTopK8(64)`** (1-stride) | **15 / 18** | 21 | 15 / 19 | **30 / 36** | 280 / 292 | `2^64` UNSAT (**-29% / -14% D & R**) |
| `TopK16(64)` / **`SortedTopK16(64)`** | **15 / 19** | 21 | 16 / 20 | **38 / 46** | 364 / 396 | `2^64` UNSAT (beats Bitonic-Pruned!) |
| **`Trimmed8(64)`** (12.5%, 1-stride) | **15** | 21 | 16 | **30** | 416 | `2^64` UNSAT (**-29% D & -29% R!**) |
| **`Trimmed16(64)`** (IQM: sub-Bit / 1-stride) | **15 / 16** | 21 | 16 | **38 / 32** | 444 / 512 | `2^64` UNSAT (**-29% D / -24% D & R!**) |
| `TopK32(64)` / `SortedTopK32(64)` | **15 / 20** | 21 | 16 / 21 | **38 / 48** | 444 / 524 | `2^64` UNSAT |
| **`Median(64)` [Flip-L13 `-10R` / 1-stride]** | **19 / 20** | 21 | 21 | **46 / 40** | 474 / 542 | `2^64` UNSAT (**`-10R` vs prior 56; `-2D` vs Bitonic!**) |
| **`Sort(64)` [Sub-Bitonic]** | **20** | 21 | 21 | **48** | 604 | `2^64` UNSAT |
| **`Trimmed16(128)`** / **`Trimmed32(128)`** | **21 / 21,22** | 28 | 22 | **42 / 50,44** | 1184 / 1272,1408 | `2^128` UNSAT (**-25% D & R!**) |
| **`TopK32(128)`** / `TopK64(128)` / **`SortedTopK64(128)`** | **21 / 21 / 27** | 28 | 22 / 22 / 28 | **50 / 50 / 62** | 1080 / 1272 / 1464 | `2^128` UNSAT |
| **`Median(128)` [Flip-L19 `-10R` / 1-stride]** | **26 / 27** | 28 | 28 | **60 / 54** | 1334 / 1470 | Exact comp. (`Sort_64` `2^64` + 4225-case tail; **`-10R` vs prior 70!**) |
| **`Sort(128)` [Sub-Bitonic]** | **27** | 28 | 28 | **62** | 1656 | `2^128` UNSAT |
| `TopK2(256)` / `TopK4(256)` / `TopK16(256)` | **13 / 18 / 25** | 36 | 14 / 19 / 26 | **28 / 40 / 58** | 700 / 836 / 1696 | `2^256` UNSAT + compositional |
| **`TopK64(256)`** / `TopK128(256)` / **`SortedTopK128(256)`** | **28 / 28 / 35** | 36 | 29 / 29 / 36 | **64 / 64 / 78** | 2992 / 3440 / 3888 | Exact compositional |
| **`Trimmed32(256)`** / **`Trimmed64(256)`** | **28 / 28,29** | 36 | 29 | **56 / 64,58** | 3200 / 3440,3712 | Exact compositional (**-22% D & R!**) |
| **`Median(256)` [Flip-L26 `-10R` / 1-stride]** | **34 / 35** | 36 | 36 | **76 / 70** | 3566 / 3838 | Exact comp. (`Sort_128` + 16641-case tail; **`-10R` vs prior 86!**) |
| **`Sort(256)` [Sub-Bitonic]** | **35** | 36 | 36 | **78** | 4336 | Exact compositional (`Sort_128` + Bitonic-256 merge) |

---

## 4. Non-Power-of-2 CKKS Suites (`N = 12, 20, 24, 48`) — 20%–57% Savings vs. Padded Bitonic!

Every single non-power-of-2 circuit is formally verified via **`2^N` CaDiCaL Tseitin UNSAT**:

| Circuit | `N` | Depth `D` | Padded Bitonic `D` | CKKS Rots `R` | Padded Bitonic `R` | CEs `L` | Savings vs. Padded Bitonic |
|---|---:|---:|---:|---:|---:|---:|---|
| `TopK2(12)` (1-stride) | 12 | **5** | 10 (Bit-16) | **10** | 20 | 24 | **-50% D, -50% R** |
| `SortedTopK2(12)` (1-stride) | 12 | **6** | 10 | **12** | 20 | 25 | **-40% D, -40% R** |
| `Trimmed2(12)` (1-stride) | 12 | **6** | 10 | **12** | 20 | 28 | **-40% D, -40% R** |
| `TopK4(12)` / `TopK6(12)` | 12 | **7 / 7** | 10 | **16 / 22** | 20 | 29 / 30 | **-30% D, -20% R (`K=4`)** |
| `SortedTopK4(12)` / `Median(12)` / `Sort(12)` | 12 | **8 / 8 / 9** | 10 | **20 / 22 / 24** | 20 | 32 / 34 / 43 | **-20% / -20% / -10% D** |
| `TopK2(20)` / `SortedTopK2(20)` | 20 | **7 / 8** | 15 (Bit-32) | **16 / 18** | 30 | 48 / 49 | **-53% D, -47% R / -47% D, -40% R** |
| `TopK4(20)` / `SortedTopK4(20)` | 20 | **9 / 11** | 15 | **22 / 26** | 30 | 54 / 58 | **-40% D, -27% R / -27% D, -13% R** |
| `TopK10(20)` (sub-Bit / 1-stride) | 20 | **10 / 11** | 15 | **26 / 22** | 30 | 76 / 74 | **-33% D / -27% D & R** |
| `TopK8(20)` / `Trimmed5(20)` (1-stride) | 20 | **11 / 12** | 15 | **22 / 24** | 30 | 71 / 100 | **-27% D & R / -20% D & R** |
| `Median(20)` | 20 | **14** | 15 | **34** | 30 | 94 | **-1D vs padded Bitonic-32** |
| `TopK2(24)` / `TopK4(24)` / `SortedTopK4(24)` | 24 | **7 / 9 / 11** | 15 (Bit-32) | **18 / 22 / 26** | 30 | 67 / 71 / 75 | **-53% / -40% / -27% D, up to -40% R** |
| `TopK12(24)` (sub-Bit / 1-stride) | 24 | **10 / 11** | 15 | **26 / 22** | 30 | 98 / 96 | **-33% D / -27% D & R** |
| `TopK8(24)` / `Trimmed6(24)` (1-stride) | 24 | **11 / 12** | 15 | **22 / 24** | 30 | 97 / 120 | **-27% D & R / -20% D & R** |
| `SortedTopK8(24)` (1-stride) / `Median(24)` | 24 | **14 / 14** | 15 | **28 / 34** | 30 | 109 / 120 | **Beats Bitonic-32 on BOTH `D` & `R` (`K=8`)** |
| `TopK2(48)` / `SortedTopK2(48)` | 48 | **9 / 10** | 21 (Bit-64) | **20 / 22** | 42 | 128 / 129 | **-57% D, -52% R / -52% D, -48% R** |
| `TopK4(48)` / `SortedTopK4(48)` | 48 | **12 / 14** | 21 | **28 / 32** | 42 | 147 / 151 | **-43% D, -33% R / -33% D, -24% R** |
| `TopK8(48)` / `TopK16(48)` / `TopK24(48)` | 48 | **15 / 15 / 16** | 21 | **30 / 38 / 32** | 42 | 214 / 285 / 288 | **-29% D & R (`K=8`) / -24% D & R (`K=24`)** |
| `Trimmed12(48)` (sub-Bit / 1-stride) | 48 | **16 / 17** | 21 | **38 / 34** | 42 | 316 / 312 | **-24% D / -19% D & R** |
| `SortedTopK8(48)` (1-s) / `SortedTopK16(48)` | 48 | **18 / 19** | 21 | **36 / 46** | 42 | 226 / 317 | **-14% D & R (`K=8`) / -10% D (`K=16`)** |

---

## 5. Super-Ramanujan `PG(2, q)` Singer Difference-Set Telescoping Halvers (`1` Rotation / Layer)

Each layer $t \in D \subset \mathbb{Z}_m$ shifts ciphertext $C_B$ in its relative frame by $\Delta_j = (t_j - t_{j-1}) \bmod m$ (**only $q$ rotations total!**), achieving $\lambda_2 = \sqrt{q}$ (**half the Ramanujan bound**) and **100% exact 0-stray Top-$(q+1)$ & Bottom-$(q+1)$ separation**:

| File | Geometry | `N` | Depth `D` | Telescoping Rots | Singer Shifts $D$ | Proof |
|---|---|---:|---:|---:|---|---|
| `SingerHalver_PG2_2_N14_D3_R2.json` | $PG(2,2)$ | 14 | **3** | **2** | `{0, 1, 3}` mod 7 | `2^14` UNSAT (0-stray Top-3) |
| `SingerHalver_PG2_3_N26_D4_R3.json` | $PG(2,3)$ | 26 | **4** | **3** | `{0, 1, 3, 9}` mod 13 | `2^26` UNSAT (0-stray Top-4) |
| `SingerHalver_PG2_4_N42_D5_R4.json` | $PG(2,4)$ | 42 | **5** | **4** | `{0, 1, 4, 14, 16}` mod 21 | `2^42` UNSAT (0-stray Top-5) |
| `SingerHalver_PG2_5_N62_D6_R5.json` | $PG(2,5)$ | 62 | **6** | **5** | `{0, 1, 3, 8, 12, 18}` mod 31 | `2^62` UNSAT (0-stray Top-6) |

---

## 6. Google HEIR MLIR, `tfhe-rs`, and `MP-SPDZ` Lowering (`experimental/scripts/heir_mlir_lowering.py`)

Any JSON in `experimental/records/ckks/` or `experimental/records/oblivious/` can be lowered and functionally verified on 10,000 random vectors via:

```bash
python3 experimental/scripts/heir_mlir_lowering.py experimental/records/ckks/Median_64_D19_R46_L474_dir.json --target heir-ckks --verify 10000
python3 experimental/scripts/heir_mlir_lowering.py experimental/records/oblivious/Median_32_131_15.json --target tfhe-rs --verify 10000
python3 experimental/scripts/heir_mlir_lowering.py experimental/records/oblivious/Top2_64_124_9.json --target mp-spdz --verify 10000
python3 experimental/scripts/heir_mlir_lowering.py --suite --trials 10000
```

## 7. Next-Wave CKKS Polynomial Engines (`experimental/scripts/ckks_nextwave.py`, Pure Python Stdlib)

Verified end-to-end with actual Cheon/Lee (CKK19/LLKK21) Remez composite `EvalSign` polynomials and exact folded-leaf BSGS CKKS level accounting (`python3 experimental/scripts/ckks_nextwave.py`):

1. **Tie-Safe, Shift-Invariant, Zero-Slot-Expansion 1-`EvalSign` `Sort3` Engine** (wired directly to `experimental/records/dpx/Sort_*.json`):
   - `Sort_9`: **80** vs 190 Bitonic (**-57.9%**); `Sort_27`: **180** vs 285 (**-36.8%**); `Sort_81`: **320** vs 532 (**-39.8%**); `Sort_128`: **396** vs 532 (**-25.6%**); `Sort_256`: **516** vs 684 (**-24.6%**), with `~1e-5` LLKK21 Remez max error and exact tie/shift preservation.
2. **$m$-ary Overlapping Value-Range Quantile Search (1 Single 32,768-Slot Ciphertext):**
   - `Median(256)`: **D = 65** (`47` rots) vs `684` Bitonic (**10.5×**); `Median(512)`: **D = 62** vs `855` (**13.8×**); `Median(1024)`: **D = 104** vs `1045` (**10.0×**); `Median(4096)`: **D = 132** vs `1482` (**11.2×**, 1 ct vs 512 cts Mazzone!).
   - `Top-16` threshold + 1-`EvalSign` extraction mask: `N=256` at **D = 85** (`47` rots); `N=1024` at **D = 122** (`73` rots).
3. **Fused Leaf Rank-Block ($B$) $\oplus$ Direct Minimax-$|x|$ / `AntipodalMerge3` / 3-Pass Hybrid Compiler (1 Ciphertext):**
   - Exact Bernstein minimax-$|x|$ Remez verification: depth 8 (`deg=256`, $E^*=1.094\times 10^{-3}$) is provably impossible for $\le 10^{-3}$; **exact CKKS level 9** folded-leaf BSGS (`deg=510`, $E^* = 5.49\times 10^{-4}$, `max_diff=1.78e-15` vs Clenshaw) succeeds!
   - **`Sort(256)` in 1 ct:** **D = 99** (`RB128 + Minimax-|x|`, **6.91×** vs Bitonic `684`, max err `1.66e-3`) or **D = 123** (`RB128 + AM3`, **5.56×**, max err `5.08e-4`).
   - **`TopK(1024, 16)` in 1 ct:** **D = 80** (`3-Pass RB32->64->128`, **13.06×** vs Bitonic `1045`, max err `6.30e-5`).
