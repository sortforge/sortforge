# Verified Hardware-Exact CPU Crossbar & Branchless Half-CE Networks (`crossbar-forge`)

**65 formally verified** (`2^N` exhaustive or exact CaDiCaL Tseitin UNSAT over `2^24`, `2^32`, and `2^64`) comparator and monotone `min`/`max` networks synthesized under real CPU ISA hardware cost models across four tracks:

1. **AVX-512 Masked `1×16`, `vpermt2d` `2×16=32`, & `4×16=64` Universal Crossbar** (`0` blends via merge-masked `vpminsd{k}` / `vpmaxsd{k}`, up to `Sort(64)` and `TopK16/32/8(64)` all `2^64` UNSAT!).
2. **ARM64 NEON Exact Register Bus (`2×4=8` & `4×4=16`)** (exact `vrev64`/`vext`/`vtrn`/`vzip`/`vuzp` permutes ONLY, **0 `vbsl` blends**, exact SAT UNSAT lower bounds).
3. **Zero-Blend Cayley & Sorted-Invariant Streaming OLAP Top-N (`Top-8`, `Top-16`, `Top-32`) + `qselect` Base Cases (`AVX2` & `AVX-512`)** (Universal `M×L → Top-L` Zero-Blend Cayley Theorem up to `8×8 → Top-8` & `4×16 → Top-16` proven `2^64` UNSAT; **up to `138.2×` vs `std::nth_element`, `16.6×` vs Bitonic SIMD, `14.99×` vs `std::priority_queue` on adversarial descending, and `8.16×–12.18×` on AVX2 `nth_element(16, 24, 32, 64)` base cases**).
4. **AlphaDev-Plus Scalar Branchless Half-CE (`2F + H`) & Monotone `min`/`max` DAGs** (**exact 1-to-1 `2F + H` hardware `vpminsd`/`vpmaxsd` instruction match with `0` branches (`jcc = 0`) verified by `objdump -d`**, **up to `17.84×` vs `std::nth_element`**).

---

## 1. AVX-512 Masked `1×16` & `vpermt2d` `2×16=32` Universal Crossbar (0 Blends)

Every `1×16` layer uses AVX-512 merge-masking (`vpminsd` + `vpmaxsd{k_max}`, **0 blend instructions**), and dead half-CE layers (`k_max = 0`) execute in a **single masked `vpminsd{k_min}`**.

### 1A. Single-Register `AVX512_1x16` (`N = 16`, Verified `2^16` + CaDiCaL UNSAT)

| Record | Task | Depth `D` | Cross-128b (`vpermd`/`vshufi32x4`) | Intra-128b (`vpshufd`) | Masked Half-CE Layers | CEs | Blends | Exact Lower Bound |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `avx512_1x16_topk4_d7_c2.json` | `TopK4(16)` | **7** | **2** | 5 | **2** | 40 | **0** | **`C <= 1` PROVEN UNSAT** (`0.62s`) |
| `avx512_1x16_stopk4_d9_c2.json` | `SortedTopK4(16)` | **9** | **2** | 7 | **2** | 44 | **0** | **`C <= 1` PROVEN UNSAT** |
| `avx512_1x16_topk8_d7_c2.json` | `TopK8(16)` | **7** | **2** (`1 vpermd + 1 vshufi32x4`) | 5 | **1** (`k_max=0`) | 51 | **0** | **`C <= 1` PROVEN UNSAT** (`1.34s`) |
| `avx512_1x16_stopk8_d10_c3.json` | `SortedTopK8(16)` | **10** | **3** | 7 | **1** | 64 | **0** | `C <= 1` UNSAT |
| `avx512_1x16_median_d10_c3.json` | `Median(16)` | **10** | **3** | 7 | — | 66 | **0** | **`C <= 1` PROVEN UNSAT** (`0.58s`) |
| `avx512_1x16_sort_d10_c3.json` | `Sort(16)` (Min-Cross) | **10** | **3** | 7 | 0 | 76 | **0** | **`C <= 1` UNSAT** (`0.73s`); **`C <= 2` POOL-UNSAT** (`D=9..11`) |
| `avx512_1x16_sort_d9_opt.json` | `Sort(16)` (Opt-Depth) | **9** | 7 | 2 | 0 | **61** | **0** | **Optimal classical depth `D = 9`** (`D=8` impossible) |

### 1B. Dual-Register `AVX512_2x16` (`N = 32`, Verified `2^32` CaDiCaL Tseitin UNSAT)

| Record | Task | Depth `D` | `vpermt2d` Rounds | `vpermd_both` | `vpshufd_both` | Free `vert` (`0` shfl) | CEs | Blends | Comparison |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `avx512_2x16_topk4_d10_c2.json` | `TopK4(32)` | **10** | **0** | **2** | 7 | **1** | 92 | **0** | Only **2 cross-128b shuffles total** for 32 → Top-4 |
| `avx512_2x16_topk8_d11_c3.json` | `TopK8(32)` | **11** | **0** | **3** | 7 | **1** | 136 | **0** | Only **3 cross-128b rounds total** for 32 → Top-8 |
| `avx512_2x16_stopk8_d14_c4.json` | `SortedTopK8(32)` | **14** | **0** | **4** | 9 | **1** | 148 | **0** | 0 `vpermt2d`, 0 blends, `2^32` UNSAT |
| `avx512_2x16_topk16_d10.json` | `TopK16(32)` (Low-Lat) | **10** | **0** | 7 | 2 | **1** | 138 | **0** | **-37.5% depth vs 16-round Cayley** (`10` vs `16`) |
| `avx512_2x16_topk16_d11_c3.json` | `TopK16(32)` (Min-Cross) | **11** | **0** | **3** | 7 | **1** | 168 | **0** | Only **3 cross-128b/reg** + 1 free `vpminsd` |
| `avx512_2x16_sort32_d14_vpermt2d.json` | `Sort(32)` (Crossbar) | **14** | 10 | 2 | 2 | 0 | **185** | **0** | **Beats Bitonic `Sort(32)` (`D=15`, `240` CEs) on depth & CEs** |
| `avx512_2x16_median_d15_c5.json` | `Median(32)` (Min-Cross) | **15** | **0** | **5** | 9 | **1** | 198 | **0** | `0 vpermt2d`, 4 masked Half-CE reduction rounds, `2^32` UNSAT |
| `avx512_2x16_median_d14_opt.json` | `Median(32)` (Opt-Depth) | **14** | **0** | — | — | **1** | **168** | **0** | `0 vpermt2d`, 4 masked Half-CE reduction rounds, `2^32` UNSAT |

### 1C. Quad-Register `AVX512_4x16` (`N = 64`, Verified `2^64` CaDiCaL Tseitin UNSAT, 0 Blends)

| Record | Task | Model / Depth | Shuffles / Cross-128b | Blends | CEs | Breakthrough |
|---|---|---|---:|---:|---:|---|
| `avx512_4x16_topk16_cayley.json` | `TopK16(64)` | Zero-Blend Cayley `4×16` (`16` rds) | **15** (`12 vpshufd + 3 vshufi32x4`) | **0** | 768 | **Universal `M×L → Top-L` Theorem (`2^64` UNSAT in `0.00s`!)** |
| `avx512_4x16_topk32_cayley_s30.json` | `TopK32(64)` | Zero-Blend Cayley `4×16` Halver | **30** (`24 vpshufd + 6 vshufi32x4`) | **0** | 1280 | `4×16` + `3×16` cascade, **0 blends, 0 `vpermt2d` (`2^64` UNSAT)** |
| `avx512_4x16_topk8_d15_c4.json` | `TopK8(64)` | Half-Cleaner Collapse (`D=15`) | **4** cross-128b rounds (`9 vpshufd + 2 vert`) | **0** | 304 | **Only 4 cross-128b rounds, 0 `vpermt2d` (`2^64` UNSAT)** |
| `avx512_4x16_sort64_d20_vpermt2d.json` | `Sort(64)` | `vpermt2d` Crossbar (**`D=20`**) | `18 vpermt2d + 2 vpshufd` | **0** | **521** | **Beats Bitonic `Sort(64)` (`D=21`, `672` CEs), `2^64` UNSAT** |

---

## 2. ARM64 NEON Exact Register Bus (`vrev64`/`vext`/`vtrn`/`vzip`/`vuzp`, 0 Blends)

Synthesized under the **exact AArch64 NEON 4×32-bit permute ISA** (no arbitrary `vpshufd` — only `vrev64`, `vext #1/#2/#3`, `vtrn1/2`, `vzip1/2`, `vuzp1/2`, `vtrn1/2_64`) with **zero `vbsl` blend instructions** and **zero mask constants**.

### 2A. `NEON_2x4` (`N = 8`, Exhaustively Verified `2^8`)

| Record | Task | NEON Permutes | `vmin/vmax` Rounds | Total Vector Insns | Blends | Exact SAT UNSAT Lower Bound |
|---|---|---:|---:|---:|---:|---|
| `neon_2x4_topk4.json` | `TopK4(8)` | **3** (`r1_ext1/2/3`) | 4 | **11** | **0** | **`P <= 2` PROVEN UNSAT** (`0.13s`) — **Exact Optimal** |
| `neon_2x4_topk2.json` | `TopK2(8)` | **4** | 5 | **14** | **0** | **`P <= 3` PROVEN UNSAT** (`0.25s`) — **Exact Optimal** |
| `neon_2x4_median_p6.json` | `Median(8)` | **6** | 6 | **18** | **0** | **`P <= 5` PROVEN UNSAT** (`13.65s`, `S<=7`) — **Exact Optimal** |
| `neon_2x4_stopk4_p8.json` | `SortedTopK4(8)` | **8** | 8 | **24** | **0** | **`P <= 6` PROVEN UNSAT** (`11.23s`, `S<=7`) |
| `neon_2x4_sort_p9.json` | `Sort(8)` | **9** (`ext1/2/3`, `trn32`, `zip32`) | 9 | **27** | **0** | Beats standard NEON Bitonic `Sort(8)` (`14+` perms + blends) |

### 2B. `NEON_4x4` (`N = 16`, Exhaustively Verified `2^16`)

| Record | Task | NEON Permutes | `col_sort4` Rounds | Blends | Exact Lower Bound / Breakthrough |
|---|---|---:|---:|---:|---|
| `neon_4x4_topk4_p3.json` | `TopK4(16)` | **3** (`r0_rev64, r0_ext2, r0_rev64`) | 4 | **0** | **`P <= 2` PROVEN UNSAT** (`0.07s`) — **Exact Optimal Klein-4 Theorem!** |
| `neon_4x4_topk8_p4.json` | `TopK8(16)` (Min-Perm) | **4** (`r1_ext3, r2_ext1, r2_ext2, r1_ext1`) | 5 | **0** | **`P <= 3` PROVEN UNSAT** (`0.15s`) — **Exact Optimal Halver(16)!** |
| `neon_4x4_topk8_p5.json` | `TopK8(16)` (Min-Round) | **5** (`shear_0123, r1_ext2, r1_ext1`) | **4** | **0** | **`P <= 4` at `R=4` PROVEN UNSAT** (`9.37s`) — Pareto-optimal! |
| `neon_4x4_median_p8.json` | `Median(16)` | **8** | 5 | **0** | 4-perm `TopK8` + 4-perm horizontal `max(r1)/min(r2)` |
| `neon_4x4_sort_p22_col_p30_row.json` | `Sort(16)` | **22** (col-major) / **30** (row-major) | 3 | **0** | **-54% col-major / -37.5% row-major** vs NEON Bitonic (`32p + 16b = 48`) |

---

## 3. Zero-Blend Cayley & Sorted-Invariant Streaming OLAP Top-N (`AVX2` & `AVX-512`)

### 3A. Verified Streaming & Register-Batched Kernels

| Record | ISA | Invariant / Input | Output | Shuffles | Cross-128b | Blends | Verification |
|---|---|---|---:|---:|---:|---:|---|
| `stream_avx2_4x8_topk8_cayley.json` | **AVX2** | `4×8 = 32` Unsorted | `Top-8` | **7** (`6 vpshufd + 1 vperm2i128`) | **1** | **0** | **`2^32` CaDiCaL UNSAT** (only 3 bubble `min/max`/round!) |
| `avx2_8x8_topk8_cayley.json` | **AVX2** | `8×8 = 64` Unsorted | `Top-8` | **7** (`6 vpshufd + 1 vperm2i128`) | **1** | **0** | **`2^64` CaDiCaL UNSAT** (64 → Top-8 in **1 cross-128b**!) |
| `avx2_3x8_topk8_cayley.json` | **AVX2** | `3×8 = 24` Unsorted | `Top-8` | **7** (`6 vpshufd + 1 vperm2i128`) | **1** | **0** | **`2^24` CaDiCaL UNSAT** (`nth_element(24, 8)` base case) |
| `avx2_4x8_topk16_cayley_s14.json` | **AVX2** | `4×8 = 32` Unsorted | `Top-16` | **14** (`12 vpshufd + 2 vperm2i128`) | **2** | **0** | **`2^32` CaDiCaL UNSAT** (`nth_element(32, 16)` Halver!) |
| `stream_avx2_4x8_topk4_c1.json` | **AVX2** | `4×8 = 32` Unsorted | `Top-4` | 10 | **1** | **0** | **`2^32` CaDiCaL UNSAT** |
| `stream_avx2_s8p8_topk8_s6.json` | **AVX2** | `Sorted(8) + Unsorted(8)` | `Top-8` | **6** (`5 vpshufd + 1 vpermd`) | **1** | 0 merge | Exhaustive `9×256` + CaDiCaL UNSAT (`D=4, S<=3` UNSAT) |
| `stream_avx2_s8p8_stopk8_s9.json` | **AVX2** | `Sorted(8) + Unsorted(8)` | `SortedTop-8` | **9** (`7 vpshufd + 2 cross`) | **2** | — | **-44% vs Bitonic (`16` shfl)**, **-31% vs from-scratch (`13`)** |
| `stream_avx512_s16p16_topk16_s10.json` | **AVX-512** | `Sorted(16) + Unsorted(16)` | `Top-16` | **10** (`7 vpshufd + 3 cross`) | **3** | **0** | **`2^32` CaDiCaL UNSAT** (vs 15 Cayley, 29 Bitonic) |
| `stream_avx512_s16p16_stopk16_s14.json` | **AVX-512** | `Sorted(16) + Unsorted(16)` | `SortedTop-16` | **14** (`9 vpshufd + 5 cross`) | **5** | **0** | **`2^32` CaDiCaL UNSAT** (vs 33 Bitonic) |

### 3B. Live Single-Core AVX2 Benchmarks (`Intel Core i3-12100`, `experimental/scripts/bench_crossbar_cpu.cpp`, 0 Errors)

**Streaming OLAP Top-8 (`int32`, `ns/elem`):**

| Distribution | `N` | **Cayley `4×8`** | `SortedInv` (9 shfl) | Bitonic SIMD | `std::nth_element` | `std::partial_sort` | `std::priority_queue` | vs `PQ` | vs `nth` | vs Bitonic |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Random | 1,024 | **0.205** | 0.167 | 0.500 | 1.116 | 0.467 | 0.581 | **2.83×** | **5.44×** | **2.44×** |
| Random | 16,384 | **0.048** | 0.040 | 0.509 | 3.436 | 0.366 | 0.389 | **8.13×** | **71.83×** | **10.64×** |
| Random | 262,144 | **0.046** | 0.052 | 0.528 | 3.725 | 0.403 | 0.358 | **7.77×** | **80.85×** | **11.46×** |
| Random | 1,048,576 | **0.072** | 0.073 | 0.557 | 6.897 | 0.554 | 0.373 | **5.19×** | **95.99×** | **7.76×** |
| Descending (Adv) | 1,024 | **0.366** | 0.556 | 0.503 | 0.577 | 3.068 | 4.223 | **11.55×** | **1.58×** | **1.38×** |
| Descending (Adv) | 16,384 | **0.370** | 0.558 | 0.506 | 0.509 | 3.121 | 4.397 | **11.87×** | **1.37×** | **1.37×** |
| Descending (Adv) | 262,144 | **0.368** | 0.562 | 0.507 | 0.566 | 3.158 | 4.390 | **11.93×** | **1.54×** | **1.38×** |
| Descending (Adv) | 1,048,576 | **0.377** | 0.579 | 0.534 | 0.882 | 3.895 | 5.647 | **14.99×** | **2.34×** | **1.42×** |
| Zipf | 1,024 | **0.180** | 0.162 | 0.591 | 1.324 | 0.515 | 0.670 | **3.73×** | **7.36×** | **3.29×** |
| Zipf | 16,384 | **0.046** | 0.043 | 0.522 | 1.186 | 0.548 | 0.467 | **10.21×** | **25.93×** | **11.41×** |
| Zipf | 262,144 | **0.036** | 0.036 | 0.523 | 3.145 | 0.409 | 0.349 | **9.81×** | **88.40×** | **14.69×** |
| Zipf | 1,048,576 | **0.103** | 0.102 | 0.646 | 4.645 | 0.514 | 0.357 | **3.47×** | **45.15×** | **6.28×** |

**Streaming OLAP Top-16 (`int32`) & Top-8 (`float32`, `N = 262,144`):**
- **Top-16 `int32` Random (`256K`)**: **`0.036 ns/elem`** (**`9.96×`** vs `priority_queue`, **`67.95×`** vs `nth_element`)
- **Top-16 `int32` Zipf (`256K`)**: **`0.036 ns/elem`** (**`9.65×`** vs `priority_queue`, **`106.71×`** vs `nth_element`)
- **Top-16 `int32` Descending (`16K..1M`)**: **`0.821 ns/elem`** (**`5.89×–11.42×`** vs `priority_queue`, **`5.14×–6.38×`** vs `partial_sort`)
- **Top-8 `int32` Zero-Blend `8×8` Cayley Descending (`256K`)**: **`0.307 ns/elem`** (**`1.27×`** faster than `4×8` Cayley, **`14.3×`** vs `PQ`, **`1.65×`** vs Bitonic SIMD!)
- **Top-8 `float32` Random (`256K`)**: **`0.050 ns/elem`** (**`104.66×`** vs `nth_element`, **`9.31×`** vs `priority_queue`)
- **Top-8 `float32` Zipf (`256K`)**: **`0.041 ns/elem`** (**`119.03×`** vs `nth_element`, **`11.01×`** vs `priority_queue`)

### 3C. Streaming OLAP Top-32 (`4-reg` Zero-Blend Cayley AVX2, `int32`, `ns/elem`, 0 Errors)

| Distribution | `N` | **Cayley `Top-32`** | Bitonic `Top-32` | `std::nth_element` | `std::partial_sort` | `std::priority_queue` | vs `PQ` | vs `nth` | vs Bitonic |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Random | 1,024 | **1.082** | 0.976 | 0.512 | 1.092 | 1.254 | **1.16×** | 0.47× | 0.90× |
| Random | 16,384 | **0.261** | 0.972 | 0.490 | 0.432 | 0.474 | **1.82×** | **1.88×** | **3.72×** |
| Random | 262,144 | **0.065** | 0.962 | 6.204 | 0.411 | 0.361 | **5.57×** | **95.69×** | **14.84×** |
| Random | 1,048,576 | **0.064** | 0.964 | 6.009 | 0.485 | 0.353 | **5.50×** | **93.64×** | **15.02×** |
| Descending (Adv) | 262,144 | **1.217** | 0.964 | 0.578 | 13.086 | 7.496 | **6.16×** | 0.48× | 0.79× |
| Zipf | 16,384 | **0.290** | 0.963 | 6.186 | 0.689 | 0.891 | **3.07×** | **21.33×** | **3.32×** |
| Zipf | 262,144 | **0.062** | 1.033 | 8.589 | 0.477 | 0.523 | **8.42×** | **138.23×** | **16.63×** |
| Zipf | 1,048,576 | **0.165** | 1.294 | 5.965 | 0.718 | 0.500 | **3.02×** | **36.06×** | **7.83×** |

### 3D. Zero-Blend AVX2 `qselect` / `nth_element(N, k)` Base Cases (100k Random Arrays, 0 Stack Spills, 0 Calls)

| Base Case | Shuffles (Cross-128b) | Blends | **SortForge AVX2** | `std::nth_element` | **Speedup** |
|---|---:|---:|---:|---:|---:|
| `nth_element(16, 8)` | **7** (1 cross) | **0** | **23.84 ns** | 194.58 ns | **8.16×** |
| `nth_element(24, 8)` | **7** (1 cross) | **0** | **25.74 ns** | 250.56 ns | **9.73×** |
| `nth_element(24, 12)` | **20** (3 cross) | 6 | **21.46 ns** | 261.49 ns | **12.18×** |
| `nth_element(32, 8)` | **7** (1 cross) | **0** | **27.21 ns** | 304.71 ns | **11.20×** |
| `nth_element(32, 16)` | **14** (2 cross) | **0** | **26.12 ns** | 311.91 ns | **11.94×** |
| `nth_element(64, 8)` | **7** (1 cross) | **0** | **46.37 ns** | 490.98 ns | **10.59×** |

---

## 4. AlphaDev-Plus Scalar Branchless Half-CE (`2F + H`) & Monotone `min`/`max` DAGs

### 4A. Verified Half-CE Catalog (`Sort(3..8)`, `Median(3..15)`, `SelectK(4..12)`)

| Record | Task | CEs (`L`) | Depth (`D`) | Breakdown (`F + H`) | **`2F + H` Ops** | vs `Sort(N)` Ops | Exact SAT UNSAT Lower Bound |
|---|---|---:|---:|---|---:|---:|---|
| `halfce_sort_3..8.json` | `Sort(3..8)` | 3,5,9,12,16,19 | 3,3,5,5,6,6 | All Full | **6,10,18,24,32,38** | — | Classical optimal `L` & `D` |
| `halfce_median_3.json` | `Median(3)` | 3 | 3 | `1F + 2H` | **4** | -33% | **`3` PROVEN UNSAT** (`0.00s`, DAG & Half-CE) |
| `halfce_median_5.json` | `Median(5)` | 7 | 5 | `3F + 4H` | **10** | **-44%** | **`9` PROVEN UNSAT** (`0.24s`); `monotone_median_5_ops10.json` matches |
| `halfce_median_7.json` | `Median(7)` | 13 | 6 | `7F + 6H` | **20** | **-38%** | **`D=5, ops<=20` PROVEN UNSAT** (`1.68s`) |
| `halfce_median_9.json` | `Median(9)` | 20 | 7 | `12F + 8H` | **32** | **-36%** | `2^9` exhaustive + CaDiCaL UNSAT |
| `halfce_median_11.json` | `Median(11)` | 28 | 8 | `18F + 10H` | **46** | **-34%** | `2^11` exhaustive + CaDiCaL UNSAT |
| `halfce_median_13.json` | `Median(13)` | 38 | 10 | `26F + 12H` | **64** | **-29%** | `2^13` exhaustive + CaDiCaL UNSAT |
| `halfce_median_15.json` | `Median(15)` | 46 | 10 | `32F + 14H` | **78** | **-30%** | `2^15` exhaustive + CaDiCaL UNSAT |
| `halfce_topk2_4.json` | `Top2(4)` | 4 | 2 | `2F + 2H` | **6** | -40% | **`5` PROVEN UNSAT** (`0.00s`) — exact `3N-6` |
| `halfce_topk2_5.json` | `Top2(5)` | 6 | 3 | `3F + 3H` | **9** | -50% | **`8` PROVEN UNSAT** (`0.01s`) — exact `3N-6` |
| `halfce_topk2_6.json` | `Top2(6)` | 8 | 4 | `4F + 4H` | **12** | -50% | **`11` PROVEN UNSAT** (`0.94s`) — exact `3N-6` |
| `halfce_topk2_7.json` | `Top2(7)` | 10 | 4 | `5F + 5H` | **15** | -53% | **`14` PROVEN UNSAT** (`3.43s`) — exact `3N-6` |
| `halfce_topk2_8.json` | `Top2(8)` | 12 | 4 | `6F + 6H` | **18** | **-53%** | **`17` (`D=4`) PROVEN UNSAT** (`5.42s`) — exact `3N-6` |
| `halfce_topk3_6.json` | `Top3(6)` | 8 | 4 | `5F + 3H` | **13** | -46% | **`12` PROVEN UNSAT** (`1.35s`) |
| `halfce_topk3_7.json` | `Top3(7)` | 11 | 5 | `7F + 4H` | **18** | -44% | `2^7` exhaustive |
| `halfce_topk3_8.json` | `Top3(8)` | 13 | 5 | `8F + 5H` | **21** | **-45%** | `2^8` exhaustive |
| `halfce_topk4_8.json` | `Top4(8)` | 14 | 4 | `10F + 4H` | **24** | -37% | **`23` (`D=4`) PROVEN UNSAT** (`4.32s`) |
| `halfce_topk3_9.json` | `Top3(9)` | 17 | 5 | `11F + 6H` | **28** | -44% | `2^9` exhaustive |
| `halfce_topk4_9.json` | `Top4(9)` | 17 | 6 | `12F + 5H` | **29** | -42% | `2^9` exhaustive |
| `halfce_topk4_12.json` | `Top4(12)` | 27 | 6 | `19F + 8H` | **46** | **-41%** | `2^12` exhaustive + CaDiCaL UNSAT |

### 4B. Live Single-Core Scalar Benchmark & `objdump -d` Branchless Audit (`Core i3-12100`, 100k Random Arrays)

| Primitive | `2F + H` | Emitted x86-64 `vpminsd`/`vpmaxsd` | Conditional Branches (`jcc`) | **SortForge Half-CE** | STL Baseline (`std::sort` / `nth_element`) | **Speedup** |
|---|---:|---:|---:|---:|---:|---:|
| `Sort(5)` | 18 | **18** | **0** | **3.85 ns** | 32.52 ns | **8.45×** |
| `Sort(8)` | 38 | **38** | **0** | **6.57 ns** | 60.92 ns | **9.27×** |
| `Median(5)` | 10 | **10** | **0** | **5.12 ns** | 36.87 ns | **7.21×** |
| `Median(7)` | 20 | **20** | **0** | **7.23 ns** | 56.84 ns | **7.86×** |
| `Median(9)` | 32 | **32** | **0** | **5.26 ns** | 83.12 ns | **15.81×** |
| `Median(15)` | 78 | **78** | **0** | **14.52 ns** | 160.46 ns | **11.05×** |
| `Top2(8)` | 18 | **18** | **0** | **3.58 ns** | 63.89 ns | **17.84×** |
| `Top4(8)` | 24 | **24** | **0** | **4.94 ns** | 79.36 ns | **16.08×** |
| `Top4(12)` | 46 | **46** | **0** | **9.80 ns** | 125.98 ns | **12.85×** |
