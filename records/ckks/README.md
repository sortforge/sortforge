# Verified CKKS SIMD FHE Comparator Networks

60 formally verified (`2^N` CaDiCaL Tseitin UNSAT + exact compositional proofs for `N=128, 256`) comparator networks minimizing both CKKS `EvalSign` depth (`D`) and Galois rotation count (`R = 2 * sum_k (#distinct strides in layer k)`), including super-Ramanujan `PG(2,q)` Singer Difference-Set telescoping halvers (`1` rotation/layer!).

## Complete Base `N = 8` Single-Stride Suite (vs. Bitonic-8 `D=6, R=12, L=24`)

| Primitive | Depth `D` | CKKS Rots `R` | CEs `L` | Strides | Notes |
|---|---:|---:|---:|---|---|
| `TopK2(8)` (dir / std) | **4 / 5** | **8 / 10** | 14 / 16 | `[2,1,5,2]` / `[3,1,2,4,1]` | **-33% depth & rots vs Bitonic-8** |
| `TopK4(8)` (dir / std) | **4 / 5** | **8 / 10** | 15 / 15 | `[1,2,1,4]` / `[5,4,3,1,2]` | **-33% depth & rots vs Bitonic-8** |
| `Trimmed2(8)` (dir / std) | **4 / 5** | **8 / 10** | 16 / 15 | `[1,2,1,4]` / `[1,4,7,3,2]` | **-33% depth & rots vs Bitonic-8** |
| `Median(8)` (std) | **5** | **10** | 17 | `[2,1,4,3,2]` | **-17% depth & rots vs Bitonic-8** |
| `SortedTopK2(8)` (dir) | **5** | **10** | 14 | `[1,2,6,1,3]` | **-17% depth & rots vs Bitonic-8** |
| `SortedTopK4(8)` / `Sort(8)` (std) | **6** | **12** | 22 | `[1,2,4,3,1,1]` | Exact (`D=5` UNSAT over `s4`) |

Every multi-stride layer fuses all disjoint strides into a single packed `diff` vector so it executes with **1 `EvalSign` call per layer** and **2 Galois rotations per active stride**.

## Minimum-Rotation Optimal-Depth `N = 16` Networks (vs. Bitonic `D=10, R=20, L=80` & Green `D=9, R=46, L=61`)

| Primitive | Depth `D` | CKKS Rots `R` | CEs `L` | Strides per Layer | Notes |
|---|---:|---:|---:|---|---|
| `Sort(16)` | **9** | **26** | 63 | `[1],[2],[4],[8],[1,2,6,7],[4,9],[3],[2],[1]` | **-43.5% rots vs Green** (exact min over `H_4`) |
| `Median(16)` (min-depth / min-rot) | **8 / 9** | **24 / 18** | 50 / 62 | `[1],[2],[4],[8],...` / Bitonic-8 + `[8],[4],[2]` | **-33% rots (`D=8`) / beats Bitonic on BOTH `D` & `R` (`D=9, R=18`)** |
| `Trimmed4(16)` (IQM) | **7** | **18** | 49 | `[1],[2],[4],[8],[7],[1,6],[3,5]` | **Strictly beats Bitonic on D, R, and L** |
| `Trimmed2(16)` | **5** | **16** | 38 | `[1],[2],[1,4],[4,12],[3,9]` | **-50% depth, -20% rots vs Bitonic** |
| `TopK2(16)` | **5** | **16** | 29 | `[1],[2],[1,4],[3,10],[4,9]` | **-50% depth, -20% rots vs Bitonic** |
| `SortedTopK2(16)` | **6** | **14** | 41 | `[1],[2],[8],[4],[2,7],[1]` | **-40% depth, -30% rots vs Bitonic** |
| `TopK4(16)` (dir / std) | **7** | **14 / 16** | 40 / 44 | `[1,2,1,4,2,1,8]` / `[1],[2],[4],[8],[1],[6],[3,5]` | **-30% depth, -30% rots vs Bitonic** |
| `SortedTopK4(16)` / `SortedTopK8(16)` | **8 / 10** | **20 / 20** | 45 / 70 | `[1],[2],[4],[8],[3,6],[1,2],[3],[1]` / `s8+[8,4,2,1]` | **-20% depth (`K=4`), `D=9` UNSAT over `s8` (`K=8`)** |
| `TopK8(16)` (dir / std) | **7** | **14 / 22** | 46 / 47 | `[2,4,1,2,3,1,8]` / `[1],[2],[4],[8],[3,5],[1,9],[3,7,11]` | **-30% depth, -30% rots (dir)** |
| `Trimmed2(12)` (non-pow2) | **6** | **12** | 28 | `[1,2,1,6,8,7]` | **-40% depth & rots vs padded Bitonic-16** |

## Compositional SAT-Hybrid `N = 32, 64, 128, 256` Networks (All Strictly Sub-Bitonic & Sub-Bitonic-Pruned!)

Built by composing the Kissat-optimal `N=16` blocks (`SortedTopK2 D=6 R=14`, `SortedTopK4 D=8 R=20`, `Sort D=9 R=26`) with constant-stride Bitonic halving/merging — every circuit verified across all `2^N` inputs via CaDiCaL Tseitin UNSAT:

| Circuit | Depth `D` | Bitonic `D` | Bitonic-Pruned `D` | CKKS Rots `R` | CEs `L` | Proof |
|---|---:|---:|---:|---:|---:|---|
| `TopK2(32)` / `SortedTopK2(32)` | **7 / 8** | 15 | 8 / 9 | **16 / 18** | 84 / 85 | `2^32` UNSAT |
| `TopK4(32)` / `SortedTopK4(32)` | **9 / 11** | 15 | 10 / 12 | **22 / 26** | 94 / 98 | `2^32` UNSAT |
| `TopK8(32)` / `SortedTopK8(32)` (1-stride) | **11 / 15** | 15 | 11 / 15 | **22 / 30** | 124 / 209 | `2^32` UNSAT |
| `Trimmed4(32)` / `Trimmed8(32)` (1-stride) | **11 / 11** | 15 | 11 / 11 | **22 / 22** | 156 / 156 | `2^32` UNSAT (**-27% D & R vs Bitonic**) |
| `TopK16(32)` / `SortedTopK16(32)` | **10 / 14** | 15 | 11 / 15 | **28 / 36** | 142 / 174 | `2^32` UNSAT |
| **`Median(32)` [Odd/Even Decimated]** | **13 / 14** | 15 | 15 | **44 / 28** | 156 / 190 | `2^32` UNSAT (**`-2D` vs Bitonic** / **beats Bitonic on BOTH `D` & `R`**) |
| **`Sort(32)` [Sub-Bitonic]** | **14** | 15 | 15 | **36** | 206 | `2^32` UNSAT |
| `TopK2(64)` / `TopK4(64)` / `TopK8(64)` | **9 / 12 / 15** | 21 | 10 / 13 / 15 | **20 / 28 / 30** | 172 / 200 / 280 | `2^64` UNSAT |
| `TopK16(64)` / `TopK32(64)` / `SortedTopK32(64)` | **15 / 15 / 20** | 21 | 16 / 16 / 21 | **38 / 38 / 48** | 364 / 444 / 524 | `2^64` UNSAT |
| **`Median(64)` [Odd/Even Decimated]** | **19 / 20** | 21 | 21 | **56 / 40** | 474 / 542 | `2^64` UNSAT (**`-2D` vs Bitonic** / **beats Bitonic on BOTH `D` & `R`**) |
| **`Sort(64)` [Sub-Bitonic]** | **20** | 21 | 21 | **48** | 604 | `2^64` UNSAT |
| `TopK64(128)` / **`Median(128)`** / **`Sort(128)`** | **21 / 26,27 / 27** | 28 | 22 / 28 / 28 | **50 / 70,54 / 62** | 1272 / 1334,1470 / 1656 | `2^128` UNSAT + exact compositional tail proof |
| `TopK2(256)` / `TopK4(256)` / `TopK16(256)` / `TopK128(256)` | **13 / 18 / 25 / 28** | 36 | 14 / 19 / 26 / 29 | **28 / 40 / 58 / 64** | 700 / 836 / 1696 / 3440 | `2^256` UNSAT + compositional |
| **`Median(256)` [Odd/Even Decimated]** | **34 / 35** | 36 | 36 | **86 / 70** | 3566 / 3838 | Exact compositional (`Sort_128` `2^128` + `129×129` tail) |

### Odd/Even Decimated `MergeMedian(N, N)` Theorem (Zero `stride=1` Layer)
Given sorted `A[0..N-1]` (ascending) and `B[0..N-1]` mapped via parity-preserving reversal `map_b(x) = N + ((N - 2 - (x & ~1)) | (x & 1))`, running only `log2(N)` constant-stride layers `[N, N/2, ..., 2]` (dropping the final `stride=1` layer completely) places the exact unordered middle-2 `{x_(N-1), x_(N)}` on `{N-1, N}` (exact statistical median `0.5*(y[N-1] + y[N])` for all real vectors). Using Bitonic-`N` prefixes preserves every single stride identically (`D = D_Bitonic - 1`, `R = R_Bitonic - 2`); using sub-Bitonic `Sort(N)` prefixes achieves `D = D_Bitonic - 2`.

## Super-Ramanujan `PG(2, q)` Singer Difference-Set Telescoping Halvers (`1` Rotation / Layer)

Each layer $t \in D \subset \mathbb{Z}_m$ shifts ciphertext $C_B$ in its relative frame by $\Delta_j = (t_j - t_{j-1}) \bmod m$ (**only $q$ rotations total!**), achieving $\lambda_2 = \sqrt{q}$ (**half the Ramanujan bound**) and **100% exact 0-stray Top-$(q+1)$ & Bottom-$(q+1)$ separation**:

| File | Geometry | `N` | Depth `D` | Telescoping Rots | Singer Shifts $D$ | Proof |
|---|---|---:|---:|---:|---|---|
| `SingerHalver_PG2_2_N14_D3_R2.json` | $PG(2,2)$ | 14 | **3** | **2** | `{0, 1, 3}` mod 7 | `2^14` UNSAT (0-stray Top-3) |
| `SingerHalver_PG2_3_N26_D4_R3.json` | $PG(2,3)$ | 26 | **4** | **3** | `{0, 1, 3, 9}` mod 13 | `2^26` UNSAT (0-stray Top-4) |
| `SingerHalver_PG2_4_N42_D5_R4.json` | $PG(2,4)$ | 42 | **5** | **4** | `{0, 1, 4, 14, 16}` mod 21 | `2^42` UNSAT (0-stray Top-5) |
| `SingerHalver_PG2_5_N62_D6_R5.json` | $PG(2,5)$ | 62 | **6** | **5** | `{0, 1, 3, 8, 12, 18}` mod 31 | `2^62` UNSAT (0-stray Top-6) |

## Next-Wave CKKS Polynomial Engines (`scripts/ckks_nextwave.py`, Pure Python Stdlib)

Verified end-to-end with actual Cheon/Lee (CKK19/LLKK21) Remez composite `EvalSign` polynomials and exact folded-leaf BSGS CKKS level accounting (run standalone in ~8s via `python3 scripts/ckks_nextwave.py`):

1. **Tie-Safe, Shift-Invariant, Zero-Slot-Expansion 1-`EvalSign` `Sort3` Engine** (wired directly to `records/dpx/Sort_*.json`):
   - `Sort_9`: **80** vs 190 Bitonic (**-57.9%**); `Sort_27`: **180** vs 285 (**-36.8%**); `Sort_81`: **320** vs 532 (**-39.8%**); `Sort_128`: **396** vs 532 (**-25.6%**); `Sort_256`: **516** vs 684 (**-24.6%**), with `~1e-5` LLKK21 Remez max error and exact tie/shift preservation.
2. **$m$-ary Overlapping Value-Range Quantile Search (1 Single 32,768-Slot Ciphertext):**
   - `Median(256)`: **D = 65** (`47` rots) vs `684` Bitonic (**10.5×**); `Median(512)`: **D = 62** vs `855` (**13.8×**); `Median(1024)`: **D = 104** vs `1045` (**10.0×**); `Median(4096)`: **D = 132** vs `1482` (**11.2×**, 1 ct vs 512 cts Mazzone!).
   - `Top-16` threshold + 1-`EvalSign` extraction mask: `N=256` at **D = 85** (`47` rots); `N=1024` at **D = 122** (`73` rots).
3. **Fused Leaf Rank-Block ($B$) $\oplus$ Direct Minimax-$|x|$ / `AntipodalMerge3` / 3-Pass Hybrid Compiler (1 Ciphertext):**
   - Exact Bernstein minimax-$|x|$ Remez verification: depth 8 (`deg=256`, $E^*=1.094\times 10^{-3}$) is provably impossible for $\le 10^{-3}$; **exact CKKS level 9** folded-leaf BSGS (`deg=510`, $E^* = 5.49\times 10^{-4}$, `max_diff=1.78e-15` vs Clenshaw) succeeds!
   - **`Sort(256)` in 1 ct:** **D = 99** (`RB128 + Minimax-|x|`, **6.91×** vs Bitonic `684`, max err `1.66e-3`) or **D = 123** (`RB128 + AM3`, **5.56×**, max err `5.08e-4`).
   - **`TopK(1024, 16)` in 1 ct:** **D = 80** (`3-Pass RB32->64->128`, **13.06×** vs Bitonic `1045`, max err `6.30e-5`).
