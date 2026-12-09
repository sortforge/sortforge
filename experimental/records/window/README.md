# Window-Forge: Formally Verified Precondition-Aware 1D, 2D, 3D & Joint Multi-Pixel Sliding-Window Median Networks

45 strictly nondominated, formally verified comparator networks and (hierarchical) shared-core forked-DAG median kernels across 1D, 2D (`3×3`, `5×5`, `7×7`, `9×9`), 3D (`3×3×3` medical/CT/LIDAR), and Joint Multi-Pixel (`Joint2`, `Joint4`) sliding windows.

Every single network in this directory is **100% formally verified** over its entire precondition state space — using BOTH 64/256-way bit-parallel SWAR exhaustive verification (testing both full-CE and Half-CE dead-output-pruned execution) AND CaDiCaL 3.1.0 Tseitin UNSAT proofs (with Column-Unary DP cardinality encoding and `S_9`-quotient symmetry proof for `2D_9x9` over all `10^9` states).

---

## 1. Structural Theorems & Exact SAT Lower Bounds Proved

1. **Wire-Conservation Law of Half-CEs**:
   For any backward dead-output-pruned comparator network on `N` wires with `|O|` live output wires using `N_used` distinct inputs, every Half-CE (`min`-only or `max`-only) kills exactly 1 wire while every Full-CE preserves wire count. Therefore:
   $$H = N_{\text{used}} - |O|, \qquad F = L - H, \qquad \text{ops} = 2F + H = 2L - (N_{\text{used}} - |O|).$$
   Every single CE saved (`-1 L`) eliminates **two** min/max instructions (`-2 ops`), and `2D_3x3` (`L >= 10` UNSAT) immediately implies `ops*(2D_3x3) = 12` unconditionally across all depths and sizes.

2. **Value-Multiplicity Conservation Theorem (Joint Multi-Pixel Impossibility Without Fan-Out)**:
   No wire-preserving (fan-out-1) comparator network can simultaneously output two overlapping-window medians `(med(W_0), med(W_1))` whenever a single element in `W_0 ∩ W_1` can be the unique simultaneous median of both windows (true for `Joint2_3x3`, `Joint4_3x3`, `Joint2_5x5`, `Joint4_5x5`, `Joint2_7x7`, `Joint2_3x3x3`, and `1D_Joint2_W`). Confirmed by CaDiCaL UNSAT (`Joint2_3x3 D=4,5`, `1D_Joint2_W5..11 D=3..5`).
   **Hardware-optimal resolution**: **Shared-Core Forked-DAGs** (and **3-Stage Hierarchical Shared-Core Forked-DAGs** for `Joint4_5x5`, where the center pair `MergeSort_5_5(Col3, Col4)` is shared across all 4 adjacent pixels!) — compute shared interior summaries once, then zero-cost SSA register-fork into read-once per-pixel branches.

3. **Read-Once `MergeMed(S+1, S)` Optimality**:
   Merging two sorted runs `c[0..=S]` and `a[0..S]` to extract the median of `2S + 1` elements is solved by the closed-form read-once Half-CE tree:
   $$\operatorname{med}(C, A) = \min_{0 \le i \le S} \max(c_i, a_{S - 1 - i})$$
   achieving exact information-theoretic optimality **`F = 0, L* = H* = ops* = 2S, D* = ceil(log2(2S + 1))`** (proved exact via CaDiCaL UNSAT for `S = 1, 3, 5, 7, 9`).

4. **Exact Stage-by-Stage Optimality of `Joint4_5x5` & Essential-Wire Fan-In Bounds**:
   - **`MergeSort_5_5`**: **`D* = 4, L*(D=4) = 13`** (`D=3` UNSAT 0.01s, `(D=4, L=12)` UNSAT 0.32s, `(D=5, L=11)` UNSAT 9.94s).
   - **`Core_2x10_Mid6`**: **`D* = 5`** (unrestricted `D=4` UNSAT in 1.74s). Together with `MergeSort_5_5 D*=4` and `MergeMed_6_5 D*=4`, `Joint4_5x5_L129_D13_ops190.json` (`D = 4 + 5 + 4 = 13`) is **stage-by-stage depth-optimal** across all 3 stages!
   - **`MergeSort_7_7`**: **`L*(D=4) = 21`** (`(D=4, L=20)` UNSAT 1.60s).
   - **`MergeSort_3_3_3`**: **`D* >= 5` and `L(D=5) >= 16`** (`D=4` UNSAT 0.13s; `(D=5, L=13, 14, 15)` all UNSAT in 5.7–13.9s).
   - **Essential-Wire Fan-In Bounds**: Every input wire is essential (sensitive to a single-bit flip) for `2D_5x5` (`2^D >= 25 => D* >= 5`), `3D_3x3x3` (`2^D >= 27 => D* >= 5`), and `2D_7x7` (`2^D >= 49 => D* >= 6`).
   - **Tightness vs Global From-Scratch `Median_N` World Records**: Prepending `M × Sort_K` to any column-presorted network yields a valid from-scratch `Median_N` network:
     - `2D_3x3`: `3×3 + 10 = 19` (= exact `Median_9` optimum)
     - `2D_5x5`: `5×9 + 51 = 96` (within 2 CEs of the all-time SorterHunter from-scratch `Median_25` WR `94`, beating Knuth `99`)
     - `3D_3x3x3`: `9×3 + 76 = 103` (matches/beats the from-scratch `Median_27` frontier `~104`)
     - `2D_7x7`: `7×16 + 142 = 254` (within 9 CEs of the global from-scratch `Median_49` WR `245`)

---

## 2. Column-Presorted 2D & Pillar-Presorted 3D Medians

Precondition: `k` ascending-sorted columns of height `k` (state space `(k+1)^k`), or `9` ascending-sorted z-pillars of height `3` for `3D_3x3x3` (state space `4^9 = 262,144`).

| File | Task | `N` | `L` (CEs) | `D` | `F` | `H` | `ops (2F+H)` | States Verified | Lower Bounds / vs From-Scratch |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `2D_3x3_L10_D5.json` | `2D_3x3` | 9 | **10** | **5** | 2 | 8 | **12** | 64 | **EXACT GLOBAL OPTIMUM**: `D=4` UNSAT, `L=9` UNSAT (all depths!), `ops=11` UNSAT; beats classical Smith/Perrot `D=6` |
| `2D_5x5_L51_D12.json` | `2D_5x5` | 25 | **51** | 12 | 27 | 24 | **78** | 7,776 | `5×Sort5 + L51 = 96` (beats Knuth 99; 2 CEs from WR 94); `-43` CEs / `-86` ops vs WR `Median_25` |
| `2D_5x5_L53_D10.json` | `2D_5x5` | 25 | 53 | **10** | 29 | 24 | 82 | 7,776 | Lowest-depth `2D_5x5` Pareto point (`D=10` vs from-scratch `D=19..20`) |
| `2D_7x7_L142_D17.json` | `2D_7x7` | 49 | **142** | **17** | 94 | 48 | **236** | 2,097,152 | vs world-record `Median_49` (`L=245, D=19, ops=442`): **-103 CEs (-42%), -206 ops (-47%), -2 depth layers** |
| `2D_9x9_L286_D26.json` | `2D_9x9` | 81 | **286** | 26 | 206 | 80 | **492** | `10^9` | **100% exact `10^9` proof** (`9×512` `S_9`-invariance + `48,620` AVX2 + CaDiCaL UNSAT); ~2× smaller than `Median_81` |
| `2D_9x9_L292_D25.json` | `2D_9x9` | 81 | 292 | **25** | 212 | 80 | 504 | `10^9` | Lower-depth `2D_9x9` Pareto point (`D=25`) |
| `3D_3x3x3_L76_D16.json` | `3D_3x3x3` | 27 | **76** | 16 | 50 | 26 | **126** | 262,144 | `9×Sort3 + L76 = 103`; vs from-scratch `Median_27` (`103..105 CEs, 180..184 ops`): **-27 CEs, -54 ops (-30%)** |
| `3D_3x3x3_L78_D15.json` | `3D_3x3x3` | 27 | 78 | 15 | 52 | 26 | 130 | 262,144 | Pareto frontier (`D=15`) |
| `3D_3x3x3_L80_D14.json` | `3D_3x3x3` | 27 | 80 | 14 | 54 | 26 | 134 | 262,144 | Pareto frontier (`D=14`) |
| `3D_3x3x3_L83_D12.json` | `3D_3x3x3` | 27 | 83 | **12** | 57 | 26 | 140 | 262,144 | **New lowest-depth `3D_3x3x3` Pareto point (`D=12`**, compressed via CaDiCaL SAT-LNS) |

---

## 3. verified Joint Multi-Pixel Shared-Window Forked-DAG Medians

Adjacent windows share interior columns/pillars via shared core stages + zero-cost register fork into read-once branch stages. Verified **end-to-end** by Exhaustive AVX2 (`<= 2.5M` states) and CaDiCaL Tseitin UNSAT (all `1,679,616` states for `Joint4_5x5` and all `16,777,216` states for `Joint2_7x7` and `Joint2_3x3x3`).

| File | Task | `N` | Outputs `P` | Total `L` (`L/px`) | `D` | Total `ops` (`ops/px`) | States Verified | Savings vs Single-Pixel / Scratch |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `Joint2_3x3_L17_D5_ops20.json` | `Joint2_3x3` | 12 | 2 | **17 (`8.50/px`)** | **5** | **20 (`10.00/px`)** | 256 | `-16.7%` ops vs optimal `2D_3x3` (`12/px`); `3.00×` fewer ops than `Median_9` (`30/px`) |
| `Joint4_3x3_L34_D5_ops40.json` | `Joint4_3x3` | 18 | 4 | **34 (`8.50/px`)** | **5** | **40 (`10.00/px`)** | 4,096 | 4 simultaneous `3×3` medians at exact minimum depth `D=5` |
| `Joint2_5x5_L65_D14_ops96.json` | `Joint2_5x5` | 30 | 2 | **65 (`32.50/px`)** | 14 | **96 (`48.00/px`)** | 46,656 | **`-38.5%` ops/px** vs `2D_5x5` (`78/px`); **`3.50×` fewer ops** than `Median_25` (`168/px`) |
| `Joint2_5x5_L66_D13_ops98.json` | `Joint2_5x5` | 30 | 2 | 66 (`33.00/px`) | 13 | 98 (`49.00/px`) | 46,656 | Balanced Pareto (`D=13`) |
| `Joint2_5x5_L69_D12_ops104.json` | `Joint2_5x5` | 30 | 2 | 69 (`34.50/px`) | **12** | 104 (`52.00/px`) | 46,656 | **Lowest-depth `Joint2_5x5` Pareto (`D=12 = 8+4`)** |
| `Joint4_5x5_L125_D14_ops182.json` | `Joint4_5x5` | 40 | 4 | **125 (`31.25/px`)** | 14 | **182 (`45.50/px`)** | 1,679,616 | **3-stage hierarchical fork DAG** (`3×Merge55 + 2×Core2x10 + 4×MergeMed6_5`): **`-41.7%` ops/px** vs `2D_5x5`, **`3.69×` fewer ops** than `Median_25`! |
| `Joint4_5x5_L129_D13_ops190.json` | `Joint4_5x5` | 40 | 4 | 129 (`32.25/px`) | **13** | 190 (`47.50/px`) | 1,679,616 | **Stage-by-stage depth-optimal `Joint4_5x5` (`D = 4 + 5 + 4 = 13`)** |
| `Joint2_7x7_L170_D21_ops278.json` | `Joint2_7x7` | 56 | 2 | **170 (`85.00/px`)** | 21 | **278 (`139.00/px`)** | 16,777,216 | **`-41.1%` ops/px** vs `2D_7x7` (`236/px`); **`3.18×` fewer ops** than `Median_49` (`442/px`) |
| `Joint2_7x7_L188_D20_ops314.json` | `Joint2_7x7` | 56 | 2 | 188 (`94.00/px`) | **20** | 314 (`157.00/px`) | 16,777,216 | Lower-depth `Joint2_7x7` Pareto point (`D=20`) |
| `Joint2_3x3x3_L112_D20_ops180.json` | `Joint2_3x3x3` | 36 | 2 | **112 (`56.00/vox`)** | 20 | **180 (`90.00/vox`)** | 16,777,216 | **`-28.6%` ops/vox** vs `3D_3x3x3` (`126/vox`); **`2.00×` fewer ops** than `Median_27` (`180/vox`) |
| `Joint2_3x3x3_L115_D19_ops186.json` | `Joint2_3x3x3` | 36 | 2 | 115 (`57.50/vox`) | **19** | 186 (`93.00/vox`) | 16,777,216 | Lower-depth `Joint2_3x3x3` Pareto point (`D=19`) |

### Read-Once `MergeMed(S+1, S)` Branch Kernels (All Exact Global Optima)

| File | Task | `N` | `L*` | `D*` | `F*` | `H*` | `ops*` | Exact Proof |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `MergeMed_4_3_L6_D3.json` | `4 sorted + 3 sorted -> med` | 7 | **6** | **3** | **0** | 6 | **6** | `D=2` UNSAT, `L=5` UNSAT |
| `MergeMed_6_5_L10_D4.json` | `6 sorted + 5 sorted -> med` | 11 | **10** | **4** | **0** | 10 | **10** | `D=3` UNSAT, `L=9` UNSAT |
| `MergeMed_8_7_L14_D4.json` | `8 sorted + 7 sorted -> med` | 15 | **14** | **4** | **0** | 14 | **14** | `D=3` UNSAT, `L=13` UNSAT |
| `MergeMed_10_9_L18_D5.json` | `10 sorted + 9 sorted -> med` | 19 | **18** | **5** | **0** | 18 | **18** | `D=4` UNSAT, `H=18` lower bound |

---

## 4. Exact Optimal 1D Sliding-Window Medians & Insertion Networks (`W = 5, 7, 9, 11, 15`)

| Family | Precondition & Postcondition | `W = 5, 7, 9, 11, 15` Exact Optima | Lower Bounds Proved |
|---|---|---|---|
| `1D_W{W}_L2_D2.json` | `W-1` sorted + 1 new -> median | **`L* = 2, D* = 2, F = 0, H = 2, ops* = 2`** (all `W`) | `D=1` UNSAT for all `W` |
| `1D_W{W}_2new_L5_D3.json` | `W-2` sorted + 2 new -> median | **`L* = 5, D* = 3, F = 1, H = 4, ops* = 6`** (all `W`) | `D=2` UNSAT, `L=4` UNSAT |
| `1D_Joint2_W{W}_L4_D2_ops4.json` | `W-1` sorted + 2 boundary -> 2 medians (Forked-DAG) | **`L* = 4 (2/px), D* = 2, F = 0, H = 4, ops* = 4 (2/px)`** | Fan-out-1 proven UNSAT (`D<=5`) |
| `1D_W{W}_sort_L{W-1}_D*.json` | `W-1` sorted + 1 new -> `W` sorted | **`L* = W - 1, D* = ceil(log2 W)`** (`W=5:(4,3)`, `7:(6,3)`, `9:(8,4)`, `11:(10,4)`, `15:(14,4)`) | Simultaneous min `L = W-1` and min `D = ceil(log2 W)` (`D-1` UNSAT) |

---

## 5. Live AVX2 Transposed-Lane Benchmarks (Intel Core i3-12100, `g++ -O3 -march=native -Wall -Wextra -Werror`)

All timings are **end-to-end wall-clock** (including strip transpose, L1/register-resident sliding column/pillar sorting, Half-CE-pruned AVX2 network execution, and output transpose). **100% of interior pixels (`1280×720`) and voxels (`128³ = 2,000,376` voxels) verified bit-exact against `std::nth_element` (zero mismatches).**

Reproduce: `g++ -O3 -march=native -std=c++20 -Wall -Wextra -Werror experimental/scripts/bench_window_avx2.cpp -o /tmp/bench_window_avx2 && /tmp/bench_window_avx2`

### 2D `1280 × 720` (`uint8_t`, 32-lane AVX2)

| Window | Method | Amortized Ops/px | Time (ms) | Mpix/sec | vs QuickSelect | vs Scratch AVX2 |
|---|---|---:|---:|---:|---:|---:|
| `3×3` | Scalar `std::nth_element` | — | 66.523 | 13.8 | 1.00× | — |
| `3×3` | AVX2 From-Scratch `Median_9` | 30 | 0.851 | 1078.0 | 78.15× | 1.00× |
| `3×3` | **AVX2 `Joint2_3x3` (L=17, D=5)** | **16** | **0.816** | **1125.1** | **81.57×** | **1.04×** |
| `5×5` | Scalar `std::nth_element` | — | 205.980 | 4.4 | 1.00× | — |
| `5×5` | AVX2 From-Scratch `Median_25` (96 CEs) | 168 | 1.754 | 520.7 | 117.40× | 1.00× |
| `5×5` | **AVX2 `2D_5x5` (L=51, D=12)** | 96 | 1.270 | 719.5 | 162.22× | 1.38× |
| `5×5` | **AVX2 `Joint2_5x5` (L=65, D=14)** | 66 | 1.161 | 786.6 | 177.35× | 1.51× |
| `5×5` | **AVX2 `Joint4_5x5` (L=125, D=14)** | **63.5** | **1.156** | **790.3** | **178.18×** | **1.52×** |
| `7×7` | Scalar `std::nth_element` | — | 388.141 | 2.3 | 1.00× | — |
| `7×7` | AVX2 From-Scratch `Median_49` (WR 245 CEs) | 442 | 3.222 | 282.3 | 120.47× | 1.00× |
| `7×7` | **AVX2 `2D_7x7` (L=142, D=17)** | 268 | 2.724 | 334.0 | 142.51× | 1.18× |
| `7×7` | **AVX2 `Joint2_7x7` (L=170, D=21)** | **171** | **1.800** | **505.3** | **215.60×** | **1.79×** |

### 2D `1280 × 720` (`float32`, 8-lane AVX2)

| Window | Method | Amortized Ops/px | Time (ms) | Mpix/sec | vs QuickSelect | vs Scratch AVX2 |
|---|---|---:|---:|---:|---:|---:|
| `3×3` | Scalar `std::nth_element` | — | 71.109 | 12.9 | 1.00× | — |
| `3×3` | AVX2 From-Scratch `Median_9` | 30 | 1.583 | 579.6 | 44.91× | 1.00× |
| `3×3` | **AVX2 `Joint4_3x3` (L=34, D=5)** | **16** | **1.476** | **621.8** | **48.18×** | **1.07×** |
| `5×5` | Scalar `std::nth_element` | — | 226.740 | 4.0 | 1.00× | — |
| `5×5` | AVX2 From-Scratch `Median_25` (96 CEs) | 168 | 3.795 | 240.7 | 59.74× | 1.00× |
| `5×5` | **AVX2 `2D_5x5` (L=51, D=12)** | 96 | 2.932 | 311.6 | 77.34× | 1.29× |
| `5×5` | **AVX2 `Joint2_5x5` (L=65, D=14)** | 66 | 2.510 | 364.0 | 90.32× | 1.51× |
| `5×5` | **AVX2 `Joint4_5x5` (L=125, D=14)** | **63.5** | **2.451** | **372.7** | **92.50×** | **1.55×** |
| `7×7` | Scalar `std::nth_element` | — | 408.339 | 2.2 | 1.00× | — |
| `7×7` | AVX2 From-Scratch `Median_49` (WR 245 CEs) | 442 | 9.960 | 91.3 | 41.00× | 1.00× |
| `7×7` | **AVX2 `2D_7x7` (L=142, D=17)** | 268 | 7.813 | 116.4 | 52.26× | 1.27× |
| `7×7` | **AVX2 `Joint2_7x7` (L=170, D=21)** | **171** | **4.459** | **204.0** | **91.57×** | **2.23×** |

### 3D `128 × 128 × 128` Volume (`float32`, 8-lane AVX2, 2,000,376 interior voxels)

| Window | Method | Amortized Ops/vox | Time (ms) | Mvox/sec | vs QuickSelect | vs Scratch AVX2 |
|---|---|---:|---:|---:|---:|---:|
| `3×3×3` | Scalar `std::nth_element` | — | 530.058 | 3.8 | 1.00× | — |
| `3×3×3` | AVX2 From-Scratch `Median_27` (103 CEs) | 180 | 7.734 | 258.6 | 68.53× | 1.00× |
| `3×3×3` | **AVX2 `3D_3x3x3` (L=76, D=16)** | 132 | 6.870 | 291.2 | 77.16× | 1.13× |
| `3×3×3` | **AVX2 `Joint2_3x3x3` (L=112, D=20)** | **96** | **5.940** | **336.7** | **89.23×** | **1.30×** |
