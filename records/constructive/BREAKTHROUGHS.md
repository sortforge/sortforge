# Constructive Sorting Network Breakthroughs (Pillar 6B)

All networks and kernels in this report are newly synthesized, explicitly constructed, and independently verified (exact $2^N$ CaDiCaL Tseitin UNSAT proofs for every network up to $N = 256$, and exact exhaustive poset + Lean 4 `PeriodicMerge.lean` modular proofs for $N \in \{512, 761, 1024\}$).

## 1. Key Mathematical Construction: 2D Young-Diagram Quarter-Split (`16×16 → 4×(8×8)` & `16×32 → 8×(8×8)`)

Prior periodic `[g, d]` constructions (`Sort_256_3693_40.json`, `Sort_512_9397_57.json`, `Sort_1024_23267_70.json`) merged $g = 16$ columns via $F(4, 16)$ at $C = 16$ comparators per 4-wire row ($16 \cdot 64 - 55 = 969$ gates on $R = 64$).

By viewing $N = 256$ as a $16 \times 16$ row-and-column-sorted matrix ($16\,S(16) + 16\,S(16) = 1{,}920$ comparators) and splitting by parity $(r \bmod 2, c \bmod 2)$ into four $8 \times 8$ row-and-column-sorted Young submatrices $M_{00}, M_{01}, M_{10}, M_{11}$:

1. Each $8 \times 8$ submatrix is sorted by our depth-reduced finite kernel $M_8^{C_8}(8)$ (`M8_C8_8_221_13.json`, $L = 221, D = 13$, $-2$ layers vs prior $D = 15$; $4 \times 221 = 884$ comparators).
2. Across all $\binom{32}{16} = 601{,}080{,}390$ Young diagrams inside $16 \times 16$, exact dynamic programming shows only **24,968** distinct zero-count 4-tuples $(z_{00}, z_{01}, z_{10}, z_{11})$ are reachable, satisfying:
   $$0 \le z_{00} - z_{01} \le 8, \quad 0 \le z_{10} - z_{11} \le 8, \quad 0 \le (z_{00} + z_{01}) - (z_{10} + z_{11}) \le 16.$$
3. Merging $(M_{00}, M_{01})$ and $(M_{10}, M_{11})$ via two copies of $F(2, 8; R = 64)$ ($2 \times 185 = 370$ gates, $D = 3$) followed by merging even rows $E$ and odd rows $O$ via $F(2, 16; R = 128)$ ($497$ gates, $D = 4$) uses only **$867$ gates ($D = 7$)** — saving **$-102$ gates** over $F(4, 16; R = 64)$ ($969$ gates) and yielding:
   $$S(256) \le 1{,}920 + 884 + 867 = \mathbf{3{,}671}, \quad D = 40$$
   (**$-22$ comparators** below `Sort_256_3693_40.json`, **$-54$** below Green's $3{,}725$, **$-168$** below Batcher's $3{,}839$; verified across all $2^{256}$ binary inputs by standalone CaDiCaL Tseitin UNSAT in $41.3\text{s}$).

The same 2D Young-diagram split on $16 \times 32$ ($N = 512$, splitting by $(r \bmod 2, c \bmod 4)$ into $8$ copies of $M_8^{C_8}(8)$ + $4 \times F(2, 8; 64)$ + $F(4, 16; 128)$) yields **$S(512) \le 9{,}381, D = 50$** (**$-16$ CEs and $-7$ layers** vs `9,397, D=57`). Combining `Sort_256_3671_40` in a 4-way $[4, 4]$ merge yields **$S(1024) \le 23{,}221, D = 63$** (**$-46$ CEs and $-7$ layers** vs `23,267, D=70`, and **$-842$** below Batcher's `24,063`).

*Status vs. Van Voorhis (1974) non-periodic $S(256) = 3{,}651$:* Our verified `Sort_256_3671_40.json` closes more than half the remaining gap from `3,693` down to `3,671` (within $20$ comparators of Van Voorhis's non-periodic 1974 benchmark) with an explicit, machine-checked $2^{256}$ CaDiCaL UNSAT certificate.

## 2. New Optimal & Depth-Reduced Finite Merge Kernels

| Kernel File | Poset / Problem | Wires $W$ | Size $L$ | Depth $D$ | Delta vs. Prior | Exhaustive Proof |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `M8_Q3_4_97_9.json` | $M_8^{Q_3}(4)$ (interleaved $16\lfloor r/2\rfloor + 2c + (r\bmod 2)$) | 32 | **97** | **9** | **-10 CEs, -5 layers** vs `M8_Q3_4_107_14.json` (matches $S(32)=185$!) | `0 / 3,490` fails (exact $Q_3$ poset) |
| `M8_C8_8_221_13.json` | $M_8^{C_8}(8)$ (row-major $8\times 8$ Young diagrams) | 64 | **221** | **13** | **-2 layers** vs `M8_C8_8_221_15.json` | `0 / 12,805` fails (exact $C_8$ poset) |
| `M4_Q2_8_79_7.json` | $M_4^{Q_2}(8)$ (interleaved) | 32 | **79** | **7** | **-1 CE, -2 layers** vs `80, D=9` | `0 / 792` fails (exact $Q_2$ poset) |
| `F4_4_R4_21_4.json` | $F_{\text{fin}}(4, 4; R = 4)$ | 16 | **21** | **4** | **-1 layer** vs `21, D=5` | `0 / 53` fails (exact monotone poset) |

## 3. New Verified Constructive Sorting Networks

| Network File | $N$ | Size $L$ | Depth $D$ | Prior Constructive | Delta vs. Prior | Delta vs. Batcher | Exact Verification |
| --- | ---: | ---: | ---: | --- | --- | ---: | --- |
| `Sort_96_959_28.json` | 96 | **959** | **28** | `971, D=29` | **-12 CEs, -1D** | -48 | CaDiCaL $2^{96}$ UNSAT (`2.50s`) |
| `Sort_128_1411_32.json` | 128 | **1,411** | **32** | `1,410, D=34` / `1,411, D=34` | **-2D** (strictly nondominated) | -60 | CaDiCaL $2^{128}$ UNSAT (`3.20s`) |
| `Sort_160_1971_36.json` | 160 | **1,971** | **36** | `1,979, D=39` | **-8 CEs, -3D** | -108 | CaDiCaL $2^{160}$ UNSAT (`11.21s`) |
| `Sort_192_2529_37.json` | 192 | **2,529** | **37** | `2,541, D=40` | **-12 CEs, -3D** | -126 | CaDiCaL $2^{192}$ UNSAT (`13.87s`) |
| `Sort_224_3137_38.json` | 224 | **3,137** | **38** | *(new milestone)* | *(new)* | -138 | CaDiCaL $2^{224}$ UNSAT (`19.83s`) |
| `Sort_240_3435_40.json` | 240 | **3,435** | **40** | `3,437, D=41` | **-2 CEs, -1D** | -132 | CaDiCaL $2^{240}$ UNSAT (`43.95s`) |
| `Sort_256_3671_40.json` | 256 | **3,671** | **40** | `3,693, D=40` | **-22 CEs** | -168 | CaDiCaL $2^{256}$ UNSAT (`41.31s`) |
| `Sort_512_9381_50.json` | 512 | **9,381** | **50** | `9,397, D=57` | **-16 CEs, -7D** | -346 | Exact modular proof (CaDiCaL base + exhaustive `M8_C8_8` + Lean 4 `PeriodicMerge.lean`) |
| `Sort_761_16104_60.json` | 761 | **16,104** | **60** | `16,151, D=63` | **-47 CEs, -3D** | -658 | NTRU Prime PQC prime size; greedy Knuth wire-fix from verified `Sort_768` (`4*Sort_192_2529_37 + M_4(192)`) |
| `Sort_1024_23221_63.json` | 1024 | **23,221** | **63** | `23,267, D=70` | **-46 CEs, -7D** | -842 | Exact modular proof (`4*Sort_256_3671_40 + M_4(256)` + Lean 4 `PeriodicMerge.lean`) |
