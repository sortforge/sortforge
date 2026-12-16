# Constructive Sorting Network Breakthroughs

The small records below use CaDiCaL Tseitin UNSAT proofs through $N = 256$ and exhaustive poset checks with the Lean 4 periodic merge results for $N \in \{512, 761, 1024\}$.

> **Subsequent external progress ([Ghaffar 2026](https://doi.org/10.5281/zenodo.25304469), [`Syed-ghaffar/young-merge`](https://github.com/Syed-ghaffar/young-merge)):** Syed Ahsan Ghaffar subsequently resolved §6 Problem 2 of `paper/main.tex` for $4 \times 4$ in Lean 4, proving unconditional optimality $f(4,4) = 21$ and minimum depth $4$ (with a complete classification of all $16$ simultaneous optimal wirings), and improved the explicit Young-merger and power-of-two sorting records to $f(8,8) \le 219$ ($D=10$), $f(16,16) \le 1{,}705$ ($D=17$), $S(128) \le 1{,}405$ ($D=29$), $S(256) \le 3{,}625$ ($D=37$), $S(512) \le 9{,}299$ ($D=45$), $S(1{,}024) \le 23{,}037$ ($D=57$), $S(2{,}048) \le 55{,}963$ ($D=70$), $S(4{,}096) \le 133{,}133$ ($D=84$), $S(65{,}536) \le 3{,}833{,}927$ ($D=145$), and an all-powers-of-two $-\frac{1}{24}N\log_2 N\log_2\log_2 N$ bound ($N = 2^R$, $R \ge 4$). Exact optimality of $f(8,8)$ and $f(16,16)$ remains open.

## Terminal caps & lifting the 835-gate corner merger

The [terminal caps proof](../../paper/terminal_caps.pdf) builds on [scale transfer](../../paper/corner_lift.pdf) to move terminal comparisons across Young-diagram joins, improving the general power-of-two second-order constant to **$-0.414194\,N\log_2 N$** and beating our previous constructive records across $N = 512\ldots 131{,}072$:

| Inputs | Comparators | Depth | Delta vs. prior SortForge |
|---:|---:|---:|---|
| 512 | **9,325** | 49 | -2 CEs (`Sort_512_9325_49.json`) |
| 1,024 | **23,091** | 61 | -2 CEs, -3D (`Sort_1024_23091_61.json`) |
| 2,048 | **56,133** | 79 | -6 CEs |
| 4,096 | **133,571** | 92 | -10 CEs |
| 8,192 | **316,267** | 104 | *(new milestone)* |
| 65,536 | **3,860,681** | 162 | -298 CEs, -2D vs. `corner_lift` (`3,860,979 D=164`) |
| 131,072 | **8,769,427** | 178 | -1,108 CEs, -2D vs. `corner_lift` (`8,770,535 D=180`) |

Reproduce and verify every leaf certificate, splice profile, and emitted circuit with `python3 -O paper/anc/terminal_caps.py` (`--emit` writes JSONs on demand), or check the unconditional Lean 4 formalizations in [TerminalCaps.lean](../../proofs/TerminalCaps.lean) and [CornerLift.lean](../../proofs/CornerLift.lean) (`lake build TerminalCaps CornerLift`).

The [scale transfer proof](../../paper/corner_lift.pdf) (implemented directly in Rust `construct`) gives `3,860,979` (`D=164`) at `65,536`, `8,770,535` (`D=180`) at `131,072`, `19,725,605` (`D=204`) at `262,144`, and `44,096,051` (`D=235`) at `524,288`:

```sh
cargo run --release -- construct 65536 --out /tmp/square.json
python3 -O paper/anc/corner_lift.py /tmp/square.json
cargo test --release forge::periodic::corner -- --include-ignored
```

## 1. Key Mathematical Construction: 2D Young-Diagram Quarter-Split (`16×16 → 4×(8×8)` & `16×32 → 8×(8×8)`)

Prior periodic `[g, d]` constructions (`Sort_256_3693_40.json`, `Sort_512_9397_57.json`, `Sort_1024_23267_70.json`) merged $g = 16$ columns via $F(4, 16)$ at $C = 16$ comparators per 4-wire row ($16 \cdot 64 - 55 = 969$ gates on $R = 64$).

By viewing $N = 256$ as a $16 \times 16$ row-and-column-sorted matrix ($16\,S(16) + 16\,S(16) = 1{,}920$ comparators) and splitting by parity $(r \bmod 2, c \bmod 2)$ into four $8 \times 8$ row-and-column-sorted Young submatrices $M_{00}, M_{01}, M_{10}, M_{11}$:

1. Each $8 \times 8$ submatrix is sorted by our depth-reduced finite kernel $M_8^{C_8}(8)$ (`M8_C8_8_221_13.json`, $L = 221, D = 13$, $-2$ layers vs prior $D = 15$; $4 \times 221 = 884$ comparators).
2. Across all $\binom{32}{16} = 601{,}080{,}390$ Young diagrams inside $16 \times 16$, the four linear skew bounds admit $27{,}873$ tuples while exact dynamic programming shows $24{,}968$ distinct zero-count 4-tuples $(z_{00}, z_{01}, z_{10}, z_{11})$ are reachable. Proving Van Voorhis's (1974, p. 926) **Quadratic Parity-Corner Inequality** $\frac{1}{2}|\Delta|(|\Delta| - 1) \le \min(z_{11}, rc - z_{00})$ (formalized in `proofs/PeriodicMerge.lean` as `youngQuarterSplit_parityCorner`) cuts the polytope to **$25{,}017$ tuples** (within 49 of exact reachability) and certifies Stage 4 directly without dynamic programming:
   $$0 \le z_{00} - z_{01} \le 8, \quad 0 \le z_{10} - z_{11} \le 8, \quad \frac{|\Delta|(|\Delta|-1)}{2} \le \min(z_{11},\; 64 - z_{00}).$$
3. The standard periodic cleanup $2 \times F(2, 8; 64) + F(2, 16; 128)$ uses $867$ gates ($D = 7$, giving `Sort_256_3671_40.json`). Exploiting the coupled corner constraints and 180° dual symmetry `(a, b) ↦ (255 - b, 255 - a)` via dual-symmetric SAT-LNS compresses the 4-quadrant merger by **$-32$ comparators** to **`Young4_16x16_835_10.json` ($L = 835, D = 10$, `0 / 25,017` parity-corner fails)**, giving $f(16, 16) \le 1{,}719$ (`-12` vs Van Voorhis's `1,731`) and:
   $$S(256) \le 1{,}920 + 884 + 835 = \mathbf{3{,}639}, \quad D = 41$$
   (**$-12$ comparators** below Van Voorhis 1974's `3,651`, **$-18$** below Drysdale–Young 1975's `3,657`, **$-86$** below Green's `3,725`, **$-200$** below Batcher's `3,839`; unconditionally proved in pure-core Lean 4 `YoungCornerSort.lean` and cross-checked across all $2^{256}$ inputs by CaDiCaL Tseitin UNSAT).
4. **Asymptotic breakthroughs (`-0.401693` on $N = 16^k$ & `-0.407086` on $N = 4^{2^k}$):**
   - Lifting $M_{16}(16) \le 2{,}679$ via promoted $F(4, 16)$ ($C = 16, \sigma = 55$) yields the Lean-verified dense family $S(16^k) \le \frac{1}{4}N(\log_2 N)^2 - \frac{617}{1536}N\log_2 N + \frac{1651}{1152}N - \frac{11}{9}$ (`c ≈ -0.401693`).
   - Seeding Van Voorhis's (1974) square-grid recursion on $N = 4^{2^k}$ ($k \ge 2$) with $f(16, 16) \le 1{,}719$ saves $(\frac{3}{256}\log_2 N - \frac{3}{64})N$ comparators over Van Voorhis's bound, lowers the asymptotic constant to **`c = c_VV - 3/256 ≈ -0.407086`**, and yields `S(65,536) ≤ 3,864,267` (unconditionally Lean-verified in `proofs/VanVoorhis1974.lean`).
5. **Infinite finite cascade & Dual-Objective $(L, D)$ Pareto frontier:**
   - `Sort_128_1409_34.json`: `16*Sort_8 + 8*Sort_16 + Y8_16_625_18` ($L = 1{,}409, D = 34$, $2^{128}$ CaDiCaL UNSAT).
   - `Sort_240_3405_40.json`: Row-pruned $M_{16}(15)$ from $M_{16}(16)$ ($L = 3{,}405, D = 40$, $-30$ vs prior `3,435`, $2^{240}$ CaDiCaL UNSAT).
   - **`Sort_256` 7-point nondominated Pareto frontier** (all $2^{256}$ CaDiCaL UNSAT): `Sort_256_3639_41.json` (flagship), `Sort_256_3641_40.json`, `Sort_256_3643_39.json`, `Sort_256_3649_38.json`, `Sort_256_3651_37.json` (ties VV `3,651` at `D=37`), `Sort_256_3683_35.json` (`-156` CEs and `-1` layer vs Batcher), and **`Sort_256_3711_34.json`** (`-32` CEs vs prior `3,743 D=34`, `-128` CEs and `-2` layers below Batcher `3,839 D=36`).
   - `Sort_512_9327_49.json`: `16*Sort_32 + 2*M_16(16) + F(2, 16; 256)` ($L = 9{,}327, D = 49$, $-54$ CEs and $-1$ layer vs prior `9,381 D=50`, $-400$ vs Batcher).
   - `Sort_1024_23093_64.json`: `16*Sort_64 + 4*M_16(16) + F(4, 16; 256)` ($L = 23{,}093, D = 64$, $-128$ CEs vs prior `23,221`, $-970$ vs Batcher).
   - `Sort_2048 = 56,139` ($-2{,}228$ vs Batcher), `Sort_3072 = 95,341` ($-3{,}474$ vs Batcher, $-276$ vs prior `95,617`), and `Sort_4096 = 133,581` ($-5{,}682$ vs Batcher; Lean-verified), strictly beating balanced Batcher on every $9 \le N \le 4{,}096$ (`4,088` strict wins, `7` ties on `2..8`, zero losses).

## 1B. Diagonal-Clamp Periodic `Young4` Theorem, Spliced `Young4(2a×16)`, & Skew-Pruned `F(3, 16)`

1. **Diagonal-Clamp Periodic `Young4` (`proofs/PeriodicMerge.lean`: `diagClampNet_sorts_young4`, `diagClampNet_strictlyBeats_even`, `diagClampNet_strictlyBeats_odd`, zero `sorry`):**
   On any $2d \times 2d$ Young quarter-split ($d = 2^k, k \ge 2$, $q$ rows of 4 quarters), one Diagonal-Clamp layer `(3, 4d - 3)` clamps $z'_{00} = \min(z_{00}, z_{11} + d) \ge \max(z_{01}, z_{10})$ and $z'_{11} = \max(z_{11}, z_{00} - d) \le \min(z_{01}, z_{10})$ with $z'_{00} - z'_{11} \le d$. Following with `(1, 1)` (chain upgrade $Q_2 \to C_4$) and promoted $F(4, d)$ achieves $(4\log_2 d + 2)q - (d + \sigma(4, d))$, **strictly dominating classical $2 F(2, d) + F(2, 2d)$ ($\sigma = 4d - 3$) for every $d = 2^k$ ($k \ge 2$)** (`33 > 29` at $16 \times 16$, `71 > 61` at $32 \times 32$, `145 > 125` at $64 \times 64$, ...). CaDiCaL CEGAR proves `Young4(d = 2)` periodic `C = 5` UNSAT (`3.67s`), confirming the interior density $4\log_2 d + 2$ is tight.
2. **Parametric Corner-Spliced `Young4(2a × 16)` & Complete $a \times 8$ Young Ladder:**
   Splicing `Young4_16x16_835_10`'s coupled corners onto any `2a × 16` ($a \ge 5$) gives $L = 14R - 61, D = 10$ (`499 / 611 / 723 / 835`) with zero extra static arrays. Combined with exact SAT-LNS kernels `Y5_8_111_13`, `Y6_8_145_13`, `Y7_8_183_13`, this delivers $M_{16}(10/12/14) = 1{,}543 / 1{,}911 / 2{,}295$, **`Sort_224 = 3,111 D=42`** (`-26` vs `3,137`, $2^{224}$ UNSAT in `7.89s`), `Sort_768 = 16,221` (`-48`), `Sort_1536 = 39,723` (`-104`), and `Sort_3072 = 95,341` (`-276`).
3. **Skew-Pruned `F(3, 8)` & `F(3, 16)` (`f3_8_valid`, `f3_16_valid` in `proofs/PeriodicMerge.lean`) + Transposed `M_8(16)`:**
   Dropping the redundant leading gate `(2, 52)` ($\delta = 18 \ge 16$) from `promotedF3Pow3 3` yields an analytic 11-gate `F(3, 16)` ($\sigma = 47$, `129` gates on $R = 16$), giving $M_{16}(3) = 309$ (`-17`), $M_3(16) = 177$ (`-4`), while `promotedF3Pow3 2` gives $M_8(3) = 101, D = 14$ (strictly dominating `M8_Q3_3_66`'s `102, D = 15`). Transposing `Y8_16_625_18` yields $M_8(16) = 929$ (`-6` vs `935`).
4. **Proved Structural Obstructions to Sub-`0.25` / `-0.800 N log2 N` Periodic Merge Families:**
   CaDiCaL exact UNSAT proofs rule out periodic sub-`0.25` density across `F(3, 4)` (`C=4` UNSAT), `F(4, 3)` (`C=6` UNSAT), `Young4(d=2)` (`C=5` UNSAT), while 175M-step interior SA hits an `err=2` wall on multi-period `F_2(4,4)` (`C=15`) and `F_3(4,4)` (`C=23`). Two independent `Young4(16×16)` basins (`2*F(2,8)+F(2,16)` and Diagonal-Clamp `(3,29)+(1,1)+F(4,8)`) both converge to `14 R - 61`, and coupled corner savings scale as $O(\sqrt{N}\log N)$ rather than $\Theta(N)$ — showing that pushing past `~-0.41 N log2 N` toward `-0.800 N log2 N` or `< 200M` across `2..=4096` requires a fundamentally non-periodic, non-divide-sort-merge construction (analogous to practical expander/AKS-style or non-oblivious-rank decompositions).

## 2. New Optimal & Depth-Reduced Finite Merge Kernels

| Kernel File | Poset / Problem | Wires $W$ | Size $L$ | Depth $D$ | Delta vs. Prior | Exhaustive Proof |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `M8_Q3_4_97_9.json` | $M_8^{Q_3}(4)$ (interleaved $16\lfloor r/2\rfloor + 2c + (r\bmod 2)$) | 32 | **97** | **9** | **-10 CEs, -5 layers** vs `M8_Q3_4_107_14.json` (matches $S(32)=185$!) | `0 / 3,490` fails (exact $Q_3$ poset) |
| `M8_C8_8_221_13.json` | $M_8^{C_8}(8)$ (row-major $8\times 8$ Young diagrams) | 64 | **221** | **13** | **-2 layers** vs `M8_C8_8_221_15.json` | `0 / 12,805` fails (exact $C_8$ poset) |
| `M4_Q2_8_79_7.json` | $M_4^{Q_2}(8)$ (interleaved) | 32 | **79** | **7** | **-1 CE, -2 layers** vs `80, D=9` | `0 / 792` fails (exact $Q_2$ poset) |
| `F4_4_R4_21_4.json` | $F_{\text{fin}}(4, 4; R = 4)$ | 16 | **21** | **4** | **-1 layer** vs `21, D=5` | `0 / 53` fails (exact monotone poset) |
| `Y5_8_111_13.json` | $5 \times 8$ Young-diagram merger | 40 | **111** | **13** | **-6 CEs, -1D** on $M_8(5)$ (`206 D=19` vs `212 D=20`) | `0 / 1,287` fails (exact $C_8$ Young poset) |
| `Y6_8_145_13.json` | $6 \times 8$ Young-diagram merger | 48 | **145** | **13** | **-5 CEs, -2D** on $M_8(6)$ (`259 D=19` vs `264 D=21`) | `0 / 3,003` fails (exact $C_8$ Young poset) |
| `Y7_8_183_13.json` | $7 \times 8$ Young-diagram merger | 56 | **183** | **13** | **-2D** on $M_8(7)$ (`316 D=19` vs `316 D=21`) | `0 / 6,435` fails (exact $C_8$ Young poset) |
| `Y8_16_625_18.json` | $8 \times 16$ Young-diagram merger | 128 | **625** | **18** | **-2 CEs** vs `627` (gives `Sort_128 = 1,409`, $M_8(16) = 929$) | CaDiCaL UNSAT across all 735,471 $8 \times 16$ Young diagrams |
| `M8_C8_8_221_12.json` | $M_8^{C_8}(8)$ (row-major $8\times 8$ Young diagrams) | 64 | **221** | **12** | **-1 layer** vs `M8_C8_8_221_13.json` (**-3D** vs prior `D=15`) | `0 / 12,870` fails + CaDiCaL UNSAT |
| `M8_C8_8_223_9.json` | $M_8^{C_8}(8)$ (depth-9 $8\times 8$ Young diagrams) | 64 | **223** | **9** | **-8 CEs** vs prior `Y8_8_231_9` (`Sort_256`: `3,711 D=34`) | `0 / 12,870` fails + CaDiCaL UNSAT |
| `Young4_8x8_137_8.json` | Coupled Young-Corner $8 \times 8$ 4-quadrant merger | 64 | **137** | **8** | Dual-sym, matches VV `137` (`-10` vs classical `147`) | `0 / 944` fails + CaDiCaL UNSAT |
| `Young4_8x8_139_5.json` | Depth-5 Coupled Young-Corner $8 \times 8$ merger | 64 | **139** | **5** | **-8 CEs** vs classical `147` at `D = 5` | `0 / 944` fails + CaDiCaL UNSAT |
| `Young4_16x16_835_10.json` | Coupled Young-Corner $16 \times 16$ 4-quadrant merger | 256 | **835** | **10** | **-32 CEs** vs standard `867` (shatters Van Voorhis 1974!) | `0 / 24,968` fails (exact $\mathcal{R}$) + Lean 4 + $2^{256}$ UNSAT |
| `Young4_16x16_837_9.json` | Depth-9 Coupled Young-Corner $16 \times 16$ merger | 256 | **837** | **9** | **-10 CEs** vs VV `847` (`Sort_256`: `3,641 D=40`, `3,649 D=38`) | `0 / 24,968` fails + CaDiCaL UNSAT |
| `Young4_16x16_839_8.json` | Depth-8 Coupled Young-Corner $16 \times 16$ merger | 256 | **839** | **8** | **-8 CEs** vs VV `847` (`Sort_256`: `3,643 D=39`, `3,651 D=37`, `3,683 D=35`) | `0 / 24,968` fails + CaDiCaL UNSAT |
| `M4_C4_13_150_8.json` | Mirror-sym $M_4^{C_4}(13)$ ($4\times 13$ Young diagrams) | 52 | **150** | **8** | **-2 layers + sym** vs `M4_C4_13_150_10.json` | Lean 4 (`M4C4Mergers.lean`) + `0 / 2,380` fails |
| `M4_C4_14_167_8.json` | Mirror-sym $M_4^{C_4}(14)$ ($4\times 14$ Young diagrams) | 56 | **167** | **8** | **-2 layers** vs prior `D=10` | Lean 4 (`M4C4Mergers.lean`) + `0 / 3,060` fails |
| `M4_C4_15_184_9.json` | Mirror-sym $M_4^{C_4}(15)$ ($4\times 15$ Young diagrams) | 60 | **184** | **9** | **-1 layer** vs `M4_C4_15_184_10.json` | Lean 4 (`M4C4Mergers.lean`) + `0 / 3,876` fails |
| `M4_C4_16_201_8.json` | Mirror-sym $M_4^{C_4}(16)$ ($4\times 16$ Young diagrams) | 64 | **201** | **8** | **-1 layer** vs `D=9` | Lean 4 (`M4C4Mergers.lean`) + `0 / 4,845` fails |

## 3. New Verified Constructive Sorting Networks

| Network File | $N$ | Size $L$ | Depth $D$ | Prior Constructive | Delta vs. Prior | Delta vs. Batcher | Exact Verification |
| --- | ---: | ---: | ---: | --- | --- | ---: | --- |
| `Sort_48_361_19.json` | 48 | **361** | **19** | `363, D=19` | **-2 CEs at D=19** (-2D vs Batcher) | -6 | CaDiCaL $2^{48}$ UNSAT (`0.32s`) |
| `Sort_52_395_21.json` | 52 | **395** | **21** | `395, D=23` | **-2D** (via `M4_C4_13_150_8.json`) | -20 | CaDiCaL $2^{52}$ UNSAT |
| `Sort_56_441_20.json` | 56 | **441** | **20** | `441, D=22` / `445, D=20` | **-2D / -4 CEs** (via `M4_C4_14_167_8.json`) | -18 | CaDiCaL $2^{56}$ UNSAT |
| `Sort_60_483_22.json` | 60 | **483** | **22** | `483, D=23` | **-1D** (via `M4_C4_15_184_9.json`) | -24 | CaDiCaL $2^{60}$ UNSAT |
| `Sort_96_959_28.json` | 96 | **959** | **28** | `971, D=29` | **-12 CEs, -1D** | -48 | CaDiCaL $2^{96}$ UNSAT (`2.50s`) |
| `Sort_100_1035_32.json` | 100 | **1,035** | **32** | `1,037, D=30` | **-2 CEs** (nondominated min-size) | -42 | CaDiCaL $2^{100}$ UNSAT |
| `Sort_128_1409_34.json` | 128 | **1,409** | **34** | `1,410, D=34` | **-1 CE** | -62 | CaDiCaL $2^{128}$ UNSAT |
| `Sort_128_1411_32.json` | 128 | **1,411** | **32** | `1,410, D=34` | **-2D** (strictly nondominated) | -60 | CaDiCaL $2^{128}$ UNSAT (`3.20s`) |
| `Sort_160_1971_36.json` | 160 | **1,971** | **36** | `1,979, D=39` | **-8 CEs, -3D** | -108 | CaDiCaL $2^{160}$ UNSAT (`11.21s`) |
| `Sort_192_2529_37.json` | 192 | **2,529** | **37** | `2,541, D=40` | **-12 CEs, -3D** | -126 | CaDiCaL $2^{192}$ UNSAT (`13.87s`) |
| `Sort_224_3111_42.json` | 224 | **3,111** | **42** | `3,137, D=38` | **-26 CEs** (nondominated min-size) | -152 | CaDiCaL $2^{224}$ UNSAT (`7.89s`) |
| `Sort_224_3137_38.json` | 224 | **3,137** | **38** | *(new milestone)* | *(nondominated `D=38`)* | -126 | CaDiCaL $2^{224}$ UNSAT (`19.83s`) |
| `Sort_240_3405_40.json` | 240 | **3,405** | **40** | `3,435, D=40` | **-30 CEs** | -162 | CaDiCaL $2^{240}$ UNSAT |
| `Sort_256_3639_41.json` | 256 | **3,639** | **41** | VV 1974: `3,651` | **-12 vs VV 1974** | -200 | Lean 4 + CaDiCaL $2^{256}$ UNSAT |
| `Sort_256_3641_40.json` | 256 | **3,641** | **40** | `3,671, D=40` | **-30 CEs at D=40** | -198 | CaDiCaL $2^{256}$ UNSAT |
| `Sort_256_3643_39.json` | 256 | **3,643** | **39** | VV 1974: `3,651` | **-8 vs VV 1974** | -196 | CaDiCaL $2^{256}$ UNSAT |
| `Sort_256_3649_38.json` | 256 | **3,649** | **38** | VV 1974: `3,651` | **-2 vs VV 1974** | -190 | CaDiCaL $2^{256}$ UNSAT |
| `Sort_256_3651_37.json` | 256 | **3,651** | **37** | VV 1974: `3,651` | **Ties VV at D=37** | -188 | CaDiCaL $2^{256}$ UNSAT |
| `Sort_256_3683_35.json` | 256 | **3,683** | **35** | Batcher `3,839, D=36` | **-1D vs Batcher** | -156 | CaDiCaL $2^{256}$ UNSAT |
| `Sort_256_3711_34.json` | 256 | **3,711** | **34** | `3,743, D=34` | **-32 CEs at D=34** (`-2D` vs Batcher) | -128 | CaDiCaL $2^{256}$ UNSAT |
| `Sort_512_9325_49.json` | 512 | **9,325** | **49** | `9,327, D=49` | **-2 CEs** (`terminal_caps`) | -402 | Exact modular proof (`paper/anc/terminal_caps.py`) |
| `Sort_512_9327_49.json` | 512 | **9,327** | **49** | `9,381, D=50` | **-54 CEs, -1D** | -400 | Exact modular proof (`16*Sort_32 + 2*M_16(16) + F(2,16;256)` + Lean 4 `PeriodicMerge.lean`) |
| `Sort_761_16104_60.json` | 761 | **16,104** | **60** | `16,151, D=63` | **-47 CEs, -3D** | -658 | NTRU Prime PQC prime size; greedy Knuth wire-fix from verified `Sort_768` (`4*Sort_192_2529_37 + M_4(192)`) |
| `Sort_1024_23091_61.json` | 1024 | **23,091** | **61** | `23,093, D=64` | **-2 CEs, -3D** (`terminal_caps`) | -972 | Exact modular proof (`paper/anc/terminal_caps.py`) |
| `Sort_1024_23093_64.json` | 1024 | **23,093** | **64** | `23,221, D=63` | **-128 CEs** | -970 | Exact modular proof (`16*Sort_64 + 4*M_16(16) + F(4,16;256)` + Lean 4 `PeriodicMerge.lean`) |
| `Sort_1024_23221_63.json` | 1024 | **23,221** | **63** | `23,267, D=70` | **-46 CEs, -7D** (nondominated `D=63`) | -842 | Exact modular proof (`4*Sort_256_3671_40 + M_4(256)` + Lean 4 `PeriodicMerge.lean`) |
