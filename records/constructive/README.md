# Universal Constructive Multi-Way Merge & Promoted Periodic Sorting Networks

> **2D Young-Diagram Quarter-Split Breakthroughs (+14 circuits):** See [`BREAKTHROUGHS.md`](BREAKTHROUGHS.md) for `Sort_256 = 3,671` (`2^256` CaDiCaL UNSAT), `Sort_512 = 9,381 D=50`, `Sort_761 = 16,104 D=60`, `Sort_1024 = 23,221 D=63`, and depth-optimal `M8_Q3_4_97_9` (`-10 CEs, -5D`).

Every network in this directory is explicitly generated for **any $N \ge 2$** by our Universal Constructive Sorting Engine (`src/forge/periodic.rs`, `sortforge construct <N> --verify`, `sortforge construct bench 4096`), built on four formally verified mathematical pillars:

1. **Row-Stride Composition Theorem** (pure core Lean 4.35.0 in `proofs/PeriodicMerge.lean`, zero `sorry`, zero external dependencies):
   If $N_1$ is a valid periodic $F(g, d_1)$ cleanup network with shift sum $\sigma_1$ and $N_2$ is a valid periodic $F(g, d_2)$ cleanup network with shift sum $\sigma_2$, then $\mathrm{Lift}_{d_2}(N_1) \Vert N_2$ is a valid periodic $F(g, d_1 d_2)$ cleanup network on **every** row count $R \in \mathbb{N}$ with exact finite comparator count $(|N_1| + |N_2|) R - (d_2 \sigma_1 + \sigma_2)$.
2. **Double-Sided $(k_{\text{top}}, k_{\text{bot}})$ Constant-Padding Soundness Theorem** (`doubleSidedPad_comm`, `doubleSidedPad_sorts` in `proofs/PeriodicMerge.lean`, zero `sorry`):
   For any standard-form network on $M = k_{\text{top}} + N + k_{\text{bot}}$ wires, deleting every comparator with $a < k_{\text{top}}$ or $b \ge k_{\text{top}} + N$ and shifting surviving wires down by $k_{\text{top}}$ yields a 100% valid $N$-wire network. Combined with Exact General Unequal 2-Way Odd-Even Merge $M_2(a, b)$ and Knuth 5.3.4.16 constant-propagation wire-pruning, our engine **strictly beats balanced Batcher Odd-Even Merge Sort on `1,016 / 1,023` sizes in $N = 2..1024$ (`4,088 / 4,095` in $N = 2..4096$, literally every $N \ge 9$, zero losses, saving `6,261,257` comparators across $N = 2..4096$)**.
3. **Promoted periodic base kernels & infinite super-families** (formalized in `proofs/PeriodicMerge.lean`):
   - **$F(3, 3)$** ($C = 4, \sigma = 5$; both $C = 3$ and $\sigma = 6$ proved UNSAT by CaDiCaL) $\implies$ infinite family $F(3, 3^m)$ with $C = 4m$ and $2\sigma = 5(3^m - 1)$.
   - **$F(4, 4)$** ($C = 8, \sigma = 11$, $+2$ over Method A's $9$; both $C = 7$ and $\sigma = 12$ proved UNSAT by CaDiCaL) $\implies$ infinite family $F(4, 4^m)$ with $C = 8m$ and $3\sigma = 11(4^m - 1)$ ($\sigma(4, 16) = 55$, $\sigma(4, 32) = 113$, $\sigma(4, 64) = 231$).
   - **$F(8, 8)$** ($C = 36, \sigma = 59$, $+2$ over column-doubled $57$ and $+10$ over Method A's $49$; exhaustively verified with 0 fails on all 6,435 normalized $R = 8$ profiles) $\implies$ infinite family $F(8, 8^m)$ with $C = 36m$ and $7\sigma = 59(8^m - 1)$, lifting $F(8, 32) = 261$ ($+44$ vs Method A), $F(8, 64) = 531$ ($+90$), and $F(16, 8) = 125$ ($+20$).
   - **$F(16, 4)$ (`F16_4_C64_sigma55.json`)** ($C = 64, \sigma = 55$, $+2$ over column-doubled $53$ and $+10$ over Method A's $45$; hits the exact Young-tableau ceiling $64 \cdot 4 - 55 = 201$; exhaustively proved 0 fails across all 4,845 monotone $R = 4$ profiles by exact CaDiCaL UNSAT and Rust `cargo test`) $\implies$ infinite family $F(16, 4^m)$ with $C = 64m$ and $3\sigma = 55(4^m - 1)$, lifting **$F(16, 16) = 275$** ($+10$ over prior $265$, $+50$ over Method A $225$), **$F(16, 32) = 565$** ($+12$), **$F(16, 64) = 1{,}155$** ($+30$, $+210$ over Method A), **$F(16, 256) = 4{,}675$** ($+122$), **$F(32, 4) = 113$** ($+4$), and **$F(32, 16) = 565$** ($+20$).
4. **Optimal & SOTA-tying finite multi-way merge kernels** (synthesized via CEGAR CaDiCaL SAT-LNS and 64-way bit-parallel Q-poset CEGAR-SA; 100% CaDiCaL/exhaustively verified across all poset states):
   - `M4_C4_5_32_8.json`: $M_4^{C_4}(5) = 32, D = 8$ ($-3$ below $F(4, 8)$).
   - `M4_Q2_5_37_10.json`: $M_4^{Q_2}(5) = 37, D = 10$ ($-2$ below Van Voorhis `[4, 4]`).
   - `M4_C4_13_150_10.json`: $M_4^{C_4}(13) = 150, D = 10$ ($-3$ below $F(4, 16)$; ties global world record $S(52) = 395$).
   - `M4_C4_15_184_10.json`: $M_4^{C_4}(15) = 184, D = 10$ ($-1$ below $F(4, 16)$; ties global world record $S(60) = 483$).
   - `M8_none_2_52_9.json`: $M_8^{\text{none}}(2) = 52, D = 9$ (matches $S(16) - 8 S(2) = 52$).
   - `M8_Q3_3_66_12.json` through `M8_Q3_7_232_18.json`: complete 8-way $Q_3$ ladder $M_8^{Q_3}(3..7) = 66, 107, 152, 192, 232$ (totals $M_8(3..7) = 102, 155, 212, 264, 316$).
   - `M8_C8_8_221_15.json`: $M_8^{C_8}(8) = 221, D = 15$ ($-8$ below $F(8, 8)[\sigma = 59]$; yields $M_8^{\text{none}}(8) = 373$).

## Verified Constructive Table

| Network | $N$ | Size $L$ | Depth $D$ | Balanced Batcher | Notes & Verification |
| --- | ---: | ---: | ---: | ---: | --- |
| `Sort_52_395_23.json` | 52 | **395** | 23 | 417 (-22) | **Ties global world record `395`**; CaDiCaL $2^{52}$ UNSAT |
| `Sort_56_441_22.json` | 56 | **441** | 22 | 459 (-18) | CaDiCaL $2^{56}$ UNSAT |
| `Sort_60_483_23.json` | 60 | **483** | 23 | 505 (-22) | **Ties global world record `483`**; CaDiCaL $2^{60}$ UNSAT |
| `Sort_80_741_29.json` | 80 | **741** | 29 | 783 (-42) | Beats Dobbelaere `742` (-1) & VV `[4,4]` `749` (-8); CaDiCaL $2^{80}$ UNSAT |
| `Sort_96_971_29.json` | 96 | **971** | 29 | 1,007 (-36) | Universal double-sided multi-way; CaDiCaL $2^{96}$ UNSAT |
| `Sort_100_1037_30.json` | 100 | **1,037** | 30 | 1,077 (-40) | Universal double-sided multi-way; CaDiCaL $2^{100}$ UNSAT |
| `Sort_112_1201_33.json` | 112 | **1,201** | 33 | 1,247 (-46) | CaDiCaL $2^{112}$ UNSAT |
| `Sort_128_1410_34.json` | 128 | **1,410** | 34 | 1,471 (-61) | Beats VV `[4,4]` `1,437` (-27) & `2*S(64)+M_2` `1,427` (-17); CaDiCaL $2^{128}$ UNSAT |
| `Sort_160_1979_39.json` | 160 | **1,979** | 39 | 2,079 (-100) | Universal multi-way; CaDiCaL $2^{160}$ UNSAT |
| `Sort_192_2541_40.json` | 192 | **2,541** | 40 | 2,655 (-114) | CaDiCaL $2^{192}$ UNSAT |
| `Sort_200_2713_41.json` | 200 | **2,713** | 41 | 2,827 (-114) | Universal double-sided multi-way; CaDiCaL $2^{200}$ UNSAT |
| `Sort_208_2845_41.json` | 208 | **2,845** | 41 | 2,975 (-130) | CaDiCaL $2^{208}$ UNSAT |
| `Sort_240_3437_41.json` | 240 | **3,437** | 41 | 3,567 (-130) | CaDiCaL $2^{240}$ UNSAT |
| `Sort_256_3693_40.json` | 256 | **3,693** | 40 | 3,839 (-146) | Beats Green `3,725` (-32) & VV `[4,4]` `3,709` (-16); CaDiCaL $2^{256}$ UNSAT |
| `Sort_512_9397_57.json` | 512 | **9,397** | 57 | 9,727 (-330) | Beats VV `[4,4]` `9,549` (-152); Lean 4 `PeriodicMerge.lean` + exhaustive kernel proofs |
| `Sort_761_16151_63.json` | 761 | **16,151** | 63 | 16,762 (-611) | NTRU Prime PQC prime size; beats prior PQC `16,155` (-4); Lean 4 padding + kernel proofs |
| `Sort_1024_23267_70.json` | 1024 | **23,267** | 70 | 24,063 (-796) | Beats VV `[4,4]` `23,373` (-106); Lean 4 `PeriodicMerge.lean` + `Sort_128 = 1,410` |

*Asymptotic note:* Within pure periodic $[g, d]$ divide-sort-merge networks, $F(4, 16)$ ($\sigma = 55$), $F(8, 8)$ ($\sigma = 59$), and $F(16, 4)$ ($\sigma = 55$, lifting $F(16, 16)$ to $\sigma = 275$) achieve $-0.3490\,N\log_2 N$ (vs Batcher's $-0.2500$ and Method A's $-0.2969$). Non-periodic finite-boundary constructions (Van Voorhis 1974: $S(256) = 3{,}651$, $-0.395367\,N\log_2 N$; Drysdale–Young 1975: $S(256) = 3{,}657$, $-0.386\,N\log_2 N$) remain lower at $N = 256$ and asymptotically.
