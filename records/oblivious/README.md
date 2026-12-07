# Verified Oblivious Selection, Ranked Top-K, Halver, and TrimmedMean Circuits

42 strictly nondominated, 100%-exact comparator networks for oblivious selection (`Top-k` / Knuth's $U_t(n)$), ranked `SortedTopK`, exact halving (`Halver` / $U_{n/2}(n)$), and Byzantine-robust outlier trimming (`TrimmedMean` / Interquartile Mean) across `N = 12, 16, 20, 24, 32, 64`.

Every circuit is verified across all $2^N$ binary inputs via exact weight-windowed `ClusterGroup64` enumeration (`sortforge verify`), plus CaDiCaL Tseitin UNSAT proofs for all `N <= 32` and `Top8_64` circuits.

Target applications: TFHE (`tfhe-rs` with Half-CE pruning), MPC (`MP-SPDZ`, ABY3, Yao garbled circuits), oblivious Top-k MoE/k-NN routing, and Byzantine-robust federated aggregation.

## Summary vs. Optimal `Sort(N)` and Batcher Odd-Even Sort

| Primitive | N | Best Size `(L, D)` | Best Depth `(L, D)` | Half-CE CMUX (`2F+H`) | Optimal `Sort(N)` | Batcher `Sort(N)` | Savings vs `Sort(N)` |
|---|---:|---:|---:|---:|---:|---:|---|
| `Top-4(12)` | 12 | **(27, 6)** | **(27, 6)** | **46** (`19F+8H`) | (39, 8) | (51, 9) | **-31% CEs, -2 depth** |
| `Top-2(16)` | 16 | **(28, 5)** | **(28, 5)** | **42** (`14F+14H`) | (60, 9) | (80, 10) | **-53% CEs, -44% depth (3.58x TFHE)** |
| `SortedTop-2(16)` | 16 | **(29, 6)** | **(29, 6)** | **44** (`15F+14H`) | (60, 9) | (80, 10) | **-52% CEs, -33% depth (3.46x TFHE)** |
| `Trimmed(16, 2)` (12.5% trim) | 16 | **(36, 5)** | **(36, 5)** | **68** (`32F+4H`) | (60, 9) | (80, 10) | **-40% CEs, -44% depth (2.26x TFHE)** |
| `Top-4(16)` | 16 | **(40, 7)** | **(40, 7)** | **68** (`28F+12H`) | (60, 9) | (80, 10) | **-33% CEs, -2 depth (2.11x TFHE)** |
| `SortedTop-4(16)` | 16 | **(42, 8)** | **(42, 8)** | **72** (`30F+12H`) | (60, 9) | (80, 10) | **-30% CEs, -1 depth (2.16x TFHE)** |
| `Top-5(16)` ($U_5(16)$) | 16 | **(39, 9)** | **(39, 9)** | — | (60, 9) | (80, 10) | **-35% CEs** (+1 above $U_4=38$) |
| `Top-6(16)` ($U_6(16)$) | 16 | **(41, 9)** | **(41, 9)** | — | (60, 9) | (80, 10) | **-32% CEs** |
| `Halver(16)` ($U_8(16)$) | 16 | **(42, 11)** | **(45, 7)** | **82** (`37F+8H`) | (60, 9) | (80, 10) | **-30% CEs / -2 depth (1.93x TFHE)** |
| `Trimmed(16, 4)` (IQM) | 16 | **(47, 8)** | **(48, 7)** | **88** (`40F+8H`) | (60, 9) | (80, 10) | **-22% CEs / -2 depth (1.70x TFHE)** |
| `SortedTop-8(16)` | 16 | **(56, 9)** | **(56, 9)** | **104** (`48F+8H`) | (60, 9) | (80, 10) | **-7% CEs, -13% CMUX** |
| `Halver(20)` ($U_{10}(20)$) | 20 | **(60, 11)** | **(60, 11)** | — | (91, 12) | (115, 13) | **-34% CEs, -1 depth** |
| `Top-5(24)` ($U_5(24)$) | 24 | **(64, 11)** | **(64, 11)** | — | (120, 13) | (156, 14) | **-47% CEs, -2 depth** |
| `Top-8(24)` ($U_8(24)$) | 24 | **(76, 13)** | **(76, 13)** | — | (120, 13) | (156, 14) | **-37% CEs** |
| `Halver(24)` ($U_{12}(24)$) | 24 | **(80, 13)** | **(81, 12)** | — | (120, 13) | (156, 14) | **-33% CEs / -1 depth** |
| `Top-4(32)` ($U_4(32)$) | 32 | **(86, 13)** | **(90, 11)** | — | (185, 14) | (231, 15) | **-54% CEs / -3 depth** (hits $3n-10$) |
| `Top-5(32)` ($U_5(32)$) | 32 | **(89, 11)** | **(89, 11)** | — | (185, 14) | (231, 15) | **-52% CEs, -3 depth** |
| `Trimmed(32, 4)` (12.5% trim) | 32 | **(106, 11)** | **(110, 10)** | — | (185, 14) | (231, 15) | **-43% CEs / -4 depth** |
| `Top-8(32)` ($U_8(32)$) | 32 | **(108, 21)** | **(116, 13)** | — | (185, 14) | (231, 15) | **-42% CEs / -1 depth** |
| `Halver(32)` ($U_{16}(32)$) | 32 | **(121, 13)** | **(122, 12)** | — | (185, 14) | (231, 15) | **-35% CEs / -2 depth** |
| `Trimmed(32, 8)` (IQM) | 32 | **(133, 12)** | **(133, 12)** | — | (185, 14) | (231, 15) | **-28% CEs, -2 depth** |
| `Top-8(64)` ($U_8(64)$) | 64 | **(241, 22)** | **(249, 16)** | — | (521, 20) | (671, 21) | **-54% CEs / -4 depth** |
| `Trimmed(64, 8)` (12.5% trim) | 64 | **(300, 16)** | **(300, 16)** | — | (521, 20) | (671, 21) | **-42% CEs, -4 depth** |
| `Halver(64)` ($U_{32}(64)$) | 64 | **(340, 25)** | **(370, 20)** | — | (521, 20) | (671, 21) | **-35% CEs** |
| `Trimmed(64, 16)` (IQM) | 64 | **(367, 24)** | **(398, 19)** | — | (521, 20) | (671, 21) | **-30% CEs / -1 depth** |

