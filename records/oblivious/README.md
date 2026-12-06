# Verified Oblivious Selection, Halver, and TrimmedMean Circuits

34 strictly nondominated, 100%-exact comparator networks for oblivious selection (`Top-k` / Knuth's $U_t(n)$), exact halving (`Halver` / $U_{n/2}(n)$), and Byzantine-robust outlier trimming (`TrimmedMean` / Interquartile Mean) across `N = 16, 20, 24, 32, 64`.

Every circuit is verified across all $2^N$ binary inputs via exact weight-windowed `ClusterGroup64` enumeration (`sortforge verify`), plus CaDiCaL Tseitin UNSAT proofs for all `N <= 32` and `Top8_64` circuits.

Target applications: TFHE (`tfhe-rs`), MPC (`MP-SPDZ`, garbled circuits), oblivious Top-k MoE/k-NN routing, and Byzantine-robust federated aggregation.

## Summary vs. Optimal `Sort(N)` and Batcher Odd-Even Sort

| Primitive | N | Best Size `(L, D)` | Best Depth `(L, D)` | Optimal `Sort(N)` | Batcher `Sort(N)` | Savings vs `Sort(N)` |
|---|---:|---:|---:|---:|---:|---|
| `Trimmed(16, 2)` (12.5% trim) | 16 | **(36, 5)** | **(36, 5)** | (60, 9) | (80, 10) | **-40% CEs, -44% depth** |
| `Top-5(16)` ($U_5(16)$) | 16 | **(39, 9)** | **(39, 9)** | (60, 9) | (80, 10) | **-35% CEs** (+1 above $U_4=38$) |
| `Top-6(16)` ($U_6(16)$) | 16 | **(41, 9)** | **(41, 9)** | (60, 9) | (80, 10) | **-32% CEs** |
| `Halver(16)` ($U_8(16)$) | 16 | **(42, 11)** | **(44, 8)** | (60, 9) | (80, 10) | **-30% CEs / -1 depth** |
| `Trimmed(16, 4)` (IQM) | 16 | **(47, 8)** | **(47, 8)** | (60, 9) | (80, 10) | **-22% CEs, -1 depth** |
| `Halver(20)` ($U_{10}(20)$) | 20 | **(60, 11)** | **(60, 11)** | (91, 12) | (115, 13) | **-34% CEs, -1 depth** |
| `Top-5(24)` ($U_5(24)$) | 24 | **(64, 11)** | **(64, 11)** | (120, 13) | (156, 14) | **-47% CEs, -2 depth** |
| `Top-8(24)` ($U_8(24)$) | 24 | **(76, 13)** | **(76, 13)** | (120, 13) | (156, 14) | **-37% CEs** |
| `Halver(24)` ($U_{12}(24)$) | 24 | **(80, 13)** | **(81, 12)** | (120, 13) | (156, 14) | **-33% CEs / -1 depth** |
| `Top-4(32)` ($U_4(32)$) | 32 | **(86, 13)** | **(90, 11)** | (185, 14) | (231, 15) | **-54% CEs / -3 depth** (hits $3n-10$) |
| `Top-5(32)` ($U_5(32)$) | 32 | **(89, 11)** | **(89, 11)** | (185, 14) | (231, 15) | **-52% CEs, -3 depth** |
| `Trimmed(32, 4)` (12.5% trim) | 32 | **(106, 11)** | **(110, 10)** | (185, 14) | (231, 15) | **-43% CEs / -4 depth** |
| `Top-8(32)` ($U_8(32)$) | 32 | **(108, 21)** | **(116, 13)** | (185, 14) | (231, 15) | **-42% CEs / -1 depth** |
| `Halver(32)` ($U_{16}(32)$) | 32 | **(121, 13)** | **(122, 12)** | (185, 14) | (231, 15) | **-35% CEs / -2 depth** |
| `Trimmed(32, 8)` (IQM) | 32 | **(133, 12)** | **(133, 12)** | (185, 14) | (231, 15) | **-28% CEs, -2 depth** |
| `Top-8(64)` ($U_8(64)$) | 64 | **(241, 22)** | **(249, 16)** | (521, 20) | (671, 21) | **-54% CEs / -4 depth** |
| `Trimmed(64, 8)` (12.5% trim) | 64 | **(300, 16)** | **(300, 16)** | (521, 20) | (671, 21) | **-42% CEs, -4 depth** |
| `Halver(64)` ($U_{32}(64)$) | 64 | **(340, 25)** | **(370, 20)** | (521, 20) | (671, 21) | **-35% CEs** |
| `Trimmed(64, 16)` (IQM) | 64 | **(367, 24)** | **(398, 19)** | (521, 20) | (671, 21) | **-30% CEs / -1 depth** |

## Codegen Example

Generate half-gate-pruned, min-liveness register-scheduled C, PyTorch, MP-SPDZ, or `tfhe-rs` code directly from any circuit:

```bash
./target/release/sortforge codegen trimmed:8 records/oblivious/Trimmed8_64_300_16.json --target tfhe
./target/release/sortforge codegen topk:8    records/oblivious/Top8_64_249_16.json     --target mpspdz
```
