# Verified Oblivious Sorting, Half-CE Median, Top-K, Quantile, Halver, and TrimmedMean Circuits

**101 strictly verified, 100%-exact comparator networks** for TFHE (`tfhe-rs` v1.7 with Half-CE pruning), MPC (`MP-SPDZ`, ABY3, Yao garbled circuits), oblivious Top-k MoE/k-NN routing, encrypted medians/quantiles, and Byzantine-robust federated aggregation across `N = 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 24, 25, 31, 32, 64`.

Every circuit is formally verified across all $2^N$ binary inputs via CaDiCaL Tseitin UNSAT proofs (`scripts/fhe_pillar4_synth.cpp`), exact weight-windowed `ClusterGroup64` enumeration (`sortforge verify`), or exact compositional proofs, plus **10,000-vector randomized real/tie simulation** in `experimental/scripts/heir_mlir_lowering.py`.

## Half-CE Cost Invariant (`2F + H` CMUX)

In TFHE (`tfhe-rs` `FheUint`) and Boolean garbled circuits:
- A **Full-CE** computes both `(min, max)` using **1 compare + 2 CMUX** (`gt.select(b, a)` and `gt.select(a, b)`).
- A **Half-CE** (whose discarded wire is dead by backward liveness analysis) computes only `min` or `max` using **1 compare + 1 CMUX** (`a.min(&b)` / `a.max(&b)`).
- For any dead-gate-pruned comparator network of size `L` with `K_live` live output wires (all `N` inputs live), backward liveness converts exactly **`H = N - K_live`** tail gates into Half-CEs (`F = L - H` Full-CEs), giving exact CMUX cost **`2F + H = 2L - (N - K_live)`** and exact MPC online communication rounds **`D`**.

Every new Pillar 4 record embeds exact `full_ce`, `half_ce`, `cmux_cost`, `mpc_rounds`, `live_outputs`, and `proof` metadata, and lowers directly to `tfhe-rs` Rust and `MP-SPDZ` Python via `experimental/scripts/heir_mlir_lowering.py`.

---

## 1. Full Oblivious Sorting (`tfhe-rs` v1.7 `bitonic_sort` Replacement & `MP-SPDZ`)

| Primitive | `N` | Best Size `(L, D)` | Best Depth `(L, D)` | CMUX (`2F+H`) | Bitonic / Batcher `(L, D)` | Bitonic CMUX | Savings vs Bitonic |
|---|---:|---:|---:|---:|---:|---:|---|
| `Sort(8)` | 8 | **(19, 6)** | **(19, 6)** | **38** (`19F+0H`) | (24, 6) | 48 | **-20.8% CEs & CMUX** |
| `Sort(12)` | 12 | **(39, 9)** | **(40, 8)** | **78 / 80** | Batcher (51, 9) / Bit-16 (80, 10) | 102 / 160 | **-23.5% vs Batcher / -51.3% vs Bit-16** |
| `Sort(16)` | 16 | **(60, 10)** | **(61, 9)** | **120 / 122** | (80, 10) | 160 | **-25.0% CMUX / -1 depth (9 vs 10)** |
| `Sort(20)` | 20 | **(91, 12)** | **(91, 12)** | **182** (`91F+0H`) | Batcher (115, 13) / Bit-32 (240, 15) | 230 / 480 | **-20.9% vs Batcher / -62.1% vs Bit-32** |
| `Sort(24)` | 24 | **(124, 15)** | **(125, 14)** | **248 / 250** | Batcher (156, 14) / Bit-32 (240, 15) | 312 / 480 | **-20.5% vs Batcher / -48.3% vs Bit-32** |
| `Sort(32)` | 32 | **(185, 14)** | **(185, 14)** | **370** (`185F+0H`) | (231, 15) / Bit-32 (240, 15) | 462 / 480 | **-19.9% vs Batcher, -22.9% vs Bitonic, -1 depth** |
| `Sort(64)` | 64 | **(521, 20)** | **(521, 20)** | **1042** (`521F+0H`) | (671, 21) / Bit-64 (672, 21) | 1342 / 1344 | **-22.4% CMUX, -1 depth (20 vs 21)** |

---

## 2. Half-CE Optimal Encrypted Medians (`K_live = 1` odd / `2` even $\Rightarrow H = N - 1$ or $N - 2$)

| Primitive | `N` | Best Size `(L, D)` | Best Depth `(L, D)` | Best CMUX (`2F+H`) | Padded Bitonic CMUX | Savings vs Padded Bitonic |
|---|---:|---:|---:|---:|---:|---|
| `Median(9)` | 9 | **(19, 7)** | **(19, 7)** | **30** (`11F+8H`) | 160 (Bit-16) | **-81.3% CMUX, -30% rounds** |
| `Median(11)` | 11 | **(26, 8)** | **(26, 8)** | **42** (`16F+10H`) | 160 (Bit-16) | **-73.8% CMUX, -20% rounds** |
| `Median(13)` | 13 | **(32, 10)** | **(32, 10)** | **52** (`20F+12H`) | 160 (Bit-16) | **-67.5% CMUX** |
| `Median(15)` | 15 | **(42, 12)** | **(43, 11)** | **70** (`28F+14H`) | 160 (Bit-16) | **-56.3% CMUX** |
| `Median(16)` | 16 | **(47, 12)** | **(50, 8)** | **80** (`33F+14H`) | 160 (Bit-16) | **-50.0% CMUX / -20% rounds (`D=8`)** |
| `Median(17)` | 17 | **(51, 13)** | **(52, 12)** | **86** (`35F+16H`) | 480 (Bit-32) | **-82.1% CMUX, -20% rounds** |
| `Median(19)` | 19 | **(61, 14)** | **(62, 13)** | **104** (`43F+18H`) | 480 (Bit-32) | **-78.3% CMUX, -13% rounds** |
| `Median(21)` | 21 | **(70, 16)** | **(71, 15)** | **120** (`50F+20H`) | 480 (Bit-32) | **-75.0% CMUX** |
| `Median(25)` | 25 | **(94, 20)** | **(95, 19)** | **164** (`70F+24H`) | 480 (Bit-32) | **-65.8% CMUX** |
| `Median(31)` | 31 | **(125, 19)** | **(135, 14)** | **220** (`95F+30H`) | 480 (Bit-32) | **-54.2% CMUX / -1 round (`D=14`)** |
| `Median(32)` | 32 | **(131, 15)** | **(138, 13)** | **232** (`101F+30H`) | 480 (Bit-32) | **-51.7% CMUX / -2 rounds (`D=13`)** |
| `Median(64)` | 64 | **(358, 19)** | **(358, 19)** | **654** (`296F+62H`) | 1344 (Bit-64) | **-51.3% CMUX, -2 rounds (`D=19`)** |

---

## 3. Half-CE Selection (`ArgMax`/`Top-1`, `Top-K`, `SortedTopK`, `Quantile Q1`, `Halver`, `TrimmedMean`)

| Primitive | `N` | Best Size `(L, D)` | Best Depth `(L, D)` | Best CMUX (`2F+H`) | Optimal `Sort(N)` | Bitonic `Sort(N)` | Savings vs Bitonic `Sort(N)` |
|---|---:|---:|---:|---:|---:|---:|---|
| `Top-1(16)` (`ArgMax`) | 16 | **(15, 4)** | **(15, 4)** | **15** (`0F+15H`) | (60, 9) | (80, 10) | **-90.6% CMUX, -60% rounds (100% Half-CE)** |
| `Top-1(32)` (`ArgMax`) | 32 | **(31, 5)** | **(31, 5)** | **31** (`0F+31H`) | (185, 14) | (240, 15) | **-93.5% CMUX, -67% rounds (100% Half-CE)** |
| `Top-1(64)` (`ArgMax`) | 64 | **(63, 6)** | **(63, 6)** | **63** (`0F+63H`) | (521, 20) | (672, 21) | **-95.3% CMUX, -71% rounds (100% Half-CE)** |
| `Top-4(12)` | 12 | **(27, 6)** | **(27, 6)** | **46** (`19F+8H`) | (39, 8) | (80, 10) | **-71.3% CMUX, -40% rounds** |
| `Top-2(16)` ($U_2=28$) | 16 | **(28, 5)** | **(28, 5)** | **42** (`14F+14H`) | (60, 9) | (80, 10) | **-73.8% CMUX, -50% rounds (3.58x TFHE)** |
| `SortedTop-2(16)` | 16 | **(29, 6)** | **(29, 6)** | **44** (`15F+14H`) | (60, 9) | (80, 10) | **-72.5% CMUX, -40% rounds** |
| `Trimmed(16, 2)` (12.5%) | 16 | **(36, 5)** | **(36, 5)** | **68** (`32F+4H`) | (60, 9) | (80, 10) | **-57.5% CMUX, -50% rounds** |
| `Top-4(16)` ($U_4=38$) | 16 | **(38, 9)** | **(40, 7)** | **64** (`26F+12H`) | (60, 9) | (80, 10) | **-60.0% CMUX (exact $U_4(16)=38$!) / -30% rounds** |
| `Top-5(16)` / `Top-6(16)` | 16 | **(39, 9)** / **(41, 9)** | **(39, 9)** / **(41, 9)** | **67** / **72** | (60, 9) | (80, 10) | **-58.1% / -55.0% CMUX** |
| `Quantile_Q1(16)` (wire 3) | 16 | **(41, 11)** | **(43, 9)** | **67** (`26F+15H`) | (60, 9) | (80, 10) | **-58.1% CMUX, -10% rounds** |
| `SortedTop-4(16)` | 16 | **(42, 8)** | **(42, 8)** | **72** (`30F+12H`) | (60, 9) | (80, 10) | **-55.0% CMUX, -20% rounds** |
| `Halver(16)` ($U_8(16)$) | 16 | **(42, 11)** | **(45, 7)** | **76** (`34F+8H`) | (60, 9) | (80, 10) | **-52.5% CMUX / -30% rounds** |
| `Trimmed(16, 4)` (IQM) | 16 | **(47, 8)** | **(48, 7)** | **86** (`39F+8H`) | (60, 9) | (80, 10) | **-46.3% CMUX / -30% rounds** |
| `SortedTop-8(16)` | 16 | **(56, 9)** | **(56, 9)** | **104** (`48F+8H`) | (60, 9) | (80, 10) | **-35.0% CMUX, -10% rounds** |
| `Halver(20)` ($U_{10}(20)$) | 20 | **(60, 11)** | **(60, 11)** | **110** (`50F+10H`) | (91, 12) | (240, 15) | **-77.1% CMUX, -27% rounds** |
| `Top-5(24)` / `Top-8(24)` | 24 | **(64, 11)** / **(76, 13)** | **(64, 11)** / **(76, 13)** | **109** / **136** | (124, 14) | (240, 15) | **-77.3% / -71.7% CMUX** |
| `Halver(24)` ($U_{12}(24)$) | 24 | **(80, 13)** | **(81, 12)** | **148** (`68F+12H`) | (124, 14) | (240, 15) | **-69.2% CMUX, -20% rounds** |
| `Top-2(32)` ($U_2=60$) | 32 | **(60, 7)** | **(60, 7)** | **90** (`30F+30H`) | (185, 14) | (240, 15) | **-81.3% CMUX, -53% rounds (exact $U_2(32)$!)** |
| `SortedTop-2(32)` | 32 | **(61, 8)** | **(61, 8)** | **92** (`31F+30H`) | (185, 14) | (240, 15) | **-80.8% CMUX, -47% rounds** |
| `Top-4(32)` ($U_4=86$) | 32 | **(86, 13)** | **(90, 11)** | **144** (`58F+28H`) | (185, 14) | (240, 15) | **-70.0% CMUX / -27% rounds (hits $3n-10$)** |
| `Top-5(32)` ($U_5(32)$) | 32 | **(89, 11)** | **(89, 11)** | **151** (`62F+27H`) | (185, 14) | (240, 15) | **-68.5% CMUX, -27% rounds** |
| `SortedTop-4(32)` | 32 | **(91, 16)** | **(95, 14)** | **154** (`63F+28H`) | (185, 14) | (240, 15) | **-67.9% CMUX / -1 round** |
| `Trimmed(32, 4)` (12.5%) | 32 | **(106, 11)** | **(110, 10)** | **204** (`98F+8H`) | (185, 14) | (240, 15) | **-57.5% CMUX / -33% rounds** |
| `Top-8(32)` ($U_8(32)$) | 32 | **(108, 21)** | **(116, 13)** | **192** (`84F+24H`) | (185, 14) | (240, 15) | **-60.0% CMUX / -13% rounds** |
| `Quantile_Q1(32)` (wire 7) | 32 | **(115, 24)** | **(123, 16)** | **199** (`84F+31H`) | (185, 14) | (240, 15) | **-58.5% CMUX** |
| `Halver(32)` ($U_{16}(32)$) | 32 | **(121, 13)** | **(122, 12)** | **226** (`105F+16H`) | (185, 14) | (240, 15) | **-52.9% CMUX / -20% rounds** |
| `SortedTop-8(32)` | 32 | **(127, 27)** | **(135, 19)** | **230** (`103F+24H`) | (185, 14) | (240, 15) | **-52.1% CMUX** |
| `Trimmed(32, 8)` (IQM) | 32 | **(133, 12)** | **(133, 12)** | **250** (`117F+16H`) | (185, 14) | (240, 15) | **-47.9% CMUX, -20% rounds** |
| `Top-2(64)` ($U_2=124$) | 64 | **(124, 9)** | **(124, 9)** | **186** (`62F+62H`) | (521, 20) | (672, 21) | **-86.2% CMUX, -57% rounds (exact $U_2(64)$!)** |
| `SortedTop-2(64)` | 64 | **(125, 10)** | **(125, 10)** | **188** (`63F+62H`) | (521, 20) | (672, 21) | **-86.0% CMUX, -52% rounds** |
| `Top-8(64)` ($U_8(64)$) | 64 | **(241, 22)** | **(249, 16)** | **426** (`185F+56H`) | (521, 20) | (672, 21) | **-68.3% CMUX / -24% rounds** |
| `SortedTop-8(64)` | 64 | **(260, 28)** | **(268, 22)** | **464** (`204F+56H`) | (521, 20) | (672, 21) | **-65.5% CMUX** |
| `Trimmed(64, 8)` (12.5%) | 64 | **(300, 16)** | **(300, 16)** | **584** (`284F+16H`) | (521, 20) | (672, 21) | **-56.5% CMUX, -24% rounds** |
| `Top-16(64)` ($U_{16}(64)$) | 64 | **(310, 27)** | **(321, 19)** | **572** (`262F+48H`) | (521, 20) | (672, 21) | **-57.4% CMUX / -10% rounds** |
| `Quantile_Q1(64)` (wire 15) | 64 | **(325, 31)** | **(336, 23)** | **587** (`262F+63H`) | (521, 20) | (672, 21) | **-56.3% CMUX** |
| `Halver(64)` ($U_{32}(64)$) | 64 | **(340, 25)** | **(370, 20)** | **648** (`308F+32H`) | (521, 20) | (672, 21) | **-51.8% CMUX / -1 round** |
| `Trimmed(64, 16)` (IQM) | 64 | **(367, 24)** | **(398, 19)** | **702** (`335F+32H`) | (521, 20) | (672, 21) | **-47.8% CMUX / -10% rounds** |
