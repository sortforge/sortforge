# sortforge

High-throughput sorting and median network synthesis engine (`N <= 64`) in lean, zero-dependency Rust + CUDA + in-process CaDiCaL 3.1.0 SAT FFI.

## New World Records (`records/world_records/`)

**29 strictly-nondominated, unclaimed Median network world records** across **21 distinct sizes (`N = 29..61`)** beating [`bertdobbelaere/SorterHunter`](https://github.com/bertdobbelaere/SorterHunter) (saving **71 total comparators** at equal or shallower depth).

Every record in `records/world_records/` has been mathematically verified across all $2^N$ binary inputs by **two independent exact exhaustive verifiers** (`sortforge` Rust `ClusterGroup64` + standalone clean-room C++17 `scripts/verify_exact_median.cpp`), plus clean-room Tseitin CNF **CaDiCaL UNSAT proofs** (`scripts/verify_sat.py`) for all 12 records up to `N = 48`:

| File | N | New `(L, D)` | Previous best at `D` | Gain | Exact $2^N$ Verification |
|---|---:|---:|---:|---:|---|
| `Median_29_115_14.json` | 29 | **(115, 14)** | (116, 14) | **-1 CE** (min depth) | CaDiCaL UNSAT (`2.0s`) + Clean-room C++17 |
| `Median_33_137_15.json` | 33 | **(137, 15)** | (138, 15) | **-1 CE** (min depth) | CaDiCaL UNSAT (`6.2s`) + Clean-room C++17 |
| `Median_35_147_16.json` | 35 | **(147, 16)** | (148, 16) | **-1 CE** | CaDiCaL UNSAT (`3.3s`) + Clean-room C++17 |
| `Median_38_171_15.json` | 38 | **(171, 15)** | (172, 15) | **-1 CE** (min depth) | CaDiCaL UNSAT (`5.7s`) + Clean-room C++17 |
| `Median_40_181_15.json` | 40 | **(181, 15)** | (182, 15) | **-1 CE** (min depth) | CaDiCaL UNSAT (`10.4s`) + Clean-room C++17 |
| `Median_45_209_19.json` | 45 | **(209, 19)** | (211, 19) | **-2 CEs** | CaDiCaL UNSAT (`181.5s`) + Clean-room C++17 |
| `Median_45_211_18.json` | 45 | **(211, 18)** | (212, 18) | **-1 CE** (min depth) | CaDiCaL UNSAT (`176.7s`) + Clean-room C++17 |
| `Median_46_219_17.json` | 46 | **(219, 17)** | (221, 17) | **-2 CEs** (min depth) | CaDiCaL UNSAT (`118.5s`) + Clean-room C++17 |
| `Median_47_220_20.json` | 47 | **(220, 20)** | (223, 20) | **-3 CEs** (dominates 3 Pareto pts) | CaDiCaL UNSAT (`218.8s`) + Clean-room C++17 |
| `Median_47_227_18.json` | 47 | **(227, 18)** | (228, 18) | **-1 CE** (min depth) | CaDiCaL UNSAT (`131.6s`) + Clean-room C++17 |
| `Median_48_229_18.json` | 48 | **(229, 18)** | (232, 18) | **-3 CEs** | CaDiCaL UNSAT (`220.9s`) + Clean-room C++17 |
| `Median_48_233_17.json` | 48 | **(233, 17)** | (235, 17) | **-2 CEs** (min depth) | CaDiCaL UNSAT (`119.8s`) + Clean-room C++17 |
| `Median_49_245_19.json` | 49 | **(245, 19)** | (247, 19) | **-2 CEs** (min depth) | Exact Rust + Clean-room C++17 $2^{49}$ proof |
| `Median_50_251_19.json` | 50 | **(251, 19)** | (253, 19) | **-2 CEs** | Exact Rust + Clean-room C++17 $2^{50}$ proof |
| `Median_51_251_22.json` | 51 | **(251, 22)** | (251, 23) / (252, 22) | **-1D / -1 CE** | Exact Rust + Clean-room C++17 $2^{51}$ proof |
| `Median_51_252_21.json` | 51 | **(252, 21)** | (252, 22) / (255, 21) | **-1D / -3 CEs** | Exact Rust + Clean-room C++17 $2^{51}$ proof |
| `Median_51_254_20.json` | 51 | **(254, 20)** | (255, 20) | **-1 CE** | Exact Rust + Clean-room C++17 $2^{51}$ proof |
| `Median_52_262_19.json` | 52 | **(262, 19)** | (266, 19) | **-4 CEs** | Exact Rust + Clean-room C++17 $2^{52}$ proof |
| `Median_53_268_21.json` | 53 | **(268, 21)** | (269, 21) | **-1 CE** | Exact Rust + Clean-room C++17 $2^{53}$ proof |
| `Median_55_279_21.json` | 55 | **(279, 21)** | (281, 21) | **-2 CEs** | Exact Rust + Clean-room C++17 $2^{55}$ proof |
| `Median_56_294_19.json` | 56 | **(294, 19)** | (299, 19) | **-5 CEs** | Exact Rust + Clean-room C++17 $2^{56}$ proof |
| `Median_57_291_22.json` | 57 | **(291, 22)** | (293, 22) / (291, 25) | **-2 CEs / -3D** | Exact Rust + Clean-room C++17 $2^{57}$ proof |
| `Median_57_301_20.json` | 57 | **(301, 20)** | (306, 20) | **-5 CEs** | Exact Rust + Clean-room C++17 $2^{57}$ proof |
| `Median_58_306_19.json` | 58 | **(306, 19)** | (312, 19) | **-6 CEs** | Exact Rust + Clean-room C++17 $2^{58}$ proof |
| `Median_59_304_22.json` | 59 | **(304, 22)** | (305, 22) / (304, 26) | **-1 CE / -4D** | Exact Rust + Clean-room C++17 $2^{59}$ proof |
| `Median_59_314_20.json` | 59 | **(314, 20)** | (318, 20) | **-4 CEs** | Exact Rust + Clean-room C++17 $2^{59}$ proof |
| `Median_60_318_19.json` | 60 | **(318, 19)** | (323, 19) | **-5 CEs** | Exact Rust + Clean-room C++17 $2^{60}$ proof |
| `Median_61_320_21.json` | 61 | **(320, 21)** | (321, 21) | **-1 CE** | Exact Rust + Clean-room C++17 $2^{61}$ proof |
| `Median_61_323_20.json` | 61 | **(323, 20)** | (330, 20) | **-7 CEs** | Exact Rust + Clean-room C++17 $2^{61}$ proof |

Additional reproduction highlights:
- `super-sat --min-size` synthesizes all 7 remaining layers of **`Sort 28 (159, 13)`** from scratch in **41s on 1 core** (tying Wang 2025's Nov 2025 world record).
- `surf` independently hits **`Sort 39 (262, 16)`** in **24s** (matching Dec 2026 Issue #21).

## Core Architecture (`v0.7.1`)

1. **Weight-Windowed `ClusterGroup64` (`src/prefix_beam.rs`)** — Exact connected-component prefix output enumerator for `N <= 64` using minimum-product ready-CE scheduling and exact Hamming-weight reachability pruning during every cluster merge (`[w_lo - rem ..= w_hi]`). Cuts intermediate cluster sizes by `50x–1000x` on `N = 45..64`, computing exact `Median 64` (`142` free tail gates) in **0.17s** where standard `ClusterGroup` OOMs. Also includes Bundala–Závodný Corollary 2 subsumption-pruned Prefix Beam Search (Sort & Median).
2. **`u64` Valid-Manifold Surfing (`src/surf64.rs` + `cuda/sortforge_surf64.cu`)** — Strictly `F = 0` valid-network surfing up to `N = 64` (CPU multi-island + 696-island 1-warp-per-island CUDA kernel with 8 KB SMEM & adaptive 32-word killer promotion):
   - **Drain-to-Best** delete pressure (`38%` above `best_l`, uphill escape capped at `best_l + 2`).
   - **`+1` Depth Bridge + Bridge-Floor Guard + 70% Critical-Path Depth-Snap:** lets islands drop `(L, D) -> (L-1, D+1)` without spiraling below `best_l_at_D - 1`, then fires critical-path-biased mutations to snap `(L-1, D+1) -> (L-1, D)`.
   - Automatic exact dead-gate stripping and full-Pareto + bridge capture.
3. **Zero-Prefix Full-Network `CEGIS-SURF64` (`src/cegis_surf.rs`)** — Mines gate-ablation sniper witnesses in parallel with in-process CaDiCaL, surfs all layers without prefix freezing, and certifies candidates live with counterexample broadcast across threads.
4. **Wang/Codish Layer-Parallel Super-SAT, Slab-LNS & Partial-Cone `RUIN-SAT` (`src/super_sat.rs`)** — Recursive $O(n^2)$ `one_up`/`one_down` encoding over in-process CaDiCaL 3.1.0, greedy `OptimizeWindowSize` + forward Knuth standardization, Codish Last-Two-Layers + Median Last-Layer lemmas, Active-Pair SAT variable elimination, incremental Sinz `AtMostK` size minimization, and compile-time `FLit::True`-folded partial-cone/wire-subset ruin-and-recreate (`ruin-sat`).
5. **Exact Cross-Pollination & Verification (`src/xpollinate.rs`, `scripts/verify_sat.py`, `scripts/verify_exact_median.cpp`)** — Forward permutation-pushing `N -> N-1` wire-fixing, Sorter→Median backward cones, in-process CaDiCaL exact verifier (`Sort` & `Median`, `N <= 64`), and standalone clean-room verifiers.

## Build & Run

```bash
# 1. Build local CaDiCaL 3.1.0 static library (third_party/cadical/build/libcadical.a)
./scripts/build-cadical.sh

# 2. Build sortforge (native CPU + fat LTO + CaDiCaL FFI)
cargo build --release

# Pure Rust build (no C/C++ dependencies)
cargo build --release --no-default-features

# Optional CUDA GPU surfer (requires nvcc)
./scripts/build-gpu.sh
```

```bash
# Verify ALL 29 world records independently across all 2^N inputs (<2s total)
g++ -O3 -std=c++17 scripts/verify_exact_median.cpp -o /tmp/verify_exact_median
/tmp/verify_exact_median records/world_records/*.json

# Independent Tseitin CNF CaDiCaL UNSAT proof (Sort or Median)
python3 scripts/verify_sat.py median records/world_records/Median_29_115_14.json
python3 scripts/verify_sat.py median records/world_records/Median_48_229_18.json

# Valid-manifold surfing (CPU or GPU)
./target/release/sortforge surf median 48 180 --seed records/world_records/Median_48_233_17.json --prefix-len 119 --sym 0 --max-depth 17 --escape 4000
./target/release/sortforge export median 61 /tmp/m61.bin --seed records/world_records/Median_61_323_20.json --prefix-len 204 --sym 0
./target/sortforge_surf64 /tmp/m61.bin 120 ./gpu_out --max-depth 20 --escape 4000

# Zero-prefix full-network CEGIS surfing (Sort N <= 64)
./target/release/sortforge cegis-surf sort 58 180 --seed Sort_58_477_19.json --pin-layers 2 --max-depth 19

# Wang/Codish Super-SAT & Partial-Cone RUIN-SAT
./target/release/sortforge super-sat sort 28 7 120 --seed Sort_28_159_13.json --prefix-len 83 --sym 1 --min-size
./target/release/sortforge ruin-sat median 28 6 20 20 --seed Median_28_109_12.json
```

## Layout

```text
cuda/
  sortforge_surf64.cu       # 1-warp-per-island CUDA u64 valid-manifold surfer (N <= 64, Depth-Snap, Full-Pareto)
records/
  world_records/            # 29 verified new Median world records (N = 29..61, SorterHunter JSON format)
scripts/
  build-cadical.sh          # Builds arminbiere/cadical locally
  build-gpu.sh              # Compiles cuda/sortforge_surf64.cu
  verify_exact_median.cpp   # Clean-room standalone C++17 exact 2^N Median verifier
  verify_sat.py             # Clean-room Tseitin CNF + CaDiCaL UNSAT verifier (Sort & Median)
src/
  cegis_surf.rs             # Zero-prefix full-network CEGIS-SURF64 with parallel gate-ablation mining
  main.rs                   # CLI (surf, cegis-surf, super-sat, ruin-sat, lns, beam, xpollinate, export, verify)
  network.rs                # u64 CE/Op, PrefixDepth, critical-path analysis, Lemire Rng, JSON I/O
  prefix_beam.rs            # Weight-Windowed ClusterGroup64 + Corollary 2 subsumption Prefix Beam
  super_sat.rs              # Wang/Codish layer-parallel Super-SAT, Slab-LNS, Partial-Cone RUIN-SAT
  surf64.rs                 # Multi-thread u64 Valid-Manifold Surfer + Bridge-Floor Depth-Snap
  xpollinate.rs             # Wire-fixing (N -> N-1), Sorter->Median cone, in-process CaDiCaL verifier
```
