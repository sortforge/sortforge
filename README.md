# sortforge

Superfast AVX2, Guided Local Search, and in-process CaDiCaL SAT sorting and median network synthesizer in ~2,900 lines of zero-dependency Rust.

## How fast?

Stupidly fast. On a modest 4-core / 8-thread Intel i3-12100 Linux box, `sortforge` evaluates **32M-55M full candidate networks per second** in valid-space Pareto hunt, **12M-17M soft-error networks per second** in invalid-space `Repair-SA + GLS`, and proves 6-12 comparator SAT windows UNSAT in milliseconds.

| Workload | Throughput (8 threads) | Time to record | vs [`SorterHunter`](https://github.com/bertdobbelaere/SorterHunter) (same box) |
|---|---|---|---|
| `Median 14` (`hunt`) | **55.1M evals/s** | `[(38,9), (40,8)]` in **1.1s-1.8s** | Full all-time Pareto from scratch |
| `Median 24` (`hunt`, 1-slice sym) | **41.4M evals/s** | `(82,13), (84,12), (85,11)` in **0.5s** | Exploits Johnson-graph single-slice reduction |
| `Sort 16` (`hunt`, 1 core / 8 cores) | **32.8M evals/s** (8t) | `[(60,10), (61,9)]` in **0.1s (1t)** / **0.2s (8t)** | `SorterHunter` hits `(61,10)` in 4.0s on 1t (**~40x faster** to record) |
| `Sort 20` (`hunt`) | **5.8M evals/s** | All-time record `(91,12)` in **1.3s** | `SorterHunter` hits `(93,12)` in 6.0s on 8t |
| `Sort 22` (`hunt`) | **25.4M evals/s** | Matches `(106,13)` | 457M full checks in 18s |
| `Sort 32` (`hunt`, pure $Q_5$ prefix) | **15.3M evals/s** | Non-Batcher `(185,15)` in **1.5s**, `(187,14)` in **2.1s** | 917M full checks in 60s |
| `Sort 32` (`repair`, `L=184` + GLS) | **12.1M soft-evals/s** (8t AVX2) | `fails = 2 / 4,084` (99.95% valid) | `SorterHunter` cannot search invalid `L_best - 1` space |
| `Sort 16 / 32` (`sortforge_gpu`, Tesla T4) | **24.8M/s** (`N=16`) / **11.5M/s** (`N=32`) | Solves `Sort 16 (60,10)` across **640 islands** | 1-warp-per-island CUDA kernel (4 KB SMEM, Pass-0 cutoff) |
| `CaDiCaL Window / Depth SAT` (`snipe`) | **1-380ms** / window | 5-layer (24-30 CE) depth tails proven UNSAT in **0.6s-1.1s** | Exact CDCL synthesis in-process via FFI |

All numbers measured on a single 4P/8T Intel i3-12100 (AVX2, 23 GiB RAM) with `-C target-cpu=native` and fat LTO.

## How it stacks up against existing repos

Most sorting-network repos live in one of two camps: evolutionary local search that gets trapped in valid-space basins, or standalone SAT encodings that blow up past `N = 16`. `sortforge` fuses both in one binary.

| Tool | Core engine | Valid-space search | Invalid-space (`L-1`) repair | Exact SAT synthesis | Median networks |
|---|---|---|---|---|---|
| [`bertdobbelaere/SorterHunter`](https://github.com/bertdobbelaere/SorterHunter) | C++ scalar/u64 + prefix table | Yes (single-island hill climb) | No | No | Yes (multi-slice) |
| Pure SAT tools (Codish / Bundala / Wang) | External CNF + SAT solver | No | No | Global / layer SAT (slow past small tails) | Rarely |
| [`totomanov/sortnet`](https://github.com/totomanov/sortnet) | Solidity codegen from known networks | No | No | No | Codegen only |
| **`sortforge`** | **Rust AVX2 256-lane + CaDiCaL 3.1.0 FFI** | **8-island lock-free Pareto + Nash R&R** | **LAHC + SA + GLS witness reweighting** | **In-process Window & Layer-Parallel CEGIS** | **Exact 1-slice symmetric & 2-slice odd** |

## Not just fast, smarter

Raw evals/sec alone stalls at catalytic local minima (the last 2-4 failing inputs usually require rewiring 5-8 comparators at once). `sortforge` combines four algorithmic moves to cross those valleys:

- **Johnson-graph median reduction:** By connectivity of the Johnson graph $J(N, m)$, any even antipodal-symmetric median network only needs a single Hamming slice ($w = m - 1$), because monotonicity automatically sandwiches slice $m$. That cuts $N = 24$ exact verification down to a handful of AVX2 chunks (**41.4M evals/s**).
- **Nash Double-Log constructive builder ($\Phi_\alpha$) + Ruin-and-Recreate:** Optimal sorting networks collapse all $N - 1$ Hamming weight slices at equal fractional log-volume. Seeding islands with $\Phi_\alpha$ greedy builds beats `SorterHunter`'s Greedy A by 10-21 comparators before local search even starts, and stale islands periodically rip off their tail (45-80%) and re-synthesize a fresh basin.
- **Direct `L_target` Soft-Error `Repair-SA` + Guided Local Search (GLS):** Instead of praying random valid moves stumble into a smaller network, `repair` drops straight to `L_best - 1` and surfs the smooth AVX2 error surface (failing inputs + adjacent inversions + depth penalty). Whenever an island stalls, GLS bumps per-witness `u16` weights on the stubborn failing inputs to deform the valley and force the search out of `fails = 2` traps.
- **In-process CaDiCaL 3.1.0 CEGIS Sniper (`snipe`):** Links `libcadical.a` directly via C FFI with zero subprocess overhead. Supports both **active-wire-pruned sliding windows** (with deterministic fixed-suffix Tseitin folding, compact 2-clause frame axioms, exact unit-clause outputs, and commutation symmetry breaking) and **layer-parallel depth-tail synthesis** (Sinz cardinality bounds over parallel matching layers). Fires automatically inline during `repair` whenever `fails <= N`, or standalone across 8 cores via `sortforge snipe`.
- **Zero-trust verification:** Every candidate that reaches the Pareto front is checked by an independent clean-room u64 verifier (`sortforge verify`), and `scripts/verify_sat.py` independently proves any network (`N <= 32`, Sort or Median) UNSAT across all $2^N$ binary inputs via Tseitin CNF + CaDiCaL (with optional DRAT proof output).

## Verified networks in `records/`

Every network committed in `records/` has been independently proved UNSAT across all $2^N$ inputs by `scripts/verify_sat.py`:

| File | Mode | N | Size (L) | Depth (D) | SAT UNSAT proof | Notes |
|---|---|---|---|---|---|---|
| `Sort_16_60_10.json` | Sort | 16 | 60 | 10 | 0.00s | Matches Green's optimal size record |
| `Sort_16_61_9.json` | Sort | 16 | 61 | 9 | 0.00s | Matches optimal depth-9 record |
| `Sort_20_91_12.json` | Sort | 20 | 91 | 12 | 0.01s | Matches all-time record from scratch in 1.3s |
| `Sort_32_185_15_Q5.json` | Sort | 32 | 185 | 15 | 0.08s | Distinct non-Batcher pure-$Q_5$ network tying Batcher's 1968 size bound |
| `Sort_32_187_14_Q5.json` | Sort | 32 | 187 | 14 | 0.07s | Pure-$Q_5$ depth-14 network |
| `Med_14_38_9.json` | Median | 14 | 38 | 9 | 0.04s | Matches optimal size record |
| `Med_14_40_8.json` | Median | 14 | 40 | 8 | 0.02s | Matches optimal depth record |
| `Med_18_56_10.json` | Median | 18 | 56 | 10 | 0.35s | Matches depth-10 record |
| `Med_20_63_12.json` | Median | 20 | 63 | 12 | 0.19s | Matches size record |
| `Med_20_64_10.json` | Median | 20 | 64 | 10 | 0.25s | Matches depth-10 record |
| `Med_22_75_11.json` | Median | 22 | 75 | 11 | 5.17s | Matches depth-11 record |

Honest status on open world records: `sortforge` ties records across `N = 14..32` and drove both `Sort 32 (L=184)` and `Med 18 (55,11)` down to `fails = 2`, without breaking a live record yet.

## Why it's so fast

`SorterHunter` runs scalar/64-bit loops with branchy comparator dispatch and single-threaded hill climbing. `sortforge` removes every layer of overhead:

- **Auto-selected AVX-512 (512-lane) / AVX2 (256-lane) engine:** Every atomic op packs `(a, b)` into 4 aligned bytes. Single-CE ops encode `b == a` (idempotent NOP), so the inner loop executes pure branchless `vpand`/`vpor` across 512 lanes (`__m512i` + hardware `vpopcntq` on Xeon/EPYC/Zen4+) or 256 lanes (`__m256i` on AVX2 CPUs) with zero branch mispredicts.
- **1-warp-per-island CUDA GPU engine (`cuda/sortforge_gpu.cu`):** Runs 640-2,000+ simultaneous `Repair-SA + GLS` islands on NVIDIA GPUs (T4/L4/A100/H100) using only 4 KB of zero-bank-conflict shared memory per block, zero cross-warp `__syncthreads()`, and Pass-0 warp early cutoff, streaming `fails <= 4` hits to JSON for host CaDiCaL sniping.
- **Monomorphized `AvxCore<const W: usize>` (`W = 16 / 24 / 32`):** Dispatched once at thread startup. `N <= 16` copies 512 B blocks instead of 1 KB, `N <= 24` copies 768 B, with zero enum dispatch in the hot loop.
- **Register-direct lane extraction:** Uses `_mm256_extracti128_si256` + `_mm_extract_epi64` instead of spilling 256-bit registers to the stack, eliminating Intel's 12-cycle store-to-load forwarding stall on every `popcnt` and killer lookup.
- **L1-hot 4-slot sparse checkpoints + instant fail-budget abort:** Both `hunt` (`HotBuffer`) and `repair` (Chunk 0) keep 4 incremental checkpoints in 2-4 KB of L1D cache. In `Repair-SA`, over-budget chunks bail out after a single 4-cycle `popcnt` without touching GLS weight tables or adjacent-inversion loops.
- **Lemire multiply-high RNG & zero hot-loop allocations:** Replaces 64-bit `DIVQ` range reductions (`%`) with a single 3-cycle `MULQ` (`((x as u128 * bound as u128) >> 64) as usize`), precomputes fixed-prefix wire depths once, and checks Pareto improvements through a lock-free `AtomicUsize` shadow table.
- **Zero external Rust crates:** Compiles from scratch in ~8s with fat LTO and `-C target-cpu=native`. CaDiCaL is optional (`--no-default-features` builds pure Rust with zero C/C++ dependencies).

## Run it

Requires an x86-64 CPU with **AVX2** and Rust (stable or nightly). For the in-process CaDiCaL SAT Sniper (enabled by default), build CaDiCaL once:

```bash
# 1. Build local CaDiCaL 3.1.0 static lib (third_party/cadical/build/libcadical.a)
./scripts/build-cadical.sh

# 2. Build sortforge with native AVX2 + fat LTO + CaDiCaL FFI
cargo build --release

# Or build pure zero-dependency Rust without SAT:
cargo build --release --no-default-features
```

```bash
# Pareto hunt from scratch (auto-uses all logical cores)
./target/release/sortforge hunt sort 16 5.0 --tag S16
./target/release/sortforge hunt sort 20 10.0 --tag S20
./target/release/sortforge hunt median 14 5.0 --tag M14

# Depth-biased Pareto hunt from a seed network (unlocking after Layer 1)
./target/release/sortforge hunt median 20 30.0 --depth \
  --seed records/Med_20_63_12.json --prefix-len 10 --tag M20_D

# Direct L_best - 1 Repair-SA + GLS + Inline CaDiCaL Endgame Sniper
./target/release/sortforge repair sort 32 60.0 \
  --target-l 184 --seed records/Sort_32_185_15_Q5.json \
  --prefix-len 80 --snipe-fails 3 --snipe-ms 250 --tag N32_184

# Standalone 8-core CaDiCaL Window Shrink Sniper (L -> L - 1)
./target/release/sortforge snipe sort 20 3.0 \
  --seed records/Sort_20_91_12.json --prefix-len 10 --target-l 90 --tag SNIPE20

# Standalone 8-core Layer-Parallel Depth-Breaker SAT Sniper (D -> D - 1)
./target/release/sortforge snipe median 20 5.0 \
  --seed records/Med_20_63_12.json --depth --target-l 63 --tag DEPTH20

# Explore N=32 Q_4 x Q_4 + Layer-5 involution prefixes and immediately hunt the tightest
./target/release/sortforge n32-prefixes 500 30.0

# Independent verification (fast u64 for N<=23, or formal CaDiCaL UNSAT proof for any N<=32)
./target/release/sortforge verify sort records/Sort_20_91_12.json
python3 scripts/verify_sat.py sort records/Sort_32_185_15_Q5.json
python3 scripts/verify_sat.py median records/Med_22_75_11.json
# Optional: build CUDA GPU Repair-SA + GLS engine (requires nvcc)
./scripts/build-gpu.sh
./target/release/sortforge export-states sort 32 /tmp/n32.bin \
  --seed records/Sort_32_185_15_Q5.json --prefix-len 80
./target/sortforge_gpu /tmp/n32.bin 184 60.0 ./gpu_out --tag GPU_N32
```

## Layout

```text
.cargo/config.toml        # -C target-cpu=native (auto-enables AVX-512 when available)
build.rs                  # Static libcadical.a discovery (CADICAL_LIB_DIR / third_party / ../deps)
cuda/
  sortforge_gpu.cu        # 1-warp-per-island CUDA Repair-SA + GLS engine (4 KB SMEM, Pass-0 cutoff)
records/                  # Independently CaDiCaL-UNSAT-verified flagship Sort & Median networks
scripts/
  build-cadical.sh        # Shallow-clones and builds arminbiere/cadical locally
  build-gpu.sh            # Compiles cuda/sortforge_gpu.cu with nvcc -O3 -arch=native
  verify_sat.py           # Clean-room Tseitin CNF + CaDiCaL formal UNSAT verifier (Sort & Median)
src/
  avx2_eval.rs            # Monomorphized AVX-512 (512-lane) / AVX2 (256-lane) AvxCore<16/24/32> + GLS
  evo.rs                  # Lock-free multi-island Pareto hunt + Hybrid Repair-SA/GLS/SAT engine
  main.rs                 # CLI (hunt, repair, snipe, verify, n32-prefixes)
  network.rs              # 4-byte Op, Lemire Rng, PrefixDepth, JSON I/O, independent u64 verifier
  prefix.rs               # Exact prefix compression (2^N, Johnson-slice, factorized N<=32), Nash builder
  sat_sniper.rs           # Native CaDiCaL 3.1.0 FFI + Windowed & Layer-Parallel CEGIS SAT Sniper
```
