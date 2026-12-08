# sortforge

Search, synthesis, codelet compilation, formal verification, and optimality proving for comparator networks in Rust, CUDA, SAT, and Lean 4.

## Network families

`sortforge` targets both classical unconstrained comparator networks and hardware-constrained topologies where standard compare-exchange models leave 2×–200× performance on the table:

- **Classical sorting, selection & constructive general-`N`** (`records/world_records/`, `records/optimal_sort/`, `records/constructive/`): 38 strictly nondominated SorterHunter world records (`Sort_58..61`, `Median_29..64`), Coupled Young-Corner Quarter-Split, Diagonal-Clamp Periodic Young4 & General-`m` Residue-Split constructive engine (`sortforge construct <N> [--min-size|--min-depth|--pareto]`, **`Sort_256 = 3,639 D=41`** `2^256` UNSAT — **shattering Van Voorhis's 52-year-old 1974 record `3,651` by `-12`**, `Sort_224 = 3,111 D=42`, `Sort_256 D=34` `L=3,743` beating Batcher depth `36`, `Sort_512 = 9,327 D=49`, `Sort_768 = 16,221 D=60`, `Sort_1024 = 23,093 D=64`, **`-0.401693 N log2 N`** beating Van Voorhis's `-0.395367`, **`8,624,294` comparators saved vs Batcher across `N = 2..4096`**), exact SAT/DRAT lower-bound proving (`D_M(1..16)` completely closed, exact `P(3, 15) = 14`, `P(3, 20) >= 16`, `P(3, 27) >= 17`), and pure-core Lean 4 formalizations.
- **GPU warp Pure-XOR, Dual-Issue ILP & AMD ROCm `wave64`** (`records/warp/`, `records/wave64/`): Single-mask `__shfl_xor_sync` (`wave32`, up to `15.77×` vs CUB on H200), dual-issue multi-item ILP warp stages (`32×4` Qwen3-MoE `128→8` in `S=8` stages), and the first formally verified 64-lane AMD ROCm `wave64` Pure-XOR catalog (`W64_MoE_1024→8` in 27 shfls vs 720 Bitonic = `26.67×` cut, sub-Bitonic `W64_Median64 D=20`, `2^64..2^1024` UNSAT).
- **3-input DPX networks** (`records/dpx/`): 103 formally verified Hopper/Blackwell (`sm_90+`) `Sort3` (`VIMNMX3` + `LOP3.LUT`) + `Sort2` networks (`Sort_3..32, 48, 64, 81, 128, 256`, `Median_9..33`, `TopK`, `Merge4`, `ByzTrim3`), exact UNSAT lower bounds (`D_DPX(7) = 4`, `D_DPX(10) = 5`, `D_DPX(Median_11) = 4`, exact min-insn proofs for `Sort_8`, `Merge_4x3/4x4/5x5`, `Merge3_3x3x3`), and bit-exact IEEE-754 `float` / packed `(fp16/bf16, u16)` KV / `s16x2` harnesses.
- **Real CPU crossbars & AlphaDev-plus scalar Half-CE** (`records/crossbar/`, `records/tier/`): Hardware-exact SAT synthesis (`crossbar-forge`, `tier-forge`) for AVX-512 `vpermt2d` + masked `vpminsd{k}` (0 blends), ARM64 NEON (`vrev64`/`vext`/`vtrn`/`vzip`/`vuzp`, `-54%` col-major vs NEON Bitonic), Universal Multi-Register Zero-Blend Cayley OLAP Top-N (`8×8 → Top-8` in 7 shfls / 1 cross-128b, `14.99×` adversarial vs `priority_queue`, `138×` Zipf vs `nth_element`), AVX2 `qselect` base cases (`8.2×–12.2×`), and branchless Half-CE scalar networks (`7.2×–17.8×`).
- **Constant-time post-quantum cryptography (`djbsort`-killer)** (`records/pqc/`): Strictly constant-time vectorized AVX2 sorters (`pqc-build`) for OpenSSH `sntrup761` (`N = 761`: **`2.18×`** faster live RDTSC than `djbsort` AVX2 Bitonic, `3.74×` faster than `std::sort`, `0` branches) and Classic McEliece (`N = 512..4096`, `1.28×–1.53×` vs `djbsort`).
- **Precondition-aware 1D/2D/3D sliding-window & joint multi-pixel medians** (`records/window/`): Column/pillar-presorted `2D_3x3` (exact global optimum `L*=10, D*=5, ops*=12`), `2D_5x5..9x9` (exact `10^9`), `3D_3x3x3`, and Shared-Core Forked-DAG `Joint2`/`Joint4` networks (`window-forge`; live AVX2 `Joint4_5x5` = **`790 Mpix/s`** `uint8` / `178×` vs QuickSelect, `Joint2_7x7` = `2.23×` vs WR `Median_49`, `3D Joint2_3x3x3` = `337 Mvox/s`).
- **FHE CKKS SIMD & Half-CE TFHE/MPC** (`records/ckks/`, `records/oblivious/`): 114 constant-stride CKKS networks (including `-10` rotation `map_b` decimated `Median(64..256)`, non-pow2 `N=12/20/24/48`, `PG(2,q)` Singer halvers, and 13 exact SAT rotation lower bounds) + 101 Half-CE TFHE/MPC networks (`Sort_8..64`, `Median_9..64`, `TopK`/`Quantile`/`Trimmed`, up to `3.58×` live `TFHE-rs` speedup) + Google HEIR MLIR lowering (`scripts/heir_mlir_lowering.py`).
- **Stateful streaming, multi-way & FAISS `WarpSelect`/`BlockSelect` merges** (`records/stream/`): 47 verified streaming Top-K & Half-Mirror/Dual-Issue multi-warp merges (`4×32` and `8×16` `BlockSelect` in `S=5`/`S=7` = **`3.00×`** vs Bitonic, `3.3×–8.3×` live H100 multi-warp `TOP_K`).
- **Universal verified codelet compiler** (`sortforge emit`): Emits production, Half-CE dead-output-pruned codelets from any verified record across **11 target families / 13 concrete targets** (`cuda-xor`, `cuda-dpx`, `triton`, `metal`, `hip-wave64`, `avx2`, `avx512`, `neon`, `scalar-cpp`, `scalar-rust`, `tfhe-rs`, `ckks-heir`, `mp-spdz`).

Every network in `records/` (**687 verified Pareto-nondominated JSON files across 14 categories**) is formally verified across its full `2^N` or precondition state space (see [records/README.md](records/README.md)).

## Build

```bash
./scripts/build-cadical.sh
cargo build --release
```

Pass `--features kissat` to enable Kissat alongside CaDiCaL, or `--no-default-features` for a pure-Rust build without SAT FFI. Run `./target/release/sortforge --help` to list subcommands.

## Layout

- `src/`: Core network, SAT, and CLI types (`main.rs`, `cli/{mod,search,forge}.rs`, `network.rs`, `sat.rs`) split into four modules:
  - `verify/`: Exact `ClusterGroup64` and bit-parallel `surf64` verifiers.
  - `search/`: Evolutionary, CEGIS, and SAT local-search optimizers.
  - `prove/`: Exact SAT/DRAT depth and size lower-bound prover (with Active-Wire Lightcone pruning).
  - `forge/`: Hardware-constrained SAT synthesizers, constructive engines, shared selection tasks (`common`), and multi-target codelet compiler (`emit/{mod,parse,gpu,cpu,crypto}.rs`, plus `xor`, `stride`, `dpx`, `stream`, `tier`, `periodic`, `pqc`, `window`, `crossbar`).
- `cuda/`: GPU bit-parallel evaluator (`sortforge_surf64.cu`).
- `proofs/`: **9 pure-core Lean 4.35.0 proof modules** (`MedianOptimality.lean`, `TripleKraft.lean`, `PeriodicMerge.lean`, `AntipodalModK.lean`, `CayleyTopL.lean`, `HalfMirrorMerge.lean`, `DpxOptimality.lean`, `WindowOptimality.lean`, `ZeroConflictPeriodic.lean` — zero external dependencies, zero `sorry`) and **6 lower-bound certificates** (`certificates/M14_D7_all_94.done` closing $D_M(1..16)$, `certificates/p3_15_ge_14.done` proving exact $P(3,15)=14$, `certificates/p3_20_ge_16.done`, `certificates/p3_27_ge_17.done`).
- `records/`: 687 verified Pareto-nondominated classical and hardware-constrained network records across 14 categories.
- `scripts/`: Solver build helpers, standalone verifiers, live CPU benchmarks (`bench_pqc_djbsort.cpp`, `bench_crossbar_cpu.cpp`, `bench_window_avx2.cpp`), DPX bit-exact harness (`verify_dpx_float_kv.cpp`), HEIR MLIR lowering (`heir_mlir_lowering.py`), `emit` verification suite (`test_emit_targets.py`), and research provers (`k3_lower_bound_prover.cpp`, `math_k3_slop_prover.cpp`, `bose_nelson_lower_bounds.cpp`).
