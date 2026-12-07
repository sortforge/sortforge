# sortforge

Search, synthesis, verification, and optimality proving for comparator networks in Rust, CUDA, SAT, and Lean 4.

## Network families

`sortforge` targets both classical unconstrained comparator networks and hardware-constrained topologies where standard compare-exchange models leave performance on the table:

- **Classical sorting and selection** (`records/world_records/`, `records/optimal_sort/`, `records/constructive/`): Unconstrained 2-input comparator networks minimizing depth or gate count for sorting and medians, alongside our Universal General-`N` Constructive Engine (`sortforge construct <N>` for any $N \ge 2$, beating balanced Batcher on all 4,088/4,095 sizes $N \in [9, 4096]$ with promoted periodic cleanups $F(3, 3^m)$, $F(4, 4^m)$, $F(8, 8^m)$, $F(16, 4^m)$ and double-sided constant-padded multi-way merges), exact SAT/DRAT lower-bound proving, and Lean 4 formalizations.
- **GPU warp XOR networks** (`records/warp/`): Networks where every layer compares lanes separated by a single uniform XOR mask (`__shfl_xor_sync`), keeping top-k selection, streaming merges, and warp sorts in registers with no shared memory.
- **3-input DPX networks** (`records/dpx/`): Sorting and merging networks built from 3-input `Sort3` gates (mapping to SM90+ `VIMNMX3` + `LOP3.LUT`) combined with 2-input gates to reduce depth and instruction count on Hopper/Blackwell GPUs.
- **Constant-stride SIMD networks** (`records/ckks/`): Networks where each layer uses a fixed lane stride so all comparisons pack into SIMD `EvalSign` calls with minimal Galois rotations under CKKS FHE.
- **Half-CE oblivious networks** (`records/oblivious/`): Selection, top-k, halver, and trimmed-mean networks that drop unused comparator outputs to cut gate and communication cost in TFHE and MPC.
- **Stateful streaming & multi-way Top-K merge** (`records/stream/`): Exact loop-invariant streaming Top-K updates (sorted vs. weaker multi-block invariants) and multi-way Top-K merges (`stream-forge`).
- **Two-tier shuffle-minimal SIMD & warp networks** (`records/tier/`): Single-shuffle permutation-bus CPU SIMD sorts/Top-K (`simd-1reg`, `simd-2reg`) and multi-item GPU warp networks (`tier-forge`).

Every network in `records/` is verified across all `2^N` zero-one inputs (see [records/README.md](records/README.md)).

## Build

```bash
./scripts/build-cadical.sh
cargo build --release
```

Pass `--features kissat` to enable Kissat alongside CaDiCaL, or `--no-default-features` for a pure-Rust build without SAT FFI. Run `./target/release/sortforge --help` to list subcommands.

## Layout

- `src/`: Core network, SAT, and CLI types (`main.rs`, `cli.rs`, `network.rs`, `sat.rs`) split into four modules:
  - `verify/`: Exact `ClusterGroup64` and bit-parallel `surf64` verifiers.
  - `search/`: Evolutionary, CEGIS, and SAT local-search optimizers.
  - `prove/`: Exact SAT/DRAT depth and size lower-bound prover (with Active-Wire Lightcone pruning).
  - `forge/`: Hardware-constrained SAT synthesizers and constructive DPX builders (`xor`, `stride`, `dpx`, `stream`, `tier`).
- `cuda/`: GPU bit-parallel evaluator (`sortforge_surf64.cu`).
- `proofs/`: Pure core Lean 4 proofs (`MedianOptimality.lean`, `TripleKraft.lean`, `PeriodicMerge.lean` — zero external dependencies, zero `sorry`) and lower-bound certificates (`certificates/p3_20_ge_16.done`, `certificates/p3_27_ge_17.done` proving $P(3, 11) \ge 13$, $P(3, 16) \ge 14$, $P(3, 20) \ge 16$, $P(3, 27) \ge 17$, and raising 10 Bose–Nelson size lower bounds $S(20..32)$ including every $N \in [26, 32]$ even and odd).
- `records/`: Verified classical and hardware-constrained network catalog.
- `scripts/`: Solver build helpers, standalone verifiers, and research engines (`k3_lower_bound_prover.cpp`, `ckks_nextwave.py`, `bose_nelson_lower_bounds.cpp`, `symsinkhorn_sat.cpp`).
