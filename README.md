# sortforge

Search, constructive synthesis, SAT/DRAT lower-bound proving, and machine-checked Lean 4 verification for comparator networks.

## Highlights

- **Beating Van Voorhis (1974) — finite & asymptotic sorting bounds (100% Lean 4 certified):** Proving Van Voorhis's (1974, p. 926) quadratic parity-corner inequality (and its exact Littlewood $2$-core IFF characterization) for $2r \times 2c$ binary Young diagrams yields a $180^\circ$-dual-symmetric $835$-comparator four-quadrant merger (`f(16, 16) ≤ 1,719` vs. `1,731`), lowering $S(256)$ to **3,639** (`D = 41`) and breaking the `-0.400 N log2 N` barrier on two unconditionally Lean-certified infinite families — including the first complete machine-checked proof of Van Voorhis's (1974) Constructions 1–6 (see [paper/main.pdf](paper/main.pdf) and [records/sorting/README.md](records/sorting/README.md)):

| Construction | $S(256)$ | Depth $D$ | Linear-log constant $c$ | Domain / Certification |
| --- | ---: | ---: | ---: | --- |
| Batcher (1968) | 3,839 | 36 | `-0.250000` | $N = 2^k$ |
| Drysdale & Young (1975) | 3,657 | — | `-0.386000` | $N = 4^{2^k}$ |
| Van Voorhis (1974) | 3,651 | — | `-0.395367` | $N = 4^{2^k}$ |
| **SortForge (depth-opt)** | 3,711 | **34** | — | $N = 256$ ($2^{256}$ SAT; 7-pt Pareto to `3,639`) |
| **SortForge (`YoungCornerSort.lean`)** | **3,639** | 41 | **`-0.401693`** ($-\frac{617}{1536}$) | $N = 16^k$ (**Lean 4**, zero SAT TCB) |
| **SortForge (`VanVoorhis1974.lean`)** | **3,639** | 41 | **`-0.407086`** ($c_{\mathrm{VV}} - \frac{3}{256}$) | $N = 4^{2^k}$ (**Lean 4**, $S(65{,}536) \le 3{,}864{,}267$) |

- **Median selection world records:** 33+ new median selection networks (`N = 29..61`) independently verified and included in [Bert Dobbelaere's sorting network archive](https://bertdobbelaere.github.io/sorting_networks.html) (see [records/median/](records/median/)).
- **Zero-dependency Lean 4 proofs & SAT lower bounds:** Pure-core Lean 4.35.0 proof modules (zero external imports, zero `sorry`, zero `native_decide`, standard axioms only, published on the [Palomar Registry](proofs/palomar/)) paired with exact SAT/DRAT/LRAT lower-bound certificates ([proofs/certificates/](proofs/certificates/)).

## Quick Verification

```bash
./scripts/build-cadical.sh
cargo test --release
lake build
```

Verify individual records directly:

```bash
./target/release/sortforge verify median records/median/Median_29_115_14.json
./target/release/sortforge verify sort records/sorting/Sort_58_475_19.json
./target/release/sortforge verify sort records/sorting/Sort_256_3639_41.json
```

Pass `--features kissat` to enable Kissat alongside CaDiCaL, or `--no-default-features` for a pure-Rust build without SAT FFI.

## Repository Layout

The repository separates **verified classical core** work from **experimental hardware/protocol prototypes**:

### Core (Production / Verified)

- `paper/`: Flagship manuscript ([paper/main.tex](paper/main.tex), [paper/main.pdf](paper/main.pdf)) covering the Littlewood $2$-core Young characterization, $S(256) \le 3{,}639$, and Van Voorhis's Constructions 1–6 / $N = 4^{2^k}$ bound, plus companion note ([paper/periodic_merge.tex](paper/periodic_merge.tex), [paper/periodic_merge.pdf](paper/periodic_merge.pdf)) on boundary-shift optimization in periodic merging, analytic dead-gate pruning, and the dense $N = 16^k$ family.
- `src/`: Core Rust network engine, SAT/DRAT lower-bound prover, constructive periodic-merge engine, evolutionary/CEGIS search, and codelet emitter (`sortforge emit`).
- `records/`: New formally verified comparator network records discovered by `sortforge` (`sorting/`, `median/`; see [records/README.md](records/README.md)).
- `data/`: Known classical reference networks and baselines (`optimal_sort/`, `baselines/`) used as building blocks and test fixtures.
- `proofs/`: Zero-dependency Lean 4.35.0 proof modules, SAT/DRAT/LRAT lower-bound certificates (`proofs/certificates/`), and Palomar Registry bundles (`proofs/palomar/`; see [proofs/README.md](proofs/README.md)).
- `scripts/`: Solver build script (`build-cadical.sh`), standalone SAT/exact verifiers, and classical lower-bound provers.
- `tests/`: End-to-end Rust verification and CLI tests.

### Experimental (`experimental/`)

- `experimental/`: Research prototypes and hardware-/protocol-constrained circuit catalogs (GPU DPX/Warp/Wave64, CPU SIMD crossbars, sliding-window medians, and FHE/MPC circuits, plus GPU evaluator, simulator, and benchmark harnesses; see [experimental/README.md](experimental/README.md)).
