# sortforge

Search, constructive synthesis, SAT/DRAT lower-bound proving, and machine-checked Lean 4 verification for comparator networks.

## Highlights

- **Constructive sorting records (beating Van Voorhis 1974):** Coupled Young-Corner Quarter-Split achieves `Sort_256` in **3,639 comparators** (`D = 41`, `2^256` SAT-verified), improving Van Voorhis's 1974 record of 3,651 by 12 comparators, and saves **8.6M+ comparators** across `N = 2..4096` (`-0.401693 N log2 N` linear term; see [records/sorting/README.md](records/sorting/README.md)).
- **Median selection world records:** 33+ new median selection networks (`N = 29..61`) independently verified and included in [Bert Dobbelaere's sorting network archive](https://bertdobbelaere.github.io/sorting_networks.html) (see [records/median/](records/median/)).
- **Zero-dependency Lean 4 proofs & SAT lower bounds:** Pure-core Lean 4.35.0 proof modules (zero `sorry`, standard axioms only, published on the [Palomar Registry](proofs/palomar/)) paired with exact SAT/DRAT/LRAT lower-bound certificates ([proofs/certificates/](proofs/certificates/)).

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

- `src/`: Core Rust network engine, SAT/DRAT lower-bound prover, constructive periodic-merge engine, evolutionary/CEGIS search, and codelet emitter (`sortforge emit`).
- `records/`: New formally verified comparator network records discovered by `sortforge` (`sorting/`, `median/`; see [records/README.md](records/README.md)).
- `data/`: Known classical reference networks and baselines (`optimal_sort/`, `baselines/`) used as building blocks and test fixtures.
- `proofs/`: Zero-dependency Lean 4.35.0 proof modules, SAT/DRAT/LRAT lower-bound certificates (`proofs/certificates/`), and Palomar Registry bundles (`proofs/palomar/`; see [proofs/README.md](proofs/README.md)).
- `scripts/`: Solver build script (`build-cadical.sh`), standalone SAT/exact verifiers, and classical lower-bound provers.
- `tests/`: End-to-end Rust verification and CLI tests.

### Experimental (`experimental/`)

- `experimental/`: Research prototypes and hardware-/protocol-constrained circuit catalogs (GPU DPX/Warp/Wave64, CPU SIMD crossbars, sliding-window medians, and FHE/MPC circuits, plus GPU evaluator, simulator, and benchmark harnesses; see [experimental/README.md](experimental/README.md)).
