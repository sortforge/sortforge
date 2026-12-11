# sortforge

Search, constructive synthesis, SAT/DRAT lower-bound proving, and Lean 4 formalization for comparator networks.

## Highlights

- **General sorting-network lower bound:** `S(N) ≥ (635447 / 500000) N log₂ N − 18 N` (`≈ 1.270894 N log₂ N`) for all `N ≥ 1`, improving Kahalé–Leighton–Ma–Plaxton–Suel–Szemerédi (STOC 1995)'s `1.12 N log₂ N` and surpassing their `≈ 1.2664` binary i.i.d. barrier, alongside a 6-page elementary `S(N) ≥ (6 − 3 log₂ 3) N log₂ N − 18 N` (`≈ 1.2451 N log₂ N`) proof ([paper/sorting_lb.pdf](paper/sorting_lb.pdf), [paper/sorting_lb_12451.pdf](paper/sorting_lb_12451.pdf)).
- **Beating Van Voorhis (1974):** `S(N) ≤ (1/4) N (log₂ N)² − 0.407086 N log₂ N + O(N)` on `N = 4^(2^k)` (`c = c_VV − 3/256`, vs. Van Voorhis's `-0.395367`), `S(16^k) ≤ (1/4) N (log₂ N)² − (617/1536) N log₂ N + O(N)` (`≈ -0.401693`), and `S(256) ≤ 3,639` (vs. `3,651`) via the Littlewood 2-core characterization of parity-split Young diagrams ([paper/main.pdf](paper/main.pdf), [paper/periodic_merge.pdf](paper/periodic_merge.pdf)).
- **Explicit `O(N log N)` sorting network:** `S(2^m) ≤ 64.65 N log₂ N` unconditionally for all `m`, strictly beating `(1/4) N (log₂ N)²` for `m ≥ 256` ([proofs/SubQuadraticSort.lean](proofs/SubQuadraticSort.lean)).
- **100+ verified records & certificates:** 59 sorting networks and merge kernels (`N = 48..1024`, including `S(256) ≤ 3,639`, `S(512) ≤ 9,327`, `S(1024) ≤ 23,093`), 34 median-selection records (`N = 29..64`, included in [Bert Dobbelaere's archive](https://bertdobbelaere.github.io/sorting_networks.html)), and SAT/DRAT lower-bound certificates ([records/](records/), [proofs/certificates/](proofs/certificates/)).
- **Lean 4 & Palomar:** Headline theorems are formalized in standalone Lean 4 ([proofs/](proofs/)) with 18 bundles packaged for the [Palomar Registry](proofs/palomar/).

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

### Core

- `paper/`: Manuscripts for the sorting lower bounds ([sorting_lb.pdf](paper/sorting_lb.pdf), [sorting_lb_12451.pdf](paper/sorting_lb_12451.pdf), ancillary verifier in [paper/anc/](paper/anc/)), the Littlewood 2-core / Van Voorhis construction ([main.pdf](paper/main.pdf)), and periodic merging ([periodic_merge.pdf](paper/periodic_merge.pdf)).
- `src/`: Rust network engine, SAT/DRAT lower-bound prover, periodic-merge constructor, evolutionary/CEGIS search, and codelet emitter (`sortforge emit`).
- `records/`: Verified sorting and median-selection records discovered by `sortforge` ([records/README.md](records/README.md)).
- `data/`: Classical reference networks and baselines (`optimal_sort/`, `baselines/`).
- `proofs/`: Lean 4 proof modules, SAT/DRAT/LRAT certificates (`proofs/certificates/`), and Palomar Registry bundles (`proofs/palomar/`; see [proofs/README.md](proofs/README.md)).
- `scripts/`: Solver build script (`build-cadical.sh`), standalone verifiers, and lower-bound provers.
- `tests/`: End-to-end Rust verification and CLI tests.

### Experimental

- `experimental/`: Research prototypes, multi-color lower-bound artifacts (`lower_bound_certs/`), and hardware-/protocol-constrained circuit catalogs (GPU DPX/Warp/Wave64, CPU SIMD crossbars, sliding-window medians, FHE/MPC; see [experimental/README.md](experimental/README.md)).
