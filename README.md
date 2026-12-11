# sortforge

[![Palomar Registry](https://img.shields.io/badge/palomar-18%20bundles-1f6feb?style=flat)](https://palomar-registry.org)
[![Lean 4](https://img.shields.io/badge/lean-4.35.0-4c566a?style=flat)](proofs/)
[![Palomar CI](https://img.shields.io/github/actions/workflow/status/sortforge/sortforge/palomar-preflight.yml?style=flat&label=palomar%20ci)](https://github.com/sortforge/sortforge/actions/workflows/palomar-preflight.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-4c566a?style=flat)](LICENSE)

**Science lab for comparator networks**

![sortforge](assets/banner.png)

[Papers](paper/) | [Lean Proofs](proofs/) | [Records](records/) | [Palomar Registry](https://palomar-registry.org)

## Highlights

1. **General sorting-network lower bound** ([paper/sorting_lb.pdf](paper/sorting_lb.pdf), [paper/sorting_lb_12451.pdf](paper/sorting_lb_12451.pdf))
   - $S(N) \ge 1.270894 N \log_2 N - 18N$ for all $N$, improving Kahalé et al. (STOC 1995)'s $1.12 N \log_2 N$ and surpassing the $1.2664$ binary i.i.d. barrier.
   - 6-page elementary proof of $S(N) \ge 1.2451 N \log_2 N - 18N$.

2. **Completing and improving Van Voorhis (1974)** ([paper/main.pdf](paper/main.pdf), [paper/periodic_merge.pdf](paper/periodic_merge.pdf))
   - $S(N) \le (1/4) N (\log_2 N)^2 - 0.407086 N \log_2 N + O(N)$ on $N = 4^{2^k}$ (improving Van Voorhis's $-0.395367$).
   - $S(256) \le 3{,}639$ (down from $3{,}651$), plus full proofs of Van Voorhis's previously unpublished Constructions 1–6.

   <picture>
     <source media="(prefers-color-scheme: dark)" srcset="assets/bounds-dark.svg">
     <img alt="Sorting network lower and upper bound comparison" src="assets/bounds-light.svg" width="100%">
   </picture>

3. **Explicit $O(N \log N)$ sorting network** ([proofs/SubQuadraticSort.lean](proofs/SubQuadraticSort.lean))
   - $S(2^m) \le 64.65 N \log_2 N$ for all $m$, beating $(1/4) N (\log_2 N)^2$ for $m \ge 256$.

4. **Verified records & Lean 4 proofs** ([records/](records/), [proofs/](proofs/))
   - 180+ records across classical sorting, median, and low-swap networks (including [Bert Dobbelaere's archive](https://bertdobbelaere.github.io/sorting_networks.html)) and constructive sorters up to $N = 1024$, plus SAT/DRAT lower-bound certificates.
   - Headline theorems formalized in standalone Lean 4, with 18 bundles packaged for the [Palomar Registry](proofs/palomar/).

## Quick Verification

```bash
./scripts/build-cadical.sh
cargo test --release
lake build
```

## Repository Layout

- `paper/`: Manuscripts and ancillary verifiers.
- `proofs/`: Lean 4 proofs, SAT/DRAT certificates, and Palomar bundles.
- `records/`: Verified sorting and median-selection records.
- `src/`: Rust verifier, SAT lower-bound prover, and search engine.
- `data/`: Classical reference networks and baselines.
- `scripts/`: Build and standalone verification scripts.
- `tests/`: End-to-end verification tests.
- `experimental/`: Exploratory prototypes and constrained circuit catalogs.
