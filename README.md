# sortforge

[![Palomar Registry](https://img.shields.io/badge/palomar-18%20bundles-1f6feb?style=flat)](https://palomar-registry.org)
[![Lean 4](https://img.shields.io/badge/lean-4.35.0-4c566a?style=flat)](proofs/)
[![Palomar CI](https://img.shields.io/github/actions/workflow/status/sortforge/sortforge/palomar-preflight.yml?style=flat&label=palomar%20ci)](https://github.com/sortforge/sortforge/actions/workflows/palomar-preflight.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-4c566a?style=flat)](LICENSE)

**Science lab for comparator networks**

![sortforge](assets/banner.png)

[Papers](paper/) | [Lean Proofs](proofs/) | [Records](records/) | [Palomar Registry](https://palomar-registry.org)

## Highlights

1. **General sorting-network lower bounds** ([paper/split_price.pdf](paper/split_price.pdf), [paper/sorting_lb.pdf](paper/sorting_lb.pdf))
   - **Deferred-output bound:** $S(N) \ge 1.4\,N\log_2 N - O(N)$ ([paper/split_price.pdf](paper/split_price.pdf)), verified by exact integer certificates ([paper/anc/split_price.py](paper/anc/split_price.py), [paper/anc/split_rules.py](paper/anc/split_rules.py); research draft, no Lean formalization yet). Builds on the $1.380002$ whole-tree proof and $1.381417$ barrier ([paper/pinned_price.pdf](paper/pinned_price.pdf)) and [covariance geometry](paper/covariance_geometry.pdf).
   - **Lean-verified lower bounds & counterexamples:** $S(N) \ge 1.270894\,N\log_2 N - 18N$ for all $N$ ([paper/sorting_lb.pdf](paper/sorting_lb.pdf)), 6-page elementary $1.2451$ proof ([paper/sorting_lb_12451.pdf](paper/sorting_lb_12451.pdf)), depth-18 KLMPSZ Conjecture 1 counterexample ([paper/butterfly_price.pdf](paper/butterfly_price.pdf), [proofs/ButterflyResidual.lean](proofs/ButterflyResidual.lean)), and the unique 93-wire counterexample to Van Voorhis's two-value formula ([paper/two_value.pdf](paper/two_value.pdf)).

2. **Completing and improving Van Voorhis (1974)** ([paper/terminal_caps.pdf](paper/terminal_caps.pdf), [paper/corner_lift.pdf](paper/corner_lift.pdf), [paper/main.pdf](paper/main.pdf), [paper/periodic_merge.pdf](paper/periodic_merge.pdf))
   - **Terminal caps & scale transfer:** $S(N) \le \frac{1}{4}N(\log_2 N)^2 - 0.414194\,N\log_2 N + O(N)$ on all powers of two $N = 2^m$ ([paper/terminal_caps.pdf](paper/terminal_caps.pdf), [paper/anc/terminal_caps.py](paper/anc/terminal_caps.py)), with exact-verified concrete sorters $S(512) \le 9{,}325$, $S(1{,}024) \le 23{,}091$ ($D=61$), $S(65{,}536) \le 3{,}860{,}681$ ($D=162$), and $S(131{,}072) \le 8{,}769{,}427$ ($D=178$).
   - **Lean-verified foundations:** $S(N) \le \frac{1}{4}N(\log_2 N)^2 - 0.407086\,N\log_2 N + O(N)$ on $N = 4^{2^k}$ (improving Van Voorhis's $-0.395367$), $S(256) \le 3{,}639$ (down from $3{,}651$), and full proofs of Van Voorhis's Constructions 1–6.

3. **$O(N \log N)$ sorting-network upper bounds** ([proofs/SubQuadraticSort.lean](proofs/SubQuadraticSort.lean), [paper/reserve_lift.pdf](paper/reserve_lift.pdf), [paper/subtree_budget.pdf](paper/subtree_budget.pdf))
   - **Explicit Lean-verified:** $S(2^m) \le 64.65\,N\log_2 N$ for all $m$, beating $\frac{1}{4}N(\log_2 N)^2$ for $m \ge 256$.
   - **Existential all-$N$ & finite bounds** (exact rational certificates, no Lean formalization): $S(N) \le 12.133736\,N\log_2 N$ for every $N \ge 1$ ($< 8\,N\log_2 N$ through $N \le 2^{43}$, $< 10\,N\log_2 N$ through $N \le 2^{80}$, strict Batcher crossover at $N \ge 2^{20}$; [paper/reserve_lift.pdf](paper/reserve_lift.pdf), standalone $12.244020$ in [paper/ranktree_v4.pdf](paper/ranktree_v4.pdf)), and asymptotic $S(N) \le 7.324475\,N\log_2 N + O(N)$ ([paper/subtree_budget.pdf](paper/subtree_budget.pdf), galactic threshold).

4. **Verified records & Lean 4 proofs** ([records/](records/), [proofs/](proofs/))
   - 190+ verified records across classical sorting, median, low-swap networks, and depth-reduced $M_4^{C_4}$ Young mergers (including [Bert Dobbelaere's archive](https://bertdobbelaere.github.io/sorting_networks.html)), constructive sorters up to $N = 131{,}072$, and SAT/DRAT lower-bound certificates.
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
