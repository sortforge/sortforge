# sortforge

[![Palomar Registry](https://img.shields.io/badge/palomar-registry-1f6feb?style=flat)](https://palomar-registry.org)
[![Lean 4](https://img.shields.io/badge/lean-4.35.0-4c566a?style=flat)](proofs/)
[![Palomar CI](https://img.shields.io/github/actions/workflow/status/sortforge/sortforge/palomar-preflight.yml?style=flat&label=palomar%20ci)](https://github.com/sortforge/sortforge/actions/workflows/palomar-preflight.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-4c566a?style=flat)](LICENSE)

**Science lab for comparator networks**

![sortforge](assets/banner.png)

[Papers](paper/) | [Lean Proofs](proofs/) | [Records](records/) | [Palomar Registry](https://palomar-registry.org)

## Highlights

1. **General sorting-network lower bounds (Lean 4 verified)** ([proofs/SplitPriceLB.lean](proofs/SplitPriceLB.lean), [paper/split_price.pdf](paper/split_price.pdf))
   - **Deferred-output bound:** $S(N) \ge 1.4\,N\lfloor\log_2 N\rfloor - O(N)$ formalized unconditionally in pure-core Lean 4 ([proofs/SplitPriceLB.lean](proofs/SplitPriceLB.lean), [paper/split_price.pdf](paper/split_price.pdf)), building on the $1.380002$ whole-tree proof and $1.381417$ barrier ([paper/pinned_price.pdf](paper/pinned_price.pdf)) and [covariance geometry](paper/covariance_geometry.pdf).
   - **Earlier bounds & counterexamples (Lean 4 verified):** $S(N) \ge 1.270894\,N\log_2 N - 18N$ for all $N$ ([paper/sorting_lb.pdf](paper/sorting_lb.pdf)), 6-page elementary $1.2451$ proof ([paper/sorting_lb_12451.pdf](paper/sorting_lb_12451.pdf)), depth-18 KLMPSZ Conjecture 1 counterexample ([proofs/ButterflyResidual.lean](proofs/ButterflyResidual.lean), [paper/butterfly_price.pdf](paper/butterfly_price.pdf)), and the unique 93-wire counterexample for $2 \le n \le 512$ to Van Voorhis's two-value formula, yielding unconditional lower bounds $S(48) \ge 244$, $S(63) \ge 352$, $S(64) \ge 356$ (and $S(48) \ge 252$, $S(64) \ge 364$ assuming $S(20) \ge 81$; $S(63) \ge 358$ assuming $S(19) \ge 76$) ([proofs/TwoValue.lean](proofs/TwoValue.lean), [paper/two_value.pdf](paper/two_value.pdf)).

2. **Completing and improving Van Voorhis (1974) (Lean 4 verified)** ([proofs/TerminalCaps.lean](proofs/TerminalCaps.lean), [proofs/CornerLift.lean](proofs/CornerLift.lean), [paper/terminal_caps.pdf](paper/terminal_caps.pdf), [paper/corner_lift.pdf](paper/corner_lift.pdf))
   - **Terminal caps & scale transfer:** $S(2^m) \le \frac{1}{4} m^2 2^m - 0.414194365339\, m 2^m + O(2^m)$ for all $m \ge 1$ formalized in pure-core Lean 4 ([proofs/TerminalCaps.lean](proofs/TerminalCaps.lean), [proofs/CornerLift.lean](proofs/CornerLift.lean)), with Lean-verified concrete sorters $S(512) \le 9{,}325$, $S(1{,}024) \le 23{,}091$ ($D=61$), $S(2{,}048) \le 56{,}133$, $S(4{,}096) \le 133{,}571$, $S(8{,}192) \le 316{,}267$, $S(65{,}536) \le 3{,}860{,}681$ ($D=162$), and $S(131{,}072) \le 8{,}769{,}427$ ($D=178$).
   - **Foundations:** $S(256) \le 3{,}639$ (down from $3{,}651$), $-0.407086\,N\log_2 N$ on $N = 4^{2^k}$, full proofs of Van Voorhis's Constructions 1–6 ([paper/main.pdf](paper/main.pdf), [paper/periodic_merge.pdf](paper/periodic_merge.pdf)), and Lean-verified depth-reduced symmetric $M_4^{C_4}$ Young mergers ([proofs/M4C4Mergers.lean](proofs/M4C4Mergers.lean)). Subsequent independent work by Syed Ahsan Ghaffar ([DOI](https://doi.org/10.5281/zenodo.25304469), [`young-merge`](https://github.com/Syed-ghaffar/young-merge)) settled Problem 2 for $4\times 4$ in Lean 4 ($f(4,4)=21, D=4$) and improved the explicit Young-merger and power-of-two bounds ($f(8,8)\le 219$, $f(16,16)\le 1{,}705$, $S(256)\le 3{,}625$, $S(65{,}536)\le 3{,}833{,}927$).

3. **$O(N \log N)$ sorting-network upper bounds (Lean 4 verified)** ([proofs/ImageCollisionSort.lean](proofs/ImageCollisionSort.lean), [proofs/SubtreeBudgetSort.lean](proofs/SubtreeBudgetSort.lean), [proofs/SubQuadraticSort.lean](proofs/SubQuadraticSort.lean), [paper/image_collision.pdf](paper/image_collision.pdf), [paper/reserve_lift.pdf](paper/reserve_lift.pdf))
   - **Asymptotic upper bounds:** unconditional all-$N$ bound $S(N) \le 6.927805\,N\lceil\log_2 N\rceil + O(N)$ for all $N \ge 1$ via depth-1 image collisions ([proofs/ImageCollisionSort.lean](proofs/ImageCollisionSort.lean), [paper/image_collision.pdf](paper/image_collision.pdf), galactic threshold), improving our earlier $7.324475\,N\lceil\log_2 N\rceil + O(N)$ subtree-budget bound ([proofs/SubtreeBudgetSort.lean](proofs/SubtreeBudgetSort.lean), [paper/subtree_budget.pdf](paper/subtree_budget.pdf)), and explicit zero-additive-constant bound $S(2^m) \le 64.65\,N\log_2 N$ beating $\frac{1}{4}N(\log_2 N)^2$ for $m \ge 256$ ([proofs/SubQuadraticSort.lean](proofs/SubQuadraticSort.lean)).
   - **Existential all-$N$ & finite bounds:** $S(N) \le 12.133736\,N\log_2 N$ for every $N \ge 1$ ($< 8\,N\log_2 N$ through $N \le 2^{43}$, $< 10\,N\log_2 N$ through $N \le 2^{80}$, strict Batcher crossover at $N \ge 2^{20}$; [proofs/ReserveLiftMain.lean](proofs/ReserveLiftMain.lean), [paper/reserve_lift.pdf](paper/reserve_lift.pdf), standalone $12.244020$ in [paper/ranktree_v4.pdf](paper/ranktree_v4.pdf)).

4. **Verified records & Lean 4 proofs** ([records/](records/), [proofs/](proofs/))
   - 190+ verified records across classical sorting, median, low-swap networks, and depth-reduced $M_4^{C_4}$ Young mergers (including [Bert Dobbelaere's archive](https://bertdobbelaere.github.io/sorting_networks.html)), constructive sorters up to $N = 131{,}072$, and SAT/DRAT lower-bound certificates.
   - Headline lower bounds, counterexamples, and constructive sorters formalized in standalone pure-core Lean 4 (zero Mathlib, zero `sorry`, `decide +kernel`), packaged for the [Palomar Registry](proofs/palomar/).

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
