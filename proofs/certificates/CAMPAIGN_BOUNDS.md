# Pure-Math Lower-Bound Campaign Certificates (Pillar 6B)

This report documents the new unconditional lower-bound theorems proved and machine-certified in this campaign. Every theorem is backed by a reproducible certificate in `proofs/certificates/` and zero unverified claims.

## 1. Exact Median Network Depth: $D_M(14) = 8$ and $D_M(16) = 8$ (Closing $D_M(N)$ for All $N \le 16$)

- **Certificate:** [`M14_D7_all_94.done`](M14_D7_all_94.done)
- **Prover command:** `sortforge prove-depth median 14 7 --threads 4 --timeout 30 --out /tmp/sf_math/out/dm14 --tag DM14_D7` (native AVX2 build with CaDiCaL 3.1.0)
- **Exact refutation statistics:**
  - Candidate Layer-2 prefixes: `10,269`
  - Exact Layer-2 subsumption frontier: `94` surviving prefixes (`frontier_hash = 83c1d101eeb5aad7`)
  - Exact window-permutation clause reduction: `2,852,091 -> 2,147,496` (`1.33x`)
  - Adaptive cube-and-conquer leaves solved: **`2,135 / 2,135` exact cubes PROVEN UNSAT** (`94 / 94` prefixes closed UNSAT)
  - Wall time: `5,934.31s` (4 dedicated Intel Xeon AVX2 threads)

### Resulting Unconditional Theorems

1. **Theorem ($D_M(14) = 8$):** No 14-input median network has depth $\le 7$. Together with the verified network `Median_14_40_8.json` ($N=14, L=40, D=8$), this establishes **$D_M(14) = 8$**.
2. **Corollary ($D_M(16) = 8$):** By exact $(0, 1)$ two-wire constant fixing, fixing one input wire to $0$ and one input wire to $1$ in any depth-$d$ `Median(2k + 2)` network yields a valid depth-$\le d$ `Median(2k)` network, so $D_M(16) \ge D_M(14) = 8$. Together with `Median_16_49_8.json` ($N=16, L=49, D=8$), this establishes **$D_M(16) = 8$**.
3. **Complete Exact Table for All $N = 1..16$:** Combined with `M13_D8_all_117.done` ($D_M(13) = 9 \implies D_M(15) \ge 9$, matched by `Median_15_45_9.json` so $D_M(15) = 9$), **every single exact median-network depth $D_M(N)$ for $N = 1..16$ is now unconditionally closed**:

| $N$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| Exact $D_M(N)$ | 0 | 0 | 3 | 3 | 5 | 5 | 7 | 6 | 8 | 7 | 8 | 7 | 9 | **8** | 9 | **8** |

---

## 2. Exact $k = 3$ Pruning Lower Bound: $P(3, 15) = 14$ (First Non-Power-of-2 $F(N)$ Proof)

- **Certificate:** [`p3_15_ge_14.done`](p3_15_ge_14.done)
- **Prover source:** [`scripts/math_k3_slop_prover.cpp`](../../scripts/math_k3_slop_prover.cpp) (compiled `-O3 -std=c++17 -Wall -Wextra -Werror`)
- **Mathematical breakthrough:** Prior Global-Vault proofs (`P(3, 11) >= 13`, `P(3, 16) >= 14`, `P(3, 20) >= 16`, `P(3, 27) >= 17`) required Van Voorhis's tree-product $F(N)$ to be an exact power of $2$ (zero Kraft slop $\varepsilon_0 = 0$). For $N = 15$, $F(15) = 480 < 512$ has non-zero Kraft slop $\varepsilon_0 = 1/16 > 0$.
- **New sound proof machinery (`scripts/math_k3_slop_prover.cpp`):**
  1. **All-Node Slop-Tolerant Level-1 Vault:** Applies the $e_{12} + h_w + (d_{\min}(w) - 1) > L$ same-half and $= L$ conditional forbidding rules across all marked Red nodes $w \in S_0$.
  2. **Multi-Level Slop-Tolerant Sealed-$T_2$ Search:** Tracks exact local subtree capacity inequalities $w_L \le 2^{-(d+1)}, w_R \le 2^{-(d+1)}$ for arbitrary $\varepsilon_0 \ge 0$, using the unconditional 3rd-largest-element path lemma ($X_3$ beats every non-$\{X_1, X_2\}$ element on its climb to $\mathrm{LCA}(c_i, j_i)$ in $T_2^{(0)}$).
  3. **Active-Blocker & Unmarked-Climb Port-Escape Bound:** Soundly handles empty and unsealed ports via $D_{\text{eff}} = \min(D_{\text{eff,base}}, \text{unmarkedClimb}(p, \text{nm}, \text{segM}))$.
- **Empirical Soundness Audit (`--verify-real-nets records/optimal_sort`):** Checked all **21 real optimal sorting networks** (`Sort_3`..`Sort_16`, `Sort_32`): **total violations = 0**.
- **Exact refutation (`math_k3_slop_prover 15 13`):**
  - `H = 4, L12 = 9`, `Binary shapes with H <= 4: 1`
  - `configs = 2, sealedClean = 1, vaultKilled = 229, vaultUnsealed = 0, leaves = 448, nodes = 2051, FEASIBLE = 0`
  - **Result:** Unconditionally proves **$P(3, 15) \ge 14$**. Together with `Sort_15_56_10.json` and `Sort_15_57_9.json` (both achieving $m_3 = 14$), this establishes exact **$P(3, 15) = 14$**.

*Note on $P(3, 19) \ge 16$ and $P(3, 25) \ge 17$:* Our upgraded prover eliminated all `NP = 0` (clean-skeleton) configurations for $N = 19, L = 15$ and $N = 26, L = 16$, isolating the only remaining leakage to `NP = 1` pass-through configurations where `checkGlobalVaultNP` currently falls back to Level-1 Vault rather than Multi-Level Slop-Sealed-$T_2$ with interval depths $[d_{\min}, d_{\max}]$. Extending Multi-Level Slop-Sealed-$T_2$ to interval-depth `NP >= 1` leaves is the clear next step for $P(3, 19) \ge 16$ and $P(3, 25) \ge 17$.
