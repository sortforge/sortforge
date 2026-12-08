# New Classical Median World Records (Pillar 6B Campaign)

All **6** networks below are **strictly Pareto-nondominated** against **both** the upstream `SorterHunter` repository (`Networks/Median/`) and all previously published files in `records/world_records/`.

Every file has been **independently verified over all $2^N$ binary inputs** with zero failures by two separate exact verifiers (plus standalone CaDiCaL Tseitin SAT/UNSAT verification for `N = 33`):
1. `sortforge verify median <file>` (Rust exact Chung–Graham bit-sliced $2^N$ verifier)
2. `scripts/verify_exact_median.cpp` (standalone clean-room C++17 exact $2^N$ verifier)
3. `scripts/verify_sat.py median <file>` (standalone CaDiCaL Tseitin UNSAT proof for `Median_33_132_16.json`)

## Summary Table

| File | $N$ | $(L, D)$ | Previous Best (`SorterHunter` + `world_records`) | Improvement | Verification |
| :--- | :---: | :---: | :--- | :--- | :--- |
| `Median_33_132_16.json` | 33 | **(132, 16)** | `Median_33_135_16.json` (SorterHunter) | **$-3$ CEs** at $D=16$ | `EXACT_CG64_PASS` + C++17 exact + CaDiCaL UNSAT (`12.57s`) |
| `Median_51_251_21.json` | 51 | **(251, 21)** | `Median_51_251_22.json` & `Median_51_252_21.json` | **Strictly dominates BOTH** ($-1D$ and $-1$ CE) | `EXACT_CG64_PASS` + C++17 exact |
| `Median_54_283_19.json` | 54 | **(283, 19)** | `Median_54_285_19.json` (SorterHunter) | **$-2$ CEs** at $D=19$ | `EXACT_CG64_PASS` + C++17 exact |
| `Median_55_288_20.json` | 55 | **(288, 20)** | `Median_55_290_20.json` (SorterHunter) | **$-2$ CEs** at $D=20$ | `EXACT_CG64_PASS` + C++17 exact |
| `Median_57_300_20.json` | 57 | **(300, 20)** | `Median_57_301_20.json` (`306, 20` in prior SorterHunter) | **$-1$ CE** at $D=20$ ($-6$ vs prior SorterHunter) | `EXACT_CG64_PASS` + C++17 exact |
| `Median_59_311_20.json` | 59 | **(311, 20)** | `Median_59_312_20.json` (`314, 20` in `world_records`) | **$-1$ CE** at $D=20$ ($-3$ vs `world_records`) | `EXACT_CG64_PASS` + C++17 exact |

## Discovery Methods

- **`Median_33_132_16.json`** and **`Median_51_251_21.json`**: Discovered via `sortforge surf` exact Chung–Graham mutation surfing seeded from the `SorterHunter` / `world_records` Pareto frontier (`records/world_records/Median_51_252_21.json` and `Median_33_135_16.json`).
- **`Median_59_311_20.json`**: Discovered via `sortforge surf` seeded from `SorterHunter/Networks/Median/Median_59_312_20.json`.
- **`Median_57_300_20.json`** and **`Median_55_288_20.json`**: Independently rediscovered by **both** `sortforge surf` and exact $(0, 1)$ two-wire fixing cascade (`Median_59_311_20` $\xrightarrow{w_0=1,w_1=56}$ `Median_57_300_20` $\xrightarrow{w_0=6,w_1=55}$ `Median_55_288_20`), which preserves exact median semantics for all $2^N$ inputs.
- **`Median_54_283_19.json`**: Discovered via exact `sortforge surf` refinement of `Median_54_285_19.json` (matching the 1-wire-fixed + middle-CE cone reduction of `Median_55_288_20.json`).

## Independent Verification Commands

```bash
# 1. Rust exact Chung-Graham verifier
for f in Median_33_132_16 Median_51_251_21 Median_54_283_19 Median_55_288_20 Median_57_300_20 Median_59_311_20; do
  ./target/release/sortforge verify median "records/world_records/${f}.json"
done

# 2. Clean-room C++17 exact 2^N verifier
g++ -O3 -std=c++17 scripts/verify_exact_median.cpp -o /tmp/verify_exact_median
/tmp/verify_exact_median \
  records/world_records/Median_33_132_16.json \
  records/world_records/Median_51_251_21.json \
  records/world_records/Median_54_283_19.json \
  records/world_records/Median_55_288_20.json \
  records/world_records/Median_57_300_20.json \
  records/world_records/Median_59_311_20.json

# 3. Standalone CaDiCaL Tseitin UNSAT verifier (N=33)
python3 scripts/verify_sat.py median records/world_records/Median_33_132_16.json
```
