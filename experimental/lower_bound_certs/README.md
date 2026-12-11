# Experimental Multi-Color Lower-Bound Artifacts (`k = 3, 4`)

Archived from the overnight `sortmaxx` lower-bound exploration.

**Verification status (important):** Unlike the exact rational binary theorem (`1.270894`, `paper/anc/cert.json` + `proofs/SplinePotential.lean`) and the pure pencil-and-paper `1.2451` theorem (`proofs/SortingLowerBound.lean`), the multi-color artifacts below are **numerically cross-VM audited** (25M+ C++ exact-FKG scans, Differential Evolution, L-BFGS-B, 16-variable HiGHS LPs, and 50-digit `mpmath` corner rays) and **NOT** yet outward-rounded interval-certified across all higher-dimensional cells. Do not cite them as machine-checked theorems without adding full interval/rational certification.

## Files
- `cert_k4e93_all_dag_1318858.npz`, `cert_k4e93_all_dag_1318858.txt`, `referee_k4e93.hpp`: 93-term `k = 4` `Fresh/Pool` + Block-Hölder lens candidate (`1.318858 n log2 n - O(n)`), triple-VM audited (`worst exact 16-var HiGHS LP ratio = 0.999380 < 1.0`).
- `cert_k3_all_dag_1307243.npz`: `k = 3` `Fresh/Pool` + Block-Hölder lens companion (`1.307243 n log2 n - O(n)`), audited with outward-rounded 3D interval Hölder exponent (`2.558625`) + 30M C++ / LP checks.
