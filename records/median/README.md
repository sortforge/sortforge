# Verified Sorting & Median World Records

> **Latest Records (+6 Median records, 42 total):** See [`NEW_RECORDS.md`](NEW_RECORDS.md) for `Median_33_132_16`, `Median_51_251_21`, `Median_54_283_19`, `Median_55_288_20`, `Median_57_300_20`, and `Median_59_311_20` (all independently verified by Rust `EXACT_CG64_PASS` + clean-room C++17 `verify_exact_median`).

36 strictly nondominated networks across `N = 29..64` (4 full Sorting networks + 32 Median networks) improving on the public [`bertdobbelaere/SorterHunter`](https://github.com/bertdobbelaere/SorterHunter) archive (91 fewer comparators and 1 fewer global-min-size layer total at equal or lower depth).

Every file is in SorterHunter JSON format (`{"N", "L", "D", "symmetric", "nw"}`) and verified across all $2^N$ binary inputs by `sortforge verify` plus the standalone C++17 verifier (`scripts/verify_exact_median.cpp`) for all 32 Median networks, and dual CaDiCaL Tseitin UNSAT proofs (`sortforge verify sort` + standalone `scripts/verify_sat.py`) for all 4 Sorting networks and `N = 29..48`.

```bash
g++ -O3 -std=c++17 scripts/verify_exact_median.cpp -o /tmp/verify_exact_median
/tmp/verify_exact_median records/median/Median_*.json
for f in records/median/Sort_*.json; do python3 scripts/verify_sat.py sort "$f"; done
```

## Sorting Networks (vs. `SorterHunter` `9b0545b8`)

| File | N | `(L, D)` | Previous best | Delta | Proof |
|---|---:|---:|---:|---:|---|
| `Sort_58_475_19.json` | 58 | (475, 19) | (477, 19) | -2 CEs | Dual CaDiCaL UNSAT $2^{58}$ |
| `Sort_59_484_19.json` | 59 | (484, 19) | (486, 19) | -2 CEs | Dual CaDiCaL UNSAT $2^{59}$ |
| `Sort_60_491_19.json` | 60 | (491, 19) | (493, 19) | -2 CEs | Dual CaDiCaL UNSAT $2^{60}$ |
| `Sort_61_496_23.json` | 61 | (496, 23) | (496, 24) | -1 layer (at global min-size) | Dual CaDiCaL UNSAT $2^{61}$ |

## Median Networks

| File | N | `(L, D)` | Previous best at `D` | Delta | Proof |
|---|---:|---:|---:|---:|---|
| `Median_26_97_12.json` | 26 | (97, 12) | (98, 12) | -1 CE | Rust + C++17 + CaDiCaL $2^{26}$ |
| `Median_28_107_12.json` | 28 | (107, 12) | (109, 12) | -2 CEs | Rust + C++17 + CaDiCaL $2^{28}$ |
| `Median_29_115_14.json` | 29 | (115, 14) | (116, 14) | -1 CE | CaDiCaL UNSAT + C++17 $2^{29}$ |
| `Median_33_137_15.json` | 33 | (137, 15) | (138, 15) | -1 CE | CaDiCaL UNSAT + C++17 $2^{33}$ |
| `Median_35_147_16.json` | 35 | (147, 16) | (148, 16) | -1 CE | CaDiCaL UNSAT + C++17 $2^{35}$ |
| `Median_38_171_15.json` | 38 | (171, 15) | (172, 15) | -1 CE | CaDiCaL UNSAT + C++17 $2^{38}$ |
| `Median_40_181_15.json` | 40 | (181, 15) | (182, 15) | -1 CE | CaDiCaL UNSAT + C++17 $2^{40}$ |
| `Median_44_207_16.json` | 44 | (207, 16) | (208, 16) | -1 CE | Rust + C++17 + CaDiCaL $2^{44}$ |
| `Median_45_209_19.json` | 45 | (209, 19) | (211, 19) | -2 CEs | CaDiCaL UNSAT + C++17 $2^{45}$ |
| `Median_45_211_18.json` | 45 | (211, 18) | (212, 18) | -1 CE | CaDiCaL UNSAT + C++17 $2^{45}$ |
| `Median_46_219_17.json` | 46 | (219, 17) | (221, 17) | -2 CEs | CaDiCaL UNSAT + C++17 $2^{46}$ |
| `Median_47_220_20.json` | 47 | (220, 20) | (223, 20) | -3 CEs | CaDiCaL UNSAT + C++17 $2^{47}$ |
| `Median_47_227_18.json` | 47 | (227, 18) | (228, 18) | -1 CE | CaDiCaL UNSAT + C++17 $2^{47}$ |
| `Median_48_229_18.json` | 48 | (229, 18) | (232, 18) | -3 CEs | CaDiCaL UNSAT + C++17 $2^{48}$ |
| `Median_48_233_17.json` | 48 | (233, 17) | (235, 17) | -2 CEs | CaDiCaL UNSAT + C++17 $2^{48}$ |
| `Median_49_229_21.json` | 49 | (229, 21) | (229, 23) / (230, 21) | -2D / -1 CE | Rust + C++17 $2^{49}$ |
| `Median_49_231_20.json` | 49 | (231, 20) | (232, 20) | -1 CE | Rust + C++17 $2^{49}$ |
| `Median_49_245_19.json` | 49 | (245, 19) | (247, 19) | -2 CEs | Rust + C++17 $2^{49}$ |
| `Median_50_251_19.json` | 50 | (251, 19) | (253, 19) | -2 CEs | Rust + C++17 $2^{50}$ |
| `Median_51_251_22.json` | 51 | (251, 22) | (251, 23) / (252, 22) | -1D / -1 CE | Rust + C++17 $2^{51}$ |
| `Median_51_252_21.json` | 51 | (252, 21) | (252, 22) / (255, 21) | -1D / -3 CEs | Rust + C++17 $2^{51}$ |
| `Median_51_254_20.json` | 51 | (254, 20) | (255, 20) | -1 CE | Rust + C++17 $2^{51}$ |
| `Median_52_262_19.json` | 52 | (262, 19) | (266, 19) | -4 CEs | Rust + C++17 $2^{52}$ |
| `Median_53_268_21.json` | 53 | (268, 21) | (269, 21) | -1 CE | Rust + C++17 $2^{53}$ |
| `Median_55_279_21.json` | 55 | (279, 21) | (281, 21) | -2 CEs | Rust + C++17 $2^{55}$ |
| `Median_56_294_19.json` | 56 | (294, 19) | (299, 19) | -5 CEs | Rust + C++17 $2^{56}$ |
| `Median_57_291_22.json` | 57 | (291, 22) | (293, 22) / (291, 25) | -2 CEs / -3D | Rust + C++17 $2^{57}$ |
| `Median_57_301_20.json` | 57 | (301, 20) | (306, 20) | -5 CEs | Rust + C++17 $2^{57}$ |
| `Median_58_306_19.json` | 58 | (306, 19) | (312, 19) | -6 CEs | Rust + C++17 $2^{58}$ |
| `Median_59_304_22.json` | 59 | (304, 22) | (305, 22) / (304, 26) | -1 CE / -4D | Rust + C++17 $2^{59}$ |
| `Median_59_314_20.json` | 59 | (314, 20) | (318, 20) | -4 CEs | Rust + C++17 $2^{59}$ |
| `Median_60_318_19.json` | 60 | (318, 19) | (323, 19) | -5 CEs | Rust + C++17 $2^{60}$ |
| `Median_61_320_21.json` | 61 | (320, 21) | (321, 21) | -1 CE | Rust + C++17 $2^{61}$ |
| `Median_61_323_20.json` | 61 | (323, 20) | (330, 20) | -7 CEs | Rust + C++17 $2^{61}$ |
| `Median_62_345_19.json` | 62 | (345, 19) | (350, 19) | -5 CEs | Rust + C++17 $2^{62}$ |
| `Median_63_351_20.json` | 63 | (351, 20) | (356, 20) | -5 CEs | Rust + C++17 $2^{63}$ |
| `Median_64_358_19.json` | 64 | (358, 19) | (362, 19) | -4 CEs | Rust + C++17 $2^{64}$ |
