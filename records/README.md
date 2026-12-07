# Verified Comparator Network Records

Every network in `records/` is formally verified across all `2^N` binary inputs (exact `ClusterGroup64` enumeration, exhaustive `2^N` 0-1 evaluation, or CaDiCaL Tseitin UNSAT proof).

## Classical (Unconstrained 2-Input CEs)
- [`world_records/`](world_records/) — Record-setting sorting (`N=58..61`) and median (`N=29..64`) networks.
- [`optimal_sort/`](optimal_sort/) — 23 optimal small-`N` sorting networks (`Sort_3..16` contiguous + `N=32, 52, 64`).
- [`baselines/`](baselines/) — Small-`N` median and sorting baselines (`N=14..22`).

## Hardware- & Protocol-Constrained
- [`oblivious/`](oblivious/) — 42 Half-CE TFHE & MPC selection, ranked Top-K, halver, and trimmed-mean networks (`N=12..64`, up to `3.58×` live encrypted `TFHE-rs` speedup).
- [`ckks/`](ckks/) — 60 constant-stride CKKS SIMD FHE networks minimizing `EvalSign` depth and Galois rotations (`N=8..256`, complete `N=8` suite, Odd/Even Decimated `Median(16..256)` beating Bitonic on both `D` and `R` + `-2D` sub-Bitonic, `PG(2,q)` Singer Difference-Set 1-rotation/layer halvers, `Sort(32/64/128)`, `TopK`/`SortedTopK`, and `Trimmed4/8(32)`), plus the standalone next-wave CKKS polynomial engine in [`scripts/ckks_nextwave.py`](../scripts/ckks_nextwave.py) (1-`EvalSign` `Sort3`, 1-ct $m$-ary quantile search up to `13.8×`, and 1-ct `Sort(256)` at `D=99` / `TopK(1024,16)` at `D=80`).
- [`dpx/`](dpx/) — 93 formally verified Hopper/Blackwell (`sm_90+`) 3-input DPX networks: sorting `Sort_3..32` contiguous + `Sort_48/64/81/128/256` (`2^256` UNSAT proven!) via exact-depth Antipodal Mod-3 2-Way Merge (`0.3155 (log_2 N)^2`, 2.52× better than Parker–Parberry / Kozachinskiy 2023), MacMahon `[3]×[3]×[2]`, and Mod-3 3-Way Merge; $AG(3,3)$/MacMahon exact `Median_9..27` (`Median_15 D=5`, `Median_19 D=6`, `Median_25/27 D=7`); Synchronized 3-ary Tournament `SortedTop2`/`SortedTop3` (`N=9..81`, incl. GPU warp `16/32/64`); Antipodal `TopKMerge` (`4x4..32x32`); `Merge_2x2..32x32`; `Merge3`; and Hollow-Triangle-Free `ByzTrim3` (`N=24, 48, 96`, `2^96` UNSAT).
- [`warp/`](warp/) — 183 Pure-XOR (`__shfl_xor_sync`) GPU warp networks for `cuVS CAGRA`/`FAISS`, `NSA`/`EAGLE-3`, and `DeepSeek-V3`/`Qwen3` MoE (up to `15.77×` vs CUB on live H200).
- [`stream/`](stream/) — 32 stateful streaming Top-K (`K=4` and `K=8` loop invariants) and half-mirror multi-way Top-K merge networks (`2x4`..`4x16`, `4x8` in 5 shfl / `8x4` in 7 shfl / `4x16` in 6 shfl; **`3.3×–8.3×` live H100 speedup** in multi-warp GPU `TOP_K`).
- [`tier/`](tier/) — 19 two-tier shuffle-minimal CPU SIMD (`1x8`, `2x4`, `2x8`, and exact-optimal AVX-512 `2x16 -> Top-16` 3-cross-lane zero-blend Cayley filter; **`2.02×` live AVX2 speedup** vs. Bitonic) and multi-item GPU warp (`4x2`, `8x2` Sort / Top-K / Sorted Top-K) networks.
