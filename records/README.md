# Verified Comparator Network Records

Every network in `records/` is formally verified across all `2^N` binary inputs (exact `ClusterGroup64` enumeration, exhaustive `2^N` 0-1 evaluation, or CaDiCaL Tseitin UNSAT proof).

## Classical (Unconstrained 2-Input CEs)
- [`world_records/`](world_records/) — Record-setting sorting (`N=58..61`) and median (`N=29..64`) networks.
- [`optimal_sort/`](optimal_sort/) — 23 optimal small-`N` sorting networks (`Sort_3..16` contiguous + `N=32, 52, 64`).
- [`baselines/`](baselines/) — Small-`N` median and sorting baselines (`N=14..22`).

## Hardware- & Protocol-Constrained
- [`oblivious/`](oblivious/) — 42 Half-CE TFHE & MPC selection, ranked Top-K, halver, and trimmed-mean networks (`N=12..64`, up to `3.58×` live encrypted `TFHE-rs` speedup).
- [`ckks/`](ckks/) — 42 constant-stride CKKS SIMD FHE networks minimizing `EvalSign` depth and Galois rotations (`N=8..256`, complete `N=8` suite, sub-Bitonic `Sort(32/64/128)` and `Trimmed4/8(32) D=11 R=22`).
- [`dpx/`](dpx/) — 21 exhaustively `2^N`-verified Hopper/Blackwell (`sm_90+`) 3-input DPX sorting (`Sort_3..16` 100% contiguous) and merging (`Merge_2x2..8x8` 100% contiguous) networks.
- [`warp/`](warp/) — 183 Pure-XOR (`__shfl_xor_sync`) GPU warp networks for `cuVS CAGRA`/`FAISS`, `NSA`/`EAGLE-3`, and `DeepSeek-V3`/`Qwen3` MoE (up to `15.77×` vs CUB on live H200).
- [`stream/`](stream/) — 32 stateful streaming Top-K (`K=4` and `K=8` loop invariants) and half-mirror multi-way Top-K merge networks (`2x4`..`4x16`, `4x8` in 5 shfl / `8x4` in 7 shfl / `4x16` in 6 shfl; **`3.3×–8.3×` live H100 speedup** in multi-warp GPU `TOP_K`).
- [`tier/`](tier/) — 17 two-tier shuffle-minimal CPU SIMD (`1x8`, `2x4`, `2x8` Sort / Top-K / Sorted Top-K; **`2.02×` live AVX2 speedup** vs. Bitonic) and multi-item GPU warp (`4x2`, `8x2` Sort / Top-K / Sorted Top-K) networks.
