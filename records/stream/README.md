# Verified Stateful Streaming Top-K & Multi-Way Top-K Merge Networks (`stream-forge`)

All networks below are exhaustively verified over 100% of their precondition 0-1 state space (`(BLK+1)^M · 2^B` for streaming invariants, `(K+1)^M` for `M`-way merges).

## 1. Weaker Loop-Invariant Streaming Top-K (`K sorted` vs. `2 sorted halves`)

Relaxing the streaming Top-K loop invariant from a single sorted buffer (`stream:4+4`) to two sorted halves (`stream:2x2+4`, still a 100%-exact zero-recall-loss closed loop invariant) strictly reduces hardware cost:

| File | Task | Backend | Depth `D` | Optimal? | Cost / Schedule | Live H100 (`sm_90`) |
|---|---|---|---:|---|---|---|
| `stream_4p4_xor_d6.json` | `4 sorted + 4 -> 4 sorted` | Pure-XOR | 6 | `D=4` UNSAT | `masks=[7,2,5,3,7,1]` | — |
| `stream_2x2p4_xor_d5.json` | `2x2 halves + 4 -> 2x2 halves` | Pure-XOR | **5** | **Exact (`D=4` UNSAT)** | `masks=[4,3,5,4,6]` | — |
| `stream_4p4_dpx_d3.json` | `4 sorted + 4 -> 4 sorted` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `6 Sort3 + 2 Sort2` (21 live insns) | `0.0371 ms` (64 hops) |
| `stream_2x2p4_dpx_d3.json` | `2x2 halves + 4 -> 2x2 halves` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `5 Sort3 + 2 Sort2` (**19 live insns**) | **`0.0339 ms` (+9.4% vs `4+4` DPX)** |
| `stream_4p4_ce_d5.json` | `4 sorted + 4 -> 4 sorted` | Classical 2-in | **5** | **Exact (`D=4` UNSAT)** | 16 CEs | — |
| `stream_2x2p4_ce_d5.json` | `2x2 halves + 4 -> 2x2 halves` | Classical 2-in | **5** | **Exact (`D=4` UNSAT)** | 16 CEs | — |

## 2. Multi-Way Top-K Merge (`M` sorted runs of `K` -> global `Top-K`)

| File | Task | Backend | Depth `D` | Optimal? | Schedule / Gates | Live H100 (`sm_90`) |
|---|---|---|---:|---|---|---|
| `mmerge_4x8_u_xor_d6.json` | `4x8 -> Top-8` (32-lane warp) | Pure-XOR | **6** | `D=3..5` no-hit | `masks=[31,4,2,3,15,2]` (6,561 states) | **`1.77x` vs Bitonic 9-shfl (`0.0648` vs `0.1146 ms`)** |
| `mmerge_4x4_u_xor_d4.json` | `4x4 -> Top-4` | Pure-XOR | **4** | **Exact (`D=3` UNSAT, matches classical!)** | `masks=[15,2,4,7]` (625 states) | — |
| `mmerge_4x4_xor_d6.json` | `4x4 -> Sorted Top-4` | Pure-XOR | **6** | **Exact (`D=5` UNSAT)** | `masks=[15,2,1,4,7,1]` (625 states) | — |
| `mmerge_4x4_u_ce_d4.json` | `4x4 -> Top-4` | Classical 2-in | **4** | **Exact (`D=3` UNSAT)** | 29 CEs | — |
| `mmerge_4x4_u_dpx_d3.json` | `4x4 -> Top-4` | SM90 DPX | **3** | **Exact (`D=2` UNSAT)** | `13 Sort3 + 2 Sort2` (33 live insns) | `0.0321 ms` vs `0.0253 ms` 2-in (`IMNMX` 2× issue rate) |
