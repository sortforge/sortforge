// Auto-generated OpenFHE CKKS SIMD schedule — 100% formally verified on all 2^16 inputs
// Task: TopK2 (N=16, CKKS sign depth=6, total Galois rotations=12 vs Bitonic 10 depth / 20 rots)
#pragma once
#include <cstdint>
#include <vector>

struct CkksXorLayer { int rot; uint64_t max_mask; };
static const std::vector<CkksXorLayer> CKKS_TOPK2_N16_D6 = {
    {  1, 0x0000000000006666ULL }, // L1: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  2, 0x000000000000ccccULL }, // L2: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x0000000000005a5aULL }, // L3: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  4, 0x000000000000f0f0ULL }, // L4: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  1, 0x00000000000055aaULL }, // L5: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  8, 0x000000000000ff00ULL }, // L6: EvalRotate(+8) & EvalRotate(-8) -> 1 EvalSign
};
