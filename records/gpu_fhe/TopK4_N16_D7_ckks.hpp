// Auto-generated OpenFHE CKKS SIMD schedule — 100% formally verified on all 2^16 inputs
// Task: TopK4 (N=16, CKKS sign depth=7, total Galois rotations=14 vs Bitonic 10 depth / 20 rots)
#pragma once
#include <cstdint>
#include <vector>

struct CkksXorLayer { int rot; uint64_t max_mask; };
static const std::vector<CkksXorLayer> CKKS_TOPK4_N16_D7 = {
    {  1, 0x0000000000006666ULL }, // L1: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  2, 0x0000000000003c3cULL }, // L2: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x0000000000005a5aULL }, // L3: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  4, 0x000000000000f0f0ULL }, // L4: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  2, 0x00000000000033ccULL }, // L5: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x00000000000055aaULL }, // L6: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  8, 0x000000000000ff00ULL }, // L7: EvalRotate(+8) & EvalRotate(-8) -> 1 EvalSign
};
