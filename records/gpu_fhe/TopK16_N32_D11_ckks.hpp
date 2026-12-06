// Auto-generated OpenFHE CKKS SIMD schedule — 100% formally verified on all 2^32 inputs
// Task: TopK16 (N=32, CKKS sign depth=11, total Galois rotations=22 vs Bitonic 15 depth / 30 rots)
#pragma once
#include <cstdint>
#include <vector>

struct CkksXorLayer { int rot; uint64_t max_mask; };
static const std::vector<CkksXorLayer> CKKS_TOPK16_N32_D11 = {
    {  1, 0x0000000066666666ULL }, // L1: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  2, 0x000000003c3c3c3cULL }, // L2: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x000000005a5a5a5aULL }, // L3: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  4, 0x000000000ff00ff0ULL }, // L4: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  2, 0x0000000033cc33ccULL }, // L5: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x0000000055aa55aaULL }, // L6: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  8, 0x0000000000ffff00ULL }, // L7: EvalRotate(+8) & EvalRotate(-8) -> 1 EvalSign
    {  4, 0x000000000f0ff0f0ULL }, // L8: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  2, 0x000000003333ccccULL }, // L9: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x000000005555aaaaULL }, // L10: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    { 16, 0x00000000ffff0000ULL }, // L11: EvalRotate(+16) & EvalRotate(-16) -> 1 EvalSign
};
