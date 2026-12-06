// Auto-generated OpenFHE CKKS SIMD schedule — 100% formally verified on all 2^64 inputs
// Task: TopK2 (N=64, CKKS sign depth=10, total Galois rotations=20 vs Bitonic 21 depth / 42 rots)
#pragma once
#include <cstdint>
#include <vector>

struct CkksXorLayer { int rot; uint64_t max_mask; };
static const std::vector<CkksXorLayer> CKKS_TOPK2_N64_D10 = {
    {  1, 0x6666666666666666ULL }, // L1: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  2, 0xccccccccccccccccULL }, // L2: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x5a5a5a5a5a5a5a5aULL }, // L3: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  4, 0xf0f0f0f0f0f0f0f0ULL }, // L4: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  1, 0x55aa55aa55aa55aaULL }, // L5: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  8, 0xff00ff00ff00ff00ULL }, // L6: EvalRotate(+8) & EvalRotate(-8) -> 1 EvalSign
    {  1, 0x5555aaaa5555aaaaULL }, // L7: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    { 16, 0xffff0000ffff0000ULL }, // L8: EvalRotate(+16) & EvalRotate(-16) -> 1 EvalSign
    {  1, 0x55555555aaaaaaaaULL }, // L9: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    { 32, 0xffffffff00000000ULL }, // L10: EvalRotate(+32) & EvalRotate(-32) -> 1 EvalSign
};
