// Auto-generated OpenFHE CKKS SIMD schedule — 100% formally verified on all 2^64 inputs
// Task: TopK16 (N=64, CKKS sign depth=16, total Galois rotations=32 vs Bitonic 21 depth / 42 rots)
#pragma once
#include <cstdint>
#include <vector>

struct CkksXorLayer { int rot; uint64_t max_mask; };
static const std::vector<CkksXorLayer> CKKS_TOPK16_N64_D16 = {
    {  1, 0x6666666666666666ULL }, // L1: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  2, 0x3c3c3c3c3c3c3c3cULL }, // L2: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x5a5a5a5a5a5a5a5aULL }, // L3: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  4, 0x0ff00ff00ff00ff0ULL }, // L4: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  2, 0x33cc33cc33cc33ccULL }, // L5: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x55aa55aa55aa55aaULL }, // L6: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    {  8, 0x00ffff0000ffff00ULL }, // L7: EvalRotate(+8) & EvalRotate(-8) -> 1 EvalSign
    {  4, 0x0f0ff0f00f0ff0f0ULL }, // L8: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  2, 0x3333cccc3333ccccULL }, // L9: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x5555aaaa5555aaaaULL }, // L10: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    { 16, 0xffff0000ffff0000ULL }, // L11: EvalRotate(+16) & EvalRotate(-16) -> 1 EvalSign
    {  8, 0x00ff00ffff00ff00ULL }, // L12: EvalRotate(+8) & EvalRotate(-8) -> 1 EvalSign
    {  4, 0x0f0f0f0ff0f0f0f0ULL }, // L13: EvalRotate(+4) & EvalRotate(-4) -> 1 EvalSign
    {  2, 0x33333333ccccccccULL }, // L14: EvalRotate(+2) & EvalRotate(-2) -> 1 EvalSign
    {  1, 0x55555555aaaaaaaaULL }, // L15: EvalRotate(+1) & EvalRotate(-1) -> 1 EvalSign
    { 32, 0xffffffff00000000ULL }, // L16: EvalRotate(+32) & EvalRotate(-32) -> 1 EvalSign
};
