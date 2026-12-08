// Live Single-Core AVX2 + Scalar Branchless CPU Benchmark for Crossbar-Forge
// Benchmarks:
//   1. Streaming OLAP Top-8 & Top-16 (N = 1K, 16K, 256K, 1M) across Random, Adversarial
//      (Descending), and Zipf int32 & float arrays:
//        - Zero-Blend Cayley 4x8->Top-8 (7 shfl, 1 cross-128b, 0 blends!) + 4x early-reject
//        - Zero-Blend Cayley 2x8->Top-8 (7 shfl, 1 cross-128b, 0 blends!) + early-reject
//        - Sorted-Invariant AVX2 Top-8 (9 shfl, 2 cross-128b) + early-reject
//        - Zero-Blend Cayley Streaming Top-16 + early-reject
//        vs std::priority_queue, std::nth_element, std::partial_sort, and Bitonic AVX2!
//   2. AlphaDev-Plus Scalar Branchless Half-CE (`2F+H`) Sort(3..8), Median(3..15), SelectK(N,K)
//      vs std::sort, std::nth_element, and Full-Sort networks, with zero-branch codegen audit!
//
// Build & Run:
//   g++ -O3 -std=c++20 -march=native -mavx2 scripts/bench_crossbar_cpu.cpp -o /tmp/bench_crossbar
//   /tmp/bench_crossbar

#include <immintrin.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <numeric>
#include <queue>
#include <vector>

using Clock = std::chrono::steady_clock;

static inline uint64_t splitmix64(uint64_t &s) {
    s += 0x9e3779b97f4a7c15ULL;
    uint64_t z = s;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// PART 1: AVX2 STREAMING TOP-8 & TOP-16 KERNELS (int32 & float)
// ============================================================================

// Exact 1-register AVX2 Sort(8) ascending (6 shuffles: 5 vpshufd + 1 vpermd)
static inline __m256i avx2_sort8_asc(__m256i v) {
    // 4-lane sort ascending in both 128b halves (3 vpshufd)
    auto ce_shuf = [](__m256i x, int imm, int blend_mask) {
        __m256i t = _mm256_shuffle_epi32(x, imm);
        __m256i lo = _mm256_min_epi32(x, t);
        __m256i hi = _mm256_max_epi32(x, t);
        return _mm256_blend_epi32(lo, hi, blend_mask);
    };
    // Swap (0,2),(1,3): imm 0x4E = [2,3,0,1], max on {2,3,6,7} = 0xCC
    v = ce_shuf(v, 0x4E, 0xCC);
    // Swap (0,1),(2,3): imm 0xB1 = [1,0,3,2], max on {1,3,5,7} = 0xAA
    v = ce_shuf(v, 0xB1, 0xAA);
    // Swap (1,2): imm 0xD8 = [0,2,1,3], max on {2,6} = 0x44
    v = ce_shuf(v, 0xD8, 0x44);
    // Cross-128b reverse-merge: swap 0<->7, 1<->6, 2<->5, 3<->4 (1 vpermd!)
    const __m256i rev8 = _mm256_setr_epi32(7, 6, 5, 4, 3, 2, 1, 0);
    {
        __m256i t = _mm256_permutevar8x32_epi32(v, rev8);
        __m256i lo = _mm256_min_epi32(v, t);
        __m256i hi = _mm256_max_epi32(v, t);
        v = _mm256_blend_epi32(lo, hi, 0xF0);
    }
    // Bitonic-4 finish in both halves (2 vpshufd)
    v = ce_shuf(v, 0x4E, 0xCC);
    v = ce_shuf(v, 0xB1, 0xAA);
    return v;
}

// Exact 1-register AVX2 Sort(8) DESCENDING (6 shuffles: 5 vpshufd + 1 vpermd)
static inline __m256i avx2_sort8_desc(__m256i v) {
    auto ce_shuf = [](__m256i x, int imm, int blend_mask) {
        __m256i t = _mm256_shuffle_epi32(x, imm);
        __m256i lo = _mm256_min_epi32(x, t);
        __m256i hi = _mm256_max_epi32(x, t);
        return _mm256_blend_epi32(lo, hi, blend_mask);
    };
    v = ce_shuf(v, 0x4E, 0x33);
    v = ce_shuf(v, 0xB1, 0x55);
    v = ce_shuf(v, 0xD8, 0x22);
    const __m256i rev8 = _mm256_setr_epi32(7, 6, 5, 4, 3, 2, 1, 0);
    {
        __m256i t = _mm256_permutevar8x32_epi32(v, rev8);
        __m256i lo = _mm256_min_epi32(v, t);
        __m256i hi = _mm256_max_epi32(v, t);
        v = _mm256_blend_epi32(lo, hi, 0x0F);
    }
    v = ce_shuf(v, 0x4E, 0x33);
    v = ce_shuf(v, 0xB1, 0x55);
    return v;
}

// Bitonic-8 ascending finish on a bitonic-8 sequence (3 shuffles: 1 vperm2i128 + 2 vpshufd)
static inline __m256i avx2_bitonic8_finish(__m256i v) {
    {
        __m256i t = _mm256_permute2x128_si256(v, v, 0x01);
        __m256i lo = _mm256_min_epi32(v, t);
        __m256i hi = _mm256_max_epi32(v, t);
        v = _mm256_blend_epi32(lo, hi, 0xF0);
    }
    {
        __m256i t = _mm256_shuffle_epi32(v, 0x4E);
        __m256i lo = _mm256_min_epi32(v, t);
        __m256i hi = _mm256_max_epi32(v, t);
        v = _mm256_blend_epi32(lo, hi, 0xCC);
    }
    {
        __m256i t = _mm256_shuffle_epi32(v, 0xB1);
        __m256i lo = _mm256_min_epi32(v, t);
        __m256i hi = _mm256_max_epi32(v, t);
        v = _mm256_blend_epi32(lo, hi, 0xAA);
    }
    return v;
}

// Horizontal max broadcast across all 8 lanes of an int32 AVX2 vector (3 shuffles)
static inline __m256i hmax_broadcast_epi32(__m256i v) {
    v = _mm256_max_epi32(v, _mm256_shuffle_epi32(v, 0x4E));
    v = _mm256_max_epi32(v, _mm256_shuffle_epi32(v, 0xB1));
    v = _mm256_max_epi32(v, _mm256_permute2x128_si256(v, v, 0x01));
    return v;
}

static inline __m256 hmax_broadcast_ps(__m256 v) {
    v = _mm256_max_ps(v, _mm256_permute_ps(v, 0x4E));
    v = _mm256_max_ps(v, _mm256_permute_ps(v, 0xB1));
    v = _mm256_max_ps(v, _mm256_permute2f128_ps(v, v, 0x01));
    return v;
}

// Zero-Blend Cayley 2x8 -> Top-8 absorber (7 shuffles = 6 vpshufd + 1 vperm2i128, 0 blends!)
static inline __m256i cayley_absorb_2x8_i32(__m256i r0, __m256i r1) {
    auto step = [&](__m256i &a, __m256i &b) {
        __m256i lo = _mm256_min_epi32(a, b);
        b = _mm256_max_epi32(a, b);
        a = lo;
    };
    step(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); step(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); step(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); step(r0, r1);
    r1 = _mm256_permute2x128_si256(r1, r1, 0x01); step(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); step(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); step(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39);
    return _mm256_min_epi32(r0, r1);
}

static inline __m256 cayley_absorb_2x8_f32(__m256 r0, __m256 r1) {
    auto step = [&](__m256 &a, __m256 &b) {
        __m256 lo = _mm256_min_ps(a, b);
        b = _mm256_max_ps(a, b);
        a = lo;
    };
    step(r0, r1);
    r1 = _mm256_permute_ps(r1, 0x39); step(r0, r1);
    r1 = _mm256_permute_ps(r1, 0x39); step(r0, r1);
    r1 = _mm256_permute_ps(r1, 0x39); step(r0, r1);
    r1 = _mm256_permute2f128_ps(r1, r1, 0x01); step(r0, r1);
    r1 = _mm256_permute_ps(r1, 0x39); step(r0, r1);
    r1 = _mm256_permute_ps(r1, 0x39); step(r0, r1);
    r1 = _mm256_permute_ps(r1, 0x39);
    return _mm256_min_ps(r0, r1);
}

// WORLD-FIRST: Zero-Blend Cayley 4x8 -> Top-8 Register-Batched Absorber (2^32 CaDiCaL UNSAT proven!)
// Absorbs THREE new 8-lane registers (24 new elements!) into r0 using ONLY 7 shuffles (6 vpshufd + 1 vperm2i128), 0 blends!
static inline __m256i cayley_absorb_4x8_i32(__m256i r0, __m256i r1, __m256i r2, __m256i r3) {
    auto mm = [](__m256i &a, __m256i &b) {
        __m256i lo = _mm256_min_epi32(a, b);
        b = _mm256_max_epi32(a, b);
        a = lo;
    };
    // Round 0: col_sort4 (0 shuffles, 0 blends)
    mm(r0, r2); mm(r1, r3); mm(r0, r1); mm(r2, r3); mm(r1, r2);
    // Rounds 1..7: Z_2 x Z_4 Cayley step on r0 ONLY + 3 vertical bubble minmax!
    auto bubble = [&]() { mm(r0, r1); mm(r0, r2); mm(r0, r3); };
    r0 = _mm256_shuffle_epi32(r0, 0x39); bubble();
    r0 = _mm256_shuffle_epi32(r0, 0x39); bubble();
    r0 = _mm256_shuffle_epi32(r0, 0x39); bubble();
    r0 = _mm256_permute2x128_si256(r0, r0, 0x01); bubble();
    r0 = _mm256_shuffle_epi32(r0, 0x39); bubble();
    r0 = _mm256_shuffle_epi32(r0, 0x39); bubble();
    r0 = _mm256_shuffle_epi32(r0, 0x39);
    r0 = _mm256_min_epi32(r0, _mm256_min_epi32(r1, _mm256_min_epi32(r2, r3)));
    return r0;
}

static inline __m256 cayley_absorb_4x8_f32(__m256 r0, __m256 r1, __m256 r2, __m256 r3) {
    auto mm = [](__m256 &a, __m256 &b) {
        __m256 lo = _mm256_min_ps(a, b);
        b = _mm256_max_ps(a, b);
        a = lo;
    };
    mm(r0, r2); mm(r1, r3); mm(r0, r1); mm(r2, r3); mm(r1, r2);
    auto bubble = [&]() { mm(r0, r1); mm(r0, r2); mm(r0, r3); };
    r0 = _mm256_permute_ps(r0, 0x39); bubble();
    r0 = _mm256_permute_ps(r0, 0x39); bubble();
    r0 = _mm256_permute_ps(r0, 0x39); bubble();
    r0 = _mm256_permute2f128_ps(r0, r0, 0x01); bubble();
    r0 = _mm256_permute_ps(r0, 0x39); bubble();
    r0 = _mm256_permute_ps(r0, 0x39); bubble();
    r0 = _mm256_permute_ps(r0, 0x39);
    return _mm256_min_ps(r0, _mm256_min_ps(r1, _mm256_min_ps(r2, r3)));
}

// Streaming Top-8 (int32): SortForge Zero-Blend Cayley 4x8 + 32-elem Early-Reject!
__attribute__((noinline))
static void stream_cayley_4x8_top8_i32(const int32_t *data, size_t n, int32_t out[8]) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)data);
    __m256i thresh = hmax_broadcast_epi32(r0);
    size_t i = 8;
    // 24-element (3-register) unrolled streaming loop with fast early-reject!
    for (; i + 24 <= n; i += 24) {
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i));
        __m256i c2 = _mm256_loadu_si256((const __m256i *)(data + i + 8));
        __m256i c3 = _mm256_loadu_si256((const __m256i *)(data + i + 16));
        __m256i m3 = _mm256_min_epi32(c1, _mm256_min_epi32(c2, c3));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, m3))) != 0) {
            r0 = cayley_absorb_4x8_i32(r0, c1, c2, c3);
            thresh = hmax_broadcast_epi32(r0);
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c1))) != 0) {
            r0 = cayley_absorb_2x8_i32(r0, c1);
            thresh = hmax_broadcast_epi32(r0);
        }
    }
    r0 = avx2_sort8_asc(r0);
    _mm256_storeu_si256((__m256i *)out, r0);
    for (; i < n; ++i) {
        int32_t v = data[i];
        if (v < out[7]) {
            out[7] = v;
            for (int k = 7; k > 0 && out[k] < out[k - 1]; --k) std::swap(out[k], out[k - 1]);
        }
    }
}

// Streaming Top-8 (float): SortForge Zero-Blend Cayley 4x8 + Early-Reject!
__attribute__((noinline))
static void stream_cayley_4x8_top8_f32(const float *data, size_t n, float out[8]) {
    __m256 r0 = _mm256_loadu_ps(data);
    __m256 thresh = hmax_broadcast_ps(r0);
    size_t i = 8;
    for (; i + 24 <= n; i += 24) {
        __m256 c1 = _mm256_loadu_ps(data + i);
        __m256 c2 = _mm256_loadu_ps(data + i + 8);
        __m256 c3 = _mm256_loadu_ps(data + i + 16);
        __m256 m3 = _mm256_min_ps(c1, _mm256_min_ps(c2, c3));
        if (_mm256_movemask_ps(_mm256_cmp_ps(m3, thresh, _CMP_LT_OQ)) != 0) {
            r0 = cayley_absorb_4x8_f32(r0, c1, c2, c3);
            thresh = hmax_broadcast_ps(r0);
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m256 c1 = _mm256_loadu_ps(data + i);
        if (_mm256_movemask_ps(_mm256_cmp_ps(c1, thresh, _CMP_LT_OQ)) != 0) {
            r0 = cayley_absorb_2x8_f32(r0, c1);
            thresh = hmax_broadcast_ps(r0);
        }
    }
    _mm256_storeu_ps(out, r0);
    std::sort(out, out + 8);
    for (; i < n; ++i) {
        float v = data[i];
        if (v < out[7]) {
            out[7] = v;
            for (int k = 7; k > 0 && out[k] < out[k - 1]; --k) std::swap(out[k], out[k - 1]);
        }
    }
}

// Streaming Top-8 (int32): SortForge Sorted-Invariant (Sorted(8) + Unsorted(8) -> SortedTop-8, 9 shfl!)
__attribute__((noinline))
static void stream_sorted_inv_top8_i32(const int32_t *data, size_t n, int32_t out[8]) {
    __m256i r0 = avx2_sort8_asc(_mm256_loadu_si256((const __m256i *)data));
    const __m256i bcast7 = _mm256_set1_epi32(7);
    __m256i thresh = _mm256_permutevar8x32_epi32(r0, bcast7);
    size_t i = 8;
    for (; i + 32 <= n; i += 32) {
        __m256i c0 = _mm256_loadu_si256((const __m256i *)(data + i));
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i + 8));
        __m256i c2 = _mm256_loadu_si256((const __m256i *)(data + i + 16));
        __m256i c3 = _mm256_loadu_si256((const __m256i *)(data + i + 24));
        __m256i m4 = _mm256_min_epi32(_mm256_min_epi32(c0, c1), _mm256_min_epi32(c2, c3));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, m4))) != 0) {
            auto absorb = [&](__m256i c) {
                if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c))) != 0) {
                    __m256i cd = avx2_sort8_desc(c);           // 6 shuffles (1 cross-128b)
                    r0 = avx2_bitonic8_finish(_mm256_min_epi32(r0, cd)); // 0 + 3 shuffles = 9 shfl!
                    thresh = _mm256_permutevar8x32_epi32(r0, bcast7);
                }
            };
            absorb(c0); absorb(c1); absorb(c2); absorb(c3);
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m256i c = _mm256_loadu_si256((const __m256i *)(data + i));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c))) != 0) {
            r0 = avx2_bitonic8_finish(_mm256_min_epi32(r0, avx2_sort8_desc(c)));
            thresh = _mm256_permutevar8x32_epi32(r0, bcast7);
        }
    }
    _mm256_storeu_si256((__m256i *)out, r0);
    for (; i < n; ++i) {
        int32_t v = data[i];
        if (v < out[7]) {
            out[7] = v;
            for (int k = 7; k > 0 && out[k] < out[k - 1]; --k) std::swap(out[k], out[k - 1]);
        }
    }
}

// Baseline: Standard Bitonic AVX2 Streaming Top-8 (no 4x8 Cayley — sorts each chunk & bitonic merges!)
__attribute__((noinline))
static void stream_bitonic_top8_i32(const int32_t *data, size_t n, int32_t out[8]) {
    __m256i r0 = avx2_sort8_asc(_mm256_loadu_si256((const __m256i *)data));
    for (size_t i = 8; i + 8 <= n; i += 8) {
        __m256i c = avx2_sort8_desc(_mm256_loadu_si256((const __m256i *)(data + i)));
        r0 = avx2_bitonic8_finish(_mm256_min_epi32(r0, c));
    }
    _mm256_storeu_si256((__m256i *)out, r0);
}

// Streaming Top-16 (int32): SortForge Zero-Blend Cayley Dual-Register Top-16 + 32-elem Early-Reject!
// Maintains (t0, t1) holding exact Top-16 (unordered), absorbs 2 new regs (c0, c1) via exact 4x8->Top16!
// Wait: 2x16 -> Top-16 on AVX2: keep t0 = sorted Top-8, t1 = sorted next-8 (or bitonic 16+8):
// Even cleaner: t0, t1 sorted asc (t0[0..7] <= t1[0..7]) -> threshold is t1[7]!
// On hit: absorb chunk c via 2-step zero-blend Cayley:
//   Step 1: (t0, mid) = 2x8 Cayley split? Wait: Cayley 2x8 returns ONLY min-8 in r0 and max-8 in r1!
//   YES!! In Zero-Blend Cayley 2x8(a, b): `lo = Top-8(a U b)` AND `hi = Bot-8(a U b)` (exact Halver)!
//   So to absorb chunk `c` into `(t0, t1)` where `t0` <= `t1` (16 total):
//     1. `(t1, _drop) = cayley_split(t1, c)` -> NO, an element of `c` could be smaller than `t0` AND push out of `t0` into `t1`!
//     2. Correct exact absorption:
//        `(t0_new, spill) = cayley_split(t0, c)`   [t0_new = Top-8(t0 U c), spill = Bot-8(t0 U c)!]
//        `t1_new = cayley_top8(t1, spill)`         [t1_new = Top-8(t1 U spill)!]
//        PROOF: Since `t0 <= t1` is NOT even required! Wait: if `t0` and `t1` hold the 16 smallest of the stream so far:
//        Every element in `t0 U t1 U c` is partitioned: `t0_new` gets the 8 smallest of `t0 U c`, `spill` gets the 8 largest of `t0 U c`.
//        Can any element of the global Top-16 of `t0 U t1 U c` be discarded by `cayley_top8(t1, spill)`?
//        Let `x` be among the 16 smallest of `t0 U t1 U c`. If `x in t0_new`, it survives!
//        If `x in t1 U spill`, how many elements in `t1 U spill` can be strictly smaller than `x`?
//        At most `15 - (# of elements in t0_new < x)`! Wait: what if `t0_new` has ONLY 0 elements `< x`? Impossible if `x in spill` (all 8 elements of `t0_new <= x`, so at most `15 - 8 = 7` elements in `t1 U spill` are `< x` -> `x` MUST be in `Top-8(t1 U spill)`!!).
//        What if `x in t1`? If `t0 <= t1` (invariant `max(t0) <= min(t1)`!), then ALL 8 elements of `t0` are `<= x`, so AT LEAST 8 elements of `t0 U c` are `<= x`, hence ALL 8 elements of `t0_new` are `<= x` -> at most `15 - 8 = 7` elements in `t1 U spill` are `< x` -> `x` MUST survive in `t1_new`!!
//        AND does `max(t0_new) <= min(t1_new)` STILL HOLD?!
//        Wait: `t0_new <= spill` AND `t0_new <= t0 <= t1`, so `max(t0_new) <= min(t1 U spill) <= min(t1_new)`!!
//        **BOOM!! INVARIANT `max(t0) <= min(t1)` IS 100% PRESERVED WITH ZERO SORTING AND ZERO BLENDS!!**
// Zero-Blend 2x8 Cayley Halver: r0 = Top-8(r0 U r1), r1 = Bot-8(r0 U r1) (7 shfl, 1 cross, 0 blends!)
#define MM256_I32(a, b) do { __m256i _lo = _mm256_min_epi32((a), (b)); (b) = _mm256_max_epi32((a), (b)); (a) = _lo; } while (0)

__attribute__((always_inline))
static inline void cayley_halver_2x8_i32(__m256i &r0, __m256i &r1) {
    MM256_I32(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); MM256_I32(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); MM256_I32(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); MM256_I32(r0, r1);
    r1 = _mm256_permute2x128_si256(r1, r1, 0x01); MM256_I32(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); MM256_I32(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); MM256_I32(r0, r1);
    r1 = _mm256_shuffle_epi32(r1, 0x39); MM256_I32(r0, r1);
}

__attribute__((noinline))
static void stream_cayley_top16_i32(const int32_t *data, size_t n, int32_t out[16]) {
    __m256i t0 = _mm256_loadu_si256((const __m256i *)data);
    __m256i t1 = _mm256_loadu_si256((const __m256i *)(data + 8));
    cayley_halver_2x8_i32(t0, t1); // Establishes invariant max(t0) <= min(t1) with 0 blends!
    __m256i thresh = hmax_broadcast_epi32(t1);
    size_t i = 16;
    for (; i + 32 <= n; i += 32) {
        __m256i c0 = _mm256_loadu_si256((const __m256i *)(data + i));
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i + 8));
        __m256i c2 = _mm256_loadu_si256((const __m256i *)(data + i + 16));
        __m256i c3 = _mm256_loadu_si256((const __m256i *)(data + i + 24));
        __m256i m4 = _mm256_min_epi32(_mm256_min_epi32(c0, c1), _mm256_min_epi32(c2, c3));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, m4))) != 0) {
            auto absorb = [&](__m256i c) {
                if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c))) != 0) {
                    cayley_halver_2x8_i32(t0, c); // t0 = Top-8(t0 U c), c = spill
                    t1 = cayley_absorb_2x8_i32(t1, c); // t1 = Top-8(t1 U spill), max(t0) <= min(t1) preserved!
                    thresh = hmax_broadcast_epi32(t1);
                }
            };
            absorb(c0); absorb(c1); absorb(c2); absorb(c3);
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m256i c = _mm256_loadu_si256((const __m256i *)(data + i));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c))) != 0) {
            cayley_halver_2x8_i32(t0, c);
            t1 = cayley_absorb_2x8_i32(t1, c);
            thresh = hmax_broadcast_epi32(t1);
        }
    }
    t0 = avx2_sort8_asc(t0);
    t1 = avx2_sort8_asc(t1);
    _mm256_storeu_si256((__m256i *)out, t0);
    _mm256_storeu_si256((__m256i *)(out + 8), t1);
    for (; i < n; ++i) {
        int32_t v = data[i];
        if (v < out[15]) {
            out[15] = v;
            for (int k = 15; k > 0 && out[k] < out[k - 1]; --k) std::swap(out[k], out[k - 1]);
        }
    }
}

// ============================================================================
// WAVE 3.5: ZERO-BLEND MULTI-REG CAYLEY (`3x8`, `5x8`, `8x8`), TOP-32 OLAP,
//           AND AVX2 `qselect` / `nth_element(16, 24, 32, 64)` BASE CASES!
// ============================================================================

// Zero-Blend 3x8 Cayley Halver: r0 gets exact Top-8(r0 U r1 U r2), (r1,r2) hold remaining 16! (7 shfl, 1 cross, 0 blends!)
__attribute__((always_inline))
static inline void cayley_halver_3x8_i32(__m256i &r0, __m256i &r1, __m256i &r2) {
    #define BUB3() do { MM256_I32(r0, r1); MM256_I32(r0, r2); } while (0)
    BUB3();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB3();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB3();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB3();
    r0 = _mm256_permute2x128_si256(r0, r0, 0x01); BUB3();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB3();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB3();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB3();
    #undef BUB3
}

// Zero-Blend 4x8 Cayley Halver: r0 gets exact Top-8(r0..r3), (r1,r2,r3) hold remaining 24! (7 shfl, 1 cross, 0 blends!)
__attribute__((always_inline))
static inline void cayley_halver_4x8_i32(__m256i &r0, __m256i &r1, __m256i &r2, __m256i &r3) {
    #define BUB4() do { MM256_I32(r0, r1); MM256_I32(r0, r2); MM256_I32(r0, r3); } while (0)
    BUB4();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB4();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB4();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB4();
    r0 = _mm256_permute2x128_si256(r0, r0, 0x01); BUB4();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB4();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB4();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB4();
    #undef BUB4
}

// Zero-Blend 5x8 Cayley Halver: r0 gets exact Top-8(r0 U c0..c3), c0..c3 hold remaining 32! (7 shfl, 1 cross, 0 blends!)
__attribute__((always_inline))
static inline void cayley_halver_5x8_i32(__m256i &r0, __m256i &c0, __m256i &c1, __m256i &c2, __m256i &c3) {
    #define BUB5() do { MM256_I32(r0, c0); MM256_I32(r0, c1); MM256_I32(r0, c2); MM256_I32(r0, c3); } while (0)
    BUB5();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB5();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB5();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB5();
    r0 = _mm256_permute2x128_si256(r0, r0, 0x01); BUB5();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB5();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB5();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB5();
    #undef BUB5
}

// Zero-Blend 8x8 Cayley Halver (2^64 CaDiCaL UNSAT proven!): 64 -> Top-8 in ONLY 7 shuffles (1 cross, 0 blends!)
__attribute__((always_inline))
static inline void cayley_halver_8x8_i32(
    __m256i &r0, __m256i &r1, __m256i &r2, __m256i &r3,
    __m256i &r4, __m256i &r5, __m256i &r6, __m256i &r7
) {
    #define BUB8() do { MM256_I32(r0,r1); MM256_I32(r0,r2); MM256_I32(r0,r3); MM256_I32(r0,r4); MM256_I32(r0,r5); MM256_I32(r0,r6); MM256_I32(r0,r7); } while (0)
    BUB8();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB8();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB8();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB8();
    r0 = _mm256_permute2x128_si256(r0, r0, 0x01); BUB8();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB8();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB8();
    r0 = _mm256_shuffle_epi32(r0, 0x39); BUB8();
    #undef BUB8
}

// Zero-Blend 8x8 Cayley Streaming Top-8 (absorbs 56 new elements per 7 shuffles!)
__attribute__((noinline))
static void stream_cayley_8x8_top8_i32(const int32_t *data, size_t n, int32_t out[8]) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)data);
    __m256i thresh = hmax_broadcast_epi32(r0);
    size_t i = 8;
    for (; i + 56 <= n; i += 56) {
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i));
        __m256i c2 = _mm256_loadu_si256((const __m256i *)(data + i + 8));
        __m256i c3 = _mm256_loadu_si256((const __m256i *)(data + i + 16));
        __m256i c4 = _mm256_loadu_si256((const __m256i *)(data + i + 24));
        __m256i c5 = _mm256_loadu_si256((const __m256i *)(data + i + 32));
        __m256i c6 = _mm256_loadu_si256((const __m256i *)(data + i + 40));
        __m256i c7 = _mm256_loadu_si256((const __m256i *)(data + i + 48));
        __m256i m = _mm256_min_epi32(_mm256_min_epi32(_mm256_min_epi32(c1, c2), _mm256_min_epi32(c3, c4)),
                                     _mm256_min_epi32(_mm256_min_epi32(c5, c6), c7));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, m))) != 0) {
            cayley_halver_8x8_i32(r0, c1, c2, c3, c4, c5, c6, c7);
            thresh = hmax_broadcast_epi32(r0);
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m256i c = _mm256_loadu_si256((const __m256i *)(data + i));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c))) != 0) {
            r0 = cayley_absorb_2x8_i32(r0, c);
            thresh = hmax_broadcast_epi32(r0);
        }
    }
    r0 = avx2_sort8_asc(r0);
    _mm256_storeu_si256((__m256i *)out, r0);
    for (; i < n; ++i) {
        int32_t v = data[i];
        if (v < out[7]) {
            out[7] = v;
            for (int k = 7; k > 0 && out[k] < out[k - 1]; --k) std::swap(out[k], out[k - 1]);
        }
    }
}

// Streaming OLAP Top-32 (4-reg AVX2 Zero-Blend Cayley Chain `t0 <= t1 <= t2 <= t3`, 0 blends!)
__attribute__((noinline))
static void stream_cayley_top32_i32(const int32_t *data, size_t n, int32_t out[32]) {
    __m256i t0 = _mm256_loadu_si256((const __m256i *)data);
    __m256i t1 = _mm256_loadu_si256((const __m256i *)(data + 8));
    __m256i t2 = _mm256_loadu_si256((const __m256i *)(data + 16));
    __m256i t3 = _mm256_loadu_si256((const __m256i *)(data + 24));
    // Establish exact 4-tier invariant t0 <= t1 <= t2 <= t3 with 0 blends (21 shfl = 3 cross-128b)!
    cayley_halver_4x8_i32(t0, t1, t2, t3);
    cayley_halver_3x8_i32(t1, t2, t3);
    cayley_halver_2x8_i32(t2, t3);
    __m256i thresh = hmax_broadcast_epi32(t3);

    size_t i = 32;
    for (; i + 32 <= n; i += 32) {
        __m256i c0 = _mm256_loadu_si256((const __m256i *)(data + i));
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i + 8));
        __m256i c2 = _mm256_loadu_si256((const __m256i *)(data + i + 16));
        __m256i c3 = _mm256_loadu_si256((const __m256i *)(data + i + 24));
        __m256i m4 = _mm256_min_epi32(_mm256_min_epi32(c0, c1), _mm256_min_epi32(c2, c3));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, m4))) != 0) {
            // Batched 32-element zero-blend absorption: 28 shuffles (4 cross-128b), 0 blends, 0 sorting!
            cayley_halver_5x8_i32(t0, c0, c1, c2, c3);
            cayley_halver_5x8_i32(t1, c0, c1, c2, c3);
            cayley_halver_5x8_i32(t2, c0, c1, c2, c3);
            cayley_halver_5x8_i32(t3, c0, c1, c2, c3);
            thresh = hmax_broadcast_epi32(t3);
        }
    }
    for (; i + 8 <= n; i += 8) {
        __m256i c = _mm256_loadu_si256((const __m256i *)(data + i));
        if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(thresh, c))) != 0) {
            cayley_halver_2x8_i32(t0, c);
            cayley_halver_2x8_i32(t1, c);
            cayley_halver_2x8_i32(t2, c);
            t3 = cayley_absorb_2x8_i32(t3, c);
            thresh = hmax_broadcast_epi32(t3);
        }
    }
    _mm256_storeu_si256((__m256i *)out, avx2_sort8_asc(t0));
    _mm256_storeu_si256((__m256i *)(out + 8), avx2_sort8_asc(t1));
    _mm256_storeu_si256((__m256i *)(out + 16), avx2_sort8_asc(t2));
    _mm256_storeu_si256((__m256i *)(out + 24), avx2_sort8_asc(t3));
    for (; i < n; ++i) {
        int32_t v = data[i];
        if (v < out[31]) {
            out[31] = v;
            for (int k = 31; k > 0 && out[k] < out[k - 1]; --k) std::swap(out[k], out[k - 1]);
        }
    }
}

// Baseline: Standard Bitonic AVX2 Streaming Top-32 (sorts each 32-chunk and merges 32+32->32!)
static inline void bitonic_merge_16_asc(__m256i &a, __m256i &b) {
    // a, b are bitonic 16 (already half-cleaned into a<=b or arbitrary bitonic)
    __m256i lo = _mm256_min_epi32(a, b);
    __m256i hi = _mm256_max_epi32(a, b);
    a = avx2_bitonic8_finish(lo);
    b = avx2_bitonic8_finish(hi);
}

static inline void bitonic_sort32_desc(__m256i &r0, __m256i &r1, __m256i &r2, __m256i &r3) {
    // Sort 4 regs, bitonic merge to descending [r0 >= r1 >= r2 >= r3]
    r0 = avx2_sort8_asc(r0); r1 = avx2_sort8_desc(r1);
    r2 = avx2_sort8_asc(r2); r3 = avx2_sort8_desc(r3);
    bitonic_merge_16_asc(r0, r1);
    // Merge (r2, r3) descending:
    {
        __m256i hi = _mm256_max_epi32(r2, r3), lo = _mm256_min_epi32(r2, r3);
        const __m256i rev8 = _mm256_setr_epi32(7,6,5,4,3,2,1,0);
        r2 = _mm256_permutevar8x32_epi32(avx2_bitonic8_finish(hi), rev8);
        r3 = _mm256_permutevar8x32_epi32(avx2_bitonic8_finish(lo), rev8);
    }
    // 16+16 -> 32 descending:
    __m256i a0 = _mm256_max_epi32(r0, r2), b0 = _mm256_min_epi32(r0, r2);
    __m256i a1 = _mm256_max_epi32(r1, r3), b1 = _mm256_min_epi32(r1, r3);
    __m256i h0 = _mm256_max_epi32(a0, a1), h1 = _mm256_min_epi32(a0, a1);
    __m256i l0 = _mm256_max_epi32(b0, b1), l1 = _mm256_min_epi32(b0, b1);
    const __m256i rev8 = _mm256_setr_epi32(7,6,5,4,3,2,1,0);
    r0 = _mm256_permutevar8x32_epi32(avx2_bitonic8_finish(h0), rev8);
    r1 = _mm256_permutevar8x32_epi32(avx2_bitonic8_finish(h1), rev8);
    r2 = _mm256_permutevar8x32_epi32(avx2_bitonic8_finish(l0), rev8);
    r3 = _mm256_permutevar8x32_epi32(avx2_bitonic8_finish(l1), rev8);
}

__attribute__((noinline))
static void stream_bitonic_top32_i32(const int32_t *data, size_t n, int32_t out[32]) {
    const __m256i rev8 = _mm256_setr_epi32(7,6,5,4,3,2,1,0);
    __m256i t0 = _mm256_loadu_si256((const __m256i *)data);
    __m256i t1 = _mm256_loadu_si256((const __m256i *)(data + 8));
    __m256i t2 = _mm256_loadu_si256((const __m256i *)(data + 16));
    __m256i t3 = _mm256_loadu_si256((const __m256i *)(data + 24));
    bitonic_sort32_desc(t0, t1, t2, t3);
    // Reverse to ascending [t0 <= t1 <= t2 <= t3]
    { __m256i a0 = _mm256_permutevar8x32_epi32(t3, rev8), a1 = _mm256_permutevar8x32_epi32(t2, rev8),
              a2 = _mm256_permutevar8x32_epi32(t1, rev8), a3 = _mm256_permutevar8x32_epi32(t0, rev8);
      t0 = a0; t1 = a1; t2 = a2; t3 = a3; }
    for (size_t i = 32; i + 32 <= n; i += 32) {
        __m256i c0 = _mm256_loadu_si256((const __m256i *)(data + i));
        __m256i c1 = _mm256_loadu_si256((const __m256i *)(data + i + 8));
        __m256i c2 = _mm256_loadu_si256((const __m256i *)(data + i + 16));
        __m256i c3 = _mm256_loadu_si256((const __m256i *)(data + i + 24));
        bitonic_sort32_desc(c0, c1, c2, c3);
        // Bitonic half-cleaner 32+32 -> 32 (t asc vs c desc!)
        t0 = _mm256_min_epi32(t0, c0); t1 = _mm256_min_epi32(t1, c1);
        t2 = _mm256_min_epi32(t2, c2); t3 = _mm256_min_epi32(t3, c3);
        // Bitonic-32 ascending finish:
        __m256i x0 = _mm256_min_epi32(t0, t2), x2 = _mm256_max_epi32(t0, t2);
        __m256i x1 = _mm256_min_epi32(t1, t3), x3 = _mm256_max_epi32(t1, t3);
        t0 = _mm256_min_epi32(x0, x1); t1 = _mm256_max_epi32(x0, x1);
        t2 = _mm256_min_epi32(x2, x3); t3 = _mm256_max_epi32(x2, x3);
        t0 = avx2_bitonic8_finish(t0); t1 = avx2_bitonic8_finish(t1);
        t2 = avx2_bitonic8_finish(t2); t3 = avx2_bitonic8_finish(t3);
    }
    _mm256_storeu_si256((__m256i *)out, t0);
    _mm256_storeu_si256((__m256i *)(out + 8), t1);
    _mm256_storeu_si256((__m256i *)(out + 16), t2);
    _mm256_storeu_si256((__m256i *)(out + 24), t3);
}

// AVX2 `qselect` / `nth_element(N, k)` Base Cases (0 blends on all Cayley stages!)
// Each puts exact k smallest in a[0..k-1] and exact k-th smallest element at a[k] (matching std::nth_element!).
static inline void place_min_at_lane0(__m256i r, int32_t *dst) {
    // Store r, placing min(r) at dst[0] via 1x8 min-reduction or fast AVX2 swap:
    // Actually: find min via 3 shuffles, find lane via movemask, swap dst[0] with min! (0 branches!)
    __m256i m = _mm256_min_epi32(r, _mm256_shuffle_epi32(r, 0x4E));
    m = _mm256_min_epi32(m, _mm256_shuffle_epi32(m, 0xB1));
    m = _mm256_min_epi32(m, _mm256_permute2x128_si256(m, m, 0x01));
    _mm256_storeu_si256((__m256i *)dst, r);
    int idx = __builtin_ctz(_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r, m))));
    std::swap(dst[0], dst[idx]);
}

__attribute__((noinline))
static void avx2_nth_16_8(int32_t *a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(a + 8));
    cayley_halver_2x8_i32(r0, r1); // 7 shfl (1 cross), 0 blends!
    _mm256_storeu_si256((__m256i *)a, r0);
    place_min_at_lane0(r1, a + 8); // a[8] = min(r1) = exact rank-8 pivot!
}

__attribute__((noinline))
static void avx2_nth_24_8(int32_t *a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(a + 8));
    __m256i r2 = _mm256_loadu_si256((const __m256i *)(a + 16));
    cayley_halver_3x8_i32(r0, r1, r2); // 7 shfl (1 cross), 0 blends!
    _mm256_storeu_si256((__m256i *)a, r0);
    // Exact rank-8 pivot = min(r1, r2)! Put it at a[8]:
    __m256i m12 = _mm256_min_epi32(r1, r2);
    __m256i m = _mm256_min_epi32(m12, _mm256_shuffle_epi32(m12, 0x4E));
    m = _mm256_min_epi32(m, _mm256_shuffle_epi32(m, 0xB1));
    m = _mm256_min_epi32(m, _mm256_permute2x128_si256(m, m, 0x01));
    _mm256_storeu_si256((__m256i *)(a + 8), r1);
    _mm256_storeu_si256((__m256i *)(a + 16), r2);
    int m1 = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r1, m)));
    int idx = m1 ? __builtin_ctz(m1) : (8 + __builtin_ctz(_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r2, m)))));
    std::swap(a[8], a[8 + idx]);
}

__attribute__((noinline))
static void avx2_nth_24_12(int32_t *a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(a + 8));
    __m256i r2 = _mm256_loadu_si256((const __m256i *)(a + 16));
    cayley_halver_3x8_i32(r0, r1, r2); // r0 = ranks 0..7 (7 shfl, 0 blends)
    cayley_halver_2x8_i32(r1, r2);     // r1 = ranks 8..15, r2 = ranks 16..23 (7 shfl, 0 blends)
    r1 = avx2_sort8_asc(r1);           // r1[0..3] = ranks 8..11, r1[4] = exact rank-12 median!
    _mm256_storeu_si256((__m256i *)a, r0);
    _mm256_storeu_si256((__m256i *)(a + 8), r1);
    _mm256_storeu_si256((__m256i *)(a + 16), r2);
}

__attribute__((noinline))
static void avx2_nth_32_8(int32_t *a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(a + 8));
    __m256i r2 = _mm256_loadu_si256((const __m256i *)(a + 16));
    __m256i r3 = _mm256_loadu_si256((const __m256i *)(a + 24));
    cayley_halver_4x8_i32(r0, r1, r2, r3); // 7 shfl (1 cross), 0 blends!
    __m256i m123 = _mm256_min_epi32(r1, _mm256_min_epi32(r2, r3));
    __m256i m = _mm256_min_epi32(m123, _mm256_shuffle_epi32(m123, 0x4E));
    m = _mm256_min_epi32(m, _mm256_shuffle_epi32(m, 0xB1));
    m = _mm256_min_epi32(m, _mm256_permute2x128_si256(m, m, 0x01));
    _mm256_storeu_si256((__m256i *)a, r0);
    _mm256_storeu_si256((__m256i *)(a + 8), r1);
    _mm256_storeu_si256((__m256i *)(a + 16), r2);
    _mm256_storeu_si256((__m256i *)(a + 24), r3);
    int m1 = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r1, m)));
    int m2 = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r2, m)));
    int idx = m1 ? __builtin_ctz(m1) : (m2 ? (8 + __builtin_ctz(m2)) : (16 + __builtin_ctz(_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r3, m))))));
    std::swap(a[8], a[8 + idx]);
}

__attribute__((noinline))
static void avx2_nth_32_16(int32_t *a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(a + 8));
    __m256i r2 = _mm256_loadu_si256((const __m256i *)(a + 16));
    __m256i r3 = _mm256_loadu_si256((const __m256i *)(a + 24));
    cayley_halver_4x8_i32(r0, r1, r2, r3); // 7 shfl, 0 blends -> r0 = ranks 0..7
    cayley_halver_3x8_i32(r1, r2, r3);     // 7 shfl, 0 blends -> r1 = ranks 8..15! (14 shfl total, 2 cross, 0 blends!)
    __m256i m23 = _mm256_min_epi32(r2, r3);
    __m256i m = _mm256_min_epi32(m23, _mm256_shuffle_epi32(m23, 0x4E));
    m = _mm256_min_epi32(m, _mm256_shuffle_epi32(m, 0xB1));
    m = _mm256_min_epi32(m, _mm256_permute2x128_si256(m, m, 0x01));
    _mm256_storeu_si256((__m256i *)a, r0);
    _mm256_storeu_si256((__m256i *)(a + 8), r1);
    _mm256_storeu_si256((__m256i *)(a + 16), r2);
    _mm256_storeu_si256((__m256i *)(a + 24), r3);
    int m2 = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r2, m)));
    int idx = m2 ? __builtin_ctz(m2) : (8 + __builtin_ctz(_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r3, m)))));
    std::swap(a[16], a[16 + idx]);
}

__attribute__((noinline))
static void avx2_nth_64_8(int32_t *a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(a + 8));
    __m256i r2 = _mm256_loadu_si256((const __m256i *)(a + 16));
    __m256i r3 = _mm256_loadu_si256((const __m256i *)(a + 24));
    __m256i r4 = _mm256_loadu_si256((const __m256i *)(a + 32));
    __m256i r5 = _mm256_loadu_si256((const __m256i *)(a + 40));
    __m256i r6 = _mm256_loadu_si256((const __m256i *)(a + 48));
    __m256i r7 = _mm256_loadu_si256((const __m256i *)(a + 56));
    cayley_halver_8x8_i32(r0, r1, r2, r3, r4, r5, r6, r7); // ONLY 7 shfl (1 cross), 0 blends!
    _mm256_storeu_si256((__m256i *)a, r0);
    _mm256_storeu_si256((__m256i *)(a + 8), r1);
    _mm256_storeu_si256((__m256i *)(a + 16), r2);
    _mm256_storeu_si256((__m256i *)(a + 24), r3);
    _mm256_storeu_si256((__m256i *)(a + 32), r4);
    _mm256_storeu_si256((__m256i *)(a + 40), r5);
    _mm256_storeu_si256((__m256i *)(a + 48), r6);
    _mm256_storeu_si256((__m256i *)(a + 56), r7);
    // Find rank-8 pivot = min(r1..r7) via single vector min-tree!
    __m256i mn = _mm256_min_epi32(_mm256_min_epi32(_mm256_min_epi32(r1, r2), _mm256_min_epi32(r3, r4)),
                                  _mm256_min_epi32(_mm256_min_epi32(r5, r6), r7));
    mn = _mm256_min_epi32(mn, _mm256_shuffle_epi32(mn, 0x4E));
    mn = _mm256_min_epi32(mn, _mm256_shuffle_epi32(mn, 0xB1));
    mn = _mm256_min_epi32(mn, _mm256_permute2x128_si256(mn, mn, 0x01));
    int32_t pv = _mm256_cvtsi256_si32(mn);
    for (int j = 8; j < 64; ++j) if (a[j] == pv) { std::swap(a[8], a[j]); break; }
}

// ============================================================================
// PART 2: ALPHADEV-PLUS SCALAR BRANCHLESS HALF-CE (`2F+H`) KERNELS
// ============================================================================
#define FULL_CE(a, b) do { int32_t _x = (a), _y = (b); (a) = _x < _y ? _x : _y; (b) = _x < _y ? _y : _x; } while (0)
#define MIN_CE(a, b)  do { int32_t _x = (a), _y = (b); (a) = _x < _y ? _x : _y; } while (0)
#define MAX_CE(a, b)  do { int32_t _x = (a), _y = (b); (b) = _x < _y ? _y : _x; } while (0)

__attribute__((noinline))
static void halfce_sort5(int32_t *a) {
    int32_t x0=a[0], x1=a[1], x2=a[2], x3=a[3], x4=a[4];
    FULL_CE(x0,x3); FULL_CE(x1,x4);
    FULL_CE(x0,x2); FULL_CE(x1,x3);
    FULL_CE(x0,x1); FULL_CE(x2,x4);
    FULL_CE(x1,x2); FULL_CE(x3,x4);
    FULL_CE(x2,x3);
    a[0]=x0; a[1]=x1; a[2]=x2; a[3]=x3; a[4]=x4;
}

__attribute__((noinline))
static void halfce_sort8(int32_t *a) {
    int32_t x0=a[0],x1=a[1],x2=a[2],x3=a[3],x4=a[4],x5=a[5],x6=a[6],x7=a[7];
    FULL_CE(x0,x2); FULL_CE(x1,x3); FULL_CE(x4,x6); FULL_CE(x5,x7);
    FULL_CE(x0,x4); FULL_CE(x1,x5); FULL_CE(x2,x6); FULL_CE(x3,x7);
    FULL_CE(x0,x1); FULL_CE(x2,x3); FULL_CE(x4,x5); FULL_CE(x6,x7);
    FULL_CE(x2,x4); FULL_CE(x3,x5);
    FULL_CE(x1,x4); FULL_CE(x3,x6);
    FULL_CE(x1,x2); FULL_CE(x3,x4); FULL_CE(x5,x6);
    a[0]=x0;a[1]=x1;a[2]=x2;a[3]=x3;a[4]=x4;a[5]=x5;a[6]=x6;a[7]=x7;
}

// Exact-optimal Median(5): 2F+H = 10 ops (3F + 4H, 9 PROVEN UNSAT!)
__attribute__((noinline))
static int32_t halfce_median5(const int32_t *a) {
    int32_t x0=a[0], x1=a[1], x2=a[2], x3=a[3], x4=a[4];
    FULL_CE(x0, x1); FULL_CE(x2, x3);
    MAX_CE(x0, x2);  MIN_CE(x1, x3);
    FULL_CE(x1, x2);
    MIN_CE(x2, x4);
    MAX_CE(x1, x2);
    return x2;
}

// Exact-optimal Median(7): L=13 D=6 2F+H=20 (7F+6H, D=5 UNSAT!)
__attribute__((noinline))
static int32_t halfce_median7(const int32_t *a) {
    int32_t x0=a[0], x1=a[1], x2=a[2], x3=a[3], x4=a[4], x5=a[5], x6=a[6];
    FULL_CE(x0,x3); FULL_CE(x2,x6); FULL_CE(x1,x4); FULL_CE(x2,x3); FULL_CE(x5,x6);
    FULL_CE(x0,x5); MAX_CE(x1,x2); MIN_CE(x4,x6); FULL_CE(x2,x5); MIN_CE(x3,x4);
    MAX_CE(x0,x2); MIN_CE(x3,x5); MAX_CE(x2,x3);
    return x3;
}

// Verified Half-CE Median(9): L=20 D=7 2F+H=32 (12F+8H vs 50 in Sort(9)!)
__attribute__((noinline))
static int32_t halfce_median9(const int32_t *a) {
    int32_t x0=a[0],x1=a[1],x2=a[2],x3=a[3],x4=a[4],x5=a[5],x6=a[6],x7=a[7],x8=a[8];
    FULL_CE(x0,x3); FULL_CE(x1,x7); FULL_CE(x2,x5); FULL_CE(x4,x8); FULL_CE(x0,x7);
    FULL_CE(x2,x4); FULL_CE(x3,x8); FULL_CE(x5,x6); MAX_CE(x0,x2); FULL_CE(x1,x3);
    FULL_CE(x4,x5); MIN_CE(x7,x8); MAX_CE(x1,x4); MIN_CE(x3,x6); MIN_CE(x5,x7);
    FULL_CE(x2,x4); FULL_CE(x3,x5); MAX_CE(x2,x3); MIN_CE(x4,x5); MAX_CE(x3,x4);
    return x4;
}

// Verified Half-CE Median(15): L=46 D=10 2F+H=78 (32F+14H vs 112 in Sort(15)!)
__attribute__((noinline))
static int32_t halfce_median15(const int32_t *a) {
    int32_t x0=a[0],x1=a[1],x2=a[2],x3=a[3],x4=a[4],x5=a[5],x6=a[6],x7=a[7],
            x8=a[8],x9=a[9],x10=a[10],x11=a[11],x12=a[12],x13=a[13],x14=a[14];
    FULL_CE(x1,x2); FULL_CE(x3,x10); FULL_CE(x4,x14); FULL_CE(x5,x8); FULL_CE(x6,x13);
    FULL_CE(x7,x12); FULL_CE(x9,x11); FULL_CE(x0,x14); FULL_CE(x1,x5); FULL_CE(x2,x8);
    FULL_CE(x3,x7); FULL_CE(x6,x9); FULL_CE(x10,x12); FULL_CE(x11,x13); FULL_CE(x0,x7);
    FULL_CE(x1,x6); FULL_CE(x2,x9); FULL_CE(x4,x10); FULL_CE(x5,x11); FULL_CE(x8,x13);
    FULL_CE(x12,x14); FULL_CE(x0,x6); FULL_CE(x2,x4); FULL_CE(x3,x5); FULL_CE(x7,x11);
    FULL_CE(x8,x10); FULL_CE(x9,x12); MIN_CE(x13,x14); MAX_CE(x0,x3); MAX_CE(x1,x2);
    FULL_CE(x4,x7); FULL_CE(x5,x9); FULL_CE(x6,x8); MIN_CE(x10,x11); MIN_CE(x12,x13);
    MAX_CE(x2,x3); MAX_CE(x4,x6); FULL_CE(x7,x9); MIN_CE(x10,x12); MAX_CE(x3,x5);
    MIN_CE(x8,x10); MAX_CE(x5,x6); FULL_CE(x7,x8); MAX_CE(x6,x7); MIN_CE(x8,x9); MIN_CE(x7,x8);
    return x7;
}

// Exact-optimal Top2(8): L=12 D=4 2F+H=18 (6F+6H, 17 PROVEN UNSAT!)
__attribute__((noinline))
static void halfce_topk2_8(const int32_t *a, int32_t out[2]) {
    int32_t x0=a[0],x1=a[1],x2=a[2],x3=a[3],x4=a[4],x5=a[5],x6=a[6],x7=a[7];
    FULL_CE(x0,x2); FULL_CE(x1,x6); FULL_CE(x3,x5); FULL_CE(x4,x7); FULL_CE(x1,x4);
    MIN_CE(x2,x5); MIN_CE(x6,x7); FULL_CE(x0,x3); MIN_CE(x1,x2); MIN_CE(x4,x6);
    MIN_CE(x0,x4); MIN_CE(x1,x3);
    out[0]=x0; out[1]=x1;
}

// Exact-optimal Top4(8): L=14 D=4 2F+H=24 (10F+4H, 23 PROVEN UNSAT!)
__attribute__((noinline))
static void halfce_topk4_8(const int32_t *a, int32_t out[4]) {
    int32_t x0=a[0],x1=a[1],x2=a[2],x3=a[3],x4=a[4],x5=a[5],x6=a[6],x7=a[7];
    FULL_CE(x0,x1); FULL_CE(x2,x3); FULL_CE(x4,x5); FULL_CE(x6,x7); FULL_CE(x0,x2);
    FULL_CE(x1,x3); FULL_CE(x4,x6); FULL_CE(x5,x7); FULL_CE(x1,x6); FULL_CE(x2,x5);
    MIN_CE(x3,x4); MIN_CE(x0,x7); MIN_CE(x1,x5); MIN_CE(x2,x6);
    out[0]=x0; out[1]=x1; out[2]=x2; out[3]=x3;
}

// Verified Half-CE Top4(12): L=27 D=6 2F+H=46 (19F+8H vs 78 in Sort(12)!)
__attribute__((noinline))
static void halfce_topk4_12(const int32_t *a, int32_t out[4]) {
    int32_t x0=a[0],x1=a[1],x2=a[2],x3=a[3],x4=a[4],x5=a[5],
            x6=a[6],x7=a[7],x8=a[8],x9=a[9],x10=a[10],x11=a[11];
    FULL_CE(x10,x11); FULL_CE(x8,x9); FULL_CE(x6,x7); FULL_CE(x4,x5); FULL_CE(x2,x3);
    FULL_CE(x0,x1); FULL_CE(x9,x11); FULL_CE(x8,x10); FULL_CE(x5,x7); FULL_CE(x4,x6);
    FULL_CE(x1,x3); FULL_CE(x0,x2); FULL_CE(x9,x10); FULL_CE(x5,x6); FULL_CE(x1,x2);
    MIN_CE(x4,x11); MIN_CE(x2,x10); FULL_CE(x1,x9); FULL_CE(x0,x8); MIN_CE(x3,x5);
    FULL_CE(x3,x8); MIN_CE(x0,x7); MIN_CE(x1,x6); FULL_CE(x2,x4); MIN_CE(x2,x9);
    MIN_CE(x1,x8); MIN_CE(x3,x4);
    out[0]=x0; out[1]=x1; out[2]=x2; out[3]=x3;
}

int main() {
    printf("=== CROSSBAR-FORGE LIVE AVX2 + SCALAR CPU BENCHMARK (Core i3-12100) ===\n\n");

    // ------------------------------------------------------------------------
    // BENCHMARK 1: Streaming OLAP Top-8 & Top-16 (int32 & float)
    // ------------------------------------------------------------------------
    const size_t sizes[4] = {1024, 16384, 262144, 1048576};
    const char *dists[3] = {"Random", "Descending(Adv)", "Zipf"};

    printf("### 1A. Streaming OLAP Top-8 (int32) — ns/elem & Speedups (0 verification errors)\n");
    printf("| Dist | N | Cayley 4x8 (ns/e) | SortedInv 9shfl | Bitonic SIMD | nth_element | partial_sort | priority_queue | Speedup vs PQ | Speedup vs nth | Speedup vs Bitonic |\n");
    printf("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n");

    for (int di = 0; di < 3; ++di) {
        for (size_t N : sizes) {
            std::vector<int32_t> data(N);
            uint64_t rng = 0x123456789ULL + di * 997 + N;
            for (size_t i = 0; i < N; ++i) {
                if (di == 0) data[i] = (int32_t)(splitmix64(rng) & 0x7FFFFFFF);
                else if (di == 1) data[i] = (int32_t)(N - i); // Worst-case descending!
                else {
                    // Zipf-like heavy tail (rank ~ 1 / u^1.2)
                    double u = (double)(splitmix64(rng) & 0xFFFFFF) / (double)0x1000000 + 1e-6;
                    data[i] = (int32_t)(1000000.0 * std::pow(u, 2.0));
                }
            }

            // Reference answer
            std::vector<int32_t> ref = data;
            std::partial_sort(ref.begin(), ref.begin() + 8, ref.end());

            // Verify all SIMD implementations match ref 100%!
            int32_t o_cay[8], o_sinv[8], o_bit[8];
            stream_cayley_4x8_top8_i32(data.data(), N, o_cay);
            stream_sorted_inv_top8_i32(data.data(), N, o_sinv);
            stream_bitonic_top8_i32(data.data(), N, o_bit);
            for (int k = 0; k < 8; ++k) {
                if (o_cay[k] != ref[k] || o_sinv[k] != ref[k] || o_bit[k] != ref[k]) {
                    fprintf(stderr, "MISMATCH at di=%d N=%zu k=%d: ref=%d cay=%d sinv=%d bit=%d\n",
                            di, N, k, ref[k], o_cay[k], o_sinv[k], o_bit[k]);
                    return 1;
                }
            }

            int reps = (N <= 1024) ? 2000 : (N <= 16384 ? 300 : (N <= 262144 ? 25 : 8));
            auto bench = [&](auto fn) -> double {
                fn(); // warmup
                auto t0 = Clock::now();
                for (int r = 0; r < reps; ++r) fn();
                double ns = (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count();
                return ns / ((double)reps * (double)N);
            };

            volatile int32_t sink = 0;
            double ns_cay = bench([&]() { stream_cayley_4x8_top8_i32(data.data(), N, o_cay); sink += o_cay[0]; });
            double ns_sinv = bench([&]() { stream_sorted_inv_top8_i32(data.data(), N, o_sinv); sink += o_sinv[0]; });
            double ns_bit = bench([&]() { stream_bitonic_top8_i32(data.data(), N, o_bit); sink += o_bit[0]; });

            std::vector<int32_t> tmp(N);
            double ns_nth = bench([&]() {
                std::memcpy(tmp.data(), data.data(), N * sizeof(int32_t));
                std::nth_element(tmp.begin(), tmp.begin() + 8, tmp.end());
                sink += tmp[0];
            });
            double ns_psort = bench([&]() {
                std::memcpy(tmp.data(), data.data(), N * sizeof(int32_t));
                std::partial_sort(tmp.begin(), tmp.begin() + 8, tmp.end());
                sink += tmp[0];
            });
            double ns_pq = bench([&]() {
                std::priority_queue<int32_t> pq;
                for (size_t i = 0; i < 8; ++i) pq.push(data[i]);
                for (size_t i = 8; i < N; ++i) {
                    if (data[i] < pq.top()) { pq.pop(); pq.push(data[i]); }
                }
                sink += pq.top();
            });
            (void)sink;
            printf("| %s | %zu | **%.3f** | %.3f | %.3f | %.3f | %.3f | %.3f | **%.2fx** | **%.2fx** | **%.2fx** |\n",
                   dists[di], N, ns_cay, ns_sinv, ns_bit, ns_nth, ns_psort, ns_pq,
                   ns_pq / ns_cay, ns_nth / ns_cay, ns_bit / ns_cay);
        }
    }

    // Streaming Top-16 (int32) & Top-8 (float)
    printf("\n### 1B. Streaming OLAP Top-16 (int32) — ns/elem & Speedups (0 verification errors)\n");
    printf("| Dist | N | Cayley Top-16 (ns/e) | nth_element | partial_sort | priority_queue | Speedup vs PQ | Speedup vs nth |\n");
    printf("|---|---:|---:|---:|---:|---:|---:|---:|\n");
    for (int di = 0; di < 3; ++di) {
        for (size_t N : {16384UL, 262144UL, 1048576UL}) {
            std::vector<int32_t> data(N);
            uint64_t rng = 0xabcdef987654ULL + di * 131 + N;
            for (size_t i = 0; i < N; ++i) {
                if (di == 0) data[i] = (int32_t)(splitmix64(rng) & 0x7FFFFFFF);
                else if (di == 1) data[i] = (int32_t)(N - i);
                else {
                    double u = (double)(splitmix64(rng) & 0xFFFFFF) / (double)0x1000000 + 1e-6;
                    data[i] = (int32_t)(1000000.0 * std::pow(u, 2.0));
                }
            }
            std::vector<int32_t> ref = data;
            std::partial_sort(ref.begin(), ref.begin() + 16, ref.end());
            int32_t o16[16];
            stream_cayley_top16_i32(data.data(), N, o16);
            for (int k = 0; k < 16; ++k) {
                if (o16[k] != ref[k]) {
                    fprintf(stderr, "TOP16 MISMATCH di=%d N=%zu k=%d: ref=%d got=%d\n", di, N, k, ref[k], o16[k]);
                    return 1;
                }
            }
            int reps = (N <= 16384 ? 200 : (N <= 262144 ? 25 : 8));
            auto bench = [&](auto fn) -> double {
                fn();
                auto t0 = Clock::now();
                for (int r = 0; r < reps; ++r) fn();
                return (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count() / ((double)reps * (double)N);
            };
            volatile int32_t sink = 0;
            std::vector<int32_t> tmp(N);
            double ns_cay = bench([&]() { stream_cayley_top16_i32(data.data(), N, o16); sink += o16[0]; });
            double ns_nth = bench([&]() { std::memcpy(tmp.data(), data.data(), N*4); std::nth_element(tmp.begin(), tmp.begin()+16, tmp.end()); sink += tmp[0]; });
            double ns_ps  = bench([&]() { std::memcpy(tmp.data(), data.data(), N*4); std::partial_sort(tmp.begin(), tmp.begin()+16, tmp.end()); sink += tmp[0]; });
            double ns_pq  = bench([&]() {
                std::priority_queue<int32_t> pq;
                for (size_t i = 0; i < 16; ++i) pq.push(data[i]);
                for (size_t i = 16; i < N; ++i) if (data[i] < pq.top()) { pq.pop(); pq.push(data[i]); }
                sink += pq.top();
            });
            (void)sink;
            printf("| %s | %zu | **%.3f** | %.3f | %.3f | %.3f | **%.2fx** | **%.2fx** |\n",
                   dists[di], N, ns_cay, ns_nth, ns_ps, ns_pq, ns_pq / ns_cay, ns_nth / ns_cay);
        }
    }

    // Float32 Streaming Top-8 (N = 256K)
    printf("\n### 1C. Streaming OLAP Top-8 (float32, N = 262144)\n");
    for (int di = 0; di < 3; ++di) {
        size_t N = 262144;
        std::vector<float> data(N);
        uint64_t rng = 0x5555aaaa1111ULL + di * 37;
        for (size_t i = 0; i < N; ++i) {
            if (di == 0) data[i] = (float)(splitmix64(rng) & 0xFFFFFF) / 16777216.0f;
            else if (di == 1) data[i] = (float)(N - i);
            else { double u = (double)(splitmix64(rng)&0xFFFFFF)/16777216.0 + 1e-6; data[i] = (float)(u * u); }
        }
        std::vector<float> ref = data;
        std::partial_sort(ref.begin(), ref.begin() + 8, ref.end());
        float of[8];
        stream_cayley_4x8_top8_f32(data.data(), N, of);
        for (int k = 0; k < 8; ++k) if (of[k] != ref[k]) { fprintf(stderr, "F32 MISMATCH\n"); return 1; }
        int reps = 30;
        auto bench = [&](auto fn) {
            fn();
            auto t0 = Clock::now();
            for (int r = 0; r < reps; ++r) fn();
            return (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count() / ((double)reps * (double)N);
        };
        volatile float sink = 0;
        std::vector<float> tmp(N);
        double ns_cay = bench([&]() { stream_cayley_4x8_top8_f32(data.data(), N, of); sink += of[0]; });
        double ns_nth = bench([&]() { std::memcpy(tmp.data(), data.data(), N*4); std::nth_element(tmp.begin(), tmp.begin()+8, tmp.end()); sink += tmp[0]; });
        double ns_pq = bench([&]() {
            std::priority_queue<float> pq;
            for (size_t i = 0; i < 8; ++i) pq.push(data[i]);
            for (size_t i = 8; i < N; ++i) if (data[i] < pq.top()) { pq.pop(); pq.push(data[i]); }
            sink += pq.top();
        });
        (void)sink;
        printf("  %-16s | Cayley 4x8 f32: %.3f ns/e | nth_element: %.3f ns/e (%.2fx) | PQ: %.3f ns/e (%.2fx)\n",
               dists[di], ns_cay, ns_nth, ns_nth / ns_cay, ns_pq, ns_pq / ns_cay);
    }

    // ------------------------------------------------------------------------
    // BENCHMARK 2: AlphaDev-Plus Scalar Branchless Sort & Half-CE Selection
    // ------------------------------------------------------------------------
    printf("\n### 2. AlphaDev-Plus Scalar Branchless Sort & Half-CE Selection (100k random arrays, ns/call)\n");
    constexpr size_t M_ARR = 100000;
    std::vector<int32_t> pool(M_ARR * 16);
    uint64_t rng = 0xfeedfacecafebeefULL;
    for (auto &v : pool) v = (int32_t)(splitmix64(rng) & 0x7FFFFFFF);

    auto bench_scalar = [&](const char *name, int n, auto fn_sf, auto fn_std) {
        std::vector<int32_t> a(n), b(n);
        // Correctness check on 1000 arrays
        for (size_t idx = 0; idx < 1000; ++idx) {
            std::memcpy(a.data(), pool.data() + idx * 16, n * 4);
            std::memcpy(b.data(), pool.data() + idx * 16, n * 4);
            int32_t r1 = fn_sf(a.data());
            int32_t r2 = fn_std(b.data());
            if (r1 != r2) {
                fprintf(stderr, "SCALAR MISMATCH in %s at idx=%zu: got=%d want=%d\n", name, idx, r1, r2);
                exit(1);
            }
        }
        volatile int64_t sink = 0;
        auto t0 = Clock::now();
        for (int r = 0; r < 10; ++r) {
            for (size_t idx = 0; idx < M_ARR; ++idx) {
                int32_t loc[16];
                std::memcpy(loc, pool.data() + idx * 16, n * 4);
                sink += fn_sf(loc);
            }
        }
        double ns_sf = (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count() / (10.0 * M_ARR);

        auto t1 = Clock::now();
        for (int r = 0; r < 10; ++r) {
            for (size_t idx = 0; idx < M_ARR; ++idx) {
                int32_t loc[16];
                std::memcpy(loc, pool.data() + idx * 16, n * 4);
                sink += fn_std(loc);
            }
        }
        double ns_std = (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t1).count() / (10.0 * M_ARR);
        (void)sink;
        printf("| %-24s | **%.2f ns** | %.2f ns | **%.2fx** |\n", name, ns_sf, ns_std, ns_std / ns_sf);
    };

    printf("| Primitive | SortForge Half-CE | STL Baseline | Speedup |\n");
    printf("|---|---:|---:|---:|\n");
    bench_scalar("Sort(5) [9F=18]", 5,
        [](int32_t *a) { halfce_sort5(a); return a[2]; },
        [](int32_t *a) { std::sort(a, a + 5); return a[2]; });
    bench_scalar("Sort(8) [19F=38]", 8,
        [](int32_t *a) { halfce_sort8(a); return a[3]; },
        [](int32_t *a) { std::sort(a, a + 8); return a[3]; });
    bench_scalar("Median(5) [3F+4H=10]", 5,
        [](int32_t *a) { return halfce_median5(a); },
        [](int32_t *a) { std::nth_element(a, a + 2, a + 5); return a[2]; });
    bench_scalar("Median(7) [7F+6H=20]", 7,
        [](int32_t *a) { return halfce_median7(a); },
        [](int32_t *a) { std::nth_element(a, a + 3, a + 7); return a[3]; });
    bench_scalar("Median(9) [12F+8H=32]", 9,
        [](int32_t *a) { return halfce_median9(a); },
        [](int32_t *a) { std::nth_element(a, a + 4, a + 9); return a[4]; });
    bench_scalar("Median(15) [32F+14H=78]", 15,
        [](int32_t *a) { return halfce_median15(a); },
        [](int32_t *a) { std::nth_element(a, a + 7, a + 15); return a[7]; });
    bench_scalar("Top2(8) [6F+6H=18]", 8,
        [](int32_t *a) { int32_t o[2]; halfce_topk2_8(a, o); return o[0] + o[1]; },
        [](int32_t *a) { std::nth_element(a, a + 2, a + 8); return a[0] + a[1]; });
    bench_scalar("Top4(8) [10F+4H=24]", 8,
        [](int32_t *a) { int32_t o[4]; halfce_topk4_8(a, o); return o[0]+o[1]+o[2]+o[3]; },
        [](int32_t *a) { std::nth_element(a, a + 4, a + 8); return a[0]+a[1]+a[2]+a[3]; });
    bench_scalar("Top4(12) [19F+8H=46]", 12,
        [](int32_t *a) { int32_t o[4]; halfce_topk4_12(a, o); return o[0]+o[1]+o[2]+o[3]; },
        [](int32_t *a) { std::nth_element(a, a + 4, a + 12); return a[0]+a[1]+a[2]+a[3]; });

    // ------------------------------------------------------------------------
    // BENCHMARK 3 (WAVE 3.5): Streaming OLAP Top-32 (4-reg AVX2) + 8x8 Top-8 Adv
    // ------------------------------------------------------------------------
    printf("\n### 3A. Wave 3.5 — Streaming OLAP Top-32 (4-reg Zero-Blend Cayley AVX2, int32, 0 errors)\n");
    printf("| Dist | N | Cayley Top-32 (ns/e) | Bitonic Top-32 | nth_element | partial_sort | priority_queue | vs PQ | vs nth | vs Bitonic |\n");
    printf("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n");
    for (int di = 0; di < 3; ++di) {
        for (size_t N : sizes) {
            std::vector<int32_t> data(N);
            uint64_t r32 = 0x998877665544ULL + di * 313 + N;
            for (size_t i = 0; i < N; ++i) {
                if (di == 0) data[i] = (int32_t)(splitmix64(r32) & 0x7FFFFFFF);
                else if (di == 1) data[i] = (int32_t)(N - i);
                else {
                    double u = (double)(splitmix64(r32) & 0xFFFFFF) / (double)0x1000000 + 1e-6;
                    data[i] = (int32_t)(1000000.0 * std::pow(u, 2.0));
                }
            }
            std::vector<int32_t> ref = data;
            std::partial_sort(ref.begin(), ref.begin() + 32, ref.end());
            int32_t o_cay[32], o_bit[32];
            stream_cayley_top32_i32(data.data(), N, o_cay);
            stream_bitonic_top32_i32(data.data(), N, o_bit);
            for (int k = 0; k < 32; ++k) {
                if (o_cay[k] != ref[k] || o_bit[k] != ref[k]) {
                    fprintf(stderr, "TOP32 MISMATCH di=%d N=%zu k=%d: ref=%d cay=%d bit=%d\n",
                            di, N, k, ref[k], o_cay[k], o_bit[k]);
                    return 1;
                }
            }
            int reps = (N <= 1024) ? 1500 : (N <= 16384 ? 200 : (N <= 262144 ? 20 : 6));
            auto bench = [&](auto fn) -> double {
                fn();
                auto t0 = Clock::now();
                for (int r = 0; r < reps; ++r) fn();
                return (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count() / ((double)reps * (double)N);
            };
            volatile int32_t sink = 0;
            std::vector<int32_t> tmp(N);
            double ns_cay = bench([&]() { stream_cayley_top32_i32(data.data(), N, o_cay); sink += o_cay[0]; });
            double ns_bit = bench([&]() { stream_bitonic_top32_i32(data.data(), N, o_bit); sink += o_bit[0]; });
            double ns_nth = bench([&]() { std::memcpy(tmp.data(), data.data(), N*4); std::nth_element(tmp.begin(), tmp.begin()+32, tmp.end()); sink += tmp[0]; });
            double ns_ps  = bench([&]() { std::memcpy(tmp.data(), data.data(), N*4); std::partial_sort(tmp.begin(), tmp.begin()+32, tmp.end()); sink += tmp[0]; });
            double ns_pq  = bench([&]() {
                std::priority_queue<int32_t> pq;
                for (size_t i = 0; i < 32; ++i) pq.push(data[i]);
                for (size_t i = 32; i < N; ++i) if (data[i] < pq.top()) { pq.pop(); pq.push(data[i]); }
                sink += pq.top();
            });
            (void)sink;
            printf("| %s | %zu | **%.3f** | %.3f | %.3f | %.3f | %.3f | **%.2fx** | **%.2fx** | **%.2fx** |\n",
                   dists[di], N, ns_cay, ns_bit, ns_nth, ns_ps, ns_pq,
                   ns_pq / ns_cay, ns_nth / ns_cay, ns_bit / ns_cay);
        }
    }

    // Bonus: Zero-Blend 8x8 -> Top-8 Cayley on Adversarial Descending & Zipf (N = 256K, 1M)
    printf("\n### 3B. Wave 3.5 — Zero-Blend 8x8->Top-8 Cayley (7 shfl for 64 elems!) vs 4x8 & PQ\n");
    for (int di = 0; di < 3; ++di) {
        size_t N = 262144;
        std::vector<int32_t> data(N);
        uint64_t r8 = 0x112233445566ULL + di * 71;
        for (size_t i = 0; i < N; ++i) {
            if (di == 0) data[i] = (int32_t)(splitmix64(r8) & 0x7FFFFFFF);
            else if (di == 1) data[i] = (int32_t)(N - i);
            else { double u = (double)(splitmix64(r8)&0xFFFFFF)/(double)0x1000000 + 1e-6; data[i] = (int32_t)(1e6*u*u); }
        }
        std::vector<int32_t> ref = data;
        std::partial_sort(ref.begin(), ref.begin() + 8, ref.end());
        int32_t o8[8], o4[8];
        stream_cayley_8x8_top8_i32(data.data(), N, o8);
        for (int k = 0; k < 8; ++k) if (o8[k] != ref[k]) { fprintf(stderr, "8x8 MISMATCH\n"); return 1; }
        auto bench = [&](auto fn) {
            fn();
            auto t0 = Clock::now();
            for (int r = 0; r < 25; ++r) fn();
            return (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count() / (25.0 * (double)N);
        };
        volatile int32_t sink = 0;
        double ns8 = bench([&]() { stream_cayley_8x8_top8_i32(data.data(), N, o8); sink += o8[0]; });
        double ns4 = bench([&]() { stream_cayley_4x8_top8_i32(data.data(), N, o4); sink += o4[0]; });
        (void)sink;
        printf("  %-16s (256K) | Cayley 8x8: **%.3f ns/e** | Cayley 4x8: %.3f ns/e | 8x8 vs 4x8: **%.2fx**\n",
               dists[di], ns8, ns4, ns4 / ns8);
    }

    // ------------------------------------------------------------------------
    // BENCHMARK 4 (WAVE 3.5): AVX2 Zero-Blend `qselect` / `nth_element(N, k)` Base Cases
    // ------------------------------------------------------------------------
    printf("\n### 4. Wave 3.5 — Zero-Blend AVX2 `qselect` / `nth_element(N, k)` Base Cases (100k random arrays, ns/call)\n");
    printf("| Base Case | Shuffles (Cross) | Blends | SortForge AVX2 | `std::nth_element` | Speedup |\n");
    printf("|---|---:|---:|---:|---:|---:|\n");

    std::vector<int32_t> qpool(M_ARR * 64);
    uint64_t qrng = 0x0123456789abcdefULL;
    for (auto &v : qpool) v = (int32_t)(splitmix64(qrng) & 0x7FFFFFFF);

    auto bench_nth = [&](const char *name, const char *shfl_str, int blends, int n, int k, auto fn_avx) {
        int32_t a[64], b[64];
        // Verify 2000 random arrays: exact partition a[0..k-1] <= a[k] <= a[k+1..n-1] AND a[k] == ref[k]!
        for (size_t idx = 0; idx < 2000; ++idx) {
            std::memcpy(a, qpool.data() + idx * 64, n * 4);
            std::memcpy(b, qpool.data() + idx * 64, n * 4);
            fn_avx(a);
            std::nth_element(b, b + k, b + n);
            if (a[k] != b[k]) {
                fprintf(stderr, "NTH PIVOT MISMATCH %s idx=%zu: got=%d want=%d\n", name, idx, a[k], b[k]);
                exit(1);
            }
            for (int i = 0; i < k; ++i) if (a[i] > a[k]) { fprintf(stderr, "NTH LO MISMATCH %s\n", name); exit(1); }
            for (int i = k + 1; i < n; ++i) if (a[i] < a[k]) { fprintf(stderr, "NTH HI MISMATCH %s\n", name); exit(1); }
        }
        volatile int64_t sink = 0;
        auto t0 = Clock::now();
        for (int r = 0; r < 6; ++r) {
            for (size_t idx = 0; idx < M_ARR; ++idx) {
                std::memcpy(a, qpool.data() + idx * 64, n * 4);
                fn_avx(a);
                sink += a[k];
            }
        }
        double ns_avx = (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t0).count() / (6.0 * M_ARR);

        auto t1 = Clock::now();
        for (int r = 0; r < 6; ++r) {
            for (size_t idx = 0; idx < M_ARR; ++idx) {
                std::memcpy(b, qpool.data() + idx * 64, n * 4);
                std::nth_element(b, b + k, b + n);
                sink += b[k];
            }
        }
        double ns_std = (double)std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - t1).count() / (6.0 * M_ARR);
        (void)sink;
        printf("| %-20s | %-16s | %d | **%.2f ns** | %.2f ns | **%.2fx** |\n",
               name, shfl_str, blends, ns_avx, ns_std, ns_std / ns_avx);
    };

    bench_nth("nth_element(16, 8)",  "7 (1 cross)",  0, 16, 8,  avx2_nth_16_8);
    bench_nth("nth_element(24, 8)",  "7 (1 cross)",  0, 24, 8,  avx2_nth_24_8);
    bench_nth("nth_element(24, 12)", "20 (3 cross)", 6, 24, 12, avx2_nth_24_12);
    bench_nth("nth_element(32, 8)",  "7 (1 cross)",  0, 32, 8,  avx2_nth_32_8);
    bench_nth("nth_element(32, 16)", "14 (2 cross)", 0, 32, 16, avx2_nth_32_16);
    bench_nth("nth_element(64, 8)",  "7 (1 cross)",  0, 64, 8,  avx2_nth_64_8);
    return 0;
}
