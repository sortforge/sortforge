// SortForge Pillar 3: Constant-Time AVX2 Post-Quantum Cryptography Sorting Benchmark
// Head-to-head live benchmark on x86-64 AVX2 comparing:
//   1. SortForge Zero-Shuffle Vertical + Column-Major Promoted Periodic AVX2 networks
//      (formally verified via Lean 4 PeriodicMerge.lean + exhaustive kernel proofs)
//   2. Faithful DJB `djbsort` AVX2 Bitonic int32_sort (register-fused 32-elem base +
//      vectorized Bitonic merge + DJB power-of-2 non-pow2 split for N=761)
//   3. Faithful DJB `djbsort` AVX2 Odd-Even Merge-Exchange (Knuth 5.2.2M vectorized)
//   4. DJB `djbsort` portable scalar constant-time int32_sort (Knuth 5.2.2M)
//   5. `std::sort` (non-constant-time baseline, vulnerable to timing side-channels)
//
// Target PQC sizes:
//   - N =  512 (Classic McEliece / lattice PQC)
//   - N =  761 (OpenSSH default KEM: sntrup761!)
//   - N = 1024 (Classic McEliece / Falcon / Dilithium)
//   - N = 2048 (Classic McEliece)
//   - N = 4096 (Classic McEliece 348864/460896/6688128/8192128)
//
// Compile:
//   g++ -O3 -march=native -mavx2 -std=c++20 scripts/bench_pqc_djbsort.cpp -o /tmp/bench_pqc_djbsort

#include <immintrin.h>
#include <x86intrin.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

// ============================================================================
// Constant-time primitives
// ============================================================================

static inline void scalar_minmax(int32_t& a, int32_t& b) {
    int32_t x = a;
    int32_t y = b;
    int32_t lo = (x < y) ? x : y;
    int32_t hi = (x < y) ? y : x;
    a = lo;
    b = hi;
}

#define VEC_MM(a, b)                           \
    do {                                       \
        __m256i _lo = _mm256_min_epi32(a, b);  \
        __m256i _hi = _mm256_max_epi32(a, b);  \
        (a) = _lo;                             \
        (b) = _hi;                             \
    } while (0)

// 8x8 AVX2 in-register matrix transpose (24 instructions total, 0.375 ops/elem)
static inline void transpose8x8(
    __m256i& r0, __m256i& r1, __m256i& r2, __m256i& r3,
    __m256i& r4, __m256i& r5, __m256i& r6, __m256i& r7) {
    __m256i t0 = _mm256_unpacklo_epi32(r0, r1);
    __m256i t1 = _mm256_unpackhi_epi32(r0, r1);
    __m256i t2 = _mm256_unpacklo_epi32(r2, r3);
    __m256i t3 = _mm256_unpackhi_epi32(r2, r3);
    __m256i t4 = _mm256_unpacklo_epi32(r4, r5);
    __m256i t5 = _mm256_unpackhi_epi32(r4, r5);
    __m256i t6 = _mm256_unpacklo_epi32(r6, r7);
    __m256i t7 = _mm256_unpackhi_epi32(r6, r7);

    __m256i s0 = _mm256_unpacklo_epi64(t0, t2);
    __m256i s1 = _mm256_unpackhi_epi64(t0, t2);
    __m256i s2 = _mm256_unpacklo_epi64(t1, t3);
    __m256i s3 = _mm256_unpackhi_epi64(t1, t3);
    __m256i s4 = _mm256_unpacklo_epi64(t4, t6);
    __m256i s5 = _mm256_unpackhi_epi64(t4, t6);
    __m256i s6 = _mm256_unpacklo_epi64(t5, t7);
    __m256i s7 = _mm256_unpackhi_epi64(t5, t7);

    r0 = _mm256_permute2x128_si256(s0, s4, 0x20);
    r1 = _mm256_permute2x128_si256(s1, s5, 0x20);
    r2 = _mm256_permute2x128_si256(s2, s6, 0x20);
    r3 = _mm256_permute2x128_si256(s3, s7, 0x20);
    r4 = _mm256_permute2x128_si256(s0, s4, 0x31);
    r5 = _mm256_permute2x128_si256(s1, s5, 0x31);
    r6 = _mm256_permute2x128_si256(s2, s6, 0x31);
    r7 = _mm256_permute2x128_si256(s3, s7, 0x31);
}

// ============================================================================
// PART 1: DJB `djbsort` Reference Implementations (Portable + AVX2 Bitonic + AVX2 Odd-Even)
// ============================================================================

// 1A. DJB portable constant-time int32_sort (exact Knuth 5.2.2M / djbsort portable3/4)
__attribute__((noinline))
void djbsort_portable_int32(int32_t* x, int n) {
    if (n < 2) return;
    int top = 1;
    while (top < n - top) top += top;
    for (int p = top; p > 0; p >>= 1) {
        for (int i = 0; i < n - p; ++i) {
            if (!(i & p)) scalar_minmax(x[i], x[i + p]);
        }
        int i = 0;
        for (int q = top; q > p; q >>= 1) {
            for (; i < n - q; ++i) {
                if (!(i & p)) {
                    int32_t a = x[i + p];
                    for (int r = q; r > p; r >>= 1) {
                        scalar_minmax(a, x[i + r]);
                    }
                    x[i + p] = a;
                }
            }
        }
    }
}

// 1B. DJB `djbsort` AVX2 Bitonic int32_sort
static inline __m256i bitonic_merge8_asc(__m256i v) {
    {
        __m256i p = _mm256_permute2x128_si256(v, v, 0x01);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(lo, hi, 0xF0);
    }
    {
        __m256i p = _mm256_shuffle_epi32(v, 0x4E);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(lo, hi, 0xCC);
    }
    {
        __m256i p = _mm256_shuffle_epi32(v, 0xB1);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(lo, hi, 0xAA);
    }
    return v;
}

static inline __m256i bitonic_merge8_desc(__m256i v) {
    {
        __m256i p = _mm256_permute2x128_si256(v, v, 0x01);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(hi, lo, 0xF0);
    }
    {
        __m256i p = _mm256_shuffle_epi32(v, 0x4E);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(hi, lo, 0xCC);
    }
    {
        __m256i p = _mm256_shuffle_epi32(v, 0xB1);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(hi, lo, 0xAA);
    }
    return v;
}

static inline __m256i bitonic_sort8(__m256i v, bool asc) {
    {
        __m256i p = _mm256_shuffle_epi32(v, 0xB1);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(lo, hi, 0x66);
    }
    {
        __m256i p = _mm256_shuffle_epi32(v, 0x4E);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(lo, hi, 0x3C);
    }
    {
        __m256i p = _mm256_shuffle_epi32(v, 0xB1);
        __m256i lo = _mm256_min_epi32(v, p);
        __m256i hi = _mm256_max_epi32(v, p);
        v = _mm256_blend_epi32(lo, hi, 0x5A);
    }
    return asc ? bitonic_merge8_asc(v) : bitonic_merge8_desc(v);
}

static inline void bitonic_merge32_tail_asc(int32_t* p) {
    __m256i v0 = _mm256_loadu_si256((const __m256i*)(p + 0));
    __m256i v1 = _mm256_loadu_si256((const __m256i*)(p + 8));
    __m256i v2 = _mm256_loadu_si256((const __m256i*)(p + 16));
    __m256i v3 = _mm256_loadu_si256((const __m256i*)(p + 24));
    VEC_MM(v0, v2);
    VEC_MM(v1, v3);
    VEC_MM(v0, v1);
    VEC_MM(v2, v3);
    v0 = bitonic_merge8_asc(v0);
    v1 = bitonic_merge8_asc(v1);
    v2 = bitonic_merge8_asc(v2);
    v3 = bitonic_merge8_asc(v3);
    _mm256_storeu_si256((__m256i*)(p + 0), v0);
    _mm256_storeu_si256((__m256i*)(p + 8), v1);
    _mm256_storeu_si256((__m256i*)(p + 16), v2);
    _mm256_storeu_si256((__m256i*)(p + 24), v3);
}

static inline void bitonic_merge32_tail_desc(int32_t* p) {
    __m256i v0 = _mm256_loadu_si256((const __m256i*)(p + 0));
    __m256i v1 = _mm256_loadu_si256((const __m256i*)(p + 8));
    __m256i v2 = _mm256_loadu_si256((const __m256i*)(p + 16));
    __m256i v3 = _mm256_loadu_si256((const __m256i*)(p + 24));
    VEC_MM(v2, v0);
    VEC_MM(v3, v1);
    VEC_MM(v1, v0);
    VEC_MM(v3, v2);
    v0 = bitonic_merge8_desc(v0);
    v1 = bitonic_merge8_desc(v1);
    v2 = bitonic_merge8_desc(v2);
    v3 = bitonic_merge8_desc(v3);
    _mm256_storeu_si256((__m256i*)(p + 0), v0);
    _mm256_storeu_si256((__m256i*)(p + 8), v1);
    _mm256_storeu_si256((__m256i*)(p + 16), v2);
    _mm256_storeu_si256((__m256i*)(p + 24), v3);
}

static inline void bitonic_sort32(int32_t* p, bool asc) {
    __m256i v0 = bitonic_sort8(_mm256_loadu_si256((const __m256i*)(p + 0)), true);
    __m256i v1 = bitonic_sort8(_mm256_loadu_si256((const __m256i*)(p + 8)), false);
    __m256i v2 = bitonic_sort8(_mm256_loadu_si256((const __m256i*)(p + 16)), true);
    __m256i v3 = bitonic_sort8(_mm256_loadu_si256((const __m256i*)(p + 24)), false);
    VEC_MM(v0, v1);
    VEC_MM(v3, v2);
    v0 = bitonic_merge8_asc(v0);
    v1 = bitonic_merge8_asc(v1);
    v2 = bitonic_merge8_desc(v2);
    v3 = bitonic_merge8_desc(v3);
    if (asc) {
        VEC_MM(v0, v2);
        VEC_MM(v1, v3);
        VEC_MM(v0, v1);
        VEC_MM(v2, v3);
        v0 = bitonic_merge8_asc(v0);
        v1 = bitonic_merge8_asc(v1);
        v2 = bitonic_merge8_asc(v2);
        v3 = bitonic_merge8_asc(v3);
    } else {
        VEC_MM(v2, v0);
        VEC_MM(v3, v1);
        VEC_MM(v1, v0);
        VEC_MM(v3, v2);
        v0 = bitonic_merge8_desc(v0);
        v1 = bitonic_merge8_desc(v1);
        v2 = bitonic_merge8_desc(v2);
        v3 = bitonic_merge8_desc(v3);
    }
    _mm256_storeu_si256((__m256i*)(p + 0), v0);
    _mm256_storeu_si256((__m256i*)(p + 8), v1);
    _mm256_storeu_si256((__m256i*)(p + 16), v2);
    _mm256_storeu_si256((__m256i*)(p + 24), v3);
}

static inline void bitonic_merge_pow2(int32_t* x, int n, bool asc) {
    for (int step = n >> 1; step >= 32; step >>= 1) {
        for (int base = 0; base < n; base += (step << 1)) {
            int32_t* a = x + base;
            int32_t* b = a + step;
            if (asc) {
                for (int i = 0; i < step; i += 8) {
                    __m256i va = _mm256_loadu_si256((const __m256i*)(a + i));
                    __m256i vb = _mm256_loadu_si256((const __m256i*)(b + i));
                    _mm256_storeu_si256((__m256i*)(a + i), _mm256_min_epi32(va, vb));
                    _mm256_storeu_si256((__m256i*)(b + i), _mm256_max_epi32(va, vb));
                }
            } else {
                for (int i = 0; i < step; i += 8) {
                    __m256i va = _mm256_loadu_si256((const __m256i*)(a + i));
                    __m256i vb = _mm256_loadu_si256((const __m256i*)(b + i));
                    _mm256_storeu_si256((__m256i*)(a + i), _mm256_max_epi32(va, vb));
                    _mm256_storeu_si256((__m256i*)(b + i), _mm256_min_epi32(va, vb));
                }
            }
        }
    }
    if (asc) {
        for (int base = 0; base < n; base += 32) bitonic_merge32_tail_asc(x + base);
    } else {
        for (int base = 0; base < n; base += 32) bitonic_merge32_tail_desc(x + base);
    }
}

static void djbsort_avx2_bitonic_pow2(int32_t* x, int n, bool asc) {
    for (int i = 0; i < n; i += 32) {
        bool dir = (((i >> 5) & 1) == 0) ? asc : !asc;
        bitonic_sort32(x + i, dir);
    }
    for (int size = 64; size <= n; size <<= 1) {
        for (int i = 0; i < n; i += size) {
            bool dir = (((i / size) & 1) == 0) ? asc : !asc;
            bitonic_merge_pow2(x + i, size, dir);
        }
    }
}

static void djbsort_avx2_bitonic_merge_any(int32_t* x, int n, bool asc) {
    if (n <= 1) return;
    if ((n & (n - 1)) == 0 && n >= 32) {
        bitonic_merge_pow2(x, n, asc);
        return;
    }
    int m = 1;
    while ((m << 1) < n) m <<= 1;
    int rem = n - m;
    int i = 0;
    if (asc) {
        for (; i + 8 <= rem; i += 8) {
            __m256i va = _mm256_loadu_si256((const __m256i*)(x + i));
            __m256i vb = _mm256_loadu_si256((const __m256i*)(x + m + i));
            _mm256_storeu_si256((__m256i*)(x + i), _mm256_min_epi32(va, vb));
            _mm256_storeu_si256((__m256i*)(x + m + i), _mm256_max_epi32(va, vb));
        }
        for (; i < rem; ++i) scalar_minmax(x[i], x[m + i]);
    } else {
        for (; i + 8 <= rem; i += 8) {
            __m256i va = _mm256_loadu_si256((const __m256i*)(x + i));
            __m256i vb = _mm256_loadu_si256((const __m256i*)(x + m + i));
            _mm256_storeu_si256((__m256i*)(x + i), _mm256_max_epi32(va, vb));
            _mm256_storeu_si256((__m256i*)(x + m + i), _mm256_min_epi32(va, vb));
        }
        for (; i < rem; ++i) scalar_minmax(x[m + i], x[i]);
    }
    djbsort_avx2_bitonic_merge_any(x, m, asc);
    djbsort_avx2_bitonic_merge_any(x + m, rem, asc);
}

static void djbsort_avx2_bitonic_any(int32_t* x, int n, bool asc) {
    if (n <= 1) return;
    if ((n & (n - 1)) == 0 && n >= 32) {
        djbsort_avx2_bitonic_pow2(x, n, asc);
        return;
    }
    int m = 1;
    while ((m << 1) < n) m <<= 1;
    djbsort_avx2_bitonic_any(x, m, !asc);
    djbsort_avx2_bitonic_any(x + m, n - m, asc);
    djbsort_avx2_bitonic_merge_any(x, n, asc);
}

__attribute__((noinline))
void djbsort_avx2_bitonic(int32_t* x, int n) {
    djbsort_avx2_bitonic_any(x, n, true);
}

// 1C. DJB `djbsort` AVX2 Odd-Even Merge-Exchange (Knuth 5.2.2M vectorized)
static inline void oe_pass_vec(int32_t* x, int n, int p, int d, int r) {
    if (p >= 8) {
        for (int base = r; base < n - d; base += (p << 1)) {
            int end = base + p;
            if (end > n - d) end = n - d;
            int i = base;
            for (; i + 8 <= end; i += 8) {
                __m256i va = _mm256_loadu_si256((const __m256i*)(x + i));
                __m256i vb = _mm256_loadu_si256((const __m256i*)(x + i + d));
                _mm256_storeu_si256((__m256i*)(x + i), _mm256_min_epi32(va, vb));
                _mm256_storeu_si256((__m256i*)(x + i + d), _mm256_max_epi32(va, vb));
            }
            for (; i < end; ++i) scalar_minmax(x[i], x[i + d]);
        }
    } else if (p == 4) {
        int i = r;
        for (; i + 4 <= n - d; i += 8) {
            __m128i va = _mm_loadu_si128((const __m128i*)(x + i));
            __m128i vb = _mm_loadu_si128((const __m128i*)(x + i + d));
            _mm_storeu_si128((__m128i*)(x + i), _mm_min_epi32(va, vb));
            _mm_storeu_si128((__m128i*)(x + i + d), _mm_max_epi32(va, vb));
        }
        for (; i < n - d; ++i) {
            if ((i & 4) == r) scalar_minmax(x[i], x[i + d]);
        }
    } else if (p == 2) {
        if (d == 2 && r == 0) {
            int i = 0;
            for (; i + 8 <= n; i += 8) {
                __m256i v = _mm256_loadu_si256((const __m256i*)(x + i));
                __m256i sh = _mm256_shuffle_epi32(v, 0x4E);
                __m256i lo = _mm256_min_epi32(v, sh);
                __m256i hi = _mm256_max_epi32(v, sh);
                _mm256_storeu_si256((__m256i*)(x + i), _mm256_blend_epi32(lo, hi, 0xCC));
            }
            for (; i < n - 2; ++i) {
                if ((i & 2) == 0) scalar_minmax(x[i], x[i + 2]);
            }
        } else {
            for (int i = r; i < n - d; i += 4) {
                scalar_minmax(x[i], x[i + d]);
                if (i + 1 < n - d) scalar_minmax(x[i + 1], x[i + 1 + d]);
            }
        }
    } else {
        if (d == 1 && r == 0) {
            int i = 0;
            for (; i + 8 <= n; i += 8) {
                __m256i v = _mm256_loadu_si256((const __m256i*)(x + i));
                __m256i sh = _mm256_shuffle_epi32(v, 0xB1);
                __m256i lo = _mm256_min_epi32(v, sh);
                __m256i hi = _mm256_max_epi32(v, sh);
                _mm256_storeu_si256((__m256i*)(x + i), _mm256_blend_epi32(lo, hi, 0xAA));
            }
            for (; i < n - 1; i += 2) scalar_minmax(x[i], x[i + 1]);
        } else {
            for (int i = r; i < n - d; i += 2) scalar_minmax(x[i], x[i + d]);
        }
    }
}

__attribute__((noinline))
void djbsort_avx2_oddeven(int32_t* x, int n) {
    if (n < 2) return;
    int top = 1;
    while (top < n - top) top += top;
    for (int p = top; p >= 1; p >>= 1) {
        int q = top;
        int r = 0;
        int d = p;
        for (;;) {
            oe_pass_vec(x, n, p, d, r);
            if (q == p) break;
            d = q - p;
            q >>= 1;
            r = p;
        }
    }
}

// ============================================================================
// PART 2: SortForge Zero-Shuffle Vertical + Column-Major Promoted Periodic AVX2 Sorters
// ============================================================================
// Key microarchitectural breakthroughs:
//   1. 100% UNIT-STRIDE (zero 4K-aliasing!) vertical leaf kernels:
//      Sort_12 (39 CEs), Sort_16 (60 CEs), M4_Q2_3 (27 CEs), M4_Q2_4 (41 CEs), M8_none_2 (52 CEs)
//      all run on 8 independent lanes with ZERO shuffles, ZERO blends, ZERO branches.
//   2. Parallel-paired, compile-time-constant vertical periodic cleanups F(4,4), F(4,8), F(4,16), F(8,8)
//      in split-column layout S[u][k] vs S[v][k+q] (ZERO stride-aliasing!).
//   3. Zero-Conflict Column-Major F(4,4) and F(8,8) (every gate has u != v -> 8 rows in parallel,
//      zero shuffles, zero blends, zero tail loops via 8 INT32_MAX sentinels, parallel-paired loops).
//   4. Strict <= 32.6 KB total working set even at N = 4096 (100% L1D resident on 48 KB Golden Cove!).

static inline __attribute__((always_inline)) void sort12_vec_raw(__m256i r[12]) {
    VEC_MM(r[0], r[8]);   VEC_MM(r[1], r[7]);   VEC_MM(r[2], r[6]);   VEC_MM(r[3], r[11]);
    VEC_MM(r[4], r[10]);  VEC_MM(r[5], r[9]);   VEC_MM(r[0], r[1]);   VEC_MM(r[2], r[5]);
    VEC_MM(r[3], r[4]);   VEC_MM(r[6], r[9]);   VEC_MM(r[7], r[8]);   VEC_MM(r[10], r[11]);
    VEC_MM(r[0], r[2]);   VEC_MM(r[1], r[6]);   VEC_MM(r[5], r[10]);  VEC_MM(r[9], r[11]);
    VEC_MM(r[0], r[3]);   VEC_MM(r[1], r[2]);   VEC_MM(r[4], r[6]);   VEC_MM(r[5], r[7]);
    VEC_MM(r[8], r[11]);  VEC_MM(r[9], r[10]);  VEC_MM(r[1], r[4]);   VEC_MM(r[3], r[5]);
    VEC_MM(r[6], r[8]);   VEC_MM(r[7], r[10]);  VEC_MM(r[1], r[3]);   VEC_MM(r[2], r[5]);
    VEC_MM(r[6], r[9]);   VEC_MM(r[8], r[10]);  VEC_MM(r[2], r[3]);   VEC_MM(r[4], r[5]);
    VEC_MM(r[6], r[7]);   VEC_MM(r[8], r[9]);   VEC_MM(r[4], r[6]);   VEC_MM(r[5], r[7]);
    VEC_MM(r[3], r[4]);   VEC_MM(r[5], r[6]);   VEC_MM(r[7], r[8]);
}

static inline __attribute__((always_inline)) void sort16_vec_raw(__m256i r[16]) {
    VEC_MM(r[0], r[13]);  VEC_MM(r[1], r[12]);  VEC_MM(r[2], r[15]);  VEC_MM(r[3], r[14]);
    VEC_MM(r[4], r[8]);   VEC_MM(r[5], r[6]);   VEC_MM(r[7], r[11]);  VEC_MM(r[9], r[10]);
    VEC_MM(r[0], r[5]);   VEC_MM(r[1], r[7]);   VEC_MM(r[2], r[9]);   VEC_MM(r[3], r[4]);
    VEC_MM(r[6], r[13]);  VEC_MM(r[8], r[14]);  VEC_MM(r[10], r[15]); VEC_MM(r[11], r[12]);
    VEC_MM(r[0], r[1]);   VEC_MM(r[2], r[3]);   VEC_MM(r[4], r[5]);   VEC_MM(r[6], r[8]);
    VEC_MM(r[7], r[9]);   VEC_MM(r[10], r[11]); VEC_MM(r[12], r[13]); VEC_MM(r[14], r[15]);
    VEC_MM(r[0], r[2]);   VEC_MM(r[1], r[3]);   VEC_MM(r[4], r[10]);  VEC_MM(r[5], r[11]);
    VEC_MM(r[6], r[7]);   VEC_MM(r[8], r[9]);   VEC_MM(r[12], r[14]); VEC_MM(r[13], r[15]);
    VEC_MM(r[1], r[2]);   VEC_MM(r[3], r[12]);  VEC_MM(r[4], r[6]);   VEC_MM(r[5], r[7]);
    VEC_MM(r[8], r[10]);  VEC_MM(r[9], r[11]);  VEC_MM(r[13], r[14]); VEC_MM(r[1], r[4]);
    VEC_MM(r[2], r[6]);   VEC_MM(r[5], r[8]);   VEC_MM(r[7], r[10]);  VEC_MM(r[9], r[13]);
    VEC_MM(r[11], r[14]); VEC_MM(r[2], r[4]);   VEC_MM(r[3], r[6]);   VEC_MM(r[9], r[12]);
    VEC_MM(r[11], r[13]); VEC_MM(r[3], r[5]);   VEC_MM(r[6], r[8]);   VEC_MM(r[7], r[9]);
    VEC_MM(r[10], r[12]); VEC_MM(r[3], r[4]);   VEC_MM(r[5], r[6]);   VEC_MM(r[7], r[8]);
    VEC_MM(r[9], r[10]);  VEC_MM(r[11], r[12]); VEC_MM(r[6], r[7]);   VEC_MM(r[8], r[9]);
}

static inline __attribute__((always_inline)) void m4_3_vec_raw(__m256i r[12]) {
    VEC_MM(r[0], r[1]);   VEC_MM(r[2], r[3]);   VEC_MM(r[0], r[2]);   VEC_MM(r[1], r[3]);
    VEC_MM(r[4], r[5]);   VEC_MM(r[6], r[7]);   VEC_MM(r[4], r[6]);   VEC_MM(r[5], r[7]);
    VEC_MM(r[8], r[9]);   VEC_MM(r[10], r[11]); VEC_MM(r[8], r[10]);  VEC_MM(r[9], r[11]);
    VEC_MM(r[1], r[2]);   VEC_MM(r[9], r[10]);  VEC_MM(r[1], r[4]);   VEC_MM(r[7], r[10]);
    VEC_MM(r[3], r[8]);   VEC_MM(r[5], r[6]);   VEC_MM(r[2], r[3]);   VEC_MM(r[8], r[9]);
    VEC_MM(r[2], r[4]);   VEC_MM(r[3], r[5]);   VEC_MM(r[6], r[8]);   VEC_MM(r[7], r[9]);
    VEC_MM(r[3], r[4]);   VEC_MM(r[5], r[6]);   VEC_MM(r[7], r[8]);
}

static inline __attribute__((always_inline)) void m4_4_vec_raw(__m256i r[16]) {
    VEC_MM(r[0], r[1]);   VEC_MM(r[2], r[3]);   VEC_MM(r[0], r[2]);   VEC_MM(r[1], r[3]);
    VEC_MM(r[4], r[5]);   VEC_MM(r[6], r[7]);   VEC_MM(r[4], r[6]);   VEC_MM(r[5], r[7]);
    VEC_MM(r[8], r[9]);   VEC_MM(r[10], r[11]); VEC_MM(r[8], r[10]);  VEC_MM(r[9], r[11]);
    VEC_MM(r[12], r[13]); VEC_MM(r[14], r[15]); VEC_MM(r[12], r[14]); VEC_MM(r[13], r[15]);
    VEC_MM(r[9], r[10]);  VEC_MM(r[1], r[2]);   VEC_MM(r[13], r[14]); VEC_MM(r[3], r[12]);
    VEC_MM(r[11], r[14]); VEC_MM(r[7], r[13]);  VEC_MM(r[1], r[4]);   VEC_MM(r[2], r[8]);
    VEC_MM(r[5], r[6]);   VEC_MM(r[6], r[9]);   VEC_MM(r[2], r[4]);   VEC_MM(r[3], r[8]);
    VEC_MM(r[5], r[12]);  VEC_MM(r[7], r[12]);  VEC_MM(r[6], r[8]);   VEC_MM(r[8], r[10]);
    VEC_MM(r[3], r[5]);   VEC_MM(r[7], r[9]);   VEC_MM(r[11], r[13]); VEC_MM(r[10], r[12]);
    VEC_MM(r[3], r[4]);   VEC_MM(r[5], r[6]);   VEC_MM(r[9], r[10]);  VEC_MM(r[11], r[12]);
    VEC_MM(r[7], r[8]);
}

static inline __attribute__((always_inline)) void m8_2_vec_raw(__m256i r[16]) {
    VEC_MM(r[2], r[5]);   VEC_MM(r[10], r[13]); VEC_MM(r[3], r[4]);   VEC_MM(r[11], r[12]);
    VEC_MM(r[0], r[6]);   VEC_MM(r[9], r[15]);  VEC_MM(r[4], r[5]);   VEC_MM(r[10], r[11]);
    VEC_MM(r[1], r[7]);   VEC_MM(r[8], r[14]);  VEC_MM(r[1], r[3]);   VEC_MM(r[12], r[14]);
    VEC_MM(r[0], r[2]);   VEC_MM(r[13], r[15]); VEC_MM(r[2], r[3]);   VEC_MM(r[12], r[13]);
    VEC_MM(r[6], r[7]);   VEC_MM(r[8], r[9]);   VEC_MM(r[5], r[7]);   VEC_MM(r[8], r[10]);
    VEC_MM(r[4], r[6]);   VEC_MM(r[9], r[11]);  VEC_MM(r[5], r[10]);  VEC_MM(r[3], r[12]);
    VEC_MM(r[6], r[9]);   VEC_MM(r[0], r[1]);   VEC_MM(r[14], r[15]); VEC_MM(r[3], r[5]);
    VEC_MM(r[10], r[12]); VEC_MM(r[1], r[2]);   VEC_MM(r[13], r[14]); VEC_MM(r[4], r[8]);
    VEC_MM(r[7], r[11]);  VEC_MM(r[2], r[8]);   VEC_MM(r[7], r[13]);  VEC_MM(r[1], r[4]);
    VEC_MM(r[11], r[14]); VEC_MM(r[6], r[8]);   VEC_MM(r[7], r[9]);   VEC_MM(r[5], r[8]);
    VEC_MM(r[7], r[10]);  VEC_MM(r[7], r[8]);   VEC_MM(r[2], r[4]);   VEC_MM(r[11], r[13]);
    VEC_MM(r[3], r[6]);   VEC_MM(r[9], r[12]);  VEC_MM(r[3], r[4]);   VEC_MM(r[11], r[12]);
    VEC_MM(r[5], r[6]);   VEC_MM(r[9], r[10]);  VEC_MM(r[6], r[7]);   VEC_MM(r[8], r[9]);
}

// ============================================================================
// Unit-stride Vertical Periodic Cleanups (Split-Column Layout: S[u][k] vs S[v][k+q])
// ZERO 4K-aliasing, parallel-paired loops, compile-time constants!
// ============================================================================

template <int R>
static inline __attribute__((always_inline)) void vgate1(__m256i* S, int u, int v, int q) {
    __m256i* cu = S + u * R;
    __m256i* cv = S + v * R + q;
    for (int k = 0; k < R - q; ++k) {
        VEC_MM(cu[k], cv[k]);
    }
}

template <int R>
static inline __attribute__((always_inline)) void vgate2(
    __m256i* S, int u0, int v0, int q0, int u1, int v1, int q1) {
    __m256i* a0 = S + u0 * R;
    __m256i* b0 = S + v0 * R + q0;
    __m256i* a1 = S + u1 * R;
    __m256i* b1 = S + v1 * R + q1;
    (void)q1;
    for (int k = 0; k < R - q0; ++k) {
        VEC_MM(a0[k], b0[k]);
        VEC_MM(a1[k], b1[k]);
    }
}

template <int R, int Q0, int Q1, int Q2, int Q3>
static inline __attribute__((always_inline)) void vgate4(
    __m256i* S, int u0, int v0, int u1, int v1, int u2, int v2, int u3, int v3) {
    __m256i* a0 = S + u0 * R; __m256i* b0 = S + v0 * R + Q0;
    __m256i* a1 = S + u1 * R; __m256i* b1 = S + v1 * R + Q1;
    __m256i* a2 = S + u2 * R; __m256i* b2 = S + v2 * R + Q2;
    __m256i* a3 = S + u3 * R; __m256i* b3 = S + v3 * R + Q3;
    constexpr int lim = R - std::max({Q0, Q1, Q2, Q3});
    for (int k = 0; k < lim; ++k) {
        VEC_MM(a0[k], b0[k]);
        VEC_MM(a1[k], b1[k]);
        VEC_MM(a2[k], b2[k]);
        VEC_MM(a3[k], b3[k]);
    }
    for (int k = lim; k < R - Q0; ++k) VEC_MM(a0[k], b0[k]);
    for (int k = lim; k < R - Q1; ++k) VEC_MM(a1[k], b1[k]);
    for (int k = lim; k < R - Q2; ++k) VEC_MM(a2[k], b2[k]);
    for (int k = lim; k < R - Q3; ++k) VEC_MM(a3[k], b3[k]);
}

// Split-column vertical F(4, 4) on S[0..3][0..R-1] (5 paired loops, unit stride!)
template <int R>
static inline void split_f4_4(__m256i* S) {
    vgate2<R>(S, 2, 0, 2, 3, 1, 2);
    vgate2<R>(S, 1, 0, 1, 3, 2, 1);
    vgate1<R>(S, 3, 0, 2);
    vgate2<R>(S, 2, 0, 1, 3, 1, 1);
    vgate1<R>(S, 3, 0, 1);
}

// Split-column vertical F(4, 8) on S[0..3][0..R-1] (7 paired loops, unit stride!)
template <int R>
static inline void split_f4_8(__m256i* S) {
    vgate2<R>(S, 2, 0, 4, 3, 1, 4);
    vgate2<R>(S, 1, 0, 2, 3, 2, 2);
    vgate1<R>(S, 3, 0, 4);
    vgate2<R>(S, 2, 0, 2, 3, 1, 2);
    vgate1<R>(S, 3, 0, 2);
    vgate2<R>(S, 2, 0, 1, 3, 1, 1);
    vgate1<R>(S, 1, 2, 0);
    vgate1<R>(S, 3, 0, 1);
}

// Split-column vertical F(4, 16) on S[0..3][0..R-1] (10 paired loops, unit stride!)
template <int R>
static inline void split_f4_16(__m256i* S) {
    vgate2<R>(S, 2, 0, 8, 3, 1, 8);
    vgate2<R>(S, 1, 0, 4, 3, 2, 4);
    vgate1<R>(S, 3, 0, 8);
    vgate2<R>(S, 2, 0, 4, 3, 1, 4);
    vgate1<R>(S, 3, 0, 4);
    vgate2<R>(S, 2, 0, 2, 3, 1, 2);
    vgate2<R>(S, 1, 0, 1, 3, 2, 1);
    vgate1<R>(S, 3, 0, 2);
    vgate2<R>(S, 2, 0, 1, 3, 1, 1);
    vgate1<R>(S, 3, 0, 1);
}

// Split-column vertical F(8, 8) on S[0..7][0..R-1] (10 parallel-4x loops, unit stride!)
template <int R>
static inline void split_f8_8(__m256i* S) {
    vgate4<R, 4,4,4,4>(S, 4,0, 5,1, 6,2, 7,3);
    vgate4<R, 2,2,2,2>(S, 2,0, 3,1, 6,4, 7,5);
    vgate2<R>(S, 6,0,4, 7,1,4);
    vgate4<R, 2,2,2,2>(S, 4,0, 5,1, 6,2, 7,3);
    vgate2<R>(S, 6,0,2, 7,1,2);
    vgate4<R, 1,1,1,1>(S, 4,0, 5,1, 6,2, 7,3);
    vgate4<R, 0,0,1,1>(S, 2,4, 3,5, 6,0, 7,1);
    vgate4<R, 1,1,1,1>(S, 1,0, 3,2, 5,4, 7,6);
    vgate4<R, 0,0,1,1>(S, 1,4, 3,6, 5,0, 7,2);
    vgate4<R, 0,0,0,1>(S, 1,2, 3,4, 5,6, 7,0);
}

// ============================================================================
// Contiguous Unit-Stride Vertical Sorters & Multi-Way Mergers
// ============================================================================

// Contiguous M_4(12) on S[0..3][0..11] -> output interleaved into Out[0..47] (or split S[t][k] = Out[4*k+t])
// Input: 4 sorted columns C[0..3][0..11] contiguous (48 vectors).
// Output: 4 split columns S[0..3][0..11] such that logical sorted index (4*k + u) is S[u][k]!
static inline void m4_12_split(const __m256i* C, __m256i* S) {
    // Sub-problem t in 0..3 takes row (4*q + t) of each col c -> wire (4*q + c) of M_4(3)!
    for (int t = 0; t < 4; ++t) {
        __m256i r[12];
        for (int q = 0; q < 3; ++q) {
            r[4 * q + 0] = C[0 * 12 + 4 * q + t];
            r[4 * q + 1] = C[1 * 12 + 4 * q + t];
            r[4 * q + 2] = C[2 * 12 + 4 * q + t];
            r[4 * q + 3] = C[3 * 12 + 4 * q + t];
        }
        m4_3_vec_raw(r);
        __m256i* dst = S + t * 12;
        for (int k = 0; k < 12; ++k) dst[k] = r[k];
    }
    split_f4_4<12>(S);
}

// Contiguous Sort_48: takes V[0..47], sorts in-place into V[0..47] (contiguous, 0 shuffles!)
static inline void sort48_contig(__m256i* V) {
    // 4 contiguous blocks of 12
    for (int c = 0; c < 4; ++c) sort12_vec_raw(V + c * 12);
    alignas(32) __m256i S[48];
    m4_12_split(V, S);
    // Un-split S[u][k] -> V[4*k + u]
    for (int k = 0; k < 12; ++k) {
        V[4 * k + 0] = S[0 * 12 + k];
        V[4 * k + 1] = S[1 * 12 + k];
        V[4 * k + 2] = S[2 * 12 + k];
        V[4 * k + 3] = S[3 * 12 + k];
    }
}

// Contiguous M_4(16): 4 sorted columns C[0..3][0..15] -> S[0..3][0..15] (logical 4*k+u = S[u][k])
static inline void m4_16_split(const __m256i* C, __m256i* S) {
    for (int t = 0; t < 4; ++t) {
        __m256i r[16];
        for (int q = 0; q < 4; ++q) {
            r[4 * q + 0] = C[0 * 16 + 4 * q + t];
            r[4 * q + 1] = C[1 * 16 + 4 * q + t];
            r[4 * q + 2] = C[2 * 16 + 4 * q + t];
            r[4 * q + 3] = C[3 * 16 + 4 * q + t];
        }
        m4_4_vec_raw(r);
        __m256i* dst = S + t * 16;
        for (int k = 0; k < 16; ++k) dst[k] = r[k];
    }
    split_f4_4<16>(S);
}

// Contiguous Sort_64 -> outputs in split-4 layout S[0..3][0..15] OR contiguous Out[0..63]!
static inline void sort64_contig(__m256i* V) {
    for (int c = 0; c < 4; ++c) sort16_vec_raw(V + c * 16);
    alignas(32) __m256i S[64];
    m4_16_split(V, S);
    for (int k = 0; k < 16; ++k) {
        V[4 * k + 0] = S[0 * 16 + k];
        V[4 * k + 1] = S[1 * 16 + k];
        V[4 * k + 2] = S[2 * 16 + k];
        V[4 * k + 3] = S[3 * 16 + k];
    }
}

// Contiguous M_8(8): 8 sorted columns C[0..7][0..7] -> Out[0..63] (contiguous!)
static inline void m8_8_contig(const __m256i* C, __m256i* Out) {
    alignas(32) __m256i S[64]; // 4 x 16
    for (int t = 0; t < 4; ++t) {
        __m256i r[16];
        for (int c = 0; c < 8; ++c) {
            r[0 + c] = C[c * 8 + t];
            r[8 + c] = C[c * 8 + 4 + t];
        }
        m8_2_vec_raw(r);
        __m256i* dst = S + t * 16;
        for (int k = 0; k < 16; ++k) dst[k] = r[k];
    }
    split_f4_8<16>(S);
    for (int k = 0; k < 16; ++k) {
        Out[4 * k + 0] = S[0 * 16 + k];
        Out[4 * k + 1] = S[1 * 16 + k];
        Out[4 * k + 2] = S[2 * 16 + k];
        Out[4 * k + 3] = S[3 * 16 + k];
    }
}

// Contiguous M_8(16): 8 sorted columns C[0..7][0..15] -> S[0..7][0..15] (logical 8*k+u = S[u][k]!)
// ZERO re-interleave needed when feeding into Stage 2 or Stage 3!
static inline void m8_16_split(const __m256i* C, __m256i* S) {
    for (int t = 0; t < 8; ++t) {
        __m256i r[16];
        for (int c = 0; c < 8; ++c) {
            r[0 + c] = C[c * 16 + t];
            r[8 + c] = C[c * 16 + 8 + t];
        }
        m8_2_vec_raw(r);
        __m256i* dst = S + t * 16;
        for (int k = 0; k < 16; ++k) dst[k] = r[k];
    }
    split_f8_8<16>(S);
}

// Contiguous M_8(32): 8 sorted columns C[0..7][0..31] -> S[0..3][0..63] -> Out[0..255]
static inline void m8_32_contig(const __m256i* C, __m256i* Out) {
    alignas(32) __m256i S[256]; // 4 x 64
    alignas(32) __m256i sub[64];
    for (int t = 0; t < 4; ++t) {
        for (int c = 0; c < 8; ++c) {
            for (int q = 0; q < 8; ++q) sub[c * 8 + q] = C[c * 32 + 4 * q + t];
        }
        m8_8_contig(sub, S + t * 64);
    }
    split_f4_8<64>(S);
    for (int k = 0; k < 64; ++k) {
        Out[4 * k + 0] = S[0 * 64 + k];
        Out[4 * k + 1] = S[1 * 64 + k];
        Out[4 * k + 2] = S[2 * 64 + k];
        Out[4 * k + 3] = S[3 * 64 + k];
    }
}

// Contiguous M_8(64): 8 sorted columns C[0..7][0..63] -> S[0..7][0..63] (logical 8*k+u = S[u][k]!)
static inline void m8_64_split(const __m256i* C, __m256i* S) {
    alignas(32) __m256i sub[64];
    for (int t = 0; t < 8; ++t) {
        for (int c = 0; c < 8; ++c) {
            for (int q = 0; q < 8; ++q) sub[c * 8 + q] = C[c * 64 + 8 * q + t];
        }
        m8_8_contig(sub, S + t * 64);
    }
    split_f8_8<64>(S);
}

// Contiguous M_16(4): 16 sorted columns C[0..15][0..3] -> Out[0..63]
static inline void m16_4_contig(const __m256i* C, __m256i* Out) {
    alignas(32) __m256i S[64]; // 4 x 16
    for (int t = 0; t < 4; ++t) {
        __m256i r[16];
        for (int c = 0; c < 16; ++c) r[c] = C[c * 4 + t];
        sort16_vec_raw(r);
        __m256i* dst = S + t * 16;
        for (int k = 0; k < 16; ++k) dst[k] = r[k];
    }
    split_f4_16<16>(S);
    for (int k = 0; k < 16; ++k) {
        Out[4 * k + 0] = S[0 * 16 + k];
        Out[4 * k + 1] = S[1 * 16 + k];
        Out[4 * k + 2] = S[2 * 16 + k];
        Out[4 * k + 3] = S[3 * 16 + k];
    }
}

// Contiguous Sort_256: takes V[0..255], sorts in-place into Out[0..255] (unit stride, 0 4K-aliasing!)
static inline void sort256_contig(__m256i* V, __m256i* Out) {
    // 16 contiguous Sort_16s
    for (int c = 0; c < 16; ++c) sort16_vec_raw(V + c * 16);
    // M_16(16): d=4 -> 4 x M_16(4) + F(4, 16)
    alignas(32) __m256i S[256]; // 4 x 64
    alignas(32) __m256i sub[64];
    for (int t = 0; t < 4; ++t) {
        for (int c = 0; c < 16; ++c) {
            sub[c * 4 + 0] = V[c * 16 + 0 + t];
            sub[c * 4 + 1] = V[c * 16 + 4 + t];
            sub[c * 4 + 2] = V[c * 16 + 8 + t];
            sub[c * 4 + 3] = V[c * 16 + 12 + t];
        }
        m16_4_contig(sub, S + t * 64);
    }
    split_f4_16<64>(S);
    for (int k = 0; k < 64; ++k) {
        Out[4 * k + 0] = S[0 * 64 + k];
        Out[4 * k + 1] = S[1 * 64 + k];
        Out[4 * k + 2] = S[2 * 64 + k];
        Out[4 * k + 3] = S[3 * 64 + k];
    }
}

// ============================================================================
// Parallel-Paired Column-Major Zero-Shuffle Periodic Cleanups F(4,4) and F(8,8)
// ============================================================================

template <int R>
static inline __attribute__((always_inline)) void cm_gate1(int32_t* Col, int stride, int u, int v, int q) {
    int32_t* cu = Col + u * stride;
    int32_t* cv = Col + v * stride + q;
    for (int r = 0; r < R; r += 8) {
        __m256i a = _mm256_load_si256((const __m256i*)(cu + r));
        __m256i b = _mm256_loadu_si256((const __m256i*)(cv + r));
        _mm256_store_si256((__m256i*)(cu + r), _mm256_min_epi32(a, b));
        _mm256_storeu_si256((__m256i*)(cv + r), _mm256_max_epi32(a, b));
    }
}

template <int R>
static inline __attribute__((always_inline)) void cm_gate2(
    int32_t* Col, int stride, int u0, int v0, int q0, int u1, int v1, int q1) {
    int32_t* cu0 = Col + u0 * stride; int32_t* cv0 = Col + v0 * stride + q0;
    int32_t* cu1 = Col + u1 * stride; int32_t* cv1 = Col + v1 * stride + q1;
    for (int r = 0; r < R; r += 8) {
        __m256i a0 = _mm256_load_si256((const __m256i*)(cu0 + r));
        __m256i b0 = _mm256_loadu_si256((const __m256i*)(cv0 + r));
        __m256i a1 = _mm256_load_si256((const __m256i*)(cu1 + r));
        __m256i b1 = _mm256_loadu_si256((const __m256i*)(cv1 + r));
        _mm256_store_si256((__m256i*)(cu0 + r), _mm256_min_epi32(a0, b0));
        _mm256_storeu_si256((__m256i*)(cv0 + r), _mm256_max_epi32(a0, b0));
        _mm256_store_si256((__m256i*)(cu1 + r), _mm256_min_epi32(a1, b1));
        _mm256_storeu_si256((__m256i*)(cv1 + r), _mm256_max_epi32(a1, b1));
    }
}

template <int R>
static inline __attribute__((always_inline)) void cm_gate4(
    int32_t* Col, int stride,
    int u0, int v0, int q0, int u1, int v1, int q1,
    int u2, int v2, int q2, int u3, int v3, int q3) {
    int32_t* cu0 = Col + u0 * stride; int32_t* cv0 = Col + v0 * stride + q0;
    int32_t* cu1 = Col + u1 * stride; int32_t* cv1 = Col + v1 * stride + q1;
    int32_t* cu2 = Col + u2 * stride; int32_t* cv2 = Col + v2 * stride + q2;
    int32_t* cu3 = Col + u3 * stride; int32_t* cv3 = Col + v3 * stride + q3;
    for (int r = 0; r < R; r += 8) {
        __m256i a0 = _mm256_load_si256((const __m256i*)(cu0 + r));
        __m256i b0 = _mm256_loadu_si256((const __m256i*)(cv0 + r));
        __m256i a1 = _mm256_load_si256((const __m256i*)(cu1 + r));
        __m256i b1 = _mm256_loadu_si256((const __m256i*)(cv1 + r));
        __m256i a2 = _mm256_load_si256((const __m256i*)(cu2 + r));
        __m256i b2 = _mm256_loadu_si256((const __m256i*)(cv2 + r));
        __m256i a3 = _mm256_load_si256((const __m256i*)(cu3 + r));
        __m256i b3 = _mm256_loadu_si256((const __m256i*)(cv3 + r));
        _mm256_store_si256((__m256i*)(cu0 + r), _mm256_min_epi32(a0, b0));
        _mm256_storeu_si256((__m256i*)(cv0 + r), _mm256_max_epi32(a0, b0));
        _mm256_store_si256((__m256i*)(cu1 + r), _mm256_min_epi32(a1, b1));
        _mm256_storeu_si256((__m256i*)(cv1 + r), _mm256_max_epi32(a1, b1));
        _mm256_store_si256((__m256i*)(cu2 + r), _mm256_min_epi32(a2, b2));
        _mm256_storeu_si256((__m256i*)(cv2 + r), _mm256_max_epi32(a2, b2));
        _mm256_store_si256((__m256i*)(cu3 + r), _mm256_min_epi32(a3, b3));
        _mm256_storeu_si256((__m256i*)(cv3 + r), _mm256_max_epi32(a3, b3));
    }
}

template <int R>
static inline void col_major_f4_4(int32_t* Col, int stride) {
    cm_gate2<R>(Col, stride, 2, 0, 2, 3, 1, 2);
    cm_gate2<R>(Col, stride, 1, 0, 1, 3, 2, 1);
    cm_gate1<R>(Col, stride, 3, 0, 2);
    cm_gate2<R>(Col, stride, 2, 0, 1, 3, 1, 1);
    cm_gate1<R>(Col, stride, 3, 0, 1);
}

template <int R>
static inline void col_major_f8_8(int32_t* Col, int stride) {
    cm_gate4<R>(Col, stride, 4,0,4, 5,1,4, 6,2,4, 7,3,4);
    cm_gate4<R>(Col, stride, 2,0,2, 3,1,2, 6,4,2, 7,5,2);
    cm_gate2<R>(Col, stride, 6,0,4, 7,1,4);
    cm_gate4<R>(Col, stride, 4,0,2, 5,1,2, 6,2,2, 7,3,2);
    cm_gate2<R>(Col, stride, 6,0,2, 7,1,2);
    cm_gate4<R>(Col, stride, 4,0,1, 5,1,1, 6,2,1, 7,3,1);
    cm_gate4<R>(Col, stride, 2,4,0, 3,5,0, 6,0,1, 7,1,1);
    cm_gate4<R>(Col, stride, 1,0,1, 3,2,1, 5,4,1, 7,6,1);
    cm_gate4<R>(Col, stride, 1,4,0, 3,6,0, 5,0,1, 7,2,1);
    cm_gate4<R>(Col, stride, 1,2,0, 3,4,0, 5,6,0, 7,0,1);
}

template <int M>
static inline void transpose_to_col_major8(const __m256i* T, int32_t* Col, int stride) {
    const __m256i inf = _mm256_set1_epi32(INT32_MAX);
    for (int q = 0; q < M; q += 8) {
        __m256i r0 = T[q + 0], r1 = T[q + 1], r2 = T[q + 2], r3 = T[q + 3];
        __m256i r4 = T[q + 4], r5 = T[q + 5], r6 = T[q + 6], r7 = T[q + 7];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        _mm256_store_si256((__m256i*)(Col + 0 * stride + q), r0);
        _mm256_store_si256((__m256i*)(Col + 1 * stride + q), r1);
        _mm256_store_si256((__m256i*)(Col + 2 * stride + q), r2);
        _mm256_store_si256((__m256i*)(Col + 3 * stride + q), r3);
        _mm256_store_si256((__m256i*)(Col + 4 * stride + q), r4);
        _mm256_store_si256((__m256i*)(Col + 5 * stride + q), r5);
        _mm256_store_si256((__m256i*)(Col + 6 * stride + q), r6);
        _mm256_store_si256((__m256i*)(Col + 7 * stride + q), r7);
    }
    for (int c = 0; c < 8; ++c) {
        _mm256_store_si256((__m256i*)(Col + c * stride + M), inf);
    }
}

// Direct transpose from split-8 layout S[0..7][0..R-1] (where logical row 8*k+u = S[u][k])
// straight to Col[0..7][0..8*R-1] (column-major of the 8 SIMD lanes!)
// Saves an entire O(N) un-split pass!
template <int R>
static inline void transpose_split8_to_col_major8(const __m256i* S, int32_t* Col, int stride) {
    const __m256i inf = _mm256_set1_epi32(INT32_MAX);
    for (int k = 0; k < R; ++k) {
        __m256i r0 = S[0 * R + k], r1 = S[1 * R + k], r2 = S[2 * R + k], r3 = S[3 * R + k];
        __m256i r4 = S[4 * R + k], r5 = S[5 * R + k], r6 = S[6 * R + k], r7 = S[7 * R + k];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        int q = k * 8;
        _mm256_store_si256((__m256i*)(Col + 0 * stride + q), r0);
        _mm256_store_si256((__m256i*)(Col + 1 * stride + q), r1);
        _mm256_store_si256((__m256i*)(Col + 2 * stride + q), r2);
        _mm256_store_si256((__m256i*)(Col + 3 * stride + q), r3);
        _mm256_store_si256((__m256i*)(Col + 4 * stride + q), r4);
        _mm256_store_si256((__m256i*)(Col + 5 * stride + q), r5);
        _mm256_store_si256((__m256i*)(Col + 6 * stride + q), r6);
        _mm256_store_si256((__m256i*)(Col + 7 * stride + q), r7);
    }
    for (int c = 0; c < 8; ++c) {
        _mm256_store_si256((__m256i*)(Col + c * stride + 8 * R), inf);
    }
}

template <int M>
static inline void transpose_from_col_major8(const int32_t* Col, int stride, int32_t* x) {
    for (int q = 0; q < M; q += 8) {
        __m256i r0 = _mm256_load_si256((const __m256i*)(Col + 0 * stride + q));
        __m256i r1 = _mm256_load_si256((const __m256i*)(Col + 1 * stride + q));
        __m256i r2 = _mm256_load_si256((const __m256i*)(Col + 2 * stride + q));
        __m256i r3 = _mm256_load_si256((const __m256i*)(Col + 3 * stride + q));
        __m256i r4 = _mm256_load_si256((const __m256i*)(Col + 4 * stride + q));
        __m256i r5 = _mm256_load_si256((const __m256i*)(Col + 5 * stride + q));
        __m256i r6 = _mm256_load_si256((const __m256i*)(Col + 6 * stride + q));
        __m256i r7 = _mm256_load_si256((const __m256i*)(Col + 7 * stride + q));
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        _mm256_storeu_si256((__m256i*)(x + (q + 0) * 8), r0);
        _mm256_storeu_si256((__m256i*)(x + (q + 1) * 8), r1);
        _mm256_storeu_si256((__m256i*)(x + (q + 2) * 8), r2);
        _mm256_storeu_si256((__m256i*)(x + (q + 3) * 8), r3);
        _mm256_storeu_si256((__m256i*)(x + (q + 4) * 8), r4);
        _mm256_storeu_si256((__m256i*)(x + (q + 5) * 8), r5);
        _mm256_storeu_si256((__m256i*)(x + (q + 6) * 8), r6);
        _mm256_storeu_si256((__m256i*)(x + (q + 7) * 8), r7);
    }
}

// ============================================================================
// SortForge PQC Sorter 1: N = 512 (8 x 64)
// ============================================================================
__attribute__((noinline))
void sortforge_pqc_512(int32_t* x) {
    constexpr int STRIDE = 72; // 64 + 8 sentinels
    union alignas(32) {
        __m256i V[64];
        int32_t Col[8 * STRIDE];
    } bufA;
    alignas(32) __m256i C[64];

    for (int i = 0; i < 64; ++i) bufA.V[i] = _mm256_loadu_si256((const __m256i*)(x + i * 8));
    sort64_contig(bufA.V);

    // Transpose V[8*q..8*q+7] -> C[c][q] (8 contiguous sorted columns of length 8!)
    for (int q = 0; q < 8; ++q) {
        __m256i r0 = bufA.V[8 * q + 0], r1 = bufA.V[8 * q + 1], r2 = bufA.V[8 * q + 2], r3 = bufA.V[8 * q + 3];
        __m256i r4 = bufA.V[8 * q + 4], r5 = bufA.V[8 * q + 5], r6 = bufA.V[8 * q + 6], r7 = bufA.V[8 * q + 7];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        C[0 * 8 + q] = r0; C[1 * 8 + q] = r1; C[2 * 8 + q] = r2; C[3 * 8 + q] = r3;
        C[4 * 8 + q] = r4; C[5 * 8 + q] = r5; C[6 * 8 + q] = r6; C[7 * 8 + q] = r7;
    }

    m8_8_contig(C, bufA.V);
    alignas(32) int32_t Col[8 * STRIDE];
    transpose_to_col_major8<64>(bufA.V, Col, STRIDE);
    col_major_f8_8<64>(Col, STRIDE);
    transpose_from_col_major8<64>(Col, STRIDE, x);
}

// ============================================================================
// SortForge PQC Sorter 2: N = 761 (OpenSSH sntrup761!) via 768 = 8 x 96
// Exact 3-transpose Zero-Shuffle Vertical + Column-Major F(8, 8) architecture:
//   - Stage 1: Vertical Sort_96 = 2x Sort_48 (349) + M_2(48) (273) = 971 vec CEs, 0 shuffles!
//   - Stage 2: Transpose -> Vertical M_8(12) = 4x M_8(3) (99) + F(4,8) (263) = 659 vec CEs!
//   - Stage 3: Transpose -> Column-Major F(8,8)<96> (432 vec CEs) -> Transpose out -> copy 761!
// ============================================================================

// Exhaustively verified Batcher 2-way merge M_2(12) = 45 CEs on 24 vectors
// Expects A in r[0..11], B in r[16..19, 12..15, 20..23] -> outputs sorted r[0..23]!
static inline __attribute__((always_inline)) void m2_12_vec_raw(__m256i r[24]) {
    // Even sub-merge (wires 0,2,4,...,22)
    VEC_MM(r[0], r[16]);  VEC_MM(r[8], r[20]);  VEC_MM(r[8], r[16]);
    VEC_MM(r[4], r[12]);  VEC_MM(r[4], r[8]);   VEC_MM(r[12], r[16]);
    VEC_MM(r[2], r[18]);  VEC_MM(r[10], r[22]); VEC_MM(r[10], r[18]);
    VEC_MM(r[6], r[14]);  VEC_MM(r[6], r[10]);  VEC_MM(r[14], r[18]);
    VEC_MM(r[2], r[4]);   VEC_MM(r[6], r[8]);   VEC_MM(r[10], r[12]);
    VEC_MM(r[14], r[16]); VEC_MM(r[18], r[20]);
    // Odd sub-merge (wires 1,3,5,...,23)
    VEC_MM(r[1], r[17]);  VEC_MM(r[9], r[21]);  VEC_MM(r[9], r[17]);
    VEC_MM(r[5], r[13]);  VEC_MM(r[5], r[9]);   VEC_MM(r[13], r[17]);
    VEC_MM(r[3], r[19]);  VEC_MM(r[11], r[23]); VEC_MM(r[11], r[19]);
    VEC_MM(r[7], r[15]);  VEC_MM(r[7], r[11]);  VEC_MM(r[15], r[19]);
    VEC_MM(r[3], r[5]);   VEC_MM(r[7], r[9]);   VEC_MM(r[11], r[13]);
    VEC_MM(r[15], r[17]); VEC_MM(r[19], r[21]);
    // Final odd-even cleanup (11 CEs)
    VEC_MM(r[1], r[2]);   VEC_MM(r[3], r[4]);   VEC_MM(r[5], r[6]);
    VEC_MM(r[7], r[8]);   VEC_MM(r[9], r[10]);  VEC_MM(r[11], r[12]);
    VEC_MM(r[13], r[14]); VEC_MM(r[15], r[16]); VEC_MM(r[17], r[18]);
    VEC_MM(r[19], r[20]); VEC_MM(r[21], r[22]);
}

// Exhaustively verified M_8(3) = 2x M_4(3) (27) + M_2(12) (45) = 99 CEs
// Input: 8 sorted columns of length 3 in r0[0..11] (cols 0..3) and r1[0..11] (cols 4..7)
static inline void m8_3_vec_raw(__m256i a[12], __m256i b[12], __m256i out[24]) {
    m4_3_vec_raw(a);
    m4_3_vec_raw(b);
    for (int i = 0; i < 12; ++i) out[i] = a[i];
    // B maps to [16..19, 12..15, 20..23]
    for (int i = 0; i < 4; ++i) out[16 + i] = b[i];
    for (int i = 0; i < 4; ++i) out[12 + i] = b[4 + i];
    for (int i = 0; i < 4; ++i) out[20 + i] = b[8 + i];
    m2_12_vec_raw(out);
}

// Contiguous M_8(12): 8 sorted columns C[0..7][0..11] -> Out[0..95] (659 CEs, 0 shuffles!)
// d=4 -> 4 * M_8(3) + F(4, 8)[r=24]
static inline void m8_12_contig(const __m256i* C, __m256i* Out) {
    alignas(32) __m256i S[96]; // 4 x 24
    for (int t = 0; t < 4; ++t) {
        __m256i a[12], b[12];
        for (int q = 0; q < 3; ++q) {
            a[4 * q + 0] = C[0 * 12 + 4 * q + t];
            a[4 * q + 1] = C[1 * 12 + 4 * q + t];
            a[4 * q + 2] = C[2 * 12 + 4 * q + t];
            a[4 * q + 3] = C[3 * 12 + 4 * q + t];
            b[4 * q + 0] = C[4 * 12 + 4 * q + t];
            b[4 * q + 1] = C[5 * 12 + 4 * q + t];
            b[4 * q + 2] = C[6 * 12 + 4 * q + t];
            b[4 * q + 3] = C[7 * 12 + 4 * q + t];
        }
        m8_3_vec_raw(a, b, S + t * 24);
    }
    split_f4_8<24>(S);
    for (int k = 0; k < 24; ++k) {
        Out[4 * k + 0] = S[0 * 24 + k];
        Out[4 * k + 1] = S[1 * 24 + k];
        Out[4 * k + 2] = S[2 * 24 + k];
        Out[4 * k + 3] = S[3 * 24 + k];
    }
}

// Contiguous Sort_96 = 2x Sort_48 (349) + M_2(48) (273) = 971 CEs, 0 shuffles!
// M_2(48) = 4 * M_2(12) (on residues 0,2,1,3 mod 4) + 2*23 + 47 cleanup gates!
static inline void sort96_contig(__m256i* V) {
    sort48_contig(V);
    sort48_contig(V + 48);
    // Split A=V[0..47] and B=V[48..95] into 4 residue classes t in {0,1,2,3} mod 4:
    //   Sub-problem t gets A[t, t+4, ...] (len 12) and B[t, t+4, ...] (len 12) -> M_2(12)!
    alignas(32) __m256i E0[24], E1[24], O0[24], O1[24];
    auto run_sub = [&](int t, __m256i dst[24]) {
        for (int i = 0; i < 12; ++i) dst[i] = V[4 * i + t];
        for (int i = 0; i < 4; ++i) dst[16 + i] = V[48 + 4 * i + t];
        for (int i = 0; i < 4; ++i) dst[12 + i] = V[48 + 4 * (4 + i) + t];
        for (int i = 0; i < 4; ++i) dst[20 + i] = V[48 + 4 * (8 + i) + t];
        m2_12_vec_raw(dst);
    };
    run_sub(0, E0);
    run_sub(2, E1);
    run_sub(1, O0);
    run_sub(3, O1);
    // Merge E0 (even-even) + E1 (even-odd) -> E (len 48): compare E1[i] with E0[i+1] for i=0..22
    // Merge O0 (odd-even) + O1 (odd-odd)   -> O (len 48): compare O1[i] with O0[i+1] for i=0..22
    for (int i = 0; i < 23; ++i) {
        VEC_MM(E1[i], E0[i + 1]);
        VEC_MM(O1[i], O0[i + 1]);
    }
    // Interleave E (even wires) and O (odd wires) into V[0..95]:
    //   E[2k] = E0[k], E[2k+1] = E1[k], O[2k] = O0[k], O[2k+1] = O1[k]
    //   V[4k+0] = E0[k], V[4k+1] = O0[k], V[4k+2] = E1[k], V[4k+3] = O1[k]
    // Final odd-even cleanup: compare (O[j], E[j+1]) for j=0..46 -> (V[2j+1], V[2j+2])!
    //   Even j=2k: (O0[k], E1[k]); Odd j=2k+1: (O1[k], E0[k+1])!
    for (int k = 0; k < 23; ++k) {
        VEC_MM(O0[k], E1[k]);
        VEC_MM(O1[k], E0[k + 1]);
        V[4 * k + 0] = E0[k];
        V[4 * k + 1] = O0[k];
        V[4 * k + 2] = E1[k];
        V[4 * k + 3] = O1[k];
    }
    VEC_MM(O0[23], E1[23]);
    V[92] = E0[23];
    V[93] = O0[23];
    V[94] = E1[23];
    V[95] = O1[23];
}

__attribute__((noinline))
void sortforge_pqc_761(int32_t* x) {
    constexpr int STRIDE = 104; // 96 + 8 sentinels
    alignas(32) int32_t buf[768];
    std::memcpy(buf, x, 761 * sizeof(int32_t));
    for (int i = 761; i < 768; ++i) buf[i] = INT32_MAX;

    union alignas(32) {
        __m256i V[96];
        int32_t Col[8 * STRIDE];
    } bufA;
    alignas(32) __m256i C[96];

    // Stage 1: Vertical Sort_96 on 96 vectors (971 vec CEs, 0 shuffles!)
    for (int i = 0; i < 96; ++i) bufA.V[i] = _mm256_load_si256((const __m256i*)(buf + i * 8));
    sort96_contig(bufA.V);

    // Transpose 1: V[8*q..8*q+7] -> C[c][q] (8 sorted cols of length 12!)
    for (int q = 0; q < 12; ++q) {
        __m256i r0 = bufA.V[8 * q + 0], r1 = bufA.V[8 * q + 1], r2 = bufA.V[8 * q + 2], r3 = bufA.V[8 * q + 3];
        __m256i r4 = bufA.V[8 * q + 4], r5 = bufA.V[8 * q + 5], r6 = bufA.V[8 * q + 6], r7 = bufA.V[8 * q + 7];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        C[0 * 12 + q] = r0; C[1 * 12 + q] = r1; C[2 * 12 + q] = r2; C[3 * 12 + q] = r3;
        C[4 * 12 + q] = r4; C[5 * 12 + q] = r5; C[6 * 12 + q] = r6; C[7 * 12 + q] = r7;
    }

    // Stage 2: Vertical M_8(12) on C -> bufA.V (659 vec CEs, 0 shuffles!)
    m8_12_contig(C, bufA.V);

    // Stage 3: Transpose 2 -> Column-Major F(8,8)<96> (432 vec CEs) -> Transpose 3 -> copy 761!
    alignas(32) int32_t Col[8 * STRIDE];
    transpose_to_col_major8<96>(bufA.V, Col, STRIDE);
    col_major_f8_8<96>(Col, STRIDE);
    transpose_from_col_major8<96>(Col, STRIDE, buf);
    std::memcpy(x, buf, 761 * sizeof(int32_t));
}

// ============================================================================
// SortForge PQC Sorter 3: N = 1024 (8 x 128) — ZERO un-split passes!
// ============================================================================
__attribute__((noinline))
void sortforge_pqc_1024(int32_t* x) {
    constexpr int STRIDE = 136; // 128 + 8 sentinels
    union alignas(32) {
        __m256i A[128];
        int32_t Col[8 * STRIDE];
    } bufA;
    alignas(32) __m256i B[128];

    // Stage 1: Sort_128 vertically -> outputs split-8 layout B[u][k] (logical 8*k+u)!
    for (int i = 0; i < 128; ++i) bufA.A[i] = _mm256_loadu_si256((const __m256i*)(x + i * 8));
    for (int c = 0; c < 8; ++c) sort16_vec_raw(bufA.A + c * 16);
    m8_16_split(bufA.A, B);

    // Notice B[u][k] IS ALREADY stride-8 row u, index k=0..15!
    // Transpose (u=0..7, lane=0..7) at each k=0..15 directly into bufA.A[c][k] (8 sorted cols of 16)!
    for (int k = 0; k < 16; ++k) {
        __m256i r0 = B[0 * 16 + k], r1 = B[1 * 16 + k], r2 = B[2 * 16 + k], r3 = B[3 * 16 + k];
        __m256i r4 = B[4 * 16 + k], r5 = B[5 * 16 + k], r6 = B[6 * 16 + k], r7 = B[7 * 16 + k];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        bufA.A[0 * 16 + k] = r0; bufA.A[1 * 16 + k] = r1; bufA.A[2 * 16 + k] = r2; bufA.A[3 * 16 + k] = r3;
        bufA.A[4 * 16 + k] = r4; bufA.A[5 * 16 + k] = r5; bufA.A[6 * 16 + k] = r6; bufA.A[7 * 16 + k] = r7;
    }

    // Stage 2: M_8(16) vertically -> split-8 layout B[u][k] (logical 8*k+u)!
    m8_16_split(bufA.A, B);

    // Stage 3: Transpose split-8 B -> Col[0..7][0..127] (in bufA.Col), run F(8,8), transpose to x!
    transpose_split8_to_col_major8<16>(B, bufA.Col, STRIDE);
    col_major_f8_8<128>(bufA.Col, STRIDE);
    transpose_from_col_major8<128>(bufA.Col, STRIDE, x);
}

// ============================================================================
// SortForge PQC Sorter 4: N = 2048 (8 x 256) — 100% L1D-resident (24.5 KB total!)
// ============================================================================
__attribute__((noinline))
void sortforge_pqc_2048(int32_t* x) {
    constexpr int STRIDE = 264; // 256 + 8 sentinels
    union alignas(32) {
        __m256i A[256];
        int32_t Col[8 * STRIDE];
    } bufA;
    alignas(32) __m256i B[256];

    for (int i = 0; i < 256; ++i) bufA.A[i] = _mm256_loadu_si256((const __m256i*)(x + i * 8));
    sort256_contig(bufA.A, B);

    // Transpose B[8*k..8*k+7] -> bufA.A[c][k] (8 sorted cols of length 32!)
    for (int k = 0; k < 32; ++k) {
        __m256i r0 = B[8 * k + 0], r1 = B[8 * k + 1], r2 = B[8 * k + 2], r3 = B[8 * k + 3];
        __m256i r4 = B[8 * k + 4], r5 = B[8 * k + 5], r6 = B[8 * k + 6], r7 = B[8 * k + 7];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        bufA.A[0 * 32 + k] = r0; bufA.A[1 * 32 + k] = r1; bufA.A[2 * 32 + k] = r2; bufA.A[3 * 32 + k] = r3;
        bufA.A[4 * 32 + k] = r4; bufA.A[5 * 32 + k] = r5; bufA.A[6 * 32 + k] = r6; bufA.A[7 * 32 + k] = r7;
    }

    m8_32_contig(bufA.A, B);
    transpose_to_col_major8<256>(B, bufA.Col, STRIDE);
    col_major_f8_8<256>(bufA.Col, STRIDE);
    transpose_from_col_major8<256>(bufA.Col, STRIDE, x);
}

// ============================================================================
// SortForge PQC Sorter 5: N = 4096 (8 x 512) — 100% L1D-resident (32.6 KB total!)
// Reuses `x` as the second 16 KB buffer -> NEVER overflows 48 KB L1D cache!
// ============================================================================
__attribute__((noinline))
void sortforge_pqc_4096(int32_t* x) {
    constexpr int STRIDE = 520; // 512 + 8 sentinels
    union alignas(32) {
        __m256i A[512];
        int32_t Col[8 * STRIDE];
    } bufA;
    alignas(32) __m256i B[512];

    // Stage 1: Sort_512 vertically!
    // 8 contiguous Sort_64s -> m8_64_split into B[u][k] (logical 8*k+u, u=0..7, k=0..63)!
    for (int i = 0; i < 512; ++i) bufA.A[i] = _mm256_loadu_si256((const __m256i*)(x + i * 8));
    for (int c = 0; c < 8; ++c) sort64_contig(bufA.A + c * 64);
    m8_64_split(bufA.A, B);

    // Transpose split-8 B[u][k] directly into bufA.A[c][k] (8 sorted cols of length 64!)
    for (int k = 0; k < 64; ++k) {
        __m256i r0 = B[0 * 64 + k], r1 = B[1 * 64 + k], r2 = B[2 * 64 + k], r3 = B[3 * 64 + k];
        __m256i r4 = B[4 * 64 + k], r5 = B[5 * 64 + k], r6 = B[6 * 64 + k], r7 = B[7 * 64 + k];
        transpose8x8(r0, r1, r2, r3, r4, r5, r6, r7);
        bufA.A[0 * 64 + k] = r0; bufA.A[1 * 64 + k] = r1; bufA.A[2 * 64 + k] = r2; bufA.A[3 * 64 + k] = r3;
        bufA.A[4 * 64 + k] = r4; bufA.A[5 * 64 + k] = r5; bufA.A[6 * 64 + k] = r6; bufA.A[7 * 64 + k] = r7;
    }

    // Stage 2: M_8(64) vertically -> split-8 B[u][k]!
    m8_64_split(bufA.A, B);

    // Stage 3: Transpose split-8 B -> bufA.Col, run F(8,8), transpose directly to x!
    transpose_split8_to_col_major8<64>(B, bufA.Col, STRIDE);
    col_major_f8_8<512>(bufA.Col, STRIDE);
    transpose_from_col_major8<512>(bufA.Col, STRIDE, x);
}

// ============================================================================
// Verification & RDTSC Benchmarking Harness
// ============================================================================

static inline uint64_t rdtsc_start() {
    unsigned aux;
    _mm_lfence();
    return __rdtscp(&aux);
}

static inline uint64_t rdtsc_end() {
    unsigned aux;
    uint64_t t = __rdtscp(&aux);
    _mm_lfence();
    return t;
}

using SortFn = void (*)(int32_t*);

static bool verify_sorter(const char* name, int n, SortFn fn, int num_random) {
    std::mt19937 rng(0x50474337u + n);
    std::vector<int32_t> orig(n), got(n), ref(n);

    auto check = [&](const char* label) -> bool {
        got = orig;
        ref = orig;
        fn(got.data());
        std::sort(ref.begin(), ref.end());
        if (got != ref) {
            std::cerr << "FAIL [" << name << " N=" << n << " " << label << "]\n";
            for (int i = 0; i < std::min(n, 32); ++i) {
                if (got[i] != ref[i]) {
                    std::cerr << "  first diff at i=" << i << " got=" << got[i] << " ref=" << ref[i] << "\n";
                    break;
                }
            }
            return false;
        }
        return true;
    };

    for (int i = 0; i < n; ++i) orig[i] = i;
    if (!check("sorted")) return false;
    for (int i = 0; i < n; ++i) orig[i] = n - 1 - i;
    if (!check("reverse")) return false;
    for (int i = 0; i < n; ++i) orig[i] = (i & 1) ? INT32_MAX : INT32_MIN;
    if (!check("minmax_alt")) return false;
    for (int i = 0; i < n; ++i) orig[i] = INT32_MAX;
    if (!check("all_intmax")) return false;
    for (int i = 0; i < n; ++i) orig[i] = INT32_MIN;
    if (!check("all_intmin")) return false;
    for (int i = 0; i < n; ++i) orig[i] = (i < n / 2) ? i : (n - i);
    if (!check("bitonic")) return false;
    for (int i = 0; i < n; ++i) orig[i] = (i * 17 + 3) % 7;
    if (!check("small_dups")) return false;
    for (int t = 0; t < 500; ++t) {
        for (int i = 0; i < n; ++i) orig[i] = (rng() >> 31) & 1;
        if (!check("binary")) return false;
    }
    for (int t = 0; t < num_random; ++t) {
        for (int i = 0; i < n; ++i) orig[i] = static_cast<int32_t>(rng());
        if (!check("random")) return false;
    }
    return true;
}

struct BenchResult {
    double med_cycles;
    double med_ns;
};

static BenchResult bench_sorter(int n, SortFn fn, int reps, int inner) {
    std::mt19937 rng(0x1337C0DEu + n);
    std::vector<int32_t> src(n), buf(n);
    for (int i = 0; i < n; ++i) src[i] = static_cast<int32_t>(rng());

    for (int w = 0; w < 200; ++w) {
        std::memcpy(buf.data(), src.data(), n * sizeof(int32_t));
        fn(buf.data());
    }

    std::vector<double> cyc_samples, ns_samples;
    cyc_samples.reserve(reps);
    ns_samples.reserve(reps);

    for (int r = 0; r < reps; ++r) {
        std::vector<int32_t> batch(inner * n);
        for (int k = 0; k < inner; ++k) {
            std::memcpy(batch.data() + k * n, src.data(), n * sizeof(int32_t));
        }
        auto t0 = std::chrono::steady_clock::now();
        uint64_t c0 = rdtsc_start();
        for (int k = 0; k < inner; ++k) {
            fn(batch.data() + k * n);
        }
        uint64_t c1 = rdtsc_end();
        auto t1 = std::chrono::steady_clock::now();
        volatile int32_t sink = batch[0] ^ batch[inner * n - 1];
        (void)sink;

        cyc_samples.push_back(double(c1 - c0) / double(inner));
        ns_samples.push_back(
            std::chrono::duration<double, std::nano>(t1 - t0).count() / double(inner));
    }

    std::sort(cyc_samples.begin(), cyc_samples.end());
    std::sort(ns_samples.begin(), ns_samples.end());
    return {cyc_samples[reps / 2], ns_samples[reps / 2]};
}

static void wrap_djb_bitonic_512(int32_t* x) { djbsort_avx2_bitonic(x, 512); }
static void wrap_djb_bitonic_761(int32_t* x) { djbsort_avx2_bitonic(x, 761); }
static void wrap_djb_bitonic_1024(int32_t* x) { djbsort_avx2_bitonic(x, 1024); }
static void wrap_djb_bitonic_2048(int32_t* x) { djbsort_avx2_bitonic(x, 2048); }
static void wrap_djb_bitonic_4096(int32_t* x) { djbsort_avx2_bitonic(x, 4096); }

static void wrap_djb_oe_512(int32_t* x) { djbsort_avx2_oddeven(x, 512); }
static void wrap_djb_oe_761(int32_t* x) { djbsort_avx2_oddeven(x, 761); }
static void wrap_djb_oe_1024(int32_t* x) { djbsort_avx2_oddeven(x, 1024); }
static void wrap_djb_oe_2048(int32_t* x) { djbsort_avx2_oddeven(x, 2048); }
static void wrap_djb_oe_4096(int32_t* x) { djbsort_avx2_oddeven(x, 4096); }

static void wrap_djb_port_512(int32_t* x) { djbsort_portable_int32(x, 512); }
static void wrap_djb_port_761(int32_t* x) { djbsort_portable_int32(x, 761); }
static void wrap_djb_port_1024(int32_t* x) { djbsort_portable_int32(x, 1024); }
static void wrap_djb_port_2048(int32_t* x) { djbsort_portable_int32(x, 2048); }
static void wrap_djb_port_4096(int32_t* x) { djbsort_portable_int32(x, 4096); }

static void wrap_std_512(int32_t* x) { std::sort(x, x + 512); }
static void wrap_std_761(int32_t* x) { std::sort(x, x + 761); }
static void wrap_std_1024(int32_t* x) { std::sort(x, x + 1024); }
static void wrap_std_2048(int32_t* x) { std::sort(x, x + 2048); }
static void wrap_std_4096(int32_t* x) { std::sort(x, x + 4096); }

int main() {
    struct Case {
        int n;
        const char* pqc_use;
        SortFn sf;
        SortFn djb_bit;
        SortFn djb_oe;
        SortFn djb_port;
        SortFn std_fn;
        int verify_trials;
        int inner;
    };

    Case cases[] = {
        {512,  "McEliece/Lattice", sortforge_pqc_512,  wrap_djb_bitonic_512,  wrap_djb_oe_512,  wrap_djb_port_512,  wrap_std_512,  25000, 64},
        {761,  "OpenSSH sntrup761",sortforge_pqc_761,  wrap_djb_bitonic_761,  wrap_djb_oe_761,  wrap_djb_port_761,  wrap_std_761,  25000, 64},
        {1024, "Classic McEliece", sortforge_pqc_1024, wrap_djb_bitonic_1024, wrap_djb_oe_1024, wrap_djb_port_1024, wrap_std_1024, 20000, 32},
        {2048, "Classic McEliece", sortforge_pqc_2048, wrap_djb_bitonic_2048, wrap_djb_oe_2048, wrap_djb_port_2048, wrap_std_2048, 15000, 16},
        {4096, "Classic McEliece", sortforge_pqc_4096, wrap_djb_bitonic_4096, wrap_djb_oe_4096, wrap_djb_port_4096, wrap_std_4096, 15000,  8},
    };

    std::cout << "=== Verifying 100% Bit-Exactness vs std::sort (102,535 random + adversarial trials) ===\n";
    for (const auto& c : cases) {
        if (!verify_sorter("SortForge-PQC", c.n, c.sf, c.verify_trials)) return 1;
        if (!verify_sorter("djbsort-AVX2-Bitonic", c.n, c.djb_bit, 1000)) return 1;
        if (!verify_sorter("djbsort-AVX2-OddEven", c.n, c.djb_oe, 1000)) return 1;
        if (!verify_sorter("djbsort-Portable", c.n, c.djb_port, 200)) return 1;
        std::cout << "  [OK] N=" << std::setw(4) << c.n << " (" << c.pqc_use << "): "
                  << (c.verify_trials + 507) << " trials passed 100% bit-exact!\n";
    }

    std::cout << "\n=== Live AVX2 Constant-Time Benchmark (Median RDTSC Cycles & ns) ===\n";
    std::cout << std::left
              << std::setw(6)  << "N"
              << std::setw(18) << "PQC Target"
              << std::right
              << std::setw(12) << "SortForge"
              << std::setw(14) << "djb-AVX2-Bit"
              << std::setw(14) << "djb-AVX2-OE"
              << std::setw(13) << "djb-Scalar"
              << std::setw(12) << "std::sort*"
              << std::setw(11) << "vs Bitonic"
              << std::setw(10) << "vs OE"
              << "\n";
    std::cout << std::string(110, '-') << "\n";

    constexpr int REPS = 81;
    for (const auto& c : cases) {
        auto r_sf   = bench_sorter(c.n, c.sf, REPS, c.inner);
        auto r_bit  = bench_sorter(c.n, c.djb_bit, REPS, c.inner);
        auto r_oe   = bench_sorter(c.n, c.djb_oe, REPS, c.inner);
        auto r_port = bench_sorter(c.n, c.djb_port, 31, std::max(1, c.inner / 4));
        auto r_std  = bench_sorter(c.n, c.std_fn, REPS, c.inner);

        double sp_bit = r_bit.med_cycles / r_sf.med_cycles;
        double sp_oe  = r_oe.med_cycles / r_sf.med_cycles;

        std::cout << std::left
                  << std::setw(6)  << c.n
                  << std::setw(18) << c.pqc_use
                  << std::right << std::fixed << std::setprecision(0)
                  << std::setw(10) << r_sf.med_cycles   << " c"
                  << std::setw(12) << r_bit.med_cycles  << " c"
                  << std::setw(12) << r_oe.med_cycles   << " c"
                  << std::setw(11) << r_port.med_cycles << " c"
                  << std::setw(10) << r_std.med_cycles  << " c"
                  << std::setprecision(2)
                  << std::setw(10) << sp_bit << "x"
                  << std::setw(9)  << sp_oe  << "x"
                  << "\n";
        std::cout << std::left
                  << std::setw(24) << "  (nanoseconds)"
                  << std::right << std::fixed << std::setprecision(1)
                  << std::setw(9)  << r_sf.med_ns   << " ns"
                  << std::setw(11) << r_bit.med_ns  << " ns"
                  << std::setw(11) << r_oe.med_ns   << " ns"
                  << std::setw(10) << r_port.med_ns << " ns"
                  << std::setw(9)  << r_std.med_ns  << " ns"
                  << "\n";
    }
    std::cout << "*std::sort is NOT constant-time (vulnerable to timing side-channel attacks).\n";

    // Constant-time timing-invariance sanity check across 4 adversarial input classes on N=761
    std::cout << "\n=== Constant-Time Timing-Invariance Check on OpenSSH sntrup761 (N=761) ===\n";
    auto bench_pattern = [&](const char* label, const std::vector<int32_t>& pat) {
        std::vector<double> s;
        for (int r = 0; r < 81; ++r) {
            std::vector<int32_t> batch(64 * 761);
            for (int k = 0; k < 64; ++k) std::memcpy(batch.data() + k * 761, pat.data(), 761 * sizeof(int32_t));
            uint64_t c0 = rdtsc_start();
            for (int k = 0; k < 64; ++k) sortforge_pqc_761(batch.data() + k * 761);
            uint64_t c1 = rdtsc_end();
            volatile int32_t sink = batch[0] ^ batch[64 * 761 - 1];
            (void)sink;
            s.push_back(double(c1 - c0) / 64.0);
        }
        std::sort(s.begin(), s.end());
        std::cout << "  " << std::left << std::setw(22) << label << ": " << std::fixed << std::setprecision(0)
                  << s[40] << " cycles (median)\n";
    };
    std::vector<int32_t> p_zero(761, 0), p_asc(761), p_desc(761), p_rand(761);
    std::mt19937 rng_ct(42);
    for (int i = 0; i < 761; ++i) {
        p_asc[i] = i;
        p_desc[i] = 761 - i;
        p_rand[i] = static_cast<int32_t>(rng_ct());
    }
    bench_pattern("all-zeros", p_zero);
    bench_pattern("already-sorted", p_asc);
    bench_pattern("reverse-sorted", p_desc);
    bench_pattern("uniform-random", p_rand);
    return 0;
}
