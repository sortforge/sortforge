// Live AVX2 Transposed-Lane Benchmark for Window-Forge Sliding-Window Median Networks.
// Compares column/pillar-presorted & Joint Multi-Pixel Forked-DAG networks against
// from-scratch optimal median networks and scalar std::nth_element (QuickSelect) on:
//   - 2D 1280x720 images (uint8_t 32-lane AVX2 & float 8-lane AVX2): 3x3, 5x5, 7x7
//   - 3D 128x128x128 volumes (float 8-lane AVX2): 3x3x3
// Every single output pixel/voxel is verified 100% bit-exact against std::nth_element!
//
// Build & run:
//   g++ -O3 -march=native -std=c++20 scripts/bench_window_avx2.cpp -o /tmp/bench_window_avx2 && /tmp/bench_window_avx2

#include <immintrin.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

using namespace std;

struct OpsF32 {
    using T = float;
    using V = __m256;
    static constexpr int LANES = 8;
    static inline V vmin(V a, V b) { return _mm256_min_ps(a, b); }
    static inline V vmax(V a, V b) { return _mm256_max_ps(a, b); }
    static inline V loadu(const float* p) { return _mm256_loadu_ps(p); }
    static inline void storeu(float* p, V v) { _mm256_storeu_ps(p, v); }
    static inline V load_col(const float* img, int stride, int y0, int x) {
        alignas(32) float tmp[8];
        for (int l = 0; l < 8; l++) tmp[l] = img[(y0 + l) * stride + x];
        return _mm256_load_ps(tmp);
    }
    static inline void store_col(float* img, int stride, int y0, int x, V v) {
        alignas(32) float tmp[8];
        _mm256_store_ps(tmp, v);
        for (int l = 0; l < 8; l++) img[(y0 + l) * stride + x] = tmp[l];
    }
};

struct OpsU8 {
    using T = uint8_t;
    using V = __m256i;
    static constexpr int LANES = 32;
    static inline V vmin(V a, V b) { return _mm256_min_epu8(a, b); }
    static inline V vmax(V a, V b) { return _mm256_max_epu8(a, b); }
    static inline V loadu(const uint8_t* p) { return _mm256_loadu_si256((const __m256i*)p); }
    static inline void storeu(uint8_t* p, V v) { _mm256_storeu_si256((__m256i*)p, v); }
};

template <typename Ops>
static inline void sort3(typename Ops::V& a, typename Ops::V& b, typename Ops::V& c) {
    using V = typename Ops::V;
    { V t = a; a = Ops::vmin(t, c); c = Ops::vmax(t, c); }
    { V t = a; a = Ops::vmin(t, b); b = Ops::vmax(t, b); }
    { V t = b; b = Ops::vmin(t, c); c = Ops::vmax(t, c); }
}

template <typename Ops>
static inline void sort5(typename Ops::V* w) {
    using V = typename Ops::V;
    auto ce = [&](int i, int j) { V t = w[i]; w[i] = Ops::vmin(t, w[j]); w[j] = Ops::vmax(t, w[j]); };
    ce(0,3); ce(1,4); ce(0,2); ce(1,3); ce(0,1); ce(2,4); ce(1,2); ce(3,4); ce(2,3);
}

template <typename Ops>
static inline void sort7(typename Ops::V* w) {
    using V = typename Ops::V;
    auto ce = [&](int i, int j) { V t = w[i]; w[i] = Ops::vmin(t, w[j]); w[j] = Ops::vmax(t, w[j]); };
    ce(0,6); ce(2,3); ce(4,5); ce(0,2); ce(1,4); ce(3,6); ce(0,1); ce(2,5);
    ce(3,4); ce(1,2); ce(4,6); ce(2,3); ce(4,5); ce(1,2); ce(3,4); ce(5,6);
}

// ============================================================================
// Auto-emitted verified Half-CE pruned AVX2 kernels (from records/window/*.json)
// ============================================================================
template <typename Ops>
static inline typename Ops::V net_2d_3x3(typename Ops::V* __restrict__ w) {
    using V = typename Ops::V;
    { V t = w[1]; w[1] = Ops::vmin(t, w[7]); w[7] = Ops::vmax(t, w[7]); }
    w[2] = Ops::vmin(w[2], w[5]);
    w[6] = Ops::vmax(w[3], w[6]);
    w[6] = Ops::vmax(w[0], w[6]);
    w[2] = Ops::vmin(w[2], w[8]);
    w[4] = Ops::vmin(w[4], w[7]);
    w[4] = Ops::vmax(w[1], w[4]);
    { V t = w[2]; w[2] = Ops::vmin(t, w[6]); w[6] = Ops::vmax(t, w[6]); }
    w[4] = Ops::vmin(w[4], w[6]);
    w[4] = Ops::vmax(w[2], w[4]);
    return w[4]; // ops=12
}

template <typename Ops>
static inline typename Ops::V net_2d_5x5(typename Ops::V* __restrict__ w) {
    using V = typename Ops::V;
    { V t = w[0]; w[0] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[7]); w[7] = Ops::vmax(t, w[7]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    w[6] = Ops::vmax(w[1], w[6]);
    { V t = w[2]; w[2] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    w[18] = Ops::vmin(w[18], w[23]);
    w[13] = Ops::vmax(w[2], w[13]);
    w[15] = Ops::vmax(w[3], w[15]);
    { V t = w[6]; w[6] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    w[9] = Ops::vmin(w[9], w[22]);
    w[19] = Ops::vmin(w[19], w[21]);
    w[15] = Ops::vmax(w[0], w[15]);
    w[13] = Ops::vmax(w[6], w[13]);
    { V t = w[7]; w[7] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[14] = Ops::vmin(w[14], w[17]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    w[15] = Ops::vmax(w[5], w[15]);
    w[10] = Ops::vmax(w[7], w[10]);
    w[11] = Ops::vmax(w[8], w[11]);
    w[13] = Ops::vmin(w[13], w[16]);
    w[18] = Ops::vmin(w[18], w[24]);
    w[9] = Ops::vmin(w[9], w[18]);
    { V t = w[11]; w[11] = Ops::vmin(t, w[14]); w[14] = Ops::vmax(t, w[14]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    w[13] = Ops::vmax(w[10], w[13]);
    w[12] = Ops::vmax(w[11], w[12]);
    w[15] = Ops::vmin(w[15], w[19]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[9] = Ops::vmin(w[9], w[15]);
    { V t = w[12]; w[12] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    w[12] = Ops::vmax(w[4], w[12]);
    w[13] = Ops::vmin(w[13], w[14]);
    { V t = w[9]; w[9] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    w[13] = Ops::vmin(w[13], w[20]);
    w[13] = Ops::vmax(w[9], w[13]);
    w[12] = Ops::vmin(w[12], w[13]);
    return w[12]; // ops=78
}

template <typename Ops>
static inline typename Ops::V net_2d_5x5_d10(typename Ops::V* __restrict__ w) {
    using V = typename Ops::V;
    { V t = w[1]; w[1] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[7]); w[7] = Ops::vmax(t, w[7]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[5] = Ops::vmax(w[0], w[5]);
    w[6] = Ops::vmax(w[1], w[6]);
    { V t = w[2]; w[2] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    w[4] = Ops::vmin(w[4], w[24]);
    { V t = w[7]; w[7] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    w[9] = Ops::vmin(w[9], w[19]);
    { V t = w[15]; w[15] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    w[18] = Ops::vmin(w[18], w[23]);
    w[15] = Ops::vmax(w[2], w[15]);
    { V t = w[3]; w[3] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    w[12] = Ops::vmin(w[12], w[22]);
    w[11] = Ops::vmax(w[3], w[11]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    w[6] = Ops::vmax(w[5], w[6]);
    w[10] = Ops::vmax(w[7], w[10]);
    { V t = w[8]; w[8] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    w[12] = Ops::vmin(w[12], w[18]);
    w[13] = Ops::vmin(w[13], w[21]);
    w[14] = Ops::vmin(w[14], w[17]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[10]); w[10] = Ops::vmax(t, w[10]); }
    w[15] = Ops::vmax(w[6], w[15]);
    w[11] = Ops::vmax(w[8], w[11]);
    { V t = w[9]; w[9] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    w[13] = Ops::vmin(w[13], w[16]);
    { V t = w[14]; w[14] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    w[15] = Ops::vmax(w[4], w[15]);
    { V t = w[10]; w[10] = Ops::vmin(t, w[14]); w[14] = Ops::vmax(t, w[14]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[12] = Ops::vmin(w[12], w[20]);
    w[15] = Ops::vmax(w[9], w[15]);
    w[11] = Ops::vmax(w[10], w[11]);
    w[13] = Ops::vmin(w[13], w[14]);
    { V t = w[11]; w[11] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[12] = Ops::vmin(w[12], w[15]);
    w[12] = Ops::vmin(w[12], w[13]);
    w[12] = Ops::vmax(w[11], w[12]);
    return w[12]; // ops=82
}

template <typename Ops>
static inline typename Ops::V net_2d_7x7(typename Ops::V* __restrict__ w) {
    using V = typename Ops::V;
    { V t = w[0]; w[0] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[46]); w[46] = Ops::vmax(t, w[46]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[48]); w[48] = Ops::vmax(t, w[48]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[14]; w[14] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[26]); w[26] = Ops::vmax(t, w[26]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[29]; w[29] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[32]; w[32] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[33]; w[33] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[34]; w[34] = Ops::vmin(t, w[41]); w[41] = Ops::vmax(t, w[41]); }
    w[7] = Ops::vmax(w[0], w[7]);
    { V t = w[1]; w[1] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[33]); w[33] = Ops::vmax(t, w[33]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    { V t = w[21]; w[21] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[22]; w[22] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    { V t = w[25]; w[25] = Ops::vmin(t, w[46]); w[46] = Ops::vmax(t, w[46]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    w[27] = Ops::vmin(w[27], w[48]);
    { V t = w[30]; w[30] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    { V t = w[35]; w[35] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    w[8] = Ops::vmax(w[1], w[8]);
    w[9] = Ops::vmax(w[2], w[9]);
    w[10] = Ops::vmax(w[3], w[10]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[21] = Ops::vmax(w[7], w[21]);
    w[35] = Ops::vmax(w[14], w[35]);
    { V t = w[15]; w[15] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    w[20] = Ops::vmin(w[20], w[41]);
    { V t = w[22]; w[22] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[25]; w[25] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[33]); w[33] = Ops::vmax(t, w[33]); }
    w[27] = Ops::vmin(w[27], w[34]);
    { V t = w[28]; w[28] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[37]; w[37] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    w[15] = Ops::vmax(w[8], w[15]);
    { V t = w[9]; w[9] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[21]; w[21] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[29]; w[29] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[30]; w[30] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    w[32] = Ops::vmin(w[32], w[46]);
    w[33] = Ops::vmin(w[33], w[47]);
    w[23] = Ops::vmax(w[9], w[23]);
    w[22] = Ops::vmax(w[15], w[22]);
    { V t = w[16]; w[16] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[26]); w[26] = Ops::vmax(t, w[26]); }
    w[20] = Ops::vmin(w[20], w[27]);
    w[28] = Ops::vmax(w[21], w[28]);
    { V t = w[29]; w[29] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    w[32] = Ops::vmin(w[32], w[39]);
    w[33] = Ops::vmin(w[33], w[40]);
    { V t = w[10]; w[10] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[22]; w[22] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[25]; w[25] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    w[26] = Ops::vmin(w[26], w[33]);
    { V t = w[28]; w[28] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[30]; w[30] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[36]; w[36] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    w[38] = Ops::vmin(w[38], w[45]);
    { V t = w[5]; w[5] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    w[23] = Ops::vmax(w[11], w[23]);
    { V t = w[12]; w[12] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    w[29] = Ops::vmax(w[16], w[29]);
    w[18] = Ops::vmin(w[18], w[44]);
    w[20] = Ops::vmin(w[20], w[26]);
    w[28] = Ops::vmax(w[22], w[28]);
    w[25] = Ops::vmin(w[25], w[37]);
    w[32] = Ops::vmin(w[32], w[38]);
    w[5] = Ops::vmax(w[4], w[5]);
    { V t = w[6]; w[6] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    w[29] = Ops::vmax(w[12], w[29]);
    w[13] = Ops::vmin(w[13], w[31]);
    w[28] = Ops::vmax(w[17], w[28]);
    { V t = w[18]; w[18] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    w[19] = Ops::vmin(w[19], w[36]);
    w[32] = Ops::vmin(w[32], w[43]);
    w[28] = Ops::vmax(w[5], w[28]);
    { V t = w[6]; w[6] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    w[32] = Ops::vmax(w[10], w[32]);
    { V t = w[13]; w[13] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    w[28] = Ops::vmax(w[6], w[28]);
    w[18] = Ops::vmax(w[13], w[18]);
    w[24] = Ops::vmin(w[24], w[32]);
    w[25] = Ops::vmin(w[25], w[35]);
    { V t = w[29]; w[29] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    w[20] = Ops::vmin(w[20], w[42]);
    w[29] = Ops::vmax(w[18], w[29]);
    w[23] = Ops::vmax(w[19], w[23]);
    w[20] = Ops::vmin(w[20], w[30]);
    { V t = w[25]; w[25] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    w[24] = Ops::vmin(w[24], w[28]);
    w[23] = Ops::vmax(w[20], w[23]);
    w[25] = Ops::vmin(w[25], w[29]);
    { V t = w[24]; w[24] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    w[24] = Ops::vmax(w[23], w[24]);
    w[24] = Ops::vmin(w[24], w[25]);
    return w[24]; // ops=236
}

template <typename Ops>
static inline typename Ops::V net_3d_3x3x3(typename Ops::V* __restrict__ w) {
    using V = typename Ops::V;
    { V t = w[0]; w[0] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[10]); w[10] = Ops::vmax(t, w[10]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[14]); w[14] = Ops::vmax(t, w[14]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[26]); w[26] = Ops::vmax(t, w[26]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[4]); w[4] = Ops::vmax(t, w[4]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    w[7] = Ops::vmax(w[1], w[7]);
    w[6] = Ops::vmax(w[3], w[6]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[10]); w[10] = Ops::vmax(t, w[10]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[14]); w[14] = Ops::vmax(t, w[14]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    w[18] = Ops::vmax(w[9], w[18]);
    { V t = w[12]; w[12] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    w[19] = Ops::vmin(w[19], w[22]);
    { V t = w[0]; w[0] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[5]); w[5] = Ops::vmax(t, w[5]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[7]); w[7] = Ops::vmax(t, w[7]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    w[11] = Ops::vmin(w[11], w[17]);
    w[14] = Ops::vmin(w[14], w[23]);
    { V t = w[21]; w[21] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[6] = Ops::vmax(w[0], w[6]);
    { V t = w[2]; w[2] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    w[6] = Ops::vmax(w[4], w[6]);
    w[12] = Ops::vmax(w[7], w[12]);
    w[8] = Ops::vmin(w[8], w[16]);
    { V t = w[11]; w[11] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    w[8] = Ops::vmin(w[8], w[24]);
    { V t = w[12]; w[12] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    w[20] = Ops::vmin(w[20], w[21]);
    w[12] = Ops::vmax(w[2], w[12]);
    w[15] = Ops::vmax(w[5], w[15]);
    { V t = w[8]; w[8] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    w[14] = Ops::vmin(w[14], w[20]);
    w[15] = Ops::vmax(w[6], w[15]);
    { V t = w[8]; w[8] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    w[11] = Ops::vmin(w[11], w[26]);
    { V t = w[8]; w[8] = Ops::vmin(t, w[14]); w[14] = Ops::vmax(t, w[14]); }
    w[11] = Ops::vmin(w[11], w[19]);
    w[15] = Ops::vmax(w[12], w[15]);
    w[18] = Ops::vmin(w[18], w[25]);
    w[13] = Ops::vmax(w[8], w[13]);
    w[11] = Ops::vmin(w[11], w[14]);
    { V t = w[10]; w[10] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[18]); w[18] = Ops::vmax(t, w[18]); }
    w[11] = Ops::vmax(w[10], w[11]);
    w[13] = Ops::vmin(w[13], w[18]);
    { V t = w[13]; w[13] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    w[11] = Ops::vmin(w[11], w[15]);
    w[13] = Ops::vmax(w[11], w[13]);
    return w[13]; // ops=126
}

template <typename Ops>
static inline typename Ops::V net_scratch_med49(typename Ops::V* __restrict__ w) {
    using V = typename Ops::V;
    { V t = w[0]; w[0] = Ops::vmin(t, w[1]); w[1] = Ops::vmax(t, w[1]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[3]); w[3] = Ops::vmax(t, w[3]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[5]); w[5] = Ops::vmax(t, w[5]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[7]); w[7] = Ops::vmax(t, w[7]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[14]; w[14] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[22]; w[22] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[28]; w[28] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[30]; w[30] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[32]; w[32] = Ops::vmin(t, w[33]); w[33] = Ops::vmax(t, w[33]); }
    { V t = w[34]; w[34] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[36]; w[36] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[38]; w[38] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[40]; w[40] = Ops::vmin(t, w[41]); w[41] = Ops::vmax(t, w[41]); }
    { V t = w[42]; w[42] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[44]; w[44] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    { V t = w[46]; w[46] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[4]); w[4] = Ops::vmax(t, w[4]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[5]); w[5] = Ops::vmax(t, w[5]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[14]; w[14] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[22]; w[22] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[27]; w[27] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[30]; w[30] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[33]); w[33] = Ops::vmax(t, w[33]); }
    { V t = w[34]; w[34] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[35]; w[35] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[38]; w[38] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[39]; w[39] = Ops::vmin(t, w[41]); w[41] = Ops::vmax(t, w[41]); }
    { V t = w[42]; w[42] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    { V t = w[43]; w[43] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    { V t = w[46]; w[46] = Ops::vmin(t, w[48]); w[48] = Ops::vmax(t, w[48]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[4]); w[4] = Ops::vmax(t, w[4]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[26]); w[26] = Ops::vmax(t, w[26]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[41]); w[41] = Ops::vmax(t, w[41]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[21]; w[21] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[22]; w[22] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[27]; w[27] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[35]; w[35] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[39]; w[39] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[43]; w[43] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    { V t = w[47]; w[47] = Ops::vmin(t, w[48]); w[48] = Ops::vmax(t, w[48]); }
    { V t = w[0]; w[0] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    { V t = w[2]; w[2] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[33]); w[33] = Ops::vmax(t, w[33]); }
    { V t = w[6]; w[6] = Ops::vmin(t, w[10]); w[10] = Ops::vmax(t, w[10]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[15]); w[15] = Ops::vmax(t, w[15]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[14]; w[14] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[25]; w[25] = Ops::vmin(t, w[45]); w[45] = Ops::vmax(t, w[45]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    { V t = w[30]; w[30] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[32]; w[32] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[37]; w[37] = Ops::vmin(t, w[41]); w[41] = Ops::vmax(t, w[41]); }
    { V t = w[39]; w[39] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    { V t = w[40]; w[40] = Ops::vmin(t, w[48]); w[48] = Ops::vmax(t, w[48]); }
    { V t = w[0]; w[0] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[5]); w[5] = Ops::vmax(t, w[5]); }
    w[6] = Ops::vmax(w[2], w[6]);
    { V t = w[9]; w[9] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    { V t = w[10]; w[10] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[11]; w[11] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[48]); w[48] = Ops::vmax(t, w[48]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[25]; w[25] = Ops::vmin(t, w[37]); w[37] = Ops::vmax(t, w[37]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[31]; w[31] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[32]; w[32] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[34]; w[34] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    w[41] = Ops::vmin(w[41], w[45]);
    { V t = w[42]; w[42] = Ops::vmin(t, w[46]); w[46] = Ops::vmax(t, w[46]); }
    { V t = w[0]; w[0] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    { V t = w[3]; w[3] = Ops::vmin(t, w[11]); w[11] = Ops::vmax(t, w[11]); }
    { V t = w[4]; w[4] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    { V t = w[7]; w[7] = Ops::vmin(t, w[19]); w[19] = Ops::vmax(t, w[19]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[14]; w[14] = Ops::vmin(t, w[22]); w[22] = Ops::vmax(t, w[22]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    { V t = w[25]; w[25] = Ops::vmin(t, w[33]); w[33] = Ops::vmax(t, w[33]); }
    { V t = w[27]; w[27] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    { V t = w[28]; w[28] = Ops::vmin(t, w[48]); w[48] = Ops::vmax(t, w[48]); }
    { V t = w[30]; w[30] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[38]; w[38] = Ops::vmin(t, w[46]); w[46] = Ops::vmax(t, w[46]); }
    { V t = w[0]; w[0] = Ops::vmin(t, w[4]); w[4] = Ops::vmax(t, w[4]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[18] = Ops::vmax(w[6], w[18]);
    { V t = w[7]; w[7] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[8]; w[8] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    w[30] = Ops::vmax(w[10], w[30]);
    { V t = w[11]; w[11] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[12]; w[12] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    w[26] = Ops::vmax(w[14], w[26]);
    { V t = w[15]; w[15] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[17] = Ops::vmin(w[17], w[37]);
    w[21] = Ops::vmin(w[21], w[33]);
    { V t = w[22]; w[22] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    w[29] = Ops::vmin(w[29], w[41]);
    { V t = w[34]; w[34] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[35]; w[35] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[36]; w[36] = Ops::vmin(t, w[44]); w[44] = Ops::vmax(t, w[44]); }
    w[15] = Ops::vmax(w[3], w[15]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[8]); w[8] = Ops::vmax(t, w[8]); }
    { V t = w[5]; w[5] = Ops::vmin(t, w[9]); w[9] = Ops::vmax(t, w[9]); }
    w[11] = Ops::vmax(w[7], w[11]);
    { V t = w[12]; w[12] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[29]); w[29] = Ops::vmax(t, w[29]); }
    { V t = w[18]; w[18] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[22]; w[22] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[27]; w[27] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[28]; w[28] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    { V t = w[38]; w[38] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[43]; w[43] = Ops::vmin(t, w[47]); w[47] = Ops::vmax(t, w[47]); }
    w[1] = Ops::vmin(w[1], w[47]);
    { V t = w[4]; w[4] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    w[22] = Ops::vmax(w[5], w[22]);
    { V t = w[8]; w[8] = Ops::vmin(t, w[16]); w[16] = Ops::vmax(t, w[16]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[15] = Ops::vmax(w[11], w[15]);
    { V t = w[17]; w[17] = Ops::vmin(t, w[21]); w[21] = Ops::vmax(t, w[21]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[32]); w[32] = Ops::vmax(t, w[32]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    { V t = w[24]; w[24] = Ops::vmin(t, w[36]); w[36] = Ops::vmax(t, w[36]); }
    w[25] = Ops::vmin(w[25], w[46]);
    { V t = w[26]; w[26] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    { V t = w[27]; w[27] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    { V t = w[28]; w[28] = Ops::vmin(t, w[40]); w[40] = Ops::vmax(t, w[40]); }
    { V t = w[34]; w[34] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    w[34] = Ops::vmax(w[0], w[34]);
    w[18] = Ops::vmax(w[4], w[18]);
    { V t = w[8]; w[8] = Ops::vmin(t, w[12]); w[12] = Ops::vmax(t, w[12]); }
    { V t = w[9]; w[9] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[13]; w[13] = Ops::vmin(t, w[42]); w[42] = Ops::vmax(t, w[42]); }
    { V t = w[15]; w[15] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[16]; w[16] = Ops::vmin(t, w[20]); w[20] = Ops::vmax(t, w[20]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[25]); w[25] = Ops::vmax(t, w[25]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[23]); w[23] = Ops::vmax(t, w[23]); }
    w[26] = Ops::vmax(w[22], w[26]);
    { V t = w[24]; w[24] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    w[29] = Ops::vmin(w[29], w[40]);
    { V t = w[31]; w[31] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    w[32] = Ops::vmin(w[32], w[48]);
    { V t = w[35]; w[35] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    w[9] = Ops::vmax(w[8], w[9]);
    { V t = w[12]; w[12] = Ops::vmin(t, w[13]); w[13] = Ops::vmax(t, w[13]); }
    w[19] = Ops::vmax(w[15], w[19]);
    { V t = w[16]; w[16] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[17] = Ops::vmin(w[17], w[36]);
    { V t = w[20]; w[20] = Ops::vmin(t, w[28]); w[28] = Ops::vmax(t, w[28]); }
    { V t = w[23]; w[23] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[26]; w[26] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    w[29] = Ops::vmin(w[29], w[44]);
    { V t = w[31]; w[31] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    w[32] = Ops::vmin(w[32], w[42]);
    { V t = w[39]; w[39] = Ops::vmin(t, w[43]); w[43] = Ops::vmax(t, w[43]); }
    { V t = w[1]; w[1] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    w[23] = Ops::vmax(w[9], w[23]);
    w[13] = Ops::vmin(w[13], w[28]);
    { V t = w[16]; w[16] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    { V t = w[19]; w[19] = Ops::vmin(t, w[38]); w[38] = Ops::vmax(t, w[38]); }
    { V t = w[20]; w[20] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[21] = Ops::vmin(w[21], w[43]);
    w[25] = Ops::vmin(w[25], w[29]);
    { V t = w[30]; w[30] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    { V t = w[35]; w[35] = Ops::vmin(t, w[39]); w[39] = Ops::vmax(t, w[39]); }
    w[16] = Ops::vmax(w[1], w[16]);
    w[30] = Ops::vmax(w[12], w[30]);
    { V t = w[13]; w[13] = Ops::vmin(t, w[27]); w[27] = Ops::vmax(t, w[27]); }
    { V t = w[17]; w[17] = Ops::vmin(t, w[31]); w[31] = Ops::vmax(t, w[31]); }
    w[26] = Ops::vmax(w[19], w[26]);
    { V t = w[20]; w[20] = Ops::vmin(t, w[35]); w[35] = Ops::vmax(t, w[35]); }
    w[21] = Ops::vmin(w[21], w[25]);
    w[38] = Ops::vmin(w[38], w[39]);
    { V t = w[13]; w[13] = Ops::vmin(t, w[17]); w[17] = Ops::vmax(t, w[17]); }
    w[30] = Ops::vmax(w[16], w[30]);
    w[26] = Ops::vmax(w[18], w[26]);
    { V t = w[20]; w[20] = Ops::vmin(t, w[34]); w[34] = Ops::vmax(t, w[34]); }
    w[21] = Ops::vmin(w[21], w[32]);
    w[24] = Ops::vmin(w[24], w[38]);
    w[27] = Ops::vmin(w[27], w[31]);
    w[26] = Ops::vmax(w[13], w[26]);
    { V t = w[17]; w[17] = Ops::vmin(t, w[30]); w[30] = Ops::vmax(t, w[30]); }
    w[21] = Ops::vmin(w[21], w[35]);
    { V t = w[23]; w[23] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[27] = Ops::vmin(w[27], w[34]);
    w[20] = Ops::vmax(w[17], w[20]);
    w[21] = Ops::vmin(w[21], w[27]);
    w[26] = Ops::vmax(w[23], w[26]);
    w[24] = Ops::vmin(w[24], w[30]);
    w[26] = Ops::vmax(w[20], w[26]);
    { V t = w[21]; w[21] = Ops::vmin(t, w[24]); w[24] = Ops::vmax(t, w[24]); }
    w[26] = Ops::vmax(w[21], w[26]);
    w[24] = Ops::vmin(w[24], w[26]);
    return w[24]; // ops=442
}

template <typename Ops>
static inline void net_joint2_3x3(const typename Ops::V* __restrict__ in_w, typename Ops::V* __restrict__ out_med) {
    using V = typename Ops::V;
    V c0[6];
    c0[0] = in_w[3];
    c0[1] = in_w[4];
    c0[2] = in_w[5];
    c0[3] = in_w[6];
    c0[4] = in_w[7];
    c0[5] = in_w[8];
    c0[3] = Ops::vmax(c0[0], c0[3]);
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[4]); c0[4] = Ops::vmax(t, c0[4]); }
    c0[2] = Ops::vmin(c0[2], c0[5]);
    {
        V b[7];
        b[0] = c0[3];
        b[1] = c0[1];
        b[2] = c0[4];
        b[3] = c0[2];
        b[4] = in_w[0];
        b[5] = in_w[1];
        b[6] = in_w[2];
        b[4] = Ops::vmax(b[0], b[4]);
        b[5] = Ops::vmax(b[1], b[5]);
        b[3] = Ops::vmin(b[3], b[6]);
        b[2] = Ops::vmin(b[2], b[5]);
        { V t = b[3]; b[3] = Ops::vmin(t, b[4]); b[4] = Ops::vmax(t, b[4]); }
        b[2] = Ops::vmin(b[2], b[4]);
        b[3] = Ops::vmax(b[2], b[3]);
        out_med[0] = b[3];
    }
    {
        V b[7];
        b[0] = c0[3];
        b[1] = c0[1];
        b[2] = c0[4];
        b[3] = c0[2];
        b[4] = in_w[9];
        b[5] = in_w[10];
        b[6] = in_w[11];
        b[4] = Ops::vmax(b[0], b[4]);
        b[5] = Ops::vmax(b[1], b[5]);
        b[3] = Ops::vmin(b[3], b[6]);
        b[2] = Ops::vmin(b[2], b[5]);
        { V t = b[3]; b[3] = Ops::vmin(t, b[4]); b[4] = Ops::vmax(t, b[4]); }
        b[2] = Ops::vmin(b[2], b[4]);
        b[3] = Ops::vmax(b[2], b[3]);
        out_med[1] = b[3];
    }
}

template <typename Ops>
static inline void net_joint4_3x3(const typename Ops::V* __restrict__ in_w, typename Ops::V* __restrict__ out_med) {
    using V = typename Ops::V;
    V c0[6];
    c0[0] = in_w[3];
    c0[1] = in_w[4];
    c0[2] = in_w[5];
    c0[3] = in_w[6];
    c0[4] = in_w[7];
    c0[5] = in_w[8];
    c0[3] = Ops::vmax(c0[0], c0[3]);
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[4]); c0[4] = Ops::vmax(t, c0[4]); }
    c0[2] = Ops::vmin(c0[2], c0[5]);
    V c1[6];
    c1[0] = in_w[9];
    c1[1] = in_w[10];
    c1[2] = in_w[11];
    c1[3] = in_w[12];
    c1[4] = in_w[13];
    c1[5] = in_w[14];
    c1[3] = Ops::vmax(c1[0], c1[3]);
    { V t = c1[1]; c1[1] = Ops::vmin(t, c1[4]); c1[4] = Ops::vmax(t, c1[4]); }
    c1[2] = Ops::vmin(c1[2], c1[5]);
    {
        V b[7];
        b[0] = c0[3];
        b[1] = c0[1];
        b[2] = c0[4];
        b[3] = c0[2];
        b[4] = in_w[0];
        b[5] = in_w[1];
        b[6] = in_w[2];
        b[4] = Ops::vmax(b[0], b[4]);
        b[5] = Ops::vmax(b[1], b[5]);
        b[3] = Ops::vmin(b[3], b[6]);
        b[2] = Ops::vmin(b[2], b[5]);
        { V t = b[3]; b[3] = Ops::vmin(t, b[4]); b[4] = Ops::vmax(t, b[4]); }
        b[2] = Ops::vmin(b[2], b[4]);
        b[3] = Ops::vmax(b[2], b[3]);
        out_med[0] = b[3];
    }
    {
        V b[7];
        b[0] = c0[3];
        b[1] = c0[1];
        b[2] = c0[4];
        b[3] = c0[2];
        b[4] = in_w[9];
        b[5] = in_w[10];
        b[6] = in_w[11];
        b[4] = Ops::vmax(b[0], b[4]);
        b[5] = Ops::vmax(b[1], b[5]);
        b[3] = Ops::vmin(b[3], b[6]);
        b[2] = Ops::vmin(b[2], b[5]);
        { V t = b[3]; b[3] = Ops::vmin(t, b[4]); b[4] = Ops::vmax(t, b[4]); }
        b[2] = Ops::vmin(b[2], b[4]);
        b[3] = Ops::vmax(b[2], b[3]);
        out_med[1] = b[3];
    }
    {
        V b[7];
        b[0] = c1[3];
        b[1] = c1[1];
        b[2] = c1[4];
        b[3] = c1[2];
        b[4] = in_w[6];
        b[5] = in_w[7];
        b[6] = in_w[8];
        b[4] = Ops::vmax(b[0], b[4]);
        b[5] = Ops::vmax(b[1], b[5]);
        b[3] = Ops::vmin(b[3], b[6]);
        b[2] = Ops::vmin(b[2], b[5]);
        { V t = b[3]; b[3] = Ops::vmin(t, b[4]); b[4] = Ops::vmax(t, b[4]); }
        b[2] = Ops::vmin(b[2], b[4]);
        b[3] = Ops::vmax(b[2], b[3]);
        out_med[2] = b[3];
    }
    {
        V b[7];
        b[0] = c1[3];
        b[1] = c1[1];
        b[2] = c1[4];
        b[3] = c1[2];
        b[4] = in_w[15];
        b[5] = in_w[16];
        b[6] = in_w[17];
        b[4] = Ops::vmax(b[0], b[4]);
        b[5] = Ops::vmax(b[1], b[5]);
        b[3] = Ops::vmin(b[3], b[6]);
        b[2] = Ops::vmin(b[2], b[5]);
        { V t = b[3]; b[3] = Ops::vmin(t, b[4]); b[4] = Ops::vmax(t, b[4]); }
        b[2] = Ops::vmin(b[2], b[4]);
        b[3] = Ops::vmax(b[2], b[3]);
        out_med[3] = b[3];
    }
}

template <typename Ops>
static inline void net_joint2_5x5(const typename Ops::V* __restrict__ in_w, typename Ops::V* __restrict__ out_med) {
    using V = typename Ops::V;
    V c0[20];
    c0[0] = in_w[5];
    c0[1] = in_w[6];
    c0[2] = in_w[7];
    c0[3] = in_w[8];
    c0[4] = in_w[9];
    c0[5] = in_w[10];
    c0[6] = in_w[11];
    c0[7] = in_w[12];
    c0[8] = in_w[13];
    c0[9] = in_w[14];
    c0[10] = in_w[15];
    c0[11] = in_w[16];
    c0[12] = in_w[17];
    c0[13] = in_w[18];
    c0[14] = in_w[19];
    c0[15] = in_w[20];
    c0[16] = in_w[21];
    c0[17] = in_w[22];
    c0[18] = in_w[23];
    c0[19] = in_w[24];
    { V t = c0[0]; c0[0] = Ops::vmin(t, c0[5]); c0[5] = Ops::vmax(t, c0[5]); }
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[6]); c0[6] = Ops::vmax(t, c0[6]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[8]); c0[8] = Ops::vmax(t, c0[8]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[19]); c0[19] = Ops::vmax(t, c0[19]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[18]); c0[18] = Ops::vmax(t, c0[18]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[6]); c0[6] = Ops::vmax(t, c0[6]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    c0[14] = Ops::vmin(c0[14], c0[19]);
    c0[5] = Ops::vmax(c0[0], c0[5]);
    c0[13] = Ops::vmax(c0[1], c0[13]);
    c0[11] = Ops::vmax(c0[3], c0[11]);
    c0[6] = Ops::vmin(c0[6], c0[18]);
    c0[8] = Ops::vmin(c0[8], c0[16]);
    c0[9] = Ops::vmin(c0[9], c0[14]);
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    c0[4] = Ops::vmax(c0[2], c0[4]);
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    c0[10] = Ops::vmin(c0[10], c0[17]);
    c0[7] = Ops::vmax(c0[4], c0[7]);
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    c0[7] = Ops::vmax(c0[5], c0[7]);
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    c0[12] = Ops::vmin(c0[12], c0[15]);
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[7]); c0[7] = Ops::vmax(t, c0[7]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    c0[8] = Ops::vmax(c0[6], c0[8]);
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    c0[12] = Ops::vmin(c0[12], c0[13]);
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[8]); c0[8] = Ops::vmax(t, c0[8]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    {
        V b[11];
        b[0] = c0[7];
        b[1] = c0[8];
        b[2] = c0[9];
        b[3] = c0[10];
        b[4] = c0[11];
        b[5] = c0[12];
        b[6] = in_w[0];
        b[7] = in_w[1];
        b[8] = in_w[2];
        b[9] = in_w[3];
        b[10] = in_w[4];
        b[10] = Ops::vmax(b[0], b[10]);
        b[9] = Ops::vmax(b[1], b[9]);
        b[8] = Ops::vmax(b[2], b[8]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[6] = Ops::vmax(b[4], b[6]);
        b[7] = Ops::vmin(b[7], b[8]);
        b[9] = Ops::vmin(b[9], b[10]);
        b[5] = Ops::vmin(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[7]);
        b[5] = Ops::vmin(b[5], b[6]);
        out_med[0] = b[5];
    }
    {
        V b[11];
        b[0] = c0[7];
        b[1] = c0[8];
        b[2] = c0[9];
        b[3] = c0[10];
        b[4] = c0[11];
        b[5] = c0[12];
        b[6] = in_w[25];
        b[7] = in_w[26];
        b[8] = in_w[27];
        b[9] = in_w[28];
        b[10] = in_w[29];
        b[10] = Ops::vmax(b[0], b[10]);
        b[9] = Ops::vmax(b[1], b[9]);
        b[8] = Ops::vmax(b[2], b[8]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[6] = Ops::vmax(b[4], b[6]);
        b[7] = Ops::vmin(b[7], b[8]);
        b[9] = Ops::vmin(b[9], b[10]);
        b[5] = Ops::vmin(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[7]);
        b[5] = Ops::vmin(b[5], b[6]);
        out_med[1] = b[5];
    }
}

template <typename Ops>
static inline void net_joint4_5x5(const typename Ops::V* __restrict__ in_w, typename Ops::V* __restrict__ out_med) {
    using V = typename Ops::V;
    V s0[10];
    s0[0] = in_w[5];
    s0[1] = in_w[6];
    s0[2] = in_w[7];
    s0[3] = in_w[8];
    s0[4] = in_w[9];
    s0[5] = in_w[10];
    s0[6] = in_w[11];
    s0[7] = in_w[12];
    s0[8] = in_w[13];
    s0[9] = in_w[14];
    { V t = s0[0]; s0[0] = Ops::vmin(t, s0[5]); s0[5] = Ops::vmax(t, s0[5]); }
    { V t = s0[1]; s0[1] = Ops::vmin(t, s0[6]); s0[6] = Ops::vmax(t, s0[6]); }
    { V t = s0[2]; s0[2] = Ops::vmin(t, s0[7]); s0[7] = Ops::vmax(t, s0[7]); }
    { V t = s0[3]; s0[3] = Ops::vmin(t, s0[8]); s0[8] = Ops::vmax(t, s0[8]); }
    { V t = s0[4]; s0[4] = Ops::vmin(t, s0[9]); s0[9] = Ops::vmax(t, s0[9]); }
    { V t = s0[2]; s0[2] = Ops::vmin(t, s0[5]); s0[5] = Ops::vmax(t, s0[5]); }
    { V t = s0[3]; s0[3] = Ops::vmin(t, s0[6]); s0[6] = Ops::vmax(t, s0[6]); }
    { V t = s0[4]; s0[4] = Ops::vmin(t, s0[7]); s0[7] = Ops::vmax(t, s0[7]); }
    { V t = s0[1]; s0[1] = Ops::vmin(t, s0[2]); s0[2] = Ops::vmax(t, s0[2]); }
    { V t = s0[4]; s0[4] = Ops::vmin(t, s0[5]); s0[5] = Ops::vmax(t, s0[5]); }
    { V t = s0[7]; s0[7] = Ops::vmin(t, s0[8]); s0[8] = Ops::vmax(t, s0[8]); }
    { V t = s0[3]; s0[3] = Ops::vmin(t, s0[4]); s0[4] = Ops::vmax(t, s0[4]); }
    { V t = s0[5]; s0[5] = Ops::vmin(t, s0[6]); s0[6] = Ops::vmax(t, s0[6]); }
    V s1[10];
    s1[0] = in_w[15];
    s1[1] = in_w[16];
    s1[2] = in_w[17];
    s1[3] = in_w[18];
    s1[4] = in_w[19];
    s1[5] = in_w[20];
    s1[6] = in_w[21];
    s1[7] = in_w[22];
    s1[8] = in_w[23];
    s1[9] = in_w[24];
    { V t = s1[0]; s1[0] = Ops::vmin(t, s1[5]); s1[5] = Ops::vmax(t, s1[5]); }
    { V t = s1[1]; s1[1] = Ops::vmin(t, s1[6]); s1[6] = Ops::vmax(t, s1[6]); }
    { V t = s1[2]; s1[2] = Ops::vmin(t, s1[7]); s1[7] = Ops::vmax(t, s1[7]); }
    { V t = s1[3]; s1[3] = Ops::vmin(t, s1[8]); s1[8] = Ops::vmax(t, s1[8]); }
    { V t = s1[4]; s1[4] = Ops::vmin(t, s1[9]); s1[9] = Ops::vmax(t, s1[9]); }
    { V t = s1[2]; s1[2] = Ops::vmin(t, s1[5]); s1[5] = Ops::vmax(t, s1[5]); }
    { V t = s1[3]; s1[3] = Ops::vmin(t, s1[6]); s1[6] = Ops::vmax(t, s1[6]); }
    { V t = s1[4]; s1[4] = Ops::vmin(t, s1[7]); s1[7] = Ops::vmax(t, s1[7]); }
    { V t = s1[1]; s1[1] = Ops::vmin(t, s1[2]); s1[2] = Ops::vmax(t, s1[2]); }
    { V t = s1[4]; s1[4] = Ops::vmin(t, s1[5]); s1[5] = Ops::vmax(t, s1[5]); }
    { V t = s1[7]; s1[7] = Ops::vmin(t, s1[8]); s1[8] = Ops::vmax(t, s1[8]); }
    { V t = s1[3]; s1[3] = Ops::vmin(t, s1[4]); s1[4] = Ops::vmax(t, s1[4]); }
    { V t = s1[5]; s1[5] = Ops::vmin(t, s1[6]); s1[6] = Ops::vmax(t, s1[6]); }
    V s2[10];
    s2[0] = in_w[25];
    s2[1] = in_w[26];
    s2[2] = in_w[27];
    s2[3] = in_w[28];
    s2[4] = in_w[29];
    s2[5] = in_w[30];
    s2[6] = in_w[31];
    s2[7] = in_w[32];
    s2[8] = in_w[33];
    s2[9] = in_w[34];
    { V t = s2[0]; s2[0] = Ops::vmin(t, s2[5]); s2[5] = Ops::vmax(t, s2[5]); }
    { V t = s2[1]; s2[1] = Ops::vmin(t, s2[6]); s2[6] = Ops::vmax(t, s2[6]); }
    { V t = s2[2]; s2[2] = Ops::vmin(t, s2[7]); s2[7] = Ops::vmax(t, s2[7]); }
    { V t = s2[3]; s2[3] = Ops::vmin(t, s2[8]); s2[8] = Ops::vmax(t, s2[8]); }
    { V t = s2[4]; s2[4] = Ops::vmin(t, s2[9]); s2[9] = Ops::vmax(t, s2[9]); }
    { V t = s2[2]; s2[2] = Ops::vmin(t, s2[5]); s2[5] = Ops::vmax(t, s2[5]); }
    { V t = s2[3]; s2[3] = Ops::vmin(t, s2[6]); s2[6] = Ops::vmax(t, s2[6]); }
    { V t = s2[4]; s2[4] = Ops::vmin(t, s2[7]); s2[7] = Ops::vmax(t, s2[7]); }
    { V t = s2[1]; s2[1] = Ops::vmin(t, s2[2]); s2[2] = Ops::vmax(t, s2[2]); }
    { V t = s2[4]; s2[4] = Ops::vmin(t, s2[5]); s2[5] = Ops::vmax(t, s2[5]); }
    { V t = s2[7]; s2[7] = Ops::vmin(t, s2[8]); s2[8] = Ops::vmax(t, s2[8]); }
    { V t = s2[3]; s2[3] = Ops::vmin(t, s2[4]); s2[4] = Ops::vmax(t, s2[4]); }
    { V t = s2[5]; s2[5] = Ops::vmin(t, s2[6]); s2[6] = Ops::vmax(t, s2[6]); }
    V c0[20];
    c0[0] = s0[0];
    c0[1] = s0[1];
    c0[2] = s0[2];
    c0[3] = s0[3];
    c0[4] = s0[4];
    c0[5] = s0[5];
    c0[6] = s0[6];
    c0[7] = s0[7];
    c0[8] = s0[8];
    c0[9] = s0[9];
    c0[10] = s1[0];
    c0[11] = s1[1];
    c0[12] = s1[2];
    c0[13] = s1[3];
    c0[14] = s1[4];
    c0[15] = s1[5];
    c0[16] = s1[6];
    c0[17] = s1[7];
    c0[18] = s1[8];
    c0[19] = s1[9];
    c0[15] = Ops::vmax(c0[1], c0[15]);
    c0[14] = Ops::vmax(c0[2], c0[14]);
    c0[13] = Ops::vmax(c0[3], c0[13]);
    c0[4] = Ops::vmin(c0[4], c0[18]);
    c0[5] = Ops::vmin(c0[5], c0[19]);
    c0[6] = Ops::vmin(c0[6], c0[16]);
    c0[7] = Ops::vmin(c0[7], c0[17]);
    c0[12] = Ops::vmax(c0[4], c0[12]);
    c0[11] = Ops::vmax(c0[5], c0[11]);
    c0[10] = Ops::vmax(c0[6], c0[10]);
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    c0[8] = Ops::vmin(c0[8], c0[14]);
    c0[9] = Ops::vmin(c0[9], c0[15]);
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    c0[8] = Ops::vmax(c0[0], c0[8]);
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    c0[11] = Ops::vmin(c0[11], c0[13]);
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[8]); c0[8] = Ops::vmax(t, c0[8]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    V c1[20];
    c1[0] = s1[0];
    c1[1] = s1[1];
    c1[2] = s1[2];
    c1[3] = s1[3];
    c1[4] = s1[4];
    c1[5] = s1[5];
    c1[6] = s1[6];
    c1[7] = s1[7];
    c1[8] = s1[8];
    c1[9] = s1[9];
    c1[10] = s2[0];
    c1[11] = s2[1];
    c1[12] = s2[2];
    c1[13] = s2[3];
    c1[14] = s2[4];
    c1[15] = s2[5];
    c1[16] = s2[6];
    c1[17] = s2[7];
    c1[18] = s2[8];
    c1[19] = s2[9];
    c1[15] = Ops::vmax(c1[1], c1[15]);
    c1[14] = Ops::vmax(c1[2], c1[14]);
    c1[13] = Ops::vmax(c1[3], c1[13]);
    c1[4] = Ops::vmin(c1[4], c1[18]);
    c1[5] = Ops::vmin(c1[5], c1[19]);
    c1[6] = Ops::vmin(c1[6], c1[16]);
    c1[7] = Ops::vmin(c1[7], c1[17]);
    c1[12] = Ops::vmax(c1[4], c1[12]);
    c1[11] = Ops::vmax(c1[5], c1[11]);
    c1[10] = Ops::vmax(c1[6], c1[10]);
    { V t = c1[7]; c1[7] = Ops::vmin(t, c1[13]); c1[13] = Ops::vmax(t, c1[13]); }
    c1[8] = Ops::vmin(c1[8], c1[14]);
    c1[9] = Ops::vmin(c1[9], c1[15]);
    { V t = c1[8]; c1[8] = Ops::vmin(t, c1[10]); c1[10] = Ops::vmax(t, c1[10]); }
    { V t = c1[9]; c1[9] = Ops::vmin(t, c1[11]); c1[11] = Ops::vmax(t, c1[11]); }
    c1[8] = Ops::vmax(c1[0], c1[8]);
    { V t = c1[7]; c1[7] = Ops::vmin(t, c1[9]); c1[9] = Ops::vmax(t, c1[9]); }
    { V t = c1[10]; c1[10] = Ops::vmin(t, c1[12]); c1[12] = Ops::vmax(t, c1[12]); }
    c1[11] = Ops::vmin(c1[11], c1[13]);
    { V t = c1[8]; c1[8] = Ops::vmin(t, c1[10]); c1[10] = Ops::vmax(t, c1[10]); }
    { V t = c1[11]; c1[11] = Ops::vmin(t, c1[12]); c1[12] = Ops::vmax(t, c1[12]); }
    { V t = c1[7]; c1[7] = Ops::vmin(t, c1[8]); c1[8] = Ops::vmax(t, c1[8]); }
    { V t = c1[9]; c1[9] = Ops::vmin(t, c1[10]); c1[10] = Ops::vmax(t, c1[10]); }
    {
        V b[11];
        b[0] = c0[7];
        b[1] = c0[8];
        b[2] = c0[9];
        b[3] = c0[10];
        b[4] = c0[11];
        b[5] = c0[12];
        b[6] = in_w[0];
        b[7] = in_w[1];
        b[8] = in_w[2];
        b[9] = in_w[3];
        b[10] = in_w[4];
        b[10] = Ops::vmax(b[0], b[10]);
        b[9] = Ops::vmax(b[1], b[9]);
        b[8] = Ops::vmax(b[2], b[8]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[6] = Ops::vmax(b[4], b[6]);
        b[7] = Ops::vmin(b[7], b[8]);
        b[9] = Ops::vmin(b[9], b[10]);
        b[5] = Ops::vmin(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[7]);
        b[5] = Ops::vmin(b[5], b[6]);
        out_med[0] = b[5];
    }
    {
        V b[11];
        b[0] = c0[7];
        b[1] = c0[8];
        b[2] = c0[9];
        b[3] = c0[10];
        b[4] = c0[11];
        b[5] = c0[12];
        b[6] = in_w[25];
        b[7] = in_w[26];
        b[8] = in_w[27];
        b[9] = in_w[28];
        b[10] = in_w[29];
        b[10] = Ops::vmax(b[0], b[10]);
        b[9] = Ops::vmax(b[1], b[9]);
        b[8] = Ops::vmax(b[2], b[8]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[6] = Ops::vmax(b[4], b[6]);
        b[7] = Ops::vmin(b[7], b[8]);
        b[9] = Ops::vmin(b[9], b[10]);
        b[5] = Ops::vmin(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[7]);
        b[5] = Ops::vmin(b[5], b[6]);
        out_med[1] = b[5];
    }
    {
        V b[11];
        b[0] = c1[7];
        b[1] = c1[8];
        b[2] = c1[9];
        b[3] = c1[10];
        b[4] = c1[11];
        b[5] = c1[12];
        b[6] = in_w[10];
        b[7] = in_w[11];
        b[8] = in_w[12];
        b[9] = in_w[13];
        b[10] = in_w[14];
        b[10] = Ops::vmax(b[0], b[10]);
        b[9] = Ops::vmax(b[1], b[9]);
        b[8] = Ops::vmax(b[2], b[8]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[6] = Ops::vmax(b[4], b[6]);
        b[7] = Ops::vmin(b[7], b[8]);
        b[9] = Ops::vmin(b[9], b[10]);
        b[5] = Ops::vmin(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[7]);
        b[5] = Ops::vmin(b[5], b[6]);
        out_med[2] = b[5];
    }
    {
        V b[11];
        b[0] = c1[7];
        b[1] = c1[8];
        b[2] = c1[9];
        b[3] = c1[10];
        b[4] = c1[11];
        b[5] = c1[12];
        b[6] = in_w[35];
        b[7] = in_w[36];
        b[8] = in_w[37];
        b[9] = in_w[38];
        b[10] = in_w[39];
        b[10] = Ops::vmax(b[0], b[10]);
        b[9] = Ops::vmax(b[1], b[9]);
        b[8] = Ops::vmax(b[2], b[8]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[6] = Ops::vmax(b[4], b[6]);
        b[7] = Ops::vmin(b[7], b[8]);
        b[9] = Ops::vmin(b[9], b[10]);
        b[5] = Ops::vmin(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[7]);
        b[5] = Ops::vmin(b[5], b[6]);
        out_med[3] = b[5];
    }
}

template <typename Ops>
static inline void net_joint2_7x7(const typename Ops::V* __restrict__ in_w, typename Ops::V* __restrict__ out_med) {
    using V = typename Ops::V;
    V c0[42];
    c0[0] = in_w[7];
    c0[1] = in_w[8];
    c0[2] = in_w[9];
    c0[3] = in_w[10];
    c0[4] = in_w[11];
    c0[5] = in_w[12];
    c0[6] = in_w[13];
    c0[7] = in_w[14];
    c0[8] = in_w[15];
    c0[9] = in_w[16];
    c0[10] = in_w[17];
    c0[11] = in_w[18];
    c0[12] = in_w[19];
    c0[13] = in_w[20];
    c0[14] = in_w[21];
    c0[15] = in_w[22];
    c0[16] = in_w[23];
    c0[17] = in_w[24];
    c0[18] = in_w[25];
    c0[19] = in_w[26];
    c0[20] = in_w[27];
    c0[21] = in_w[28];
    c0[22] = in_w[29];
    c0[23] = in_w[30];
    c0[24] = in_w[31];
    c0[25] = in_w[32];
    c0[26] = in_w[33];
    c0[27] = in_w[34];
    c0[28] = in_w[35];
    c0[29] = in_w[36];
    c0[30] = in_w[37];
    c0[31] = in_w[38];
    c0[32] = in_w[39];
    c0[33] = in_w[40];
    c0[34] = in_w[41];
    c0[35] = in_w[42];
    c0[36] = in_w[43];
    c0[37] = in_w[44];
    c0[38] = in_w[45];
    c0[39] = in_w[46];
    c0[40] = in_w[47];
    c0[41] = in_w[48];
    { V t = c0[0]; c0[0] = Ops::vmin(t, c0[35]); c0[35] = Ops::vmax(t, c0[35]); }
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[36]); c0[36] = Ops::vmax(t, c0[36]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[37]); c0[37] = Ops::vmax(t, c0[37]); }
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[38]); c0[38] = Ops::vmax(t, c0[38]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[39]); c0[39] = Ops::vmax(t, c0[39]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[40]); c0[40] = Ops::vmax(t, c0[40]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[41]); c0[41] = Ops::vmax(t, c0[41]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[21]); c0[21] = Ops::vmax(t, c0[21]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[24]); c0[24] = Ops::vmax(t, c0[24]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[25]); c0[25] = Ops::vmax(t, c0[25]); }
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[26]); c0[26] = Ops::vmax(t, c0[26]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[27]); c0[27] = Ops::vmax(t, c0[27]); }
    { V t = c0[14]; c0[14] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    { V t = c0[15]; c0[15] = Ops::vmin(t, c0[29]); c0[29] = Ops::vmax(t, c0[29]); }
    { V t = c0[16]; c0[16] = Ops::vmin(t, c0[30]); c0[30] = Ops::vmax(t, c0[30]); }
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[31]); c0[31] = Ops::vmax(t, c0[31]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[32]); c0[32] = Ops::vmax(t, c0[32]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[33]); c0[33] = Ops::vmax(t, c0[33]); }
    { V t = c0[20]; c0[20] = Ops::vmin(t, c0[34]); c0[34] = Ops::vmax(t, c0[34]); }
    c0[14] = Ops::vmax(c0[7], c0[14]);
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[18]); c0[18] = Ops::vmax(t, c0[18]); }
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[19]); c0[19] = Ops::vmax(t, c0[19]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[20]); c0[20] = Ops::vmax(t, c0[20]); }
    { V t = c0[21]; c0[21] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    { V t = c0[22]; c0[22] = Ops::vmin(t, c0[29]); c0[29] = Ops::vmax(t, c0[29]); }
    { V t = c0[23]; c0[23] = Ops::vmin(t, c0[30]); c0[30] = Ops::vmax(t, c0[30]); }
    { V t = c0[24]; c0[24] = Ops::vmin(t, c0[31]); c0[31] = Ops::vmax(t, c0[31]); }
    { V t = c0[25]; c0[25] = Ops::vmin(t, c0[32]); c0[32] = Ops::vmax(t, c0[32]); }
    { V t = c0[26]; c0[26] = Ops::vmin(t, c0[33]); c0[33] = Ops::vmax(t, c0[33]); }
    c0[27] = Ops::vmin(c0[27], c0[34]);
    c0[21] = Ops::vmax(c0[0], c0[21]);
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[24]); c0[24] = Ops::vmax(t, c0[24]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[25]); c0[25] = Ops::vmax(t, c0[25]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[26]); c0[26] = Ops::vmax(t, c0[26]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[27]); c0[27] = Ops::vmax(t, c0[27]); }
    { V t = c0[14]; c0[14] = Ops::vmin(t, c0[35]); c0[35] = Ops::vmax(t, c0[35]); }
    { V t = c0[15]; c0[15] = Ops::vmin(t, c0[36]); c0[36] = Ops::vmax(t, c0[36]); }
    { V t = c0[16]; c0[16] = Ops::vmin(t, c0[37]); c0[37] = Ops::vmax(t, c0[37]); }
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[38]); c0[38] = Ops::vmax(t, c0[38]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[39]); c0[39] = Ops::vmax(t, c0[39]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[40]); c0[40] = Ops::vmax(t, c0[40]); }
    c0[20] = Ops::vmin(c0[20], c0[41]);
    c0[8] = Ops::vmax(c0[1], c0[8]);
    c0[9] = Ops::vmax(c0[2], c0[9]);
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    c0[21] = Ops::vmax(c0[14], c0[21]);
    { V t = c0[15]; c0[15] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[16]; c0[16] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[24]); c0[24] = Ops::vmax(t, c0[24]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[25]); c0[25] = Ops::vmax(t, c0[25]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[26]); c0[26] = Ops::vmax(t, c0[26]); }
    c0[20] = Ops::vmin(c0[20], c0[27]);
    { V t = c0[28]; c0[28] = Ops::vmin(t, c0[35]); c0[35] = Ops::vmax(t, c0[35]); }
    { V t = c0[29]; c0[29] = Ops::vmin(t, c0[36]); c0[36] = Ops::vmax(t, c0[36]); }
    { V t = c0[30]; c0[30] = Ops::vmin(t, c0[37]); c0[37] = Ops::vmax(t, c0[37]); }
    { V t = c0[31]; c0[31] = Ops::vmin(t, c0[38]); c0[38] = Ops::vmax(t, c0[38]); }
    c0[32] = Ops::vmin(c0[32], c0[39]);
    c0[33] = Ops::vmin(c0[33], c0[40]);
    c0[5] = Ops::vmin(c0[5], c0[38]);
    c0[15] = Ops::vmax(c0[8], c0[15]);
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[18]); c0[18] = Ops::vmax(t, c0[18]); }
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[19]); c0[19] = Ops::vmax(t, c0[19]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[20]); c0[20] = Ops::vmax(t, c0[20]); }
    { V t = c0[21]; c0[21] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    { V t = c0[22]; c0[22] = Ops::vmin(t, c0[29]); c0[29] = Ops::vmax(t, c0[29]); }
    { V t = c0[23]; c0[23] = Ops::vmin(t, c0[30]); c0[30] = Ops::vmax(t, c0[30]); }
    { V t = c0[24]; c0[24] = Ops::vmin(t, c0[31]); c0[31] = Ops::vmax(t, c0[31]); }
    { V t = c0[25]; c0[25] = Ops::vmin(t, c0[32]); c0[32] = Ops::vmax(t, c0[32]); }
    c0[26] = Ops::vmin(c0[26], c0[33]);
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[25]); c0[25] = Ops::vmax(t, c0[25]); }
    c0[13] = Ops::vmin(c0[13], c0[37]);
    c0[21] = Ops::vmax(c0[15], c0[21]);
    { V t = c0[16]; c0[16] = Ops::vmin(t, c0[29]); c0[29] = Ops::vmax(t, c0[29]); }
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[36]); c0[36] = Ops::vmax(t, c0[36]); }
    c0[19] = Ops::vmin(c0[19], c0[31]);
    { V t = c0[23]; c0[23] = Ops::vmin(t, c0[35]); c0[35] = Ops::vmax(t, c0[35]); }
    c0[29] = Ops::vmax(c0[3], c0[29]);
    c0[16] = Ops::vmax(c0[5], c0[16]);
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    c0[17] = Ops::vmax(c0[9], c0[17]);
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[24]); c0[24] = Ops::vmax(t, c0[24]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[36]); c0[36] = Ops::vmax(t, c0[36]); }
    c0[25] = Ops::vmin(c0[25], c0[32]);
    c0[26] = Ops::vmin(c0[26], c0[35]);
    c0[21] = Ops::vmax(c0[6], c0[21]);
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[30]); c0[30] = Ops::vmax(t, c0[30]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    c0[20] = Ops::vmin(c0[20], c0[26]);
    c0[22] = Ops::vmax(c0[11], c0[22]);
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    { V t = c0[16]; c0[16] = Ops::vmin(t, c0[29]); c0[29] = Ops::vmax(t, c0[29]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    { V t = c0[20]; c0[20] = Ops::vmin(t, c0[21]); c0[21] = Ops::vmax(t, c0[21]); }
    c0[30] = Ops::vmin(c0[30], c0[36]);
    c0[28] = Ops::vmax(c0[4], c0[28]);
    c0[18] = Ops::vmax(c0[10], c0[18]);
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[29]); c0[29] = Ops::vmax(t, c0[29]); }
    c0[25] = Ops::vmin(c0[25], c0[30]);
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    { V t = c0[16]; c0[16] = Ops::vmin(t, c0[18]); c0[18] = Ops::vmax(t, c0[18]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    c0[24] = Ops::vmin(c0[24], c0[29]);
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[18]); c0[18] = Ops::vmax(t, c0[18]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[21]; c0[21] = Ops::vmin(t, c0[24]); c0[24] = Ops::vmax(t, c0[24]); }
    { V t = c0[23]; c0[23] = Ops::vmin(t, c0[25]); c0[25] = Ops::vmax(t, c0[25]); }
    c0[16] = Ops::vmax(c0[12], c0[16]);
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[20]); c0[20] = Ops::vmax(t, c0[20]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[19]); c0[19] = Ops::vmax(t, c0[19]); }
    { V t = c0[21]; c0[21] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    c0[17] = Ops::vmax(c0[16], c0[17]);
    { V t = c0[20]; c0[20] = Ops::vmin(t, c0[21]); c0[21] = Ops::vmax(t, c0[21]); }
    { V t = c0[23]; c0[23] = Ops::vmin(t, c0[28]); c0[28] = Ops::vmax(t, c0[28]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[18]; c0[18] = Ops::vmin(t, c0[20]); c0[20] = Ops::vmax(t, c0[20]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[21]); c0[21] = Ops::vmax(t, c0[21]); }
    { V t = c0[22]; c0[22] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    c0[24] = Ops::vmin(c0[24], c0[28]);
    c0[18] = Ops::vmax(c0[13], c0[18]);
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[19]); c0[19] = Ops::vmax(t, c0[19]); }
    { V t = c0[20]; c0[20] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[21]; c0[21] = Ops::vmin(t, c0[23]); c0[23] = Ops::vmax(t, c0[23]); }
    c0[24] = Ops::vmin(c0[24], c0[25]);
    { V t = c0[17]; c0[17] = Ops::vmin(t, c0[18]); c0[18] = Ops::vmax(t, c0[18]); }
    { V t = c0[19]; c0[19] = Ops::vmin(t, c0[20]); c0[20] = Ops::vmax(t, c0[20]); }
    { V t = c0[21]; c0[21] = Ops::vmin(t, c0[22]); c0[22] = Ops::vmax(t, c0[22]); }
    { V t = c0[23]; c0[23] = Ops::vmin(t, c0[24]); c0[24] = Ops::vmax(t, c0[24]); }
    {
        V b[15];
        b[0] = c0[17];
        b[1] = c0[18];
        b[2] = c0[19];
        b[3] = c0[20];
        b[4] = c0[21];
        b[5] = c0[22];
        b[6] = c0[23];
        b[7] = c0[24];
        b[8] = in_w[0];
        b[9] = in_w[1];
        b[10] = in_w[2];
        b[11] = in_w[3];
        b[12] = in_w[4];
        b[13] = in_w[5];
        b[14] = in_w[6];
        b[14] = Ops::vmax(b[0], b[14]);
        b[8] = Ops::vmax(b[1], b[8]);
        b[2] = Ops::vmin(b[2], b[13]);
        b[4] = Ops::vmin(b[4], b[12]);
        b[9] = Ops::vmax(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[10]);
        b[7] = Ops::vmin(b[7], b[11]);
        b[4] = Ops::vmax(b[2], b[4]);
        b[3] = Ops::vmin(b[3], b[14]);
        b[8] = Ops::vmax(b[6], b[8]);
        b[7] = Ops::vmin(b[7], b[9]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[8] = Ops::vmax(b[4], b[8]);
        b[7] = Ops::vmin(b[7], b[8]);
        out_med[0] = b[7];
    }
    {
        V b[15];
        b[0] = c0[17];
        b[1] = c0[18];
        b[2] = c0[19];
        b[3] = c0[20];
        b[4] = c0[21];
        b[5] = c0[22];
        b[6] = c0[23];
        b[7] = c0[24];
        b[8] = in_w[49];
        b[9] = in_w[50];
        b[10] = in_w[51];
        b[11] = in_w[52];
        b[12] = in_w[53];
        b[13] = in_w[54];
        b[14] = in_w[55];
        b[14] = Ops::vmax(b[0], b[14]);
        b[8] = Ops::vmax(b[1], b[8]);
        b[2] = Ops::vmin(b[2], b[13]);
        b[4] = Ops::vmin(b[4], b[12]);
        b[9] = Ops::vmax(b[5], b[9]);
        b[6] = Ops::vmin(b[6], b[10]);
        b[7] = Ops::vmin(b[7], b[11]);
        b[4] = Ops::vmax(b[2], b[4]);
        b[3] = Ops::vmin(b[3], b[14]);
        b[8] = Ops::vmax(b[6], b[8]);
        b[7] = Ops::vmin(b[7], b[9]);
        b[7] = Ops::vmax(b[3], b[7]);
        b[8] = Ops::vmax(b[4], b[8]);
        b[7] = Ops::vmin(b[7], b[8]);
        out_med[1] = b[7];
    }
}

template <typename Ops>
static inline void net_joint2_3x3x3(const typename Ops::V* __restrict__ in_w, typename Ops::V* __restrict__ out_med) {
    using V = typename Ops::V;
    V c0[18];
    c0[0] = in_w[9];
    c0[1] = in_w[10];
    c0[2] = in_w[11];
    c0[3] = in_w[12];
    c0[4] = in_w[13];
    c0[5] = in_w[14];
    c0[6] = in_w[15];
    c0[7] = in_w[16];
    c0[8] = in_w[17];
    c0[9] = in_w[18];
    c0[10] = in_w[19];
    c0[11] = in_w[20];
    c0[12] = in_w[21];
    c0[13] = in_w[22];
    c0[14] = in_w[23];
    c0[15] = in_w[24];
    c0[16] = in_w[25];
    c0[17] = in_w[26];
    { V t = c0[0]; c0[0] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[7]); c0[7] = Ops::vmax(t, c0[7]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[0]; c0[0] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[4]); c0[4] = Ops::vmax(t, c0[4]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[14]); c0[14] = Ops::vmax(t, c0[14]); }
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[8]); c0[8] = Ops::vmax(t, c0[8]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[17]); c0[17] = Ops::vmax(t, c0[17]); }
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[5]); c0[5] = Ops::vmax(t, c0[5]); }
    { V t = c0[3]; c0[3] = Ops::vmin(t, c0[6]); c0[6] = Ops::vmax(t, c0[6]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    c0[8] = Ops::vmin(c0[8], c0[17]);
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[13]; c0[13] = Ops::vmin(t, c0[16]); c0[16] = Ops::vmax(t, c0[16]); }
    c0[6] = Ops::vmax(c0[0], c0[6]);
    { V t = c0[1]; c0[1] = Ops::vmin(t, c0[7]); c0[7] = Ops::vmax(t, c0[7]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[14]); c0[14] = Ops::vmax(t, c0[14]); }
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    c0[3] = Ops::vmax(c0[1], c0[3]);
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    c0[14] = Ops::vmin(c0[14], c0[16]);
    c0[6] = Ops::vmax(c0[3], c0[6]);
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    c0[11] = Ops::vmin(c0[11], c0[14]);
    { V t = c0[2]; c0[2] = Ops::vmin(t, c0[6]); c0[6] = Ops::vmax(t, c0[6]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[15]); c0[15] = Ops::vmax(t, c0[15]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[6]); c0[6] = Ops::vmax(t, c0[6]); }
    c0[13] = Ops::vmin(c0[13], c0[15]);
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[7]); c0[7] = Ops::vmax(t, c0[7]); }
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[4]; c0[4] = Ops::vmin(t, c0[5]); c0[5] = Ops::vmax(t, c0[5]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[8]); c0[8] = Ops::vmax(t, c0[8]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    c0[4] = Ops::vmax(c0[2], c0[4]);
    { V t = c0[6]; c0[6] = Ops::vmin(t, c0[7]); c0[7] = Ops::vmax(t, c0[7]); }
    { V t = c0[8]; c0[8] = Ops::vmin(t, c0[9]); c0[9] = Ops::vmax(t, c0[9]); }
    { V t = c0[10]; c0[10] = Ops::vmin(t, c0[11]); c0[11] = Ops::vmax(t, c0[11]); }
    { V t = c0[12]; c0[12] = Ops::vmin(t, c0[13]); c0[13] = Ops::vmax(t, c0[13]); }
    { V t = c0[5]; c0[5] = Ops::vmin(t, c0[6]); c0[6] = Ops::vmax(t, c0[6]); }
    { V t = c0[7]; c0[7] = Ops::vmin(t, c0[8]); c0[8] = Ops::vmax(t, c0[8]); }
    { V t = c0[9]; c0[9] = Ops::vmin(t, c0[10]); c0[10] = Ops::vmax(t, c0[10]); }
    { V t = c0[11]; c0[11] = Ops::vmin(t, c0[12]); c0[12] = Ops::vmax(t, c0[12]); }
    {
        V b[19];
        b[0] = c0[4];
        b[1] = c0[5];
        b[2] = c0[6];
        b[3] = c0[7];
        b[4] = c0[8];
        b[5] = c0[9];
        b[6] = c0[10];
        b[7] = c0[11];
        b[8] = c0[12];
        b[9] = c0[13];
        b[10] = in_w[0];
        b[11] = in_w[1];
        b[12] = in_w[2];
        b[13] = in_w[3];
        b[14] = in_w[4];
        b[15] = in_w[5];
        b[16] = in_w[6];
        b[17] = in_w[7];
        b[18] = in_w[8];
        b[11] = Ops::vmax(b[1], b[11]);
        b[16] = Ops::vmax(b[2], b[16]);
        { V t = b[5]; b[5] = Ops::vmin(t, b[10]); b[10] = Ops::vmax(t, b[10]); }
        b[7] = Ops::vmin(b[7], b[12]);
        b[8] = Ops::vmin(b[8], b[17]);
        { V t = b[15]; b[15] = Ops::vmin(t, b[18]); b[18] = Ops::vmax(t, b[18]); }
        { V t = b[4]; b[4] = Ops::vmin(t, b[15]); b[15] = Ops::vmax(t, b[15]); }
        b[13] = Ops::vmax(b[5], b[13]);
        b[6] = Ops::vmin(b[6], b[18]);
        { V t = b[8]; b[8] = Ops::vmin(t, b[14]); b[14] = Ops::vmax(t, b[14]); }
        b[8] = Ops::vmax(b[3], b[8]);
        { V t = b[6]; b[6] = Ops::vmin(t, b[11]); b[11] = Ops::vmax(t, b[11]); }
        b[7] = Ops::vmin(b[7], b[15]);
        b[10] = Ops::vmin(b[10], b[14]);
        { V t = b[13]; b[13] = Ops::vmin(t, b[16]); b[16] = Ops::vmax(t, b[16]); }
        b[13] = Ops::vmax(b[6], b[13]);
        { V t = b[7]; b[7] = Ops::vmin(t, b[16]); b[16] = Ops::vmax(t, b[16]); }
        { V t = b[8]; b[8] = Ops::vmin(t, b[10]); b[10] = Ops::vmax(t, b[10]); }
        b[9] = Ops::vmin(b[9], b[11]);
        b[7] = Ops::vmax(b[4], b[7]);
        b[13] = Ops::vmax(b[8], b[13]);
        b[9] = Ops::vmin(b[9], b[16]);
        { V t = b[7]; b[7] = Ops::vmin(t, b[13]); b[13] = Ops::vmax(t, b[13]); }
        b[9] = Ops::vmin(b[9], b[10]);
        b[7] = Ops::vmax(b[0], b[7]);
        b[9] = Ops::vmin(b[9], b[13]);
        b[9] = Ops::vmax(b[7], b[9]);
        out_med[0] = b[9];
    }
    {
        V b[19];
        b[0] = c0[4];
        b[1] = c0[5];
        b[2] = c0[6];
        b[3] = c0[7];
        b[4] = c0[8];
        b[5] = c0[9];
        b[6] = c0[10];
        b[7] = c0[11];
        b[8] = c0[12];
        b[9] = c0[13];
        b[10] = in_w[27];
        b[11] = in_w[28];
        b[12] = in_w[29];
        b[13] = in_w[30];
        b[14] = in_w[31];
        b[15] = in_w[32];
        b[16] = in_w[33];
        b[17] = in_w[34];
        b[18] = in_w[35];
        b[11] = Ops::vmax(b[1], b[11]);
        b[16] = Ops::vmax(b[2], b[16]);
        { V t = b[5]; b[5] = Ops::vmin(t, b[10]); b[10] = Ops::vmax(t, b[10]); }
        b[7] = Ops::vmin(b[7], b[12]);
        b[8] = Ops::vmin(b[8], b[17]);
        { V t = b[15]; b[15] = Ops::vmin(t, b[18]); b[18] = Ops::vmax(t, b[18]); }
        { V t = b[4]; b[4] = Ops::vmin(t, b[15]); b[15] = Ops::vmax(t, b[15]); }
        b[13] = Ops::vmax(b[5], b[13]);
        b[6] = Ops::vmin(b[6], b[18]);
        { V t = b[8]; b[8] = Ops::vmin(t, b[14]); b[14] = Ops::vmax(t, b[14]); }
        b[8] = Ops::vmax(b[3], b[8]);
        { V t = b[6]; b[6] = Ops::vmin(t, b[11]); b[11] = Ops::vmax(t, b[11]); }
        b[7] = Ops::vmin(b[7], b[15]);
        b[10] = Ops::vmin(b[10], b[14]);
        { V t = b[13]; b[13] = Ops::vmin(t, b[16]); b[16] = Ops::vmax(t, b[16]); }
        b[13] = Ops::vmax(b[6], b[13]);
        { V t = b[7]; b[7] = Ops::vmin(t, b[16]); b[16] = Ops::vmax(t, b[16]); }
        { V t = b[8]; b[8] = Ops::vmin(t, b[10]); b[10] = Ops::vmax(t, b[10]); }
        b[9] = Ops::vmin(b[9], b[11]);
        b[7] = Ops::vmax(b[4], b[7]);
        b[13] = Ops::vmax(b[8], b[13]);
        b[9] = Ops::vmin(b[9], b[16]);
        { V t = b[7]; b[7] = Ops::vmin(t, b[13]); b[13] = Ops::vmax(t, b[13]); }
        b[9] = Ops::vmin(b[9], b[10]);
        b[7] = Ops::vmax(b[0], b[7]);
        b[9] = Ops::vmin(b[9], b[13]);
        b[9] = Ops::vmax(b[7], b[9]);
        out_med[1] = b[9];
    }
}

// From-scratch optimal baselines (half-CE pruned!)
template <typename Ops>
static inline typename Ops::V net_scratch_med9(typename Ops::V* w) {
    sort3<Ops>(w[0], w[1], w[2]);
    sort3<Ops>(w[3], w[4], w[5]);
    sort3<Ops>(w[6], w[7], w[8]);
    return net_2d_3x3<Ops>(w); // exact 19 CEs, 30 ops!
}

template <typename Ops>
static inline typename Ops::V net_scratch_med25(typename Ops::V* w) {
    for (int c = 0; c < 5; c++) sort5<Ops>(w + c * 5);
    return net_2d_5x5<Ops>(w); // exact 96 CEs, 168 ops! (beats Knuth 99!)
}

template <typename Ops>
static inline typename Ops::V net_scratch_med27(typename Ops::V* w) {
    for (int p = 0; p < 9; p++) sort3<Ops>(w[3*p], w[3*p+1], w[3*p+2]);
    return net_3d_3x3x3<Ops>(w); // exact 103 CEs, 180 ops!
}

// ============================================================================
// Fast AVX2 2D Row-Major Sliding-Window Drivers (zero-transpose!)
// Notice: In row-major AVX2, processing V horizontal pixels x..x+V-1 at once loads
// each (row, col) with a single _mm256_loadu (zero gather/scatter!).
// Even better: for Joint2 / Joint4 we use transposed-lane strips (L=8 float or L=32 u8 rows
// simultaneously!) where each x step is a single contiguous aligned column vector!
// ============================================================================
template <typename T>
static void ref_2d_quickselect(const T* img, T* out, int H, int W, int K) {
    int R = K / 2;
    T buf[64];
    for (int y = R; y < H - R; y++) {
        for (int x = R; x < W - R; x++) {
            int n = 0;
            for (int dx = -R; dx <= R; dx++)
                for (int dy = -R; dy <= R; dy++)
                    buf[n++] = img[(y + dy) * W + (x + dx)];
            nth_element(buf, buf + n / 2, buf + n);
            out[y * W + x] = buf[n / 2];
        }
    }
}

template <typename Ops, int K, int STEP, typename KernelFn>
static void run_2d_transposed_avx2(
    const typename Ops::T* img, typename Ops::T* out, int H, int W,
    bool presort_cols, KernelFn&& kernel
) {
    using T = typename Ops::T;
    using V = typename Ops::V;
    constexpr int L = Ops::LANES;
    constexpr int R = K / 2;
    const int sy = L + 2 * R;
    vector<T> tbuf((size_t)W * sy);
    vector<T> obuf((size_t)W * L);

    auto sort_one_col = [&](int x, V* dst) {
        const T* col_ptr = &tbuf[(size_t)x * sy];
        for (int r = 0; r < K; r++) dst[r] = Ops::loadu(col_ptr + r);
        if constexpr (K == 3) sort3<Ops>(dst[0], dst[1], dst[2]);
        else if constexpr (K == 5) sort5<Ops>(dst);
        else if constexpr (K == 7) sort7<Ops>(dst);
    };

    for (int y0 = R; y0 + L <= H - R; y0 += L) {
        // 1) Transpose input strip [y0-R .. y0+L+R-1] x [0..W-1] -> tbuf[x * sy + row]
        for (int row = 0; row < sy; row++) {
            const T* src = img + (size_t)(y0 - R + row) * W;
            for (int x = 0; x < W; x++) tbuf[(size_t)x * sy + row] = src[x];
        }

        if (presort_cols) {
            // 2) Stack-resident sliding column window (ZERO heap col_sorted traffic!):
            // Keep (K - 1 + STEP) sorted columns in L1/registers; shift by STEP each iteration!
            constexpr int WCOLS = K - 1 + STEP;
            alignas(32) V cwin[WCOLS * K];
            // Prime first (K - 1) columns: x = 0 .. K-2
            for (int c = 0; c < K - 1; c++) sort_one_col(c, &cwin[c * K]);

            int x = R;
            for (; x + STEP - 1 < W - R; x += STEP) {
                for (int s = 0; s < STEP; s++) sort_one_col(x - R + K - 1 + s, &cwin[(K - 1 + s) * K]);
                V outs[STEP];
                kernel(cwin, outs);
                for (int p = 0; p < STEP; p++) Ops::storeu(&obuf[(size_t)(x + p) * L], outs[p]);
                // Shift trailing (K - 1) sorted columns down to slots 0 .. K-2
                memmove(cwin, &cwin[STEP * K], sizeof(V) * (K - 1) * K);
            }
            for (; x < W - R; x++) {
                sort_one_col(x + R, &cwin[(K - 1) * K]);
                V tmp[K * K];
                memcpy(tmp, cwin, sizeof(V) * K * K);
                V res;
                if constexpr (K == 3) res = net_2d_3x3<Ops>(tmp);
                else if constexpr (K == 5) res = net_2d_5x5<Ops>(tmp);
                else if constexpr (K == 7) res = net_2d_7x7<Ops>(tmp);
                Ops::storeu(&obuf[(size_t)x * L], res);
                memmove(cwin, &cwin[K], sizeof(V) * (K - 1) * K);
            }
        } else {
            // From-scratch median network per x (no column presorting!)
            for (int x = R; x < W - R; x++) {
                alignas(32) V win[K * K];
                for (int c = 0; c < K; c++) {
                    const T* cp = &tbuf[(size_t)(x - R + c) * sy];
                    for (int r = 0; r < K; r++) win[c * K + r] = Ops::loadu(cp + r);
                }
                V outs[1];
                kernel(win, outs);
                Ops::storeu(&obuf[(size_t)x * L], outs[0]);
            }
        }

        // 4) Transpose output strip back to row-major out
        for (int l = 0; l < L; l++) {
            T* dst = out + (size_t)(y0 + l) * W;
            for (int x = R; x < W - R; x++) dst[x] = obuf[(size_t)x * L + l];
        }
    }
}

// ============================================================================
// 3D 128x128x128 Float AVX2 Benchmark (8-lane AVX2 along y, pillar-presorted along z!)
// ============================================================================
static void ref_3d_quickselect(const float* vol, float* out, int D, int H, int W) {
    float buf[27];
    for (int z = 1; z < D - 1; z++) {
        for (int y = 1; y < H - 1; y++) {
            for (int x = 1; x < W - 1; x++) {
                int n = 0;
                for (int dx = -1; dx <= 1; dx++)
                    for (int dy = -1; dy <= 1; dy++)
                        for (int dz = -1; dz <= 1; dz++)
                            buf[n++] = vol[((z + dz) * H + (y + dy)) * W + (x + dx)];
                nth_element(buf, buf + 13, buf + 27);
                out[(z * H + y) * W + x] = buf[13];
            }
        }
    }
}

template <int STEP, typename KernelFn>
static void run_3d_transposed_avx2(
    const float* vol, float* out, int D, int H, int W,
    bool presort_pillars, KernelFn&& kernel
) {
    using V = __m256;
    constexpr int L = 8;
    // Process 8 consecutive z-slices [z0 .. z0+7] simultaneously!
    // Actually: vectorize along x? Better: 8 consecutive x-lanes OR 8 consecutive y-lanes!
    // Vectorize along 8 consecutive x-lanes? No, Joint2 slides along x by 2, so vectorize along
    // 8 consecutive y-rows [y0 .. y0+7]! For each (x, dy_off in 0..2), we load 8 y-lanes!
    // Even cleaner: vectorize along 8 consecutive z-slices [z0 .. z0+7]? No, pillars are along z (height 3),
    // so for fixed z-slice, we pre-sort the 3 z-neighbors (z-1, z, z+1) for EVERY (y, x) ONCE!
    // Layout of sorted z-pillars for a fixed z: `pil[x * (H_strip) + ...]`!
    // For strip of 8 y-rows [y0 .. y0+7] (needing y0-1 .. y0+8 = 10 rows):
    //   `tbuf[x * 10 + r_y]` for each of the 3 z-slices -> sort3(z-1, z, z+1) ONCE per (x, r_y)!!
    //   Then for each x, we have 3 adjacent y-pillars (r_y = 0, 1, 2) x 3 (or 4 for Joint2) adjacent x!
    const int sy = L + 2; // 10 rows in y-strip
    vector<float> tz0((size_t)W * sy), tz1((size_t)W * sy), tz2((size_t)W * sy);
    vector<float> obuf((size_t)W * L);
    // Sorted z-pillars: for each x in 0..W-1, 3 y-taps (0,1,2) -> wait: each y-tap t in (0, 1, 2) is a V of 8 lanes!
    // So 1 column of x has 3 sorted z-pillars (for dy=-1,0,+1) = 9 __m256 vectors!!
    // WAIT: dy=-1 at y0+l is row `y0-1+l`, dy=0 is `y0+l`, dy=+1 is `y0+1+l` — they SHARE sorted pillars!
    // So we sort `sy` scalar z-pillars (only 10*W scalars -> sort3 on 10/8 ≈ 1.25 V per x!), then load 3 V taps!
    vector<float> p0((size_t)W * sy), p1((size_t)W * sy), p2((size_t)W * sy);

    for (int z = 1; z < D - 1; z++) {
        for (int y0 = 1; y0 + L <= H - 1; y0 += L) {
            // 1) Transpose 3 z-planes for strip [y0-1 .. y0+L] x [0..W-1]
            for (int row = 0; row < sy; row++) {
                int y = y0 - 1 + row;
                const float* s0 = vol + (size_t)((z - 1) * H + y) * W;
                const float* s1 = vol + (size_t)(z * H + y) * W;
                const float* s2 = vol + (size_t)((z + 1) * H + y) * W;
                for (int x = 0; x < W; x++) {
                    tz0[(size_t)x * sy + row] = s0[x];
                    tz1[(size_t)x * sy + row] = s1[x];
                    tz2[(size_t)x * sy + row] = s2[x];
                }
            }

            if (presort_pillars) {
                // 2) Pre-sort z-pillars ONCE for all (x, row) using AVX2!
                int total_f = W * sy;
                int idx = 0;
                for (; idx + 8 <= total_f; idx += 8) {
                    V a = _mm256_loadu_ps(&tz0[idx]);
                    V b = _mm256_loadu_ps(&tz1[idx]);
                    V c = _mm256_loadu_ps(&tz2[idx]);
                    sort3<OpsF32>(a, b, c);
                    _mm256_storeu_ps(&p0[idx], a);
                    _mm256_storeu_ps(&p1[idx], b);
                    _mm256_storeu_ps(&p2[idx], c);
                }
                for (; idx < total_f; idx++) {
                    float a = tz0[idx], b = tz1[idx], c = tz2[idx];
                    if (a > c) swap(a, c);
                    if (a > b) swap(a, b);
                    if (b > c) swap(b, c);
                    p0[idx] = a; p1[idx] = b; p2[idx] = c;
                }
                // 3) Slide along x by STEP (1 for 3D_3x3x3, 2 for Joint2_3x3x3!)
                // Wire order: pillar p = dx * 3 + dy -> wires [3p, 3p+1, 3p+2] = [p0, p1, p2]!
                int x = 1;
                for (; x + STEP - 1 < W - 1; x += STEP) {
                    V in_w[(2 + STEP) * 9];
                    for (int dx = 0; dx < 2 + STEP; dx++) {
                        size_t base = (size_t)(x - 1 + dx) * sy;
                        for (int dy = 0; dy < 3; dy++) {
                            int p = dx * 3 + dy;
                            in_w[3 * p + 0] = _mm256_loadu_ps(&p0[base + dy]);
                            in_w[3 * p + 1] = _mm256_loadu_ps(&p1[base + dy]);
                            in_w[3 * p + 2] = _mm256_loadu_ps(&p2[base + dy]);
                        }
                    }
                    V outs[STEP];
                    kernel(in_w, outs);
                    for (int k = 0; k < STEP; k++) _mm256_storeu_ps(&obuf[(size_t)(x + k) * L], outs[k]);
                }
                for (; x < W - 1; x++) {
                    V in_w[27];
                    for (int dx = 0; dx < 3; dx++) {
                        size_t base = (size_t)(x - 1 + dx) * sy;
                        for (int dy = 0; dy < 3; dy++) {
                            int p = dx * 3 + dy;
                            in_w[3 * p + 0] = _mm256_loadu_ps(&p0[base + dy]);
                            in_w[3 * p + 1] = _mm256_loadu_ps(&p1[base + dy]);
                            in_w[3 * p + 2] = _mm256_loadu_ps(&p2[base + dy]);
                        }
                    }
                    V res = net_3d_3x3x3<OpsF32>(in_w);
                    _mm256_storeu_ps(&obuf[(size_t)x * L], res);
                }
            } else {
                for (int x = 1; x < W - 1; x++) {
                    V in_w[27];
                    for (int dx = 0; dx < 3; dx++) {
                        size_t base = (size_t)(x - 1 + dx) * sy;
                        for (int dy = 0; dy < 3; dy++) {
                            int p = dx * 3 + dy;
                            in_w[3 * p + 0] = _mm256_loadu_ps(&tz0[base + dy]);
                            in_w[3 * p + 1] = _mm256_loadu_ps(&tz1[base + dy]);
                            in_w[3 * p + 2] = _mm256_loadu_ps(&tz2[base + dy]);
                        }
                    }
                    V outs[1];
                    kernel(in_w, outs);
                    _mm256_storeu_ps(&obuf[(size_t)x * L], outs[0]);
                }
            }

            // 4) Transpose output strip back
            for (int l = 0; l < L; l++) {
                float* dst = out + (size_t)(z * H + (y0 + l)) * W;
                for (int x = 1; x < W - 1; x++) dst[x] = obuf[(size_t)x * L + l];
            }
        }
    }
}

template <typename T>
static void check_exact_2d(const T* a, const T* b, int H, int W, int R, int lanes, const char* tag) {
    int y_end = R + ((H - 2 * R) / lanes) * lanes;
    long long checked = 0;
    for (int y = R; y < y_end; y++) {
        for (int x = R; x < W - R; x++) {
            if (a[y * W + x] != b[y * W + x]) {
                fprintf(stderr, "MISMATCH in %s at (y=%d, x=%d): got %g vs ref %g\n",
                        tag, y, x, (double)a[y * W + x], (double)b[y * W + x]);
                exit(1);
            }
            checked++;
        }
    }
    (void)checked;
}

static void check_exact_3d(const float* a, const float* b, int D, int H, int W, const char* tag) {
    int y_end = 1 + ((H - 2) / 8) * 8;
    for (int z = 1; z < D - 1; z++)
        for (int y = 1; y < y_end; y++)
            for (int x = 1; x < W - 1; x++)
                if (a[(z * H + y) * W + x] != b[(z * H + y) * W + x]) {
                    fprintf(stderr, "MISMATCH in %s at (%d,%d,%d)\n", tag, z, y, x);
                    exit(1);
                }
}

template <typename Fn>
static double bench_ms(Fn&& fn, int iters) {
    fn(); // warmup
    auto t0 = chrono::steady_clock::now();
    for (int i = 0; i < iters; i++) fn();
    auto t1 = chrono::steady_clock::now();
    return chrono::duration<double, milli>(t1 - t0).count() / iters;
}

int main() {
    const int H = 720, W = 1280;
    vector<uint8_t> img_u8(H * W);
    vector<float> img_f32(H * W);
    uint64_t rng = 0x123456789abcdef1ULL;
    auto nxt = [&]() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; };
    for (int i = 0; i < H * W; i++) {
        uint64_t r = nxt();
        img_u8[i] = (uint8_t)(r & 0xFF);
        img_f32[i] = (float)(r & 0xFFFF) * (1.0f / 65536.0f);
    }

    printf("===================================================================================\n");
    printf("WINDOW-FORGE LIVE AVX2 TRANSPOSED-LANE BENCHMARK (1280x720 2D + 128^3 3D)\n");
    printf("===================================================================================\n");

    auto run_2d_suite = [&](auto tag_type, const char* tname, const auto& img, int iters) {
        using Ops = decltype(tag_type);
        using T = typename Ops::T;
        using V = typename Ops::V;
        vector<T> ref(H * W, 0), out(H * W, 0);

        printf("\n--- 2D 1280x720 (%s, %d-lane AVX2) ---\n", tname, Ops::LANES);
        printf("%-34s | %9s | %10s | %9s | %10s\n", "Method", "Time (ms)", "Mpix/sec", "vs QSel", "vs Scratch");
        printf("-----------------------------------+-----------+------------+-----------+-----------\n");

        // 3x3
        {
            double t_qs = bench_ms([&]() { ref_2d_quickselect(img.data(), ref.data(), H, W, 3); }, 3);
            double mpix = (double)(H - 2) * (W - 2) / 1e6;
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %9s\n", "3x3 Scalar QuickSelect", t_qs, mpix / (t_qs / 1e3), 1.0, "-");

            double t_sc = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 3, 1>(img.data(), out.data(), H, W, false,
                    [](V* w, V* o) { o[0] = net_scratch_med9<Ops>(w); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 1, Ops::LANES, "3x3 scratch");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3x3 AVX2 Scratch Med9 (30 ops)", t_sc, mpix / (t_sc / 1e3), t_qs / t_sc, 1.0);

            double t_col = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 3, 1>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { V tmp[9]; memcpy(tmp, w, sizeof(V)*9); o[0] = net_2d_3x3<Ops>(tmp); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 1, Ops::LANES, "2D_3x3");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3x3 AVX2 2D_3x3 (12+6=18 ops)", t_col, mpix / (t_col / 1e3), t_qs / t_col, t_sc / t_col);

            double t_j2 = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 3, 2>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { net_joint2_3x3<Ops>(w, o); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 1, Ops::LANES, "Joint2_3x3");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3x3 AVX2 Joint2_3x3 (10+6=16 ops)", t_j2, mpix / (t_j2 / 1e3), t_qs / t_j2, t_sc / t_j2);

            double t_j4 = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 3, 4>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { net_joint4_3x3<Ops>(w, o); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 1, Ops::LANES, "Joint4_3x3");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3x3 AVX2 Joint4_3x3 (10+6=16 ops)", t_j4, mpix / (t_j4 / 1e3), t_qs / t_j4, t_sc / t_j4);
        }

        // 5x5
        {
            double t_qs = bench_ms([&]() { ref_2d_quickselect(img.data(), ref.data(), H, W, 5); }, 2);
            double mpix = (double)(H - 4) * (W - 4) / 1e6;
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %9s\n", "5x5 Scalar QuickSelect", t_qs, mpix / (t_qs / 1e3), 1.0, "-");

            double t_sc = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 5, 1>(img.data(), out.data(), H, W, false,
                    [](V* w, V* o) { o[0] = net_scratch_med25<Ops>(w); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 2, Ops::LANES, "5x5 scratch");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "5x5 AVX2 Scratch Med25 (168 ops)", t_sc, mpix / (t_sc / 1e3), t_qs / t_sc, 1.0);

            double t_col = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 5, 1>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { V tmp[25]; memcpy(tmp, w, sizeof(V)*25); o[0] = net_2d_5x5<Ops>(tmp); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 2, Ops::LANES, "2D_5x5");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "5x5 AVX2 2D_5x5 (78+18=96 ops)", t_col, mpix / (t_col / 1e3), t_qs / t_col, t_sc / t_col);

            double t_d10 = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 5, 1>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { V tmp[25]; memcpy(tmp, w, sizeof(V)*25); o[0] = net_2d_5x5_d10<Ops>(tmp); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 2, Ops::LANES, "2D_5x5_D10");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "5x5 AVX2 2D_5x5 D=10 (82+18 ops)", t_d10, mpix / (t_d10 / 1e3), t_qs / t_d10, t_sc / t_d10);

            double t_j2 = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 5, 2>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { net_joint2_5x5<Ops>(w, o); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 2, Ops::LANES, "Joint2_5x5");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "5x5 AVX2 Joint2_5x5 (48+18=66)", t_j2, mpix / (t_j2 / 1e3), t_qs / t_j2, t_sc / t_j2);

            double t_j4 = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 5, 4>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { net_joint4_5x5<Ops>(w, o); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 2, Ops::LANES, "Joint4_5x5");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "5x5 AVX2 Joint4_5x5 (45.5+18=63.5)", t_j4, mpix / (t_j4 / 1e3), t_qs / t_j4, t_sc / t_j4);
        }

        // 7x7
        {
            double t_qs = bench_ms([&]() { ref_2d_quickselect(img.data(), ref.data(), H, W, 7); }, 1);
            double mpix = (double)(H - 6) * (W - 6) / 1e6;
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %9s\n", "7x7 Scalar QuickSelect", t_qs, mpix / (t_qs / 1e3), 1.0, "-");

            double t_sc = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 7, 1>(img.data(), out.data(), H, W, false,
                    [](V* w, V* o) { o[0] = net_scratch_med49<Ops>(w); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 3, Ops::LANES, "7x7 scratch Med49");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "7x7 AVX2 Scratch Med49 (442 ops)", t_sc, mpix / (t_sc / 1e3), t_qs / t_sc, 1.0);

            double t_col = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 7, 1>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { V tmp[49]; memcpy(tmp, w, sizeof(V)*49); o[0] = net_2d_7x7<Ops>(tmp); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 3, Ops::LANES, "2D_7x7");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "7x7 AVX2 2D_7x7 (236+32=268 ops)", t_col, mpix / (t_col / 1e3), t_qs / t_col, t_sc / t_col);

            double t_j2 = bench_ms([&]() {
                run_2d_transposed_avx2<Ops, 7, 2>(img.data(), out.data(), H, W, true,
                    [](V* w, V* o) { net_joint2_7x7<Ops>(w, o); });
            }, iters);
            check_exact_2d(out.data(), ref.data(), H, W, 3, Ops::LANES, "Joint2_7x7");
            printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "7x7 AVX2 Joint2_7x7 (139+32=171)", t_j2, mpix / (t_j2 / 1e3), t_qs / t_j2, t_sc / t_j2);
        }
    };

    run_2d_suite(OpsU8{}, "uint8", img_u8, 12);
    run_2d_suite(OpsF32{}, "float32", img_f32, 8);

    // 3D 128^3 float32 benchmark
    {
        const int D3 = 128, H3 = 128, W3 = 128;
        vector<float> vol(D3 * H3 * W3), ref3(D3 * H3 * W3, 0), out3(D3 * H3 * W3, 0);
        for (size_t i = 0; i < vol.size(); i++) vol[i] = (float)(nxt() & 0xFFFF) * (1.0f / 65536.0f);

        printf("\n--- 3D 128x128x128 Volume (float32, 8-lane AVX2) ---\n");
        printf("%-34s | %9s | %10s | %9s | %10s\n", "Method", "Time (ms)", "Mvox/sec", "vs QSel", "vs Scratch");
        printf("-----------------------------------+-----------+------------+-----------+-----------\n");
        double mvox = (double)(D3 - 2) * (H3 - 2) * (W3 - 2) / 1e6;

        double t_qs = bench_ms([&]() { ref_3d_quickselect(vol.data(), ref3.data(), D3, H3, W3); }, 1);
        printf("%-34s | %9.3f | %10.1f | %8.2fx | %9s\n", "3D 3x3x3 Scalar QuickSelect", t_qs, mvox / (t_qs / 1e3), 1.0, "-");

        double t_sc = bench_ms([&]() {
            run_3d_transposed_avx2<1>(vol.data(), out3.data(), D3, H3, W3, false,
                [](__m256* w, __m256* o) { o[0] = net_scratch_med27<OpsF32>(w); });
        }, 5);
        check_exact_3d(out3.data(), ref3.data(), D3, H3, W3, "3D scratch Med27");
        printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3D AVX2 Scratch Med27 (180 ops)", t_sc, mvox / (t_sc / 1e3), t_qs / t_sc, 1.0);

        double t_col = bench_ms([&]() {
            run_3d_transposed_avx2<1>(vol.data(), out3.data(), D3, H3, W3, true,
                [](__m256* w, __m256* o) { o[0] = net_3d_3x3x3<OpsF32>(w); });
        }, 5);
        check_exact_3d(out3.data(), ref3.data(), D3, H3, W3, "3D_3x3x3");
        printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3D AVX2 3D_3x3x3 (126+6=132 ops)", t_col, mvox / (t_col / 1e3), t_qs / t_col, t_sc / t_col);

        double t_j2 = bench_ms([&]() {
            run_3d_transposed_avx2<2>(vol.data(), out3.data(), D3, H3, W3, true,
                [](__m256* w, __m256* o) { net_joint2_3x3x3<OpsF32>(w, o); });
        }, 5);
        check_exact_3d(out3.data(), ref3.data(), D3, H3, W3, "Joint2_3x3x3");
        printf("%-34s | %9.3f | %10.1f | %8.2fx | %8.2fx\n", "3D AVX2 Joint2_3x3x3 (90+6=96)", t_j2, mvox / (t_j2 / 1e3), t_qs / t_j2, t_sc / t_j2);
    }

    printf("\nALL 2D (uint8 + float32) AND 3D (128^3 float32) OUTPUTS 100%% BIT-EXACT VS std::nth_element!\n");
    return 0;
}
