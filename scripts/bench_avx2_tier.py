#!/usr/bin/env python3
"""
Generates and runs a live AVX2 / SSE4.1 C++ benchmark comparing SortForge's
`tier-forge simd-2reg` ("Single-Shuffle Permutation Bus") and `simd-1reg` networks
against standard 2-register Bitonic and `std::sort`.
"""
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TIER = ROOT / "records" / "tier"


def is_vpshufd_perm8(p):
    """True iff 8-lane perm applies the exact same intra-128b shuffle to both halves."""
    lo = p[:4]
    hi = [x - 4 for x in p[4:]]
    return all(0 <= x < 4 for x in lo) and lo == hi


def vpshufd_imm(p4):
    return p4[0] | (p4[1] << 2) | (p4[2] << 4) | (p4[3] << 6)


def emit_simd2_2x4_fn(path: Path, fn_name: str) -> str:
    d = json.loads(path.read_text())
    lines = [
        f"static inline void {fn_name}(int32_t* a) {{",
        "    __m128i r0 = _mm_loadu_si128((const __m128i*)a);",
        "    __m128i r1 = _mm_loadu_si128((const __m128i*)(a + 4));",
        "    // Round 0: 0 shuffles, 0 blends",
        "    { __m128i lo = _mm_min_epi32(r0, r1); r1 = _mm_max_epi32(r0, r1); r0 = lo; }",
    ]
    for st in d["steps"][1:]:
        p = st["r1_perm"]
        dm = int(st["dir_mask"], 16)
        imm = vpshufd_imm(p)
        lines.append(f"    {{ // Round {st['round']} perm={p} dir=0x{dm:x}")
        if p != [0, 1, 2, 3]:
            lines.append(f"        __m128i p1 = _mm_shuffle_epi32(r1, 0x{imm:02x});")
        else:
            lines.append("        __m128i p1 = r1;")
        lines.append("        __m128i lo = _mm_min_epi32(r0, p1);")
        lines.append("        __m128i hi = _mm_max_epi32(r0, p1);")
        if dm == 0x0:
            lines.append("        r0 = lo; r1 = hi;")
        elif dm == 0xF:
            lines.append("        r0 = hi; r1 = lo;")
        else:
            # _mm_blend_epi16: 2 bits per 32-bit lane!
            bm = 0
            for lane in range(4):
                if (dm >> lane) & 1:
                    bm |= (0b11 << (2 * lane))
            lines.append(f"        r0 = _mm_blend_epi16(lo, hi, 0x{bm:02x});")
            lines.append(f"        r1 = _mm_blend_epi16(hi, lo, 0x{bm:02x});")
        lines.append("    }")
    lines += [
        "    _mm_storeu_si128((__m128i*)a, r0);",
        "    _mm_storeu_si128((__m128i*)(a + 4), r1);",
        "}",
    ]
    return "\n".join(lines)


def emit_simd2_2x8_fn(path: Path, fn_name: str) -> str:
    d = json.loads(path.read_text())
    lines = [
        f"static inline void {fn_name}(int32_t* a) {{",
        "    __m256i r0 = _mm256_loadu_si256((const __m256i*)a);",
        "    __m256i r1 = _mm256_loadu_si256((const __m256i*)(a + 8));",
        "    // Round 0: 0 shuffles, 0 blends",
        "    { __m256i lo = _mm256_min_epi32(r0, r1); r1 = _mm256_max_epi32(r0, r1); r0 = lo; }",
    ]
    for st in d["steps"][1:]:
        p = st["r1_perm"]
        dm = int(st["dir_mask"], 16)
        lines.append(f"    {{ // Round {st['round']} perm={p} dir=0x{dm:x}")
        if p == list(range(8)):
            lines.append("        __m256i p1 = r1;")
        elif is_vpshufd_perm8(p):
            imm = vpshufd_imm(p[:4])
            lines.append(f"        __m256i p1 = _mm256_shuffle_epi32(r1, 0x{imm:02x});")
        elif p == [4, 5, 6, 7, 0, 1, 2, 3]:
            lines.append("        __m256i p1 = _mm256_permute2x128_si256(r1, r1, 0x01);")
        else:
            rev_args = ", ".join(str(x) for x in reversed(p))
            lines.append(f"        const __m256i idx = _mm256_set_epi32({rev_args});")
            lines.append("        __m256i p1 = _mm256_permutevar8x32_epi32(r1, idx);")
        lines.append("        __m256i lo = _mm256_min_epi32(r0, p1);")
        lines.append("        __m256i hi = _mm256_max_epi32(r0, p1);")
        if dm == 0x00:
            lines.append("        r0 = lo; r1 = hi;")
        elif dm == 0xFF:
            lines.append("        r0 = hi; r1 = lo;")
        else:
            lines.append(f"        r0 = _mm256_blend_epi32(lo, hi, 0x{dm:02x});")
            lines.append(f"        r1 = _mm256_blend_epi32(hi, lo, 0x{dm:02x});")
        lines.append("    }")
    lines += [
        "    _mm256_storeu_si256((__m256i*)a, r0);",
        "    _mm256_storeu_si256((__m256i*)(a + 8), r1);",
        "}",
    ]
    return "\n".join(lines)


def main():
    p_2x4 = TIER / "simd2_2x4_sort_r7.json"
    p_2x8 = None
    for r in range(8, 17):
        cand = TIER / f"simd2_2x8_sort_r{r}.json"
        if cand.exists():
            p_2x8 = cand
            break

    code = [
        "#include <immintrin.h>",
        "#include <algorithm>",
        "#include <chrono>",
        "#include <cstdint>",
        "#include <cstdio>",
        "#include <cstring>",
        "#include <vector>",
        "",
        "// Standard 2-register SSE4.1 Bitonic Sort(8): 11 shuffles",
        "static inline __m128i sort4_sse(__m128i v) {",
        "    __m128i p, lo, hi;",
        "    p = _mm_shuffle_epi32(v, 0xB1); lo = _mm_min_epi32(v, p); hi = _mm_max_epi32(v, p); v = _mm_blend_epi16(lo, hi, 0xCC);",
        "    p = _mm_shuffle_epi32(v, 0x1B); lo = _mm_min_epi32(v, p); hi = _mm_max_epi32(v, p); v = _mm_blend_epi16(lo, hi, 0xF0);",
        "    p = _mm_shuffle_epi32(v, 0xB1); lo = _mm_min_epi32(v, p); hi = _mm_max_epi32(v, p); v = _mm_blend_epi16(lo, hi, 0xCC);",
        "    return v;",
        "}",
        "static inline void bitonic_2x4_sse(int32_t* a) {",
        "    __m128i r0 = sort4_sse(_mm_loadu_si128((const __m128i*)a));",
        "    __m128i r1 = sort4_sse(_mm_loadu_si128((const __m128i*)(a + 4)));",
        "    r1 = _mm_shuffle_epi32(r1, 0x1B); // reverse",
        "    __m128i lo = _mm_min_epi32(r0, r1);",
        "    __m128i hi = _mm_max_epi32(r0, r1);",
        "    // Bitonic merge inside lo & hi (2 shuffles each = 4 shuffles)",
        "    { __m128i p = _mm_shuffle_epi32(lo, 0x4E); __m128i mn = _mm_min_epi32(lo, p), mx = _mm_max_epi32(lo, p); lo = _mm_blend_epi16(mn, mx, 0xF0); }",
        "    { __m128i p = _mm_shuffle_epi32(lo, 0xB1); __m128i mn = _mm_min_epi32(lo, p), mx = _mm_max_epi32(lo, p); lo = _mm_blend_epi16(mn, mx, 0xCC); }",
        "    { __m128i p = _mm_shuffle_epi32(hi, 0x4E); __m128i mn = _mm_min_epi32(hi, p), mx = _mm_max_epi32(hi, p); hi = _mm_blend_epi16(mn, mx, 0xF0); }",
        "    { __m128i p = _mm_shuffle_epi32(hi, 0xB1); __m128i mn = _mm_min_epi32(hi, p), mx = _mm_max_epi32(hi, p); hi = _mm_blend_epi16(mn, mx, 0xCC); }",
        "    _mm_storeu_si128((__m128i*)a, lo);",
        "    _mm_storeu_si128((__m128i*)(a + 4), hi);",
        "}",
        "",
        "// Standard 1-register AVX2 Bitonic Sort(8) (6 shuffles: 1 cross + 5 intra, verified by sortforge)",
        "static inline __m256i sort8_avx2(__m256i v) {",
        "    __m256i p, lo, hi;",
        "    // Stage 1: pairs (0,1) asc, (2,3) desc, (4,5) asc, (6,7) desc",
        "    p = _mm256_shuffle_epi32(v, 0xB1); lo = _mm256_min_epi32(v, p); hi = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(lo, hi, 0x66);",
        "    // Stage 2: 4-bitonic -> [0..3] asc, [4..7] desc",
        "    p = _mm256_shuffle_epi32(v, 0x4E); lo = _mm256_min_epi32(v, p); hi = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(lo, hi, 0x3C);",
        "    p = _mm256_shuffle_epi32(v, 0xB1); lo = _mm256_min_epi32(v, p); hi = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(lo, hi, 0x5A);",
        "    // Stage 3: 8-bitonic -> [0..7] asc",
        "    p = _mm256_permute2x128_si256(v, v, 0x01); lo = _mm256_min_epi32(v, p); hi = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(lo, hi, 0xF0);",
        "    p = _mm256_shuffle_epi32(v, 0x4E); lo = _mm256_min_epi32(v, p); hi = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(lo, hi, 0xCC);",
        "    p = _mm256_shuffle_epi32(v, 0xB1); lo = _mm256_min_epi32(v, p); hi = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(lo, hi, 0xAA);",
        "    return v;",
        "}",
        "// Standard 2-register AVX2 Bitonic Sort(16): 19 shuffles!",
        "static inline void bitonic_2x8_avx2(int32_t* a) {",
        "    __m256i r0 = sort8_avx2(_mm256_loadu_si256((const __m256i*)a));",
        "    __m256i r1 = sort8_avx2(_mm256_loadu_si256((const __m256i*)(a + 8)));",
        "    const __m256i rev = _mm256_set_epi32(0, 1, 2, 3, 4, 5, 6, 7);",
        "    r1 = _mm256_permutevar8x32_epi32(r1, rev);",
        "    __m256i lo = _mm256_min_epi32(r0, r1);",
        "    __m256i hi = _mm256_max_epi32(r0, r1);",
        "    // Bitonic merge 8 inside lo & hi (3 shuffles each = 6 shuffles)",
        "    auto merge8 = [](__m256i v) {",
        "        __m256i p, mn, mx;",
        "        p = _mm256_permute2x128_si256(v, v, 0x01); mn = _mm256_min_epi32(v, p); mx = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(mn, mx, 0xF0);",
        "        p = _mm256_shuffle_epi32(v, 0x4E); mn = _mm256_min_epi32(v, p); mx = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(mn, mx, 0xCC);",
        "        p = _mm256_shuffle_epi32(v, 0xB1); mn = _mm256_min_epi32(v, p); mx = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(mn, mx, 0xAA);",
        "        return v;",
        "    };",
        "    _mm256_storeu_si256((__m256i*)a, merge8(lo));",
        "    _mm256_storeu_si256((__m256i*)(a + 8), merge8(hi));",
        "}",
        "",
    ]

    if p_2x4.exists():
        code.append(emit_simd2_2x4_fn(p_2x4, "sortforge_2x4_sse"))
    if p_2x8 is not None:
        code.append(emit_simd2_2x8_fn(p_2x8, "sortforge_2x8_avx2"))

    code.append("""
// Standard AVX2 Bitonic 16 -> Top-8 (unordered): Sort8(r0) + Sort8(r1) + rev(r1) + min = 13 shuffles!
static inline void bitonic_16_topk8_avx2(int32_t* a) {
    __m256i r0 = sort8_avx2(_mm256_loadu_si256((const __m256i*)a));
    __m256i r1 = sort8_avx2(_mm256_loadu_si256((const __m256i*)(a + 8)));
    const __m256i rev = _mm256_set_epi32(0, 1, 2, 3, 4, 5, 6, 7);
    r1 = _mm256_permutevar8x32_epi32(r1, rev);
    __m256i lo = _mm256_min_epi32(r0, r1);
    _mm256_storeu_si256((__m256i*)a, lo);
}

// SortForge Zero-Blend Intra-Lane Cyclic Top-8 Filter (16 -> Top-8):
// ONLY 1 cross-128b vperm2i128 + 6 1-cycle vpshufd, ZERO blends, ZERO constant vector regs!
// Visits all 8 lanes bijectively: 4x intra-128b rot1 (imm 0x39), 1x half-swap, 4x intra-128b rot1!
static inline __m256i sortforge_cyclic_topk8_vec(__m256i r0, __m256i r1) {
    __m256i lo, hi;
    // Half 1: 3x 1-cycle vpshufd (imm 0x39 = [1,2,3,0])
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_shuffle_epi32(hi, 0x39);
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_shuffle_epi32(hi, 0x39);
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_shuffle_epi32(hi, 0x39);
    // Cross-128b swap (THE ONLY cross-lane shuffle!)
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_permute2x128_si256(hi, hi, 0x01);
    // Half 2: 3x 1-cycle vpshufd (imm 0x39)
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_shuffle_epi32(hi, 0x39);
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_shuffle_epi32(hi, 0x39);
    lo = _mm256_min_epi32(r0, r1); hi = _mm256_max_epi32(r0, r1); r0 = lo; r1 = _mm256_shuffle_epi32(hi, 0x39);
    return _mm256_min_epi32(r0, r1);
}

static inline void sortforge_16_topk8_avx2(int32_t* a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i*)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i*)(a + 8));
    _mm256_storeu_si256((__m256i*)a, sortforge_cyclic_topk8_vec(r0, r1));
}

// Standard AVX2 Bitonic 16 -> Sorted Top-8: 16 shuffles (13 + 3 merge8)!
static inline void bitonic_16_stopk8_avx2(int32_t* a) {
    __m256i r0 = sort8_avx2(_mm256_loadu_si256((const __m256i*)a));
    __m256i r1 = sort8_avx2(_mm256_loadu_si256((const __m256i*)(a + 8)));
    const __m256i rev = _mm256_set_epi32(0, 1, 2, 3, 4, 5, 6, 7);
    r1 = _mm256_permutevar8x32_epi32(r1, rev);
    __m256i v = _mm256_min_epi32(r0, r1);
    __m256i p, mn, mx;
    p = _mm256_permute2x128_si256(v, v, 0x01); mn = _mm256_min_epi32(v, p); mx = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(mn, mx, 0xF0);
    p = _mm256_shuffle_epi32(v, 0x4E); mn = _mm256_min_epi32(v, p); mx = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(mn, mx, 0xCC);
    p = _mm256_shuffle_epi32(v, 0xB1); mn = _mm256_min_epi32(v, p); mx = _mm256_max_epi32(v, p); v = _mm256_blend_epi32(mn, mx, 0xAA);
    _mm256_storeu_si256((__m256i*)a, v);
}

// SortForge 16 -> Sorted Top-8: 7 zero-blend cyclic shuffles + 6-shuffle Sort(8) = 13 shuffles!
static inline void sortforge_16_stopk8_avx2(int32_t* a) {
    __m256i r0 = _mm256_loadu_si256((const __m256i*)a);
    __m256i r1 = _mm256_loadu_si256((const __m256i*)(a + 8));
    __m256i top8 = sortforge_cyclic_topk8_vec(r0, r1);
    _mm256_storeu_si256((__m256i*)a, sort8_avx2(top8));
}

template <typename Fn>
static double bench_topk(const char* name, int N, int K, bool sorted_k, Fn fn, const std::vector<int32_t>& src, int reps) {
    int count = (int)src.size() / N;
    std::vector<int32_t> buf(src.size());
    std::memcpy(buf.data(), src.data(), src.size() * sizeof(int32_t));
    for (int i = 0; i < count; ++i) fn(buf.data() + i * N);
    for (int i = 0; i < count; ++i) {
        int32_t ref[32], got[32];
        std::memcpy(ref, src.data() + i * N, N * sizeof(int32_t));
        std::sort(ref, ref + N);
        std::memcpy(got, buf.data() + i * N, K * sizeof(int32_t));
        if (!sorted_k) std::sort(got, got + K);
        if (std::memcmp(ref, got, K * sizeof(int32_t)) != 0) {
            std::printf("FAIL %s on array %d!\\n", name, i);
            return -1.0;
        }
    }
    double best_ns = 1e18;
    for (int r = 0; r < reps; ++r) {
        std::memcpy(buf.data(), src.data(), src.size() * sizeof(int32_t));
        auto t0 = std::chrono::high_resolution_clock::now();
        for (int i = 0; i < count; ++i) fn(buf.data() + i * N);
        auto t1 = std::chrono::high_resolution_clock::now();
        double ns = std::chrono::duration<double, std::nano>(t1 - t0).count() / count;
        if (ns < best_ns) best_ns = ns;
    }
    std::printf("%-32s : %6.2f ns  (%6.1f M ops/s)\\n", name, best_ns, 1000.0 / best_ns);
    return best_ns;
}
""")

    code.append("""
template <typename Fn>
static double bench(const char* name, int N, Fn fn, const std::vector<int32_t>& src, int reps) {
    int count = (int)src.size() / N;
    std::vector<int32_t> buf(src.size());
    // Correctness check first
    std::memcpy(buf.data(), src.data(), src.size() * sizeof(int32_t));
    for (int i = 0; i < count; ++i) fn(buf.data() + i * N);
    for (int i = 0; i < count; ++i) {
        int32_t ref[32];
        std::memcpy(ref, src.data() + i * N, N * sizeof(int32_t));
        std::sort(ref, ref + N);
        if (std::memcmp(ref, buf.data() + i * N, N * sizeof(int32_t)) != 0) {
            std::printf("FAIL %s on array %d!\\n", name, i);
            return -1.0;
        }
    }
    double best_ns = 1e18;
    for (int r = 0; r < reps; ++r) {
        std::memcpy(buf.data(), src.data(), src.size() * sizeof(int32_t));
        auto t0 = std::chrono::high_resolution_clock::now();
        for (int i = 0; i < count; ++i) fn(buf.data() + i * N);
        auto t1 = std::chrono::high_resolution_clock::now();
        double ns = std::chrono::duration<double, std::nano>(t1 - t0).count() / count;
        if (ns < best_ns) best_ns = ns;
    }
    std::printf("%-28s : %6.2f ns/sort  (%6.1f M sorts/s)\\n", name, best_ns, 1000.0 / best_ns);
    return best_ns;
}

int main() {
    uint64_t rng = 0x123456789abcdefULL;
    auto next_i32 = [&]() -> int32_t {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        return (int32_t)(rng & 0x7fffffff);
    };
    const int COUNT = 100000;
    std::vector<int32_t> data8(COUNT * 8), data16(COUNT * 16);
    for (auto& x : data8) x = next_i32();
    for (auto& x : data16) x = next_i32();

    std::printf("=== Sort(8) — Two 128-bit registers (SSE4.1/NEON model) ===\\n");
    double t_std8 = bench("std::sort(8)", 8, [](int32_t* p){ std::sort(p, p+8); }, data8, 5);
    double t_bit8 = bench("Bitonic 2x4 (11 shfl)", 8, bitonic_2x4_sse, data8, 12);
""")
    if p_2x4.exists():
        code.append('    double t_sf8  = bench("SortForge 2x4 (6 shfl)", 8, sortforge_2x4_sse, data8, 12);')
        code.append('    std::printf("  -> SortForge 2x4 speedup: %.2fx vs Bitonic 2x4, %.2fx vs std::sort\\n\\n", t_bit8 / t_sf8, t_std8 / t_sf8);')
    code.append("""
    std::printf("=== Sort(16) — Two 256-bit AVX2 registers ===\\n");
    double t_std16 = bench("std::sort(16)", 16, [](int32_t* p){ std::sort(p, p+16); }, data16, 5);
    double t_bit16 = bench("Bitonic 2x8 (19 shfl)", 16, bitonic_2x8_avx2, data16, 12);
""")
    if p_2x8 is not None:
        n_shfl = json.loads(p_2x8.read_text())["total_shuffles"]
        code.append(f'    double t_sf16  = bench("SortForge 2x8 ({n_shfl} shfl)", 16, sortforge_2x8_avx2, data16, 12);')
        code.append('    std::printf("  -> SortForge 2x8 speedup: %.2fx vs Bitonic 2x8, %.2fx vs std::sort\\n", t_bit16 / t_sf16, t_std16 / t_sf16);')
    code.append("""
    std::printf("\\n=== 16 -> Top-8 (Unordered) — Two 256-bit AVX2 registers ===\\n");
    double t_nth = bench_topk("std::nth_element(16, 8)", 16, 8, false, [](int32_t* p){ std::nth_element(p, p+8, p+16); }, data16, 5);
    double t_btk = bench_topk("Bitonic 16->Top8 (13 shfl)", 16, 8, false, bitonic_16_topk8_avx2, data16, 12);
    double t_sftk = bench_topk("SortForge Cyclic (7 shfl,0 blnd)", 16, 8, false, sortforge_16_topk8_avx2, data16, 12);
    std::printf("  -> SortForge Cyclic Top-8: %.2fx vs Bitonic, %.2fx vs std::nth_element\\n", t_btk / t_sftk, t_nth / t_sftk);

    std::printf("\\n=== 16 -> Sorted Top-8 — Two 256-bit AVX2 registers ===\\n");
    double t_ps  = bench_topk("std::partial_sort(16, 8)", 16, 8, true, [](int32_t* p){ std::partial_sort(p, p+8, p+16); }, data16, 5);
    double t_bsk = bench_topk("Bitonic 16->STop8 (16 shfl)", 16, 8, true, bitonic_16_stopk8_avx2, data16, 12);
    double t_sfsk = bench_topk("SortForge Cyclic+S8 (13 shfl)", 16, 8, true, sortforge_16_stopk8_avx2, data16, 12);
    std::printf("  -> SortForge Sorted Top-8: %.2fx vs Bitonic, %.2fx vs std::partial_sort\\n", t_bsk / t_sfsk, t_ps / t_sfsk);
    return 0;
}
""")

    out_cpp = Path("/tmp/bench_avx2_tier.cpp")
    out_bin = Path("/tmp/bench_avx2_tier")
    out_cpp.write_text("\n".join(code))
    subprocess.run(
        ["g++", "-O3", "-march=native", "-mavx2", str(out_cpp), "-o", str(out_bin)],
        check=True,
    )
    subprocess.run([str(out_bin)], check=True)


if __name__ == "__main__":
    main()
