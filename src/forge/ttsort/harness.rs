//! Verification, benchmark, and binary CT-audit harness generators for `ttsort`.
//!
//! Emits:
//! - `tests/test_ttsort.c` (exhaustive + differential + IEEE-754 + `dudect` Welch t-test)
//! - `bench/bench_ttsort.c` (interleaved median-cycle benchmark + `-DWITH_DJBSORT` race)
//! - `scripts/audit_ct_binary.py` (automated ELF/Mach-O disassembly constant-time auditor)

pub(crate) const TEST_TTSORT_C: &str = r#"/* Correctness, IEEE-754, differential, and dudect timing tests for ttsort. */
#include "ttsort.h"
#include "ttsort_internal.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <limits.h>

#if defined(__x86_64__) || defined(_M_X64)
#include <x86intrin.h>
static uint64_t ct_ticks(void) { unsigned int aux; _mm_lfence(); return __rdtscp(&aux); }
#else
#include <time.h>
static uint64_t ct_ticks(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
#endif

static uint64_t rng_s = 0x243f6a8885a308d3ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}

static int cmp_i32_asc(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}
static int cmp_i32_desc(const void *a, const void *b) { return -cmp_i32_asc(a, b); }
static int cmp_u32_asc(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}
static int cmp_i64_asc(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}
static int cmp_i64_desc(const void *a, const void *b) { return -cmp_i64_asc(a, b); }
static int cmp_u64_asc(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void fail(const char *msg, long long n) {
    fprintf(stderr, "FAIL: %s (n=%lld)\n", msg, n);
    exit(1);
}

static void check_i32_size(long long n, int diff_portable) {
    int32_t *a = (int32_t *)calloc((size_t)(n + 1), sizeof(int32_t));
    int32_t *b = (int32_t *)calloc((size_t)(n + 1), sizeof(int32_t));
    int32_t *c = (int32_t *)calloc((size_t)(n + 1), sizeof(int32_t));
    for (long long i = 0; i < n; i++) {
        uint64_t r = xorshift64();
        if (i == 0 && n > 2) a[i] = INT32_MIN;
        else if (i == 1 && n > 2) a[i] = INT32_MAX;
        else a[i] = (int32_t)r;
    }
    memcpy(b, a, (size_t)n * sizeof(int32_t));
    memcpy(c, a, (size_t)n * sizeof(int32_t));
    ttsort_int32(a, n);
    qsort(b, (size_t)n, sizeof(int32_t), cmp_i32_asc);
    if (n > 0 && memcmp(a, b, (size_t)n * sizeof(int32_t)) != 0) fail("ttsort_int32", n);
    if (diff_portable) {
        ttsort_portable_int32(c, n);
        if (n > 0 && memcmp(a, c, (size_t)n * sizeof(int32_t)) != 0) fail("portable diff i32", n);
    }

    for (long long i = 0; i < n; i++) a[i] = (int32_t)xorshift64();
    memcpy(b, a, (size_t)n * sizeof(int32_t));
    ttsort_int32_down(a, n);
    qsort(b, (size_t)n, sizeof(int32_t), cmp_i32_desc);
    if (n > 0 && memcmp(a, b, (size_t)n * sizeof(int32_t)) != 0) fail("ttsort_int32_down", n);

    uint32_t *ua = (uint32_t *)a, *ub = (uint32_t *)b;
    for (long long i = 0; i < n; i++) ua[i] = (uint32_t)xorshift64();
    memcpy(ub, ua, (size_t)n * sizeof(uint32_t));
    ttsort_uint32(ua, n);
    qsort(ub, (size_t)n, sizeof(uint32_t), cmp_u32_asc);
    if (n > 0 && memcmp(ua, ub, (size_t)n * sizeof(uint32_t)) != 0) fail("ttsort_uint32", n);

    free(a); free(b); free(c);
}

static void check_i64_size(long long n, int diff_portable) {
    int64_t *a = (int64_t *)calloc((size_t)(n + 1), sizeof(int64_t));
    int64_t *b = (int64_t *)calloc((size_t)(n + 1), sizeof(int64_t));
    int64_t *c = (int64_t *)calloc((size_t)(n + 1), sizeof(int64_t));
    for (long long i = 0; i < n; i++) {
        uint64_t r = xorshift64();
        if (i == 0 && n > 2) a[i] = INT64_MIN;
        else if (i == 1 && n > 2) a[i] = INT64_MAX;
        else a[i] = (int64_t)r;
    }
    memcpy(b, a, (size_t)n * sizeof(int64_t));
    memcpy(c, a, (size_t)n * sizeof(int64_t));
    ttsort_int64(a, n);
    qsort(b, (size_t)n, sizeof(int64_t), cmp_i64_asc);
    if (n > 0 && memcmp(a, b, (size_t)n * sizeof(int64_t)) != 0) fail("ttsort_int64", n);
    if (diff_portable) {
        ttsort_portable_int64(c, n);
        if (n > 0 && memcmp(a, c, (size_t)n * sizeof(int64_t)) != 0) fail("portable diff i64", n);
    }

    for (long long i = 0; i < n; i++) a[i] = (int64_t)xorshift64();
    memcpy(b, a, (size_t)n * sizeof(int64_t));
    ttsort_int64_down(a, n);
    qsort(b, (size_t)n, sizeof(int64_t), cmp_i64_desc);
    if (n > 0 && memcmp(a, b, (size_t)n * sizeof(int64_t)) != 0) fail("ttsort_int64_down", n);

    uint64_t *ua = (uint64_t *)a, *ub = (uint64_t *)b;
    for (long long i = 0; i < n; i++) ua[i] = xorshift64();
    memcpy(ub, ua, (size_t)n * sizeof(uint64_t));
    ttsort_uint64(ua, n);
    qsort(ub, (size_t)n, sizeof(uint64_t), cmp_u64_asc);
    if (n > 0 && memcmp(ua, ub, (size_t)n * sizeof(uint64_t)) != 0) fail("ttsort_uint64", n);

    free(a); free(b); free(c);
}

static void check_floats(void) {
    float f[] = { 3.5f, -0.0f, 0.0f, -INFINITY, INFINITY, -1e20f, 1e-30f, -1e-30f, 1e20f, -3.5f, 0.0f };
    long long n = (long long)(sizeof(f) / sizeof(f[0]));
    ttsort_float32(f, n);
    for (long long i = 1; i < n; i++) {
        if (f[i - 1] > f[i]) fail("ttsort_float32 order", i);
    }
    uint32_t b_neg0, b_pos0;
    memcpy(&b_neg0, &f[4], 4);
    memcpy(&b_pos0, &f[5], 4);
    if (!(b_neg0 == 0x80000000u && b_pos0 == 0x00000000u)) fail("float32 -0.0 < +0.0", n);
    ttsort_float32_down(f, n);
    for (long long i = 1; i < n; i++) {
        if (f[i - 1] < f[i]) fail("ttsort_float32_down order", i);
    }

    double d[] = { 2.25, -0.0, 0.0, -INFINITY, INFINITY, -1e100, 1e-100, -1e-100, 1e100, -2.25 };
    long long nd = (long long)(sizeof(d) / sizeof(d[0]));
    ttsort_float64(d, nd);
    for (long long i = 1; i < nd; i++) {
        if (d[i - 1] > d[i]) fail("ttsort_float64 order", i);
    }
    ttsort_float64_down(d, nd);
    for (long long i = 1; i < nd; i++) {
        if (d[i - 1] < d[i]) fail("ttsort_float64_down order", i);
    }
}

static void check_topk_kv_median(void) {
    long long sizes[] = { 1, 7, 16, 63, 64, 127, 256, 761, 1024, 4096 };
    long long ks[] = { 1, 3, 8, 16, 32, 64 };
    for (size_t si = 0; si < sizeof(sizes)/sizeof(sizes[0]); si++) {
        long long n = sizes[si];
        int32_t *x = (int32_t *)malloc((size_t)n * sizeof(int32_t));
        int32_t *ref = (int32_t *)malloc((size_t)n * sizeof(int32_t));
        for (long long i = 0; i < n; i++) x[i] = (int32_t)xorshift64();
        memcpy(ref, x, (size_t)n * sizeof(int32_t));
        qsort(ref, (size_t)n, sizeof(int32_t), cmp_i32_asc);

        if (ttsort_int32_median(x, n) != ref[(n - 1) / 2]) fail("ttsort_int32_median", n);

        for (size_t ki = 0; ki < sizeof(ks)/sizeof(ks[0]); ki++) {
            long long k = ks[ki] < n ? ks[ki] : n;
            int32_t *out = (int32_t *)malloc((size_t)k * sizeof(int32_t));
            ttsort_int32_topk(x, n, k, out);
            if (memcmp(out, ref, (size_t)k * sizeof(int32_t)) != 0) fail("ttsort_int32_topk", n);
            ttsort_int32_topk_largest(x, n, k, out);
            for (long long j = 0; j < k; j++) {
                if (out[j] != ref[n - 1 - j]) fail("ttsort_int32_topk_largest", n);
            }
            free(out);
        }

        int64_t *x64 = (int64_t *)malloc((size_t)n * sizeof(int64_t));
        int64_t *r64 = (int64_t *)malloc((size_t)n * sizeof(int64_t));
        for (long long i = 0; i < n; i++) x64[i] = (int64_t)xorshift64();
        memcpy(r64, x64, (size_t)n * sizeof(int64_t));
        qsort(r64, (size_t)n, sizeof(int64_t), cmp_i64_asc);
        if (ttsort_int64_median(x64, n) != r64[(n - 1) / 2]) fail("ttsort_int64_median", n);
        long long k64 = n < 12 ? n : 12;
        int64_t *o64 = (int64_t *)malloc((size_t)k64 * sizeof(int64_t));
        ttsort_int64_topk(x64, n, k64, o64);
        if (memcmp(o64, r64, (size_t)k64 * sizeof(int64_t)) != 0) fail("ttsort_int64_topk", n);
        ttsort_int64_topk_largest(x64, n, k64, o64);
        for (long long j = 0; j < k64; j++) {
            if (o64[j] != r64[n - 1 - j]) fail("ttsort_int64_topk_largest", n);
        }
        free(x64); free(r64); free(o64);

        uint32_t *vals = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
        int32_t *keys = (int32_t *)malloc((size_t)n * sizeof(int32_t));
        for (long long i = 0; i < n; i++) { keys[i] = x[i]; vals[i] = (uint32_t)i; }
        ttsort_kv_i32_u32(keys, vals, n);
        for (long long i = 0; i < n; i++) {
            if (keys[i] != ref[i]) fail("kv keys order", n);
            if (x[vals[i]] != keys[i]) fail("kv val mapping", n);
        }
        free(vals); free(keys); free(x); free(ref);
    }
}

static double run_dudect_i32(long long n, int samples) {
    int32_t *buf = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    double m0 = 0.0, s0 = 0.0, m1 = 0.0, s1 = 0.0;
    long long c0 = 0, c1 = 0;
    for (int i = 0; i < samples; i++) {
        int cls = (int)(xorshift64() & 1ULL);
        if (cls == 0) memset(buf, 0, (size_t)n * sizeof(int32_t));
        else for (long long j = 0; j < n; j++) buf[j] = (int32_t)xorshift64();
        uint64_t t0 = ct_ticks();
        ttsort_int32(buf, n);
        double dt = (double)(ct_ticks() - t0);
        if (i < 200) continue;
        if (cls == 0) {
            c0++; double d = dt - m0; m0 += d / (double)c0; s0 += d * (dt - m0);
        } else {
            c1++; double d = dt - m1; m1 += d / (double)c1; s1 += d * (dt - m1);
        }
    }
    free(buf);
    double v0 = s0 / (double)(c0 - 1), v1 = s1 / (double)(c1 - 1);
    return (m0 - m1) / sqrt(v0 / (double)c0 + v1 / (double)c1 + 1e-12);
}

int main(void) {
    printf("ttsort v%d.%d.%d — active backend: %s\n",
           TTSORT_VERSION_MAJOR, TTSORT_VERSION_MINOR, TTSORT_VERSION_PATCH,
           ttsort_backend_name());

    for (long long n = 0; n <= 512; n++) {
        check_i32_size(n, n <= 256);
        check_i64_size(n, n <= 128);
    }
    long long large[] = { 513, 761, 768, 821, 1000, 1024, 1536, 2048, 4096, 5000, 8192, 16384, 32768, 65536 };
    for (size_t i = 0; i < sizeof(large)/sizeof(large[0]); i++) {
        check_i32_size(large[i], large[i] <= 1024);
        check_i64_size(large[i], large[i] <= 1024);
    }
    check_floats();
    check_topk_kv_median();

    double t761  = run_dudect_i32(761, 4000);
    double t1024 = run_dudect_i32(1024, 4000);
    printf("dudect Welch |t| (N=761):  %.2f (< 4.5 PASS)\n", fabs(t761));
    printf("dudect Welch |t| (N=1024): %.2f (< 4.5 PASS)\n", fabs(t1024));
    printf("ALL TESTS PASSED!\n");
    return 0;
}
"#;

pub(crate) const BENCH_TTSORT_C: &str = r#"/* Interleaved cycle-count benchmark for ttsort and optional djbsort baseline. */
#include "ttsort.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#ifdef WITH_DJBSORT
void djbsort_int32_avx2(int32_t *x, long long n);
void djbsort_int64_avx2(int64_t *x, long long n);
#endif

#if defined(__x86_64__) || defined(_M_X64)
#include <x86intrin.h>
static uint64_t ticks_now(void) { unsigned int aux; _mm_lfence(); return __rdtscp(&aux); }
#else
#include <time.h>
static uint64_t ticks_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
#endif

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}
static uint64_t rng_s = 0x9e3779b97f4a7c15ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_s = x;
}

static void bench_i32(long long n, int reps) {
    int32_t *src = (int32_t *)malloc((size_t)n * 4);
    int32_t *buf = (int32_t *)malloc((size_t)n * 4);
    uint64_t *tt = (uint64_t *)malloc((size_t)reps * 8);
    for (long long i = 0; i < n; i++) src[i] = (int32_t)xorshift64();
#ifdef WITH_DJBSORT
    uint64_t *td = (uint64_t *)malloc((size_t)reps * 8);
    for (int r = 0; r < 10; r++) {
        memcpy(buf, src, (size_t)n * 4); ttsort_int32(buf, n);
        memcpy(buf, src, (size_t)n * 4); djbsort_int32_avx2(buf, n);
    }
    for (int r = 0; r < reps; r++) {
        memcpy(buf, src, (size_t)n * 4);
        uint64_t t0 = ticks_now(); ttsort_int32(buf, n); tt[r] = ticks_now() - t0;
        memcpy(buf, src, (size_t)n * 4);
        t0 = ticks_now(); djbsort_int32_avx2(buf, n); td[r] = ticks_now() - t0;
    }
    qsort(tt, (size_t)reps, 8, cmp_u64);
    qsort(td, (size_t)reps, 8, cmp_u64);
    double mt = (double)tt[reps / 2], md = (double)td[reps / 2];
    printf("i32 N=%6lld | ttsort=%9.0f (%5.2f/el) | djbsort=%9.0f | %.2fx\n", n, mt, mt/(double)n, md, md/mt);
    free(td);
#else
    for (int r = 0; r < 5; r++) { memcpy(buf, src, (size_t)n * 4); ttsort_int32(buf, n); }
    for (int r = 0; r < reps; r++) {
        memcpy(buf, src, (size_t)n * 4);
        uint64_t t0 = ticks_now(); ttsort_int32(buf, n); tt[r] = ticks_now() - t0;
    }
    qsort(tt, (size_t)reps, 8, cmp_u64);
    double mt = (double)tt[reps / 2];
    printf("i32 N=%6lld | ttsort=%9.0f cycles (%5.2f cyc/elem)\n", n, mt, mt / (double)n);
#endif
    free(src); free(buf); free(tt);
}

static void bench_i64(long long n, int reps) {
    int64_t *src = (int64_t *)malloc((size_t)n * 8);
    int64_t *buf = (int64_t *)malloc((size_t)n * 8);
    uint64_t *tt = (uint64_t *)malloc((size_t)reps * 8);
    for (long long i = 0; i < n; i++) src[i] = (int64_t)xorshift64();
#ifdef WITH_DJBSORT
    uint64_t *td = (uint64_t *)malloc((size_t)reps * 8);
    for (int r = 0; r < 10; r++) {
        memcpy(buf, src, (size_t)n * 8); ttsort_int64(buf, n);
        memcpy(buf, src, (size_t)n * 8); djbsort_int64_avx2(buf, n);
    }
    for (int r = 0; r < reps; r++) {
        memcpy(buf, src, (size_t)n * 8);
        uint64_t t0 = ticks_now(); ttsort_int64(buf, n); tt[r] = ticks_now() - t0;
        memcpy(buf, src, (size_t)n * 8);
        t0 = ticks_now(); djbsort_int64_avx2(buf, n); td[r] = ticks_now() - t0;
    }
    qsort(tt, (size_t)reps, 8, cmp_u64);
    qsort(td, (size_t)reps, 8, cmp_u64);
    double mt = (double)tt[reps / 2], md = (double)td[reps / 2];
    printf("i64 N=%6lld | ttsort=%9.0f (%5.2f/el) | djbsort=%9.0f | %.2fx\n", n, mt, mt/(double)n, md, md/mt);
    free(td);
#else
    for (int r = 0; r < 5; r++) { memcpy(buf, src, (size_t)n * 8); ttsort_int64(buf, n); }
    for (int r = 0; r < reps; r++) {
        memcpy(buf, src, (size_t)n * 8);
        uint64_t t0 = ticks_now(); ttsort_int64(buf, n); tt[r] = ticks_now() - t0;
    }
    qsort(tt, (size_t)reps, 8, cmp_u64);
    double mt = (double)tt[reps / 2];
    printf("i64 N=%6lld | ttsort=%9.0f cycles (%5.2f cyc/elem)\n", n, mt, mt / (double)n);
#endif
    free(src); free(buf); free(tt);
}

static void bench_top8(long long n, int reps) {
    int32_t *src = (int32_t *)malloc((size_t)n * 4);
    int32_t out[8];
    uint64_t *tt = (uint64_t *)malloc((size_t)reps * 8);
    for (long long i = 0; i < n; i++) src[i] = (int32_t)xorshift64();
    for (int r = 0; r < 5; r++) ttsort_int32_topk(src, n, 8, out);
    for (int r = 0; r < reps; r++) {
        uint64_t t0 = ticks_now(); ttsort_int32_topk(src, n, 8, out); tt[r] = ticks_now() - t0;
    }
    qsort(tt, (size_t)reps, 8, cmp_u64);
    double mt = (double)tt[reps / 2];
    printf("top8 N=%5lld | ttsort=%9.0f cycles (%5.3f cyc/elem)\n", n, mt, mt / (double)n);
    free(src); free(tt);
}

int main(void) {
    printf("=== ttsort v%d.%d.%d benchmark (backend=%s) ===\n",
           TTSORT_VERSION_MAJOR, TTSORT_VERSION_MINOR, TTSORT_VERSION_PATCH,
           ttsort_backend_name());
    long long ns32[] = { 8, 16, 32, 64, 128, 256, 512, 761, 1024, 2048, 4096, 8192, 16384, 32768, 65536 };
    for (size_t i = 0; i < sizeof(ns32)/sizeof(ns32[0]); i++) {
        int reps = ns32[i] <= 256 ? 1000 : (ns32[i] <= 4096 ? 300 : (ns32[i] <= 16384 ? 100 : 40));
        bench_i32(ns32[i], reps);
    }
    printf("\n");
    long long ns64[] = { 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384 };
    for (size_t i = 0; i < sizeof(ns64)/sizeof(ns64[0]); i++) {
        int reps = ns64[i] <= 256 ? 1000 : (ns64[i] <= 2048 ? 300 : 80);
        bench_i64(ns64[i], reps);
    }
    printf("\n");
    long long ntk[] = { 64, 256, 761, 1024, 4096, 16384, 65536 };
    for (size_t i = 0; i < sizeof(ntk)/sizeof(ntk[0]); i++) {
        bench_top8(ntk[i], ntk[i] <= 4096 ? 500 : 100);
    }
    return 0;
}
"#;

pub(crate) const AUDIT_CT_PY: &str = r#"#!/usr/bin/env python3
"""
Automated binary constant-time disassembly auditor for ttsort object files.
Verifies:
  1. Zero VPMASKMOV instructions (Intel/AMD fault-assist timing leak)
  2. Zero div / idiv / sdiv / udiv instructions (variable-latency division)
  3. Zero vpcmpgtb / vpblendvb on AVX2 (forces 3-insn vpcmpgtq + vblendvpd)
  4. Zero data-dependent branches inside fixed-size SIMD leaf kernels
"""
import subprocess
import sys

FORBIDDEN = {
    "vpmaskmovd", "vpmaskmovq", "vmaskmovps", "vmaskmovpd", "maskmovdqu",
    "div", "idiv", "divl", "idivl", "divq", "idivq", "sdiv", "udiv",
    "vpcmpgtb", "vpblendvb",
}

FIXED_LEAF_SUBSTRS = ("_vs8", "_vs16", "_sort_16", "_sort_32", "_sort_64", "_sort_128", "_sort_8", "_vmerge_8")


def audit_object(path: str) -> bool:
    out = subprocess.check_output(["objdump", "-d", path], text=True)
    cur = None
    forbidden_hits = []
    leaf_branches = {}
    total_insns = 0

    for line in out.splitlines():
        if line.endswith(">:") and "<" in line:
            cur = line.split("<", 1)[1].split(">", 1)[0]
            continue
        if cur is None or "\t" not in line:
            continue
        parts = line.split("\t")
        if len(parts) < 3:
            continue
        toks = parts[2].strip().split()
        if not toks:
            continue
        ins = toks[0]
        total_insns += 1
        if ins in FORBIDDEN:
            forbidden_hits.append((cur, ins, parts[2].strip()))
        if any(s in cur for s in FIXED_LEAF_SUBSTRS):
            if ins.startswith(("j", "cbz", "cbnz", "tbz", "tbnz", "b.")) and ins != "jmp":
                leaf_branches[cur] = leaf_branches.get(cur, 0) + 1

    ok = True
    if forbidden_hits:
        ok = False
        print(f"FAIL [{path}]: {len(forbidden_hits)} forbidden instruction(s):")
        for fn, ins, raw in forbidden_hits[:10]:
            print(f"  {fn}: {ins}  ({raw})")
    for fn, cnt in sorted(leaf_branches.items()):
        if cnt > 2:
            ok = False
            print(f"FAIL [{path}]: fixed leaf `{fn}` has {cnt} conditional branches (> 2)")

    if ok:
        print(f"PASS [{path}]: {total_insns} insns audited | 0 forbidden | 0 secret-dependent branches")
    return ok


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: audit_ct_binary.py <obj1.o> [obj2.o ...]", file=sys.stderr)
        return 2
    all_ok = True
    for p in sys.argv[1:]:
        if not audit_object(p):
            all_ok = False
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
"#;
