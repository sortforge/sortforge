//! Shared parametric C99 template generators for all `ttsort` backends.
//!
//! Emits `src/ttsort_vpm.inc` and `src/ttsort_topk.inc` directly from verified
//! Rust network constants (`SORT8_19`, `SORT16_60`, `VM4_2_15`, `VM4_4_41`),
//! eliminating cross-ISA duplication in the generated C codebase.

use std::fmt::Write;

/// Optimal 19-comparator sorting network on 8 wires (matches `proofs/VpmSort.lean:sort8_net`).
#[rustfmt::skip]
pub(crate) const SORT8_19: [(usize, usize); 19] = [
    (0, 2), (1, 3), (4, 6), (5, 7),
    (0, 4), (1, 5), (2, 6), (3, 7),
    (0, 1), (2, 3), (4, 5), (6, 7),
    (2, 4), (3, 5), (1, 4), (3, 6),
    (1, 2), (3, 4), (5, 6),
];

/// Exact 15-comparator 4-way base merger `M_4(2)` (matches `proofs/VpmSort.lean:vm4_2_net`).
#[rustfmt::skip]
pub(crate) const VM4_2_15: [(usize, usize); 15] = [
    (0, 1), (2, 3), (0, 2), (1, 3), (1, 2),
    (4, 5), (6, 7), (4, 6), (5, 7), (5, 6),
    (2, 4), (3, 5), (1, 2), (3, 4), (5, 6),
];

/// Exact 41-comparator 4-way base merger `M_4(4)` (matches `proofs/VpmSort.lean:vm4_4_net`).
#[rustfmt::skip]
pub(crate) const VM4_4_41: [(usize, usize); 41] = [
    (0, 1), (2, 3), (0, 2), (1, 3),
    (4, 5), (6, 7), (4, 6), (5, 7),
    (8, 9), (10, 11), (8, 10), (9, 11),
    (12, 13), (14, 15), (12, 14), (13, 15),
    (9, 10), (1, 2), (13, 14), (3, 12),
    (11, 14), (7, 13), (1, 4), (2, 8),
    (5, 6), (6, 9), (2, 4), (3, 8),
    (5, 12), (7, 12), (6, 8), (8, 10),
    (3, 5), (7, 9), (11, 13), (10, 12),
    (3, 4), (5, 6), (9, 10), (11, 12),
    (7, 8),
];

/// Optimal 60-comparator sorting network on 16 wires (Green 1969 / SortForge verified).
#[rustfmt::skip]
pub(crate) const SORT16_60: [(usize, usize); 60] = [
    (0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10),
    (0, 5), (1, 7), (2, 9), (3, 4), (6, 13), (8, 14), (10, 15), (11, 12),
    (0, 1), (2, 3), (4, 5), (6, 8), (7, 9), (10, 11), (12, 13), (14, 15),
    (0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9), (12, 14), (13, 15),
    (1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14),
    (1, 4), (2, 6), (5, 8), (7, 10), (9, 13), (11, 14),
    (2, 4), (3, 6), (9, 12), (11, 13), (3, 5), (6, 8), (7, 9), (10, 12),
    (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (6, 7), (8, 9),
];

/// Parameters for instantiating `src/ttsort_vpm.inc`.
pub(crate) struct VpmSpec<'a> {
    pub pfx: &'a str,
    pub elem_ty: &'a str,
    pub vec_ty: &'a str,
    pub load_mac: &'a str,
    pub store_mac: &'a str,
    pub mm_mac: &'a str,
    pub rev_mac: &'a str,
    pub lanes: usize,
    pub belady_vs16_slots: Option<usize>,
}

/// Configuration for emitting zero-XOR Lang 3-stage arbitrary-N merge primitives.
pub(crate) struct LangMergeSpec<'a> {
    pub pfx: &'a str,
    pub elem_ty: &'a str,
    pub vec_ty: &'a str,
    pub load_mac: &'a str,
    pub store_mac: &'a str,
    pub mm_mac: &'a str,
    pub scalar_mm_fn: &'a str,
    pub tail_load_fn: &'a str,
    pub tail_store_fn: &'a str,
    pub lanes: usize,
    pub min_q_3stage: usize,
    pub guard_scalar_tail: bool,
    pub emit_1stage_2: bool,
    pub small_v_hook: Option<(&'a str, &'a str)>,
}

/// Parameters for instantiating `src/ttsort_topk.inc`.
pub(crate) struct TopkSpec<'a> {
    pub fn_name: &'a str,
    pub backend: &'a str,
    pub elem_ty: &'a str,
    pub unsigned_ty: &'a str,
    pub max_const: &'a str,
    pub sort_full: &'a str,
    pub sort_pow2_asc: &'a str,
    pub sort_pow2_desc: &'a str,
    pub merge_pow2_asc: &'a str,
    pub stack_max_b: usize,
    pub merge_min_loop: &'a str,
    pub fast_path: Option<&'a str>,
    pub public_base: &'a str,
    pub mask_zero: &'a str,
    pub mask_all_ones: &'a str,
}

fn emit_template_net_body(
    out: &mut String,
    ptr: &str,
    step: &str,
    wires: usize,
    quarter_m: Option<usize>,
    net: &[(usize, usize)],
    indent: &str,
) {
    let load_idx = |i: usize| match quarter_m {
        Some(m) => (i % 4) * m + (i / 4),
        None => i,
    };
    for i in (0..wires).step_by(2) {
        let j = i + 1;
        let li = load_idx(i);
        let lj = load_idx(j);
        let _ = writeln!(
            out,
            "{indent}VPM_VEC v{i} = VPM_LOAD({ptr} + {li} * {step}), v{j} = VPM_LOAD({ptr} + {lj} * {step});"
        );
    }
    for chunk in net.chunks(4) {
        out.push_str(indent);
        for (idx, &(a, b)) in chunk.iter().enumerate() {
            if idx > 0 {
                out.push(' ');
            }
            let _ = write!(out, "VPM_MM(v{a}, v{b});");
        }
        out.push('\n');
    }
    for i in (0..wires).step_by(2) {
        let j = i + 1;
        let _ = writeln!(
            out,
            "{indent}VPM_STORE({ptr} + {i} * {step}, v{i}); VPM_STORE({ptr} + {j} * {step}, v{j});"
        );
    }
}

/// Generate the shared `src/ttsort_vpm.inc` C99 template included by AVX2, AVX-512, and NEON.
pub(crate) fn generate_vpm_inc() -> String {
    let mut out = String::with_capacity(8_192);
    out.push_str(
        r#"/*
 * Shared VPM-Sort vertical core, column merger, and vector reversal template.
 * Define VPM_PFX, VPM_TY, VPM_VEC, VPM_LOAD, VPM_STORE, VPM_MM, VPM_REV, VPM_LANES
 * before including this file. Optionally define VPM_CUSTOM_VS16 to supply a custom vs16.
 */
#define VPM_CAT2(a, b) a##_##b
#define VPM_CAT(a, b)  VPM_CAT2(a, b)
#define VPM_FN(name)   VPM_CAT(VPM_PFX, name)

/*
 * 4-way vertical periodic merge across VPM_LANES lanes in parallel.
 * Uses a sliding window over 11 vector registers to avoid spilling on x86-64.
 */
TTSORT_NOINLINE static void VPM_FN(vf4_4_reg)(VPM_TY *x, long long R, long long stride) {
    long long S = stride * VPM_LANES;
    for (long long t = 0; t < S; t += VPM_LANES) {
        VPM_TY *p = x + t;
        VPM_VEC b0 = VPM_LOAD(p + 0 * S), b1 = VPM_LOAD(p + 1 * S);
        VPM_VEC b2 = VPM_LOAD(p + 2 * S), b3 = VPM_LOAD(p + 3 * S);
        VPM_VEC c0 = VPM_LOAD(p + 4 * S), c1 = VPM_LOAD(p + 5 * S);
        VPM_VEC c2 = VPM_LOAD(p + 6 * S), c3 = VPM_LOAD(p + 7 * S);
        VPM_VEC d0 = VPM_LOAD(p + 8 * S), d1 = VPM_LOAD(p + 9 * S);
        /* Prologue for s = 0 */
        VPM_MM(b2, d0); VPM_MM(b3, d1); VPM_MM(b1, c0); VPM_MM(b2, c0);
        VPM_STORE(p + 0 * S, b0); VPM_STORE(p + 1 * S, b1); VPM_STORE(p + 2 * S, b2);
        VPM_VEC a3 = b3;
        b0 = c0; b1 = c1; b2 = c2; b3 = c3;
        c0 = d0; c1 = d1;
        c2 = VPM_LOAD(p + 10 * S); c3 = VPM_LOAD(p + 11 * S);
        /* Main sliding-window pass */
        for (long long s = 1; s <= R - 3; s++) {
            long long base = 4 * s;
            d0 = VPM_LOAD(p + (base + 8) * S); d1 = VPM_LOAD(p + (base + 9) * S);
            VPM_MM(b2, d0); VPM_MM(b3, d1); VPM_MM(b1, c0); VPM_MM(a3, b2);
            VPM_MM(a3, c0); VPM_MM(b2, c0); VPM_MM(a3, b1); VPM_MM(a3, b0);
            VPM_STORE(p + (base - 1) * S, a3); VPM_STORE(p + (base + 0) * S, b0);
            VPM_STORE(p + (base + 1) * S, b1); VPM_STORE(p + (base + 2) * S, b2);
            a3 = b3; b0 = c0; b1 = c1; b2 = c2; b3 = c3;
            c0 = d0; c1 = d1;
            c2 = VPM_LOAD(p + (base + 10) * S); c3 = VPM_LOAD(p + (base + 11) * S);
        }
        /* Epilogue for s = R - 2 */
        {
            long long base = 4 * (R - 2);
            VPM_MM(b1, c0); VPM_MM(a3, b2); VPM_MM(a3, c0);
            VPM_MM(b2, c0); VPM_MM(a3, b1); VPM_MM(a3, b0);
            VPM_STORE(p + (base - 1) * S, a3); VPM_STORE(p + (base + 0) * S, b0);
            VPM_STORE(p + (base + 1) * S, b1); VPM_STORE(p + (base + 2) * S, b2);
            a3 = b3; b0 = c0; b1 = c1; b2 = c2; b3 = c3;
        }
        /* Epilogue for s = R - 1 */
        {
            long long base = 4 * (R - 1);
            VPM_MM(a3, b2); VPM_MM(a3, b1); VPM_MM(a3, b0);
            VPM_STORE(p + (base - 1) * S, a3); VPM_STORE(p + (base + 0) * S, b0);
            VPM_STORE(p + (base + 1) * S, b1); VPM_STORE(p + (base + 2) * S, b2);
            VPM_STORE(p + (base + 3) * S, b3);
        }
    }
}

TTSORT_NOINLINE static void VPM_FN(vm4_2)(VPM_TY *x, long long stride) {
    long long S = stride * VPM_LANES;
    for (long long t = 0; t < S; t += VPM_LANES) {
        VPM_TY *p = x + t;
"#,
    );
    emit_template_net_body(&mut out, "p", "S", 8, Some(2), &VM4_2_15, "        ");
    out.push_str(
        r#"    }
}

TTSORT_NOINLINE static void VPM_FN(vm4_4)(VPM_TY *x, long long stride) {
    long long S = stride * VPM_LANES;
    for (long long t = 0; t < S; t += VPM_LANES) {
        VPM_TY *p = x + t;
"#,
    );
    emit_template_net_body(&mut out, "p", "S", 16, Some(4), &VM4_4_41, "        ");
    out.push_str(
        r#"    }
}

TTSORT_NOINLINE static void VPM_FN(vs8)(VPM_TY *x) {
"#,
    );
    emit_template_net_body(&mut out, "x", "VPM_LANES", 8, None, &SORT8_19, "    ");
    out.push_str(
        r#"}

#ifndef VPM_CUSTOM_VS16
TTSORT_NOINLINE static void VPM_FN(vs16)(VPM_TY *x) {
"#,
    );
    emit_template_net_body(&mut out, "x", "VPM_LANES", 16, None, &SORT16_60, "    ");
    out.push_str(
        r#"}
#endif

static void VPM_FN(vpm_merge4)(VPM_TY *x, long long m, long long stride) {
    if (m == 2) { VPM_FN(vm4_2)(x, stride); return; }
    if (m == 4) { VPM_FN(vm4_4)(x, stride); return; }
    VPM_FN(vpm_merge4)(x, m >> 2, stride << 2);
    VPM_FN(vf4_4_reg)(x, m, stride);
}

static void VPM_FN(vpm_vsort)(VPM_TY *x, long long M) {
    if (M == 8)  { VPM_FN(vs8)(x); return; }
    if (M == 16) { VPM_FN(vs16)(x); return; }
    long long m = M >> 2;
    VPM_FN(vpm_vsort)(x, m);
    VPM_FN(vpm_vsort)(x + VPM_LANES * m, m);
    VPM_FN(vpm_vsort)(x + 2 * VPM_LANES * m, m);
    VPM_FN(vpm_vsort)(x + 3 * VPM_LANES * m, m);
    VPM_FN(vpm_merge4)(x, m, 1);
}

static void VPM_FN(vmerge_8)(VPM_TY *x) {
    VPM_VEC x0 = VPM_LOAD(x + 0 * VPM_LANES), x1 = VPM_LOAD(x + 1 * VPM_LANES);
    VPM_VEC x2 = VPM_LOAD(x + 2 * VPM_LANES), x3 = VPM_LOAD(x + 3 * VPM_LANES);
    VPM_VEC x4 = VPM_LOAD(x + 4 * VPM_LANES), x5 = VPM_LOAD(x + 5 * VPM_LANES);
    VPM_VEC x6 = VPM_LOAD(x + 6 * VPM_LANES), x7 = VPM_LOAD(x + 7 * VPM_LANES);
    VPM_MM(x0, x4); VPM_MM(x1, x5); VPM_MM(x2, x6); VPM_MM(x3, x7);
    VPM_MM(x0, x2); VPM_MM(x1, x3); VPM_MM(x4, x6); VPM_MM(x5, x7);
    VPM_MM(x0, x1); VPM_MM(x2, x3); VPM_MM(x4, x5); VPM_MM(x6, x7);
    VPM_STORE(x + 0 * VPM_LANES, x0); VPM_STORE(x + 1 * VPM_LANES, x1);
    VPM_STORE(x + 2 * VPM_LANES, x2); VPM_STORE(x + 3 * VPM_LANES, x3);
    VPM_STORE(x + 4 * VPM_LANES, x4); VPM_STORE(x + 5 * VPM_LANES, x5);
    VPM_STORE(x + 6 * VPM_LANES, x6); VPM_STORE(x + 7 * VPM_LANES, x7);
}

static void VPM_FN(vmerge_up)(VPM_TY *x, long long M) {
    enum { S8 = 8 * VPM_LANES };
    if (M == 8) { VPM_FN(vmerge_8)(x); return; }
    if (M == 16) {
        for (int i = 0; i < S8; i += VPM_LANES) {
            VPM_VEC a = VPM_LOAD(x + i), b = VPM_LOAD(x + S8 + i);
            VPM_MM(a, b);
            VPM_STORE(x + i, a); VPM_STORE(x + S8 + i, b);
        }
        VPM_FN(vmerge_8)(x); VPM_FN(vmerge_8)(x + S8);
        return;
    }
    if (M == 32) {
        for (int i = 0; i < S8; i += VPM_LANES) {
            VPM_VEC a0 = VPM_LOAD(x + i),          a1 = VPM_LOAD(x + S8 + i);
            VPM_VEC a2 = VPM_LOAD(x + 2 * S8 + i), a3 = VPM_LOAD(x + 3 * S8 + i);
            VPM_MM(a0, a2); VPM_MM(a1, a3); VPM_MM(a0, a1); VPM_MM(a2, a3);
            VPM_STORE(x + i, a0);          VPM_STORE(x + S8 + i, a1);
            VPM_STORE(x + 2 * S8 + i, a2); VPM_STORE(x + 3 * S8 + i, a3);
        }
        for (int i = 0; i < 4; i++) VPM_FN(vmerge_8)(x + S8 * i);
        return;
    }
    long long P = M >> 3, p = P * VPM_LANES;
    for (long long i = 0; i < p; i += VPM_LANES) {
        VPM_VEC x0 = VPM_LOAD(x + i),         x1 = VPM_LOAD(x + p + i);
        VPM_VEC x2 = VPM_LOAD(x + 2 * p + i), x3 = VPM_LOAD(x + 3 * p + i);
        VPM_VEC x4 = VPM_LOAD(x + 4 * p + i), x5 = VPM_LOAD(x + 5 * p + i);
        VPM_VEC x6 = VPM_LOAD(x + 6 * p + i), x7 = VPM_LOAD(x + 7 * p + i);
        VPM_MM(x0, x4); VPM_MM(x1, x5); VPM_MM(x2, x6); VPM_MM(x3, x7);
        VPM_MM(x0, x2); VPM_MM(x1, x3); VPM_MM(x4, x6); VPM_MM(x5, x7);
        VPM_MM(x0, x1); VPM_MM(x2, x3); VPM_MM(x4, x5); VPM_MM(x6, x7);
        VPM_STORE(x + i, x0);         VPM_STORE(x + p + i, x1);
        VPM_STORE(x + 2 * p + i, x2); VPM_STORE(x + 3 * p + i, x3);
        VPM_STORE(x + 4 * p + i, x4); VPM_STORE(x + 5 * p + i, x5);
        VPM_STORE(x + 6 * p + i, x6); VPM_STORE(x + 7 * p + i, x7);
    }
    for (int i = 0; i < 8; i++) VPM_FN(vmerge_up)(x + p * i, P);
}

static void VPM_FN(reverse)(VPM_TY *x, long long n) {
    long long i = 0, j = n;
    while (j - i >= 2 * VPM_LANES) {
        VPM_VEC a = VPM_LOAD(x + i), b = VPM_LOAD(x + j - VPM_LANES);
        VPM_STORE(x + i, VPM_REV(b));
        VPM_STORE(x + j - VPM_LANES, VPM_REV(a));
        i += VPM_LANES; j -= VPM_LANES;
    }
    for (long long r = j - 1; i < r; i++, r--) {
        VPM_TY t = x[i]; x[i] = x[r]; x[r] = t;
    }
}

#undef VPM_FN
#undef VPM_CAT
#undef VPM_CAT2
#undef VPM_PFX
#undef VPM_TY
#undef VPM_VEC
#undef VPM_LOAD
#undef VPM_STORE
#undef VPM_MM
#undef VPM_REV
#undef VPM_LANES
#undef VPM_CUSTOM_VS16
"#,
    );
    out
}

/// Generate the shared `src/ttsort_topk.inc` C99 template included by all four backends.
pub(crate) fn generate_topk_inc() -> String {
    r#"/* Shared constant-time streaming top-k template. */
static void TOPK_FN(const TOPK_TY *x, long long n, long long k, TOPK_TY *out, TOPK_UTY xormask) {
    if (k <= 0 || n <= 0) return;
    if (k > n) k = n;
#ifdef TOPK_FAST_PATH
    TOPK_FAST_PATH
#endif
    long long B = 8;
    while (B < k) B <<= 1;
    if (n <= 2 * B) {
        TOPK_TY *tmp = ttsort_alloc(n, sizeof *tmp);
        if (!tmp) return;
        for (long long i = 0; i < n; i++) tmp[i] = (TOPK_TY)((TOPK_UTY)x[i] ^ xormask);
        TOPK_SORT_FULL(tmp, n);
        for (long long i = 0; i < k; i++) out[i] = (TOPK_TY)((TOPK_UTY)tmp[i] ^ xormask);
        free(tmp);
        return;
    }
    TOPK_TY stack_buf[2 * TOPK_STACK_MAX_B];
    TOPK_TY *acc = (B <= TOPK_STACK_MAX_B) ? stack_buf : ttsort_alloc(2 * B, sizeof *acc);
    if (!acc) return;
    TOPK_TY *blk = acc + B;
    for (long long i = 0; i < B; i++) acc[i] = (TOPK_TY)((TOPK_UTY)x[i] ^ xormask);
    TOPK_SORT_POW2_ASC;
    long long pos = B;
    for (; pos + B <= n; pos += B) {
        for (long long i = 0; i < B; i++) blk[i] = (TOPK_TY)((TOPK_UTY)x[pos + i] ^ xormask);
        TOPK_SORT_POW2_DESC;
        TOPK_MERGE_MIN;
        TOPK_MERGE_POW2_ASC;
    }
    if (pos < n) {
        long long rem = n - pos;
        for (long long i = 0; i < rem; i++) blk[i] = (TOPK_TY)((TOPK_UTY)x[pos + i] ^ xormask);
        for (long long i = rem; i < B; i++) blk[i] = TOPK_MAX;
        TOPK_SORT_POW2_DESC;
        TOPK_MERGE_MIN;
        TOPK_MERGE_POW2_ASC;
    }
    for (long long i = 0; i < k; i++) out[i] = (TOPK_TY)((TOPK_UTY)acc[i] ^ xormask);
    if (B > TOPK_STACK_MAX_B) free(acc);
}

void TOPK_PUB_SMALL(const TOPK_TY *x, long long n, long long k, TOPK_TY *out) {
    TOPK_FN(x, n, k, out, TOPK_MASK_ZERO);
}
void TOPK_PUB_LARGE(const TOPK_TY *x, long long n, long long k, TOPK_TY *out) {
    TOPK_FN(x, n, k, out, TOPK_MASK_ONES);
}

#undef TOPK_FN
#undef TOPK_TY
#undef TOPK_UTY
#undef TOPK_MAX
#undef TOPK_SORT_FULL
#undef TOPK_SORT_POW2_ASC
#undef TOPK_SORT_POW2_DESC
#undef TOPK_MERGE_POW2_ASC
#undef TOPK_STACK_MAX_B
#undef TOPK_MERGE_MIN
#undef TOPK_FAST_PATH
#undef TOPK_PUB_SMALL
#undef TOPK_PUB_LARGE
#undef TOPK_MASK_ZERO
#undef TOPK_MASK_ONES
"#
    .to_string()
}

/// Emit a `#include "ttsort_vpm.inc"` instantiation block (plus Belady `vs16` when requested).
pub(crate) fn emit_vpm_core(out: &mut String, spec: &VpmSpec<'_>) {
    let VpmSpec {
        pfx,
        elem_ty,
        vec_ty,
        load_mac,
        store_mac,
        mm_mac,
        rev_mac,
        lanes,
        belady_vs16_slots,
    } = *spec;

    if let Some(slots) = belady_vs16_slots {
        emit_vs16_belady(out, spec, slots);
    }

    let _ = writeln!(out, "#define VPM_PFX   {pfx}");
    let _ = writeln!(out, "#define VPM_TY    {elem_ty}");
    let _ = writeln!(out, "#define VPM_VEC   {vec_ty}");
    let _ = writeln!(out, "#define VPM_LOAD  {load_mac}");
    let _ = writeln!(out, "#define VPM_STORE {store_mac}");
    let _ = writeln!(out, "#define VPM_MM    {mm_mac}");
    let _ = writeln!(out, "#define VPM_REV   {rev_mac}");
    let _ = writeln!(out, "#define VPM_LANES {lanes}");
    if belady_vs16_slots.is_some() {
        out.push_str("#define VPM_CUSTOM_VS16 1\n");
    }
    out.push_str("#include \"ttsort_vpm.inc\"\n\n");
}

/// Locality-preserving topological schedule for `SORT16_60`.
pub(crate) fn schedule_sort16_locality(slots: usize) -> Vec<(usize, usize)> {
    let m = SORT16_60.len();
    let mut last_on = [usize::MAX; 16];
    let mut succ = vec![Vec::new(); m];
    let mut indeg = vec![0usize; m];
    for (idx, &(a, b)) in SORT16_60.iter().enumerate() {
        for w in [a, b] {
            if last_on[w] != usize::MAX && last_on[w] != idx {
                succ[last_on[w]].push(idx);
                indeg[idx] += 1;
            }
            last_on[w] = idx;
        }
    }
    let mut ready: Vec<usize> = (0..m).filter(|&i| indeg[i] == 0).collect();
    let mut hot: Vec<usize> = Vec::with_capacity(slots + 1);
    let mut order: Vec<(usize, usize)> = Vec::with_capacity(m);
    while !ready.is_empty() {
        let best_i = ready
            .iter()
            .enumerate()
            .max_by_key(|&(_, &g)| {
                let (a, b) = SORT16_60[g];
                usize::from(hot.contains(&a)) + usize::from(hot.contains(&b))
            })
            .map_or(0, |(i, _)| i);
        let g = ready.remove(best_i);
        let (a, b) = SORT16_60[g];
        order.push((a, b));
        for w in [a, b] {
            if let Some(pos) = hot.iter().position(|&x| x == w) {
                hot.remove(pos);
            }
            hot.push(w);
            if hot.len() > slots {
                hot.remove(0);
            }
        }
        for &s in &succ[g] {
            indeg[s] -= 1;
            if indeg[s] == 0 {
                ready.push(s);
            }
        }
    }
    order
}

/// Compact software register-allocated `Sort_16_60` using at most `slots` live vector regs.
fn emit_vs16_belady(out: &mut String, spec: &VpmSpec<'_>, slots: usize) {
    let VpmSpec {
        pfx,
        elem_ty,
        vec_ty,
        load_mac,
        store_mac,
        mm_mac,
        lanes,
        ..
    } = *spec;
    let order = schedule_sort16_locality(slots);

    let _ = writeln!(
        out,
        "TTSORT_NOINLINE static void {pfx}_vs16({elem_ty} *x) {{"
    );
    let decls: Vec<String> = (0..slots).map(|s| format!("r{s}")).collect();
    let _ = writeln!(out, "    {vec_ty} {};", decls.join(", "));

    let mut slot_of = [usize::MAX; 16];
    let mut wire_of = vec![usize::MAX; slots];
    let mut dirty = vec![false; slots];
    let mut stmts: Vec<String> = Vec::with_capacity(110);

    for (step, &(a, b)) in order.iter().enumerate() {
        let mut load_wire = |w: usize, avoid: usize| -> usize {
            if slot_of[w] != usize::MAX {
                return slot_of[w];
            }
            let s = (0..slots)
                .find(|&c| c != avoid && wire_of[c] == usize::MAX)
                .unwrap_or_else(|| {
                    (0..slots)
                        .filter(|&c| c != avoid)
                        .max_by_key(|&c| {
                            let cand = wire_of[c];
                            order
                                .iter()
                                .enumerate()
                                .skip(step)
                                .find(|&(_, &(u, v))| u == cand || v == cand)
                                .map_or(usize::MAX, |(j, _)| j)
                        })
                        .unwrap()
                });
            if wire_of[s] != usize::MAX {
                let ow = wire_of[s];
                if dirty[s] {
                    stmts.push(format!("{store_mac}(x + {ow} * {lanes}, r{s});"));
                }
                slot_of[ow] = usize::MAX;
            }
            stmts.push(format!("r{s} = {load_mac}(x + {w} * {lanes});"));
            wire_of[s] = w;
            slot_of[w] = s;
            dirty[s] = false;
            s
        };
        let sa = load_wire(a, usize::MAX);
        let sb = load_wire(b, sa);
        stmts.push(format!("{mm_mac}(r{sa}, r{sb});"));
        dirty[sa] = true;
        dirty[sb] = true;
    }
    for (s, &w) in wire_of.iter().enumerate() {
        if w != usize::MAX && dirty[s] {
            stmts.push(format!("{store_mac}(x + {w} * {lanes}, r{s});"));
        }
    }
    for chunk in stmts.chunks(3) {
        let _ = writeln!(out, "    {}", chunk.join(" "));
    }
    out.push_str("}\n\n");
}

/// Generate the shared `src/ttsort_merge.inc` C99 template included by AVX2, AVX-512, and NEON.
pub(crate) fn generate_merge_inc() -> String {
    r#"/*
 * Shared zero-XOR Lang 3-stage arbitrary-N merge template.
 * Define LM_PFX, LM_TY, LM_VEC, LM_LOAD, LM_STORE, LM_MM, LM_SCALAR_MM,
 * LM_TAIL_LOAD, LM_TAIL_STORE, LM_LANES, LM_MIN_Q before including this file.
 * Optional: LM_EMIT_1STAGE_2, LM_GUARD_SCALAR_TAIL, LM_SMALL_V_DECLS, LM_SMALL_V_HOOK.
 */
#define LM_CAT2(a, b) a##_##b
#define LM_CAT(a, b)  LM_CAT2(a, b)
#define LM_FN(name)   LM_CAT(LM_PFX, name)

#define LM_3STAGE_CORE(K, x0, x1, x2, x3, x4, x5, x6, x7) do { \
    if (K>4) { LM_MM(x0,x4); } \
    if (K>5) { LM_MM(x1,x5); } \
    if (K>6) { LM_MM(x2,x6); } \
    if (K>7) { LM_MM(x3,x7); } \
    LM_MM(x0,x2); LM_MM(x1,x3); \
    if (K>6) { LM_MM(x4,x6); } \
    if (K>7) { LM_MM(x5,x7); } \
    LM_MM(x0,x1); LM_MM(x2,x3); \
    if (K>5) { LM_MM(x4,x5); } \
    if (K>7) { LM_MM(x6,x7); } \
} while (0)

#define LM_DEF_UP(K) \
TTSORT_NOINLINE static void LM_FN(3stage_##K##_up)(LM_TY *x, long long p, long long n) { \
    for (long long i = 0; i < n; i += LM_LANES) { \
        LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i), x2=LM_LOAD(x+2*p+i), x3=LM_LOAD(x+3*p+i); \
        LM_VEC x4=(K>4)?LM_LOAD(x+4*p+i):x0, x5=(K>5)?LM_LOAD(x+5*p+i):x0; \
        LM_VEC x6=(K>6)?LM_LOAD(x+6*p+i):x0, x7=(K>7)?LM_LOAD(x+7*p+i):x0; \
        LM_3STAGE_CORE(K, x0, x1, x2, x3, x4, x5, x6, x7); \
        LM_STORE(x+i,x0); LM_STORE(x+p+i,x1); LM_STORE(x+2*p+i,x2); LM_STORE(x+3*p+i,x3); \
        if (K>4) { LM_STORE(x+4*p+i,x4); } \
        if (K>5) { LM_STORE(x+5*p+i,x5); } \
        if (K>6) { LM_STORE(x+6*p+i,x6); } \
        if (K>7) { LM_STORE(x+7*p+i,x7); } \
    } \
}
LM_DEF_UP(4)
LM_DEF_UP(5)
LM_DEF_UP(6)
LM_DEF_UP(7)
LM_DEF_UP(8)
#undef LM_DEF_UP

/* Single straddling vector at offset b: streams 0..K-2 are full vectors, stream K-1 pads rem..LM_LANES with +inf. */
#define LM_DEF_BDY(K) \
static inline void LM_FN(3stage_bdy_##K)(LM_TY *x, long long p, long long b, long long rem) { \
    LM_VEC x0=LM_LOAD(x+b), x1=LM_LOAD(x+p+b), x2=LM_LOAD(x+2*p+b), x3=LM_LOAD(x+3*p+b); \
    LM_VEC x4=(K==5)?LM_TAIL_LOAD(x+4*p+b,rem):LM_LOAD(x+4*p+b); \
    LM_VEC x5=(K==6)?LM_TAIL_LOAD(x+5*p+b,rem):((K>6)?LM_LOAD(x+5*p+b):x0); \
    LM_VEC x6=(K==7)?LM_TAIL_LOAD(x+6*p+b,rem):((K>7)?LM_LOAD(x+6*p+b):x0); \
    LM_VEC x7=(K==8)?LM_TAIL_LOAD(x+7*p+b,rem):x0; \
    LM_3STAGE_CORE(K, x0, x1, x2, x3, x4, x5, x6, x7); \
    LM_STORE(x+b,x0); LM_STORE(x+p+b,x1); LM_STORE(x+2*p+b,x2); LM_STORE(x+3*p+b,x3); \
    if (K>5) { LM_STORE(x+4*p+b,x4); } \
    if (K>6) { LM_STORE(x+5*p+b,x5); } \
    if (K>7) { LM_STORE(x+6*p+b,x6); } \
    if (K==5)      { LM_TAIL_STORE(x+4*p+b, rem, x4); } \
    else if (K==6) { LM_TAIL_STORE(x+5*p+b, rem, x5); } \
    else if (K==7) { LM_TAIL_STORE(x+6*p+b, rem, x6); } \
    else           { LM_TAIL_STORE(x+7*p+b, rem, x7); } \
}
LM_DEF_BDY(5)
LM_DEF_BDY(6)
LM_DEF_BDY(7)
LM_DEF_BDY(8)
#undef LM_DEF_BDY
#undef LM_3STAGE_CORE

TTSORT_NOINLINE static void LM_FN(3stage_8_down)(LM_TY *x, long long p) {
    for (long long i = 0; i < p; i += LM_LANES) {
        LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i), x2=LM_LOAD(x+2*p+i), x3=LM_LOAD(x+3*p+i);
        LM_VEC x4=LM_LOAD(x+4*p+i), x5=LM_LOAD(x+5*p+i), x6=LM_LOAD(x+6*p+i), x7=LM_LOAD(x+7*p+i);
        LM_MM(x4,x0); LM_MM(x5,x1); LM_MM(x6,x2); LM_MM(x7,x3);
        LM_MM(x2,x0); LM_MM(x3,x1); LM_MM(x6,x4); LM_MM(x7,x5);
        LM_MM(x1,x0); LM_MM(x3,x2); LM_MM(x5,x4); LM_MM(x7,x6);
        LM_STORE(x+i,x0); LM_STORE(x+p+i,x1); LM_STORE(x+2*p+i,x2); LM_STORE(x+3*p+i,x3);
        LM_STORE(x+4*p+i,x4); LM_STORE(x+5*p+i,x5); LM_STORE(x+6*p+i,x6); LM_STORE(x+7*p+i,x7);
    }
}

TTSORT_NOINLINE static void LM_FN(3stage_6_down)(LM_TY *x, long long p) {
    for (long long i = 0; i < p; i += LM_LANES) {
        LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i), x2=LM_LOAD(x+2*p+i);
        LM_VEC x3=LM_LOAD(x+3*p+i), x4=LM_LOAD(x+4*p+i), x5=LM_LOAD(x+5*p+i);
        LM_MM(x4,x0); LM_MM(x5,x1);
        LM_MM(x2,x0); LM_MM(x3,x1);
        LM_MM(x1,x0); LM_MM(x3,x2); LM_MM(x5,x4);
        LM_STORE(x+i,x0); LM_STORE(x+p+i,x1); LM_STORE(x+2*p+i,x2);
        LM_STORE(x+3*p+i,x3); LM_STORE(x+4*p+i,x4); LM_STORE(x+5*p+i,x5);
    }
}

TTSORT_NOINLINE static void LM_FN(2stage_4)(LM_TY *x, long long p, int down) {
    if (!down) {
        for (long long i = 0; i < p; i += LM_LANES) {
            LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i), x2=LM_LOAD(x+2*p+i), x3=LM_LOAD(x+3*p+i);
            LM_MM(x0,x2); LM_MM(x1,x3); LM_MM(x0,x1); LM_MM(x2,x3);
            LM_STORE(x+i,x0); LM_STORE(x+p+i,x1); LM_STORE(x+2*p+i,x2); LM_STORE(x+3*p+i,x3);
        }
    } else {
        for (long long i = 0; i < p; i += LM_LANES) {
            LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i), x2=LM_LOAD(x+2*p+i), x3=LM_LOAD(x+3*p+i);
            LM_MM(x2,x0); LM_MM(x3,x1); LM_MM(x1,x0); LM_MM(x3,x2);
            LM_STORE(x+i,x0); LM_STORE(x+p+i,x1); LM_STORE(x+2*p+i,x2); LM_STORE(x+3*p+i,x3);
        }
    }
}

#ifdef LM_EMIT_1STAGE_2
TTSORT_NOINLINE static void LM_FN(1stage_2)(LM_TY *x, long long p, int down) {
    if (!down) {
        for (long long i = 0; i < p; i += LM_LANES) {
            LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i);
            LM_MM(x0,x1);
            LM_STORE(x+i,x0); LM_STORE(x+p+i,x1);
        }
    } else {
        for (long long i = 0; i < p; i += LM_LANES) {
            LM_VEC x0=LM_LOAD(x+i), x1=LM_LOAD(x+p+i);
            LM_MM(x1,x0);
            LM_STORE(x+i,x0); LM_STORE(x+p+i,x1);
        }
    }
}
#endif

static void LM_FN(V_pow2)(LM_TY *x, long long n, int down);
#ifdef LM_SMALL_V_DECLS
LM_SMALL_V_DECLS
#endif

static void LM_FN(V_sort)(LM_TY *x, long long q, long long n) {
    while (n > 1) {
        if (n == (q << 1)) { LM_FN(V_pow2)(x, n, 0); return; }
#ifdef LM_SMALL_V_HOOK
        LM_SMALL_V_HOOK
#endif
        if (q >= LM_MIN_Q) {
            long long p = q >> 2;
            #define LM_STEP(K, KM1, r_expr) do { \
                long long tt_r = (r_expr); \
                long long tt_b = tt_r & ~((long long)(LM_LANES - 1)); \
                long long tt_rem = tt_r - tt_b; \
                long long tt_hi = tt_b + (tt_rem ? LM_LANES : 0); \
                if (tt_b > 0)  LM_FN(3stage_##K##_up)(x, p, tt_b); \
                if (tt_hi < p) LM_FN(3stage_##KM1##_up)(x + tt_hi, p, p - tt_hi); \
                if (tt_rem)    LM_FN(3stage_bdy_##K)(x, p, tt_b, tt_rem); \
            } while (0)
            if (7*p < n)      { LM_STEP(8, 7, n - 7*p); }
            else if (6*p < n) { LM_STEP(7, 6, n - 6*p); }
            else if (5*p < n) { LM_STEP(6, 5, n - 5*p); }
            else              { LM_STEP(5, 4, n - 4*p); }
            #undef LM_STEP
            while (n >= p) {
                LM_FN(V_pow2)(x, p, 0);
                x += p;
                n -= p;
            }
            if (n <= 1) return;
            while (q >= n) q >>= 1;
            continue;
        }
        long long d = n - q, i = 0;
        for (; i + LM_LANES <= d; i += LM_LANES) {
            LM_VEC a = LM_LOAD(x + i), b = LM_LOAD(x + q + i);
            LM_MM(a, b);
            LM_STORE(x + i, a); LM_STORE(x + q + i, b);
        }
        for (; i < d; i++) {
#ifdef LM_GUARD_SCALAR_TAIL
            __asm__ volatile("" : "+r"(i));
#endif
            LM_SCALAR_MM(&x[i], &x[q + i]);
        }
        LM_FN(V_pow2)(x, q, 0);
        x += q;
        n = d;
        while (q >= n && q > 1) q >>= 1;
    }
}

#undef LM_CAT2
#undef LM_CAT
#undef LM_FN
#undef LM_PFX
#undef LM_TY
#undef LM_VEC
#undef LM_LOAD
#undef LM_STORE
#undef LM_MM
#undef LM_SCALAR_MM
#undef LM_TAIL_LOAD
#undef LM_TAIL_STORE
#undef LM_LANES
#undef LM_MIN_Q
#undef LM_EMIT_1STAGE_2
#undef LM_GUARD_SCALAR_TAIL
#undef LM_SMALL_V_DECLS
#undef LM_SMALL_V_HOOK
"#
    .to_string()
}

/// Emit a `#include "ttsort_merge.inc"` instantiation block.
pub(crate) fn emit_lang_merge(out: &mut String, spec: &LangMergeSpec<'_>) {
    let LangMergeSpec {
        pfx,
        elem_ty,
        vec_ty,
        load_mac,
        store_mac,
        mm_mac,
        scalar_mm_fn,
        tail_load_fn,
        tail_store_fn,
        lanes,
        min_q_3stage,
        guard_scalar_tail,
        emit_1stage_2,
        small_v_hook,
    } = *spec;

    let _ = writeln!(out, "#define LM_PFX        {pfx}");
    let _ = writeln!(out, "#define LM_TY         {elem_ty}");
    let _ = writeln!(out, "#define LM_VEC        {vec_ty}");
    let _ = writeln!(out, "#define LM_LOAD       {load_mac}");
    let _ = writeln!(out, "#define LM_STORE      {store_mac}");
    let _ = writeln!(out, "#define LM_MM         {mm_mac}");
    let _ = writeln!(out, "#define LM_SCALAR_MM  {scalar_mm_fn}");
    let _ = writeln!(out, "#define LM_TAIL_LOAD  {tail_load_fn}");
    let _ = writeln!(out, "#define LM_TAIL_STORE {tail_store_fn}");
    let _ = writeln!(out, "#define LM_LANES      {lanes}");
    let _ = writeln!(out, "#define LM_MIN_Q      {min_q_3stage}");
    if emit_1stage_2 {
        out.push_str("#define LM_EMIT_1STAGE_2 1\n");
    }
    if guard_scalar_tail {
        out.push_str("#define LM_GUARD_SCALAR_TAIL 1\n");
    }
    if let Some((decls, hook)) = small_v_hook {
        let d = decls.trim().replace('\n', " \\\n    ");
        let h = hook.trim().replace('\n', " \\\n    ");
        let _ = writeln!(out, "#define LM_SMALL_V_DECLS {d}");
        let _ = writeln!(out, "#define LM_SMALL_V_HOOK  {h}");
    }
    out.push_str("#include \"ttsort_merge.inc\"\n\n");
}

/// Emit a `#include "ttsort_topk.inc"` instantiation block.
pub(crate) fn emit_topk_general(out: &mut String, spec: &TopkSpec<'_>) {
    let TopkSpec {
        fn_name,
        backend,
        elem_ty,
        unsigned_ty,
        max_const,
        sort_full,
        sort_pow2_asc,
        sort_pow2_desc,
        merge_pow2_asc,
        stack_max_b,
        merge_min_loop,
        fast_path,
        public_base,
        mask_zero,
        mask_all_ones,
    } = *spec;

    let _ = writeln!(out, "#define TOPK_FN             {fn_name}");
    let _ = writeln!(out, "#define TOPK_TY             {elem_ty}");
    let _ = writeln!(out, "#define TOPK_UTY            {unsigned_ty}");
    let _ = writeln!(out, "#define TOPK_MAX            {max_const}");
    let _ = writeln!(out, "#define TOPK_SORT_FULL      {sort_full}");
    let _ = writeln!(out, "#define TOPK_SORT_POW2_ASC  {sort_pow2_asc}");
    let _ = writeln!(out, "#define TOPK_SORT_POW2_DESC {sort_pow2_desc}");
    let _ = writeln!(out, "#define TOPK_MERGE_POW2_ASC {merge_pow2_asc}");
    let _ = writeln!(out, "#define TOPK_STACK_MAX_B    {stack_max_b}");
    let _ = writeln!(out, "#define TOPK_MERGE_MIN      {merge_min_loop}");
    if let Some(fp) = fast_path {
        let single_line = fp.trim().replace('\n', " \\\n    ");
        let _ = writeln!(out, "#define TOPK_FAST_PATH      {single_line}");
    }
    let _ = writeln!(
        out,
        "#define TOPK_PUB_SMALL      ttsort_{backend}_{public_base}_topk"
    );
    let _ = writeln!(
        out,
        "#define TOPK_PUB_LARGE      ttsort_{backend}_{public_base}_topk_largest"
    );
    let _ = writeln!(out, "#define TOPK_MASK_ZERO      {mask_zero}");
    let _ = writeln!(out, "#define TOPK_MASK_ONES      {mask_all_ones}");
    out.push_str("#include \"ttsort_topk.inc\"\n\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply_net(mut v: u32, net: &[(usize, usize)]) -> u32 {
        for &(a, b) in net {
            if ((v >> a) & 1) > ((v >> b) & 1) {
                v ^= (1u32 << a) | (1u32 << b);
            }
        }
        v
    }

    fn sorted_mask(wires: u32, ones: u32) -> u32 {
        if ones == 0 {
            0
        } else {
            ((!0u32) << (wires - ones)) & ((1u32 << wires) - 1)
        }
    }

    fn check_quarter_merger(m: usize, net: &[(usize, usize)]) {
        let wires = (4 * m) as u32;
        for z0 in 0..=m {
            for z1 in 0..=m {
                for z2 in 0..=m {
                    for z3 in 0..=m {
                        let zs = [z0, z1, z2, z3];
                        let mut inp = 0u32;
                        for r in 0..m {
                            for (q, &zq) in zs.iter().enumerate() {
                                if r >= zq {
                                    inp |= 1u32 << (4 * r + q);
                                }
                            }
                        }
                        let total_zeros = (z0 + z1 + z2 + z3) as u32;
                        assert_eq!(
                            apply_net(inp, net),
                            sorted_mask(wires, wires - total_zeros),
                            "M_4({m}) failed for zeros={zs:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn sort8_and_quarter_mergers_pass_exhaustive_01_check() {
        for mask in 0u32..(1u32 << 8) {
            assert_eq!(
                apply_net(mask, &SORT8_19),
                sorted_mask(8, mask.count_ones()),
                "Sort_8_19 failed on {mask:#04x}"
            );
        }
        check_quarter_merger(2, &VM4_2_15);
        check_quarter_merger(4, &VM4_4_41);
    }

    #[test]
    fn belady_schedule_sorts_all_65536_binary_inputs() {
        let order = schedule_sort16_locality(12);
        assert_eq!(order.len(), 60);
        for mask in 0u32..(1u32 << 16) {
            assert_eq!(
                apply_net(mask, &order),
                sorted_mask(16, mask.count_ones()),
                "failed on binary mask {mask:#06x}"
            );
        }
    }
}
