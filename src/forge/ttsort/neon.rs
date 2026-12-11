//! Native ARM64 NEON VPM-Sort constant-time backend (`src/ttsort_neon.c`).
//!
//! Uses ARM64's 32 128-bit NEON registers (zero spills):
//! - In-register `int32x4_t` leaves (`N = 4, 8, 16, 32`) + VPM-Sort + 4x4 transpose + Top-4
//! - In-register `int64x2_t` leaves (`N = 4, 8, 16`) + branchless `vcgtq_s64`+`vbslq_s64` VPM-Sort
//! - Fused 3-stage Lang arbitrary-N merges, `vext` aligned pads, `3q/2` & `3q/4` splits

use std::fmt::Write;

use super::common::{
    emit_lang_merge, emit_topk_general, emit_vpm_core, LangMergeSpec, TopkSpec, VpmSpec, SORT16_60,
    SORT8_19, VM4_2_15, VM4_4_41,
};

fn emit_neon_pairs(out: &mut String, mm: &str, pfx: &str, pairs: &[(usize, usize)]) {
    for chunk in pairs.chunks(4) {
        out.push_str("    ");
        for (i, &(a, b)) in chunk.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            let _ = write!(out, "{mm}({pfx}{a},{pfx}{b});");
        }
        out.push('\n');
    }
}

fn emit_neon_vmerge16(out: &mut String, mm: &str) {
    let stages: [&[(usize, usize)]; 4] = [
        &[
            (0, 8),
            (1, 9),
            (2, 10),
            (3, 11),
            (4, 12),
            (5, 13),
            (6, 14),
            (7, 15),
        ],
        &[
            (0, 4),
            (1, 5),
            (2, 6),
            (3, 7),
            (8, 12),
            (9, 13),
            (10, 14),
            (11, 15),
        ],
        &[
            (0, 2),
            (1, 3),
            (4, 6),
            (5, 7),
            (8, 10),
            (9, 11),
            (12, 14),
            (13, 15),
        ],
        &[
            (0, 1),
            (2, 3),
            (4, 5),
            (6, 7),
            (8, 9),
            (10, 11),
            (12, 13),
            (14, 15),
        ],
    ];
    for stage in stages {
        for chunk in stage.chunks(4) {
            out.push_str("    ");
            for (i, &(a, b)) in chunk.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let _ = write!(out, "{mm}(v{a},v{b});");
            }
            out.push('\n');
        }
    }
}

fn emit_neon_i32_sort16_body(out: &mut String) {
    out.push_str(
        "    MINMAX32_N(v0,v1); MINMAX32_N(v2,v3); MINMAX32_N(v0,v2); MINMAX32_N(v1,v3); MINMAX32_N(v1,v2);\n\
         \x20   v2 = vrev64q_s32(v2); v3 = vrev64q_s32(v3);\n\
         \x20   MINMAX32_N(v1,v2); MINMAX32_N(v0,v3);\n\
         \x20   v0 = vrev64q_s32(v0); v3 = vrev64q_s32(v3);\n\
         \x20   MINMAX32_N(v1,v0); MINMAX32_N(v2,v3);\n\
         \x20   int32x4_t a0 = vtrn1q_s32(v1,v0), a1 = vtrn2q_s32(v1,v0);\n\
         \x20   int32x4_t a2 = vtrn1q_s32(v2,v3), a3 = vtrn2q_s32(v2,v3);\n\
         \x20   MINMAX32_N(a0,a1); MINMAX32_N(a2,a3);\n\
         \x20   a3 = rev4_i32(a3); a1 = rev4_i32(a1);\n\
         \x20   MINMAX32_N(a0,a3); MINMAX32_N(a2,a1);\n\
         \x20   MINMAX32_N(a0,a2); MINMAX32_N(a3,a1);\n\
         \x20   int32x4_t b0 = vtrn1q_s32(a0,a2), b1 = vtrn2q_s32(a0,a2);\n\
         \x20   int32x4_t b2 = vtrn1q_s32(a3,a1), b3 = vtrn2q_s32(a3,a1);\n\
         \x20   MINMAX32_N(b0,b1); MINMAX32_N(b2,b3);\n\
         \x20   int32x4_t c0 = TTN32_ZIP1_64(b0,b1), c1 = TTN32_ZIP2_64(b0,b1);\n\
         \x20   int32x4_t c2 = TTN32_ZIP1_64(b2,b3), c3 = TTN32_ZIP2_64(b2,b3);\n\
         \x20   MINMAX32_N(c0,c1); MINMAX32_N(c2,c3);\n\
         \x20   v0 = vtrn1q_s32(c0,c1); v1 = vtrn2q_s32(c0,c1);\n\
         \x20   v2 = vtrn1q_s32(c2,c3); v3 = vtrn2q_s32(c2,c3);\n",
    );
}

fn emit_neon_i32_sort16_fns(out: &mut String) {
    out.push_str(
        "TTSORT_NOINLINE static void ttn32_sort_16(int32_t *x, int down) {\n\
         \x20   int32x4_t v0=LOAD32(x), v1=LOAD32(x+4), v2=LOAD32(x+8), v3=LOAD32(x+12);\n\
         \x20   if (down) { v0=vmvnq_s32(v0); v1=vmvnq_s32(v1); v2=vmvnq_s32(v2); v3=vmvnq_s32(v3); }\n",
    );
    emit_neon_i32_sort16_body(out);
    out.push_str(
        "    if (down) { v0=vmvnq_s32(v0); v1=vmvnq_s32(v1); v2=vmvnq_s32(v2); v3=vmvnq_s32(v3); }\n\
         \x20   STORE32(x, v0); STORE32(x+4, v1); STORE32(x+8, v2); STORE32(x+12, v3);\n\
         }\n\n\
         TTSORT_NOINLINE static void ttn32_sort_8to16(int32_t *x, long long n) {\n\
         \x20   int32x4_t v0=LOAD32(x), v1=LOAD32(x+4);\n\
         \x20   int32x4_t v2=ttn32_load_tail(x, 8, n), v3=ttn32_load_tail(x, 12, n);\n",
    );
    emit_neon_i32_sort16_body(out);
    out.push_str(
        "    ttn32_store_tail(x, 12, n, v3); ttn32_store_tail(x, 8, n, v2);\n\
         \x20   STORE32(x+4, v1); STORE32(x, v0);\n\
         }\n\n",
    );
}

/// Emit fused VPM-in-register `int32x4` sorter on `r_cnt` NEON regs (`8 -> N=32`, `16 -> N=64`).
/// Runs optimal `Sort_R` + `4x4` transposes + 4-way `VM4` + `H[3,1]/E[3,1]` Young-tableau finisher.
fn emit_neon_i32_vpm_inreg(
    out: &mut String,
    r_cnt: usize,
    sort_net: &[(usize, usize)],
    vm4_net: &[(usize, usize)],
    masked: bool,
) {
    let n = 4 * r_cnt;
    let k = r_cnt / 2;
    if masked {
        let _ = writeln!(
            out,
            "TTSORT_NOINLINE static void ttn32_sort_{}to{n}(int32_t *x, long long n) {{",
            n / 2
        );
        for r in (0..r_cnt / 2).step_by(4) {
            let _ = writeln!(
                out,
                "    int32x4_t v{}=LOAD32(x+{}), v{}=LOAD32(x+{}), v{}=LOAD32(x+{}), v{}=LOAD32(x+{});",
                r, 4 * r, r + 1, 4 * (r + 1), r + 2, 4 * (r + 2), r + 3, 4 * (r + 3)
            );
        }
        for r in (r_cnt / 2..r_cnt).step_by(2) {
            let _ = writeln!(
                out,
                "    int32x4_t v{}=ttn32_load_tail(x, {}, n), v{}=ttn32_load_tail(x, {}, n);",
                r,
                4 * r,
                r + 1,
                4 * (r + 1)
            );
        }
    } else {
        let _ = writeln!(
            out,
            "TTSORT_NOINLINE static void ttn32_sort_{n}(int32_t *x, int down) {{"
        );
        for r in (0..r_cnt).step_by(4) {
            let _ = writeln!(
                out,
                "    int32x4_t v{}=LOAD32(x+{}), v{}=LOAD32(x+{}), v{}=LOAD32(x+{}), v{}=LOAD32(x+{});",
                r, 4 * r, r + 1, 4 * (r + 1), r + 2, 4 * (r + 2), r + 3, 4 * (r + 3)
            );
        }
        out.push_str("    if (down) {\n");
        for r in (0..r_cnt).step_by(4) {
            let _ = writeln!(
                out,
                "        v{}=vmvnq_s32(v{}); v{}=vmvnq_s32(v{}); v{}=vmvnq_s32(v{}); v{}=vmvnq_s32(v{});",
                r, r, r + 1, r + 1, r + 2, r + 2, r + 3, r + 3
            );
        }
        out.push_str("    }\n");
    }

    emit_neon_pairs(out, "MINMAX32_N", "v", sort_net);
    for base in (0..r_cnt).step_by(4) {
        let _ = writeln!(
            out,
            "    TTN32_TRANSPOSE4(v{},v{},v{},v{});",
            base,
            base + 1,
            base + 2,
            base + 3
        );
    }
    emit_neon_pairs(out, "MINMAX32_N", "v", vm4_net);

    for j in 0..k {
        let _ = writeln!(
            out,
            "    int32x4_t eh{j}=TTN32_ZIP1_64(v{},v{}), oh{j}=TTN32_ZIP2_64(v{},v{});",
            2 * j,
            2 * j + 1,
            2 * j,
            2 * j + 1
        );
    }
    out.push_str("    ");
    for j in 0..k - 1 {
        let _ = write!(out, "MINMAX32_N(oh{j},eh{}); ", j + 1);
    }
    out.push('\n');

    for j in 0..k - 1 {
        let _ = writeln!(
            out,
            "    int32x4_t es{j}=vextq_s32(eh{j},eh{},2); MINMAX32_N(oh{j},es{j});",
            j + 1
        );
    }
    let km1 = k - 1;
    let _ = writeln!(
        out,
        "    int32x4_t es{km1}=TTN32_ZIP2_64(eh{km1},oh{km1}); MINMAX32_N(oh{km1},es{km1});"
    );

    for j in 0..k {
        let _ = writeln!(
            out,
            "    int32x4_t ev{j}=vtrn1q_s32(oh{j},es{j}), od{j}=vtrn2q_s32(oh{j},es{j});"
        );
    }
    let _ = writeln!(
        out,
        "    od{km1} = vsetq_lane_s32(vgetq_lane_s32(eh0, 1), od{km1}, 3);"
    );

    for j in 0..k - 1 {
        let _ = writeln!(
            out,
            "    int32x4_t e3_{j}=vextq_s32(ev{j},ev{},2); MINMAX32_N(od{j},e3_{j});",
            j + 1
        );
    }
    let _ = writeln!(
        out,
        "    int32x4_t e3_{km1}=vsetq_lane_s32(vgetq_lane_s32(ev{km1},2), od{km1}, 0);\n\
         \x20   e3_{km1}=vsetq_lane_s32(vgetq_lane_s32(ev0,1), e3_{km1}, 3);\n\
         \x20   MINMAX32_N(od{km1},e3_{km1});"
    );

    let _ = writeln!(
        out,
        "    int32x4_t e1_0=vextq_s32(e3_{km1},e3_0,3); MINMAX32_N(od0,e1_0);"
    );
    for j in 1..k - 1 {
        let _ = writeln!(
            out,
            "    int32x4_t e1_{j}=vextq_s32(e3_{},e3_{j},3); MINMAX32_N(od{j},e1_{j});",
            j - 1
        );
    }
    let km2 = k - 2;
    let _ = writeln!(
        out,
        "    int32x4_t e1_{km1}=vextq_s32(e3_{km2},e3_{km1},3);\n\
         \x20   e1_{km1}=vsetq_lane_s32(vgetq_lane_s32(od{km1},2), e1_{km1}, 2);\n\
         \x20   e1_{km1}=vsetq_lane_s32(vgetq_lane_s32(ev0,0), e1_{km1}, 3);\n\
         \x20   MINMAX32_N(od{km1},e1_{km1});"
    );

    if !masked {
        out.push_str("    if (!down) {\n");
        let _ = writeln!(
            out,
            "        x[0]=vgetq_lane_s32(eh0,0); x[1]=vgetq_lane_s32(od{km1},3); x[2]=vgetq_lane_s32(e1_{km1},3);"
        );
        for j in 0..k - 1 {
            let _ = writeln!(
                out,
                "        STORE32(x+{}, vzip1q_s32(od{j},e1_{j})); STORE32(x+{}, vzip2q_s32(od{j},e1_{j}));",
                8 * j + 3,
                8 * j + 7
            );
        }
        let _ = writeln!(
            out,
            "        STORE32(x+{}, vzip1q_s32(od{km1},e1_{km1})); x[{}]=vgetq_lane_s32(od{km1},2);",
            n - 5,
            n - 1
        );
        out.push_str("    } else {\n");
        let _ = writeln!(
            out,
            "        x[0]=~vgetq_lane_s32(eh0,0); x[1]=~vgetq_lane_s32(od{km1},3); x[2]=~vgetq_lane_s32(e1_{km1},3);"
        );
        for j in 0..k - 1 {
            let _ = writeln!(
                out,
                "        STORE32(x+{}, vmvnq_s32(vzip1q_s32(od{j},e1_{j}))); STORE32(x+{}, vmvnq_s32(vzip2q_s32(od{j},e1_{j})));",
                8 * j + 3,
                8 * j + 7
            );
        }
        let _ = writeln!(
            out,
            "        STORE32(x+{}, vmvnq_s32(vzip1q_s32(od{km1},e1_{km1}))); x[{}]=~vgetq_lane_s32(od{km1},2);",
            n - 5,
            n - 1
        );
        out.push_str("    }\n}\n\n");
    } else {
        for j in 0..k - 1 {
            let _ = writeln!(
                out,
                "    int32x4_t s{}=vzip1q_s32(od{j},e1_{j}), s{}=vzip2q_s32(od{j},e1_{j});",
                2 * j,
                2 * j + 1
            );
        }
        let sm1 = r_cnt - 2;
        let _ = writeln!(
            out,
            "    int32x4_t s{sm1}=vzip1q_s32(od{km1},e1_{km1});\n\
             \x20   int32x4_t o0=vsetq_lane_s32(vgetq_lane_s32(od{km1},3), eh0, 1);\n\
             \x20   o0=vsetq_lane_s32(vgetq_lane_s32(e1_{km1},3), o0, 2);\n\
             \x20   o0=vsetq_lane_s32(vgetq_lane_s32(s0,0), o0, 3);"
        );
        for i in 1..r_cnt - 1 {
            let _ = writeln!(out, "    int32x4_t o{i}=vextq_s32(s{},s{i},1);", i - 1);
        }
        let rm1 = r_cnt - 1;
        let _ = writeln!(
            out,
            "    int32x4_t o{rm1}=vextq_s32(s{sm1}, vextq_s32(od{km1},od{km1},2), 1);"
        );
        for r in (r_cnt / 2..r_cnt).rev() {
            let _ = writeln!(out, "    ttn32_store_tail(x, {}, n, o{r});", 4 * r);
        }
        for r in (0..r_cnt / 2).rev() {
            let _ = writeln!(out, "    STORE32(x+{}, o{r});", 4 * r);
        }
        out.push_str("}\n\n");
    }
}

/// Emit pairwise in-register `int32x4` V-mergers (`R = 4, 8, 16`), exact or zero-stack masked.
fn emit_neon_i32_v_kernel(out: &mut String, r_cnt: usize, masked: bool) {
    let n = 4 * r_cnt;
    if masked {
        let _ = writeln!(
            out,
            "TTSORT_NOINLINE static void ttn32_V_{}to{n}(int32_t *x, long long n) {{",
            n / 2
        );
        for r in 0..r_cnt / 2 {
            let _ = writeln!(out, "    int32x4_t v{r}=LOAD32(x+{});", 4 * r);
        }
        for r in r_cnt / 2..r_cnt {
            let _ = writeln!(out, "    int32x4_t v{r}=ttn32_load_tail(x, {}, n);", 4 * r);
        }
        let mut s = r_cnt / 2;
        while s >= 1 {
            out.push_str("    ");
            let mut base = 0;
            while base < r_cnt {
                for i in 0..s {
                    let _ = write!(out, "MINMAX32_N(v{},v{}); ", base + i, base + i + s);
                }
                base += 2 * s;
            }
            out.push('\n');
            s /= 2;
        }
        for j in (0..r_cnt).step_by(2) {
            let _ = writeln!(out, "    TTN32_V_FINISH_PAIR(v{j}, v{}, 0);", j + 1);
        }
        for r in (r_cnt / 2..r_cnt).rev() {
            let _ = writeln!(out, "    ttn32_store_tail(x, {}, n, v{r});", 4 * r);
        }
        for r in (0..r_cnt / 2).rev() {
            let _ = writeln!(out, "    STORE32(x+{}, v{r});", 4 * r);
        }
        out.push_str("}\n\n");
    } else {
        let _ = writeln!(
            out,
            "TTSORT_NOINLINE static void ttn32_V_{n}(int32_t *x, int down) {{"
        );
        for r in (0..r_cnt).step_by(4) {
            let _ = writeln!(
                out,
                "    int32x4_t v{}=LOAD32(x+{}), v{}=LOAD32(x+{}), v{}=LOAD32(x+{}), v{}=LOAD32(x+{});",
                r, 4 * r, r + 1, 4 * (r + 1), r + 2, 4 * (r + 2), r + 3, 4 * (r + 3)
            );
        }
        for (branch, is_down) in [("if (!down) {", false), ("} else {", true)] {
            let _ = writeln!(out, "    {branch}");
            let mut s = r_cnt / 2;
            while s >= 1 {
                out.push_str("        ");
                let mut base = 0;
                while base < r_cnt {
                    for i in 0..s {
                        let (a, b) = if !is_down {
                            (base + i, base + i + s)
                        } else {
                            (base + i + s, base + i)
                        };
                        let _ = write!(out, "MINMAX32_N(v{a},v{b}); ");
                    }
                    base += 2 * s;
                }
                out.push('\n');
                s /= 2;
            }
            let d = usize::from(is_down);
            for j in (0..r_cnt).step_by(2) {
                let _ = writeln!(out, "        TTN32_V_FINISH_PAIR(v{j}, v{}, {d});", j + 1);
            }
        }
        out.push_str("    }\n");
        for r in (0..r_cnt).step_by(4) {
            let _ =
                writeln!(
                out,
                "    STORE32(x+{},v{}); STORE32(x+{},v{}); STORE32(x+{},v{}); STORE32(x+{},v{});",
                4 * r, r, 4 * (r + 1), r + 1, 4 * (r + 2), r + 2, 4 * (r + 3), r + 3
            );
        }
        out.push_str("}\n\n");
    }
}

fn emit_neon_i64_sort32(out: &mut String) {
    out.push_str("TTSORT_NOINLINE static void ttn64_sort_32(int64_t *x, int down) {\n");
    for r in (0..16).step_by(4) {
        let _ =
            writeln!(
            out,
            "    int64x2_t v{}=LOAD64(x+{}), v{}=LOAD64(x+{}), v{}=LOAD64(x+{}), v{}=LOAD64(x+{});",
            r, 2*r, r+1, 2*(r+1), r+2, 2*(r+2), r+3, 2*(r+3)
        );
    }
    emit_neon_pairs(out, "MINMAX64_N", "v", &SORT16_60);
    out.push_str(
        "    ttn64_r1(&v0,&v15); ttn64_r1(&v1,&v14); ttn64_r1(&v2,&v13); ttn64_r1(&v3,&v12);\n\
         \x20   ttn64_r1(&v4,&v11); ttn64_r1(&v5,&v10); ttn64_r1(&v6,&v9); ttn64_r1(&v7,&v8);\n",
    );
    emit_neon_vmerge16(out, "MINMAX64_N");
    out.push_str("    if (!down) {\n");
    for p in 0..8 {
        let _ = writeln!(
            out,
            "        STORE64(x+{}, vtrn1q_s64(v{},v{})); STORE64(x+{}, vtrn2q_s64(v{},v{}));",
            2 * p,
            2 * p,
            2 * p + 1,
            16 + 2 * p,
            2 * p,
            2 * p + 1
        );
    }
    out.push_str("    } else {\n");
    for p in 0..8 {
        let _ = writeln!(
            out,
            "        STORE64(x+{}, rev2_i64(vtrn1q_s64(v{},v{}))); STORE64(x+{}, rev2_i64(vtrn2q_s64(v{},v{})));",
            30-2*p, 2*p, 2*p+1, 14-2*p, 2*p, 2*p+1
        );
    }
    out.push_str("    }\n}\n\n");
}

pub(crate) fn generate_neon() -> String {
    let mut out = String::with_capacity(28_000);
    out.push_str(NEON_PREAMBLE);

    emit_vpm_core(
        &mut out,
        &VpmSpec {
            pfx: "ttn32",
            elem_ty: "int32_t",
            vec_ty: "int32x4_t",
            load_mac: "LOAD32",
            store_mac: "STORE32",
            mm_mac: "MINMAX32_N",
            rev_mac: "rev4_i32",
            lanes: 4,
            belady_vs16_slots: None,
        },
    );
    emit_vpm_core(
        &mut out,
        &VpmSpec {
            pfx: "ttn64",
            elem_ty: "int64_t",
            vec_ty: "int64x2_t",
            load_mac: "LOAD64",
            store_mac: "STORE64",
            mm_mac: "MINMAX64_N",
            rev_mac: "rev2_i64",
            lanes: 2,
            belady_vs16_slots: None,
        },
    );

    emit_lang_merge(
        &mut out,
        &LangMergeSpec {
            pfx: "ttn32",
            elem_ty: "int32_t",
            vec_ty: "int32x4_t",
            load_mac: "LOAD32",
            store_mac: "STORE32",
            mm_mac: "MINMAX32_N",
            scalar_mm_fn: "ttsort_ct_minmax32",
            tail_load_fn: "ttn32_tail_load",
            tail_store_fn: "ttn32_tail_store",
            lanes: 4,
            min_q_3stage: 64,
            guard_scalar_tail: false,
            emit_1stage_2: false,
            small_v_hook: Some((
                "static void ttn32_V_8to16(int32_t *x, long long n);\n\
                 static void ttn32_V_16to32(int32_t *x, long long n);\n\
                 static void ttn32_V_32to64(int32_t *x, long long n);\n",
                "        if (q == 8)  { ttn32_V_8to16(x, n); return; }\n\
                 \x20       if (q == 16) { ttn32_V_16to32(x, n); return; }\n\
                 \x20       if (q == 32) { ttn32_V_32to64(x, n); return; }\n",
            )),
        },
    );
    out.push_str(NEON_I32_HEAD);
    emit_neon_i32_sort16_fns(&mut out);
    emit_neon_i32_vpm_inreg(&mut out, 8, &SORT8_19, &VM4_2_15, false);
    emit_neon_i32_vpm_inreg(&mut out, 8, &SORT8_19, &VM4_2_15, true);
    emit_neon_i32_vpm_inreg(&mut out, 16, &SORT16_60, &VM4_4_41, false);
    emit_neon_i32_vpm_inreg(&mut out, 16, &SORT16_60, &VM4_4_41, true);
    for r_cnt in [4usize, 8, 16] {
        emit_neon_i32_v_kernel(&mut out, r_cnt, false);
        emit_neon_i32_v_kernel(&mut out, r_cnt, true);
    }
    out.push_str(NEON_I32_TAIL);

    emit_lang_merge(
        &mut out,
        &LangMergeSpec {
            pfx: "ttn64",
            elem_ty: "int64_t",
            vec_ty: "int64x2_t",
            load_mac: "LOAD64",
            store_mac: "STORE64",
            mm_mac: "MINMAX64_N",
            scalar_mm_fn: "ttsort_ct_minmax64",
            tail_load_fn: "ttn64_tail_load",
            tail_store_fn: "ttn64_tail_store",
            lanes: 2,
            min_q_3stage: 16,
            guard_scalar_tail: false,
            emit_1stage_2: true,
            small_v_hook: None,
        },
    );
    out.push_str(NEON_I64_HEAD);
    emit_neon_i64_sort32(&mut out);
    out.push_str(NEON_I64_TAIL);

    emit_topk_general(
        &mut out,
        &TopkSpec {
            fn_name: "ttn32_topk_impl",
            backend: "neon",
            elem_ty: "int32_t",
            unsigned_ty: "uint32_t",
            max_const: "INT32_MAX",
            sort_full: "ttsort_neon_int32",
            sort_pow2_asc: "ttn32_sort_pow2(acc, B, 0)",
            sort_pow2_desc: "ttn32_sort_pow2(blk, B, 1)",
            merge_pow2_asc: "ttn32_V_pow2(acc, B, 0)",
            stack_max_b: 512,
            merge_min_loop:
                "for (long long i = 0; i < B; i += 4) STORE32(acc + i, vminq_s32(LOAD32(acc + i), LOAD32(blk + i)));",
            fast_path: Some(NEON_TOP4_FAST_PATH),
            public_base: "int32",
            mask_zero: "0u",
            mask_all_ones: "0xFFFFFFFFu",
        },
    );
    emit_topk_general(
        &mut out,
        &TopkSpec {
            fn_name: "ttn64_topk_impl",
            backend: "neon",
            elem_ty: "int64_t",
            unsigned_ty: "uint64_t",
            max_const: "INT64_MAX",
            sort_full: "ttsort_neon_int64",
            sort_pow2_asc: "ttn64_sort_pow2(acc, B, 0)",
            sort_pow2_desc: "ttn64_sort_pow2(blk, B, 1)",
            merge_pow2_asc: "ttn64_V_pow2(acc, B, 0)",
            stack_max_b: 256,
            merge_min_loop: "for (long long i = 0; i < B; i += 2) { int64x2_t a = LOAD64(acc + i), b = LOAD64(blk + i); STORE64(acc + i, vbslq_s64(vcgtq_s64(a, b), b, a)); }",
            fast_path: None,
            public_base: "int64",
            mask_zero: "0ULL",
            mask_all_ones: "0xFFFFFFFFFFFFFFFFULL",
        },
    );
    out.push_str("#endif /* __aarch64__ || _M_ARM64 */\n");
    out
}

const NEON_PREAMBLE: &str = r#"/* ARM64 NEON backend for int32x4 and int64x2. Generated by sortforge. */
#if defined(__aarch64__) || defined(_M_ARM64)
#include "ttsort_internal.h"
#include <arm_neon.h>

#define LOAD32(p)     vld1q_s32((const int32_t *)(p))
#define STORE32(p, v) vst1q_s32((int32_t *)(p), (v))
#define LOAD64(p)     vld1q_s64((const int64_t *)(p))
#define STORE64(p, v) vst1q_s64((int64_t *)(p), (v))

static inline int32x4_t ttn32_tail_load(const int32_t *ptr, long long rem) {
    static const uint8_t ramp[16] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
    static const int32_t off[4] = {0, 1, 2, 3};
    uint8_t sh_bytes = (uint8_t)(4u * (uint32_t)(4 - rem));
    uint8x16_t idx = vaddq_u8(vld1q_u8(ramp), vdupq_n_u8(sh_bytes));
    int32x4_t sh = vreinterpretq_s32_s8(vqtbl1q_s8(vreinterpretq_s8_s32(LOAD32(ptr + rem - 4)), idx));
    uint32x4_t mask = vcltq_s32(vld1q_s32(off), vdupq_n_s32((int32_t)rem));
    return vbslq_s32(mask, sh, vdupq_n_s32(INT32_MAX));
}

static inline void ttn32_tail_store(int32_t *ptr, long long rem, int32x4_t v) {
    static const uint8_t ramp[16] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
    static const int32_t off[4] = {0, 1, 2, 3};
    long long sh = 4 - rem;
    uint8x16_t idx = vsubq_u8(vld1q_u8(ramp), vdupq_n_u8((uint8_t)(4u * (uint32_t)sh)));
    int32x4_t vsh = vreinterpretq_s32_s8(vqtbl1q_s8(vreinterpretq_s8_s32(v), idx));
    int32x4_t keep = LOAD32(ptr + rem - 4);
    uint32x4_t mask = vcltq_s32(vld1q_s32(off), vdupq_n_s32((int32_t)sh));
    STORE32(ptr + rem - 4, vbslq_s32(mask, keep, vsh));
}

static inline int64x2_t ttn64_tail_load(const int64_t *ptr, long long rem) {
    (void)rem;
    return vextq_s64(LOAD64(ptr - 1), vdupq_n_s64(INT64_MAX), 1);
}

static inline void ttn64_tail_store(int64_t *ptr, long long rem, int64x2_t v) {
    (void)rem;
    STORE64(ptr - 1, vzip1q_s64(LOAD64(ptr - 1), v));
}

#define MINMAX32_N(a, b) do { \
    int32x4_t tt_lo = vminq_s32((a), (b)); \
    (b) = vmaxq_s32((a), (b)); \
    (a) = tt_lo; \
} while (0)

#define MINMAX64_N(a, b) do { \
    uint64x2_t tt_m = vcgtq_s64((a), (b)); \
    int64x2_t tt_lo = vbslq_s64(tt_m, (b), (a)); \
    (b) = vbslq_s64(tt_m, (a), (b)); \
    (a) = tt_lo; \
} while (0)

#define SCALAR_MINMAX32(a, b) ttsort_ct_minmax32(&(a), &(b))
#define SCALAR_MINMAX64(a, b) ttsort_ct_minmax64(&(a), &(b))

static inline int32x4_t rev4_i32(int32x4_t v) {
    int32x4_t s = vrev64q_s32(v);
    return vextq_s32(s, s, 2);
}

static inline int64x2_t rev2_i64(int64x2_t v) {
    return vextq_s64(v, v, 1);
}

"#;

const NEON_TOP4_FAST_PATH: &str = r#"    if (k <= 4 && n >= 8) {
        uint32x4_t xv = vdupq_n_u32(xormask);
        int32x4_t acc = vdupq_n_s32(INT32_MAX);
        long long i = 0;
        for (; i + 4 <= n; i += 4) {
            int32x4_t v = vreinterpretq_s32_u32(veorq_u32(vld1q_u32((const uint32_t *)(x + i)), xv));
            v = ttn32_sort_4_reg(v);
            acc = ttn32_V_4_reg(vminq_s32(acc, rev4_i32(v)));
        }
        if (i < n) {
            int32_t tail[4] = { INT32_MAX, INT32_MAX, INT32_MAX, INT32_MAX };
            for (long long j = 0; j < n - i; j++) tail[j] = (int32_t)((uint32_t)x[i + j] ^ xormask);
            int32x4_t v = ttn32_sort_4_reg(LOAD32(tail));
            acc = ttn32_V_4_reg(vminq_s32(acc, rev4_i32(v)));
        }
        int32_t res[4];
        STORE32(res, vreinterpretq_s32_u32(veorq_u32(vreinterpretq_u32_s32(acc), xv)));
        for (long long j = 0; j < k; j++) out[j] = res[j];
        return;
    }
"#;

const NEON_I32_HEAD: &str = r#"/* int32x4 horizontal rounds, in-register leaves, and VPM-Sort */

static inline int32x4_t ttn32_V_4_reg(int32x4_t v) {
    int32x4_t p = vextq_s32(v, v, 2);
    int32x4_t lo = vminq_s32(v, p), hi = vmaxq_s32(v, p);
    v = vcombine_s32(vget_low_s32(lo), vget_high_s32(hi));
    p = vrev64q_s32(v);
    lo = vminq_s32(v, p); hi = vmaxq_s32(v, p);
    return vtrn1q_s32(lo, vrev64q_s32(hi));
}

static inline int32x4_t ttn32_sort_4_reg(int32x4_t v) {
    int32x4_t p = vrev64q_s32(v);
    int32x4_t lo = vminq_s32(v, p), hi = vmaxq_s32(v, p);
    int32x2_t a = vtrn1_s32(vget_low_s32(lo), vget_low_s32(hi));
    int32x2_t b = vtrn1_s32(vget_high_s32(hi), vget_high_s32(lo));
    return ttn32_V_4_reg(vcombine_s32(a, b));
}

static inline void ttn32_r1(int32x4_t *vk, int32x4_t *vm) {
    int32x4_t a = *vk, vp = vrev64q_s32(*vm);
    int32x4_t lo = vminq_s32(a, vp), hi = vmaxq_s32(a, vp);
    *vk = vtrn1q_s32(lo, vrev64q_s32(hi));
    *vm = vrev64q_s32(vtrn1q_s32(hi, vrev64q_s32(lo)));
}

static inline void ttn32_r2(int32x4_t *vk, int32x4_t *vm) {
    int32x4_t a = *vk, vp = rev4_i32(*vm);
    int32x4_t lo = vminq_s32(a, vp), hi = vmaxq_s32(a, vp);
    int32x4_t nk = vcombine_s32(vget_low_s32(lo), vget_high_s32(hi));
    int32x4_t nm = rev4_i32(vcombine_s32(vget_low_s32(hi), vget_high_s32(lo)));
    int32x4_t pk = vrev64q_s32(nk);
    *vk = vtrn1q_s32(vminq_s32(nk, pk), vrev64q_s32(vmaxq_s32(nk, pk)));
    int32x4_t pm = vrev64q_s32(nm);
    *vm = vtrn1q_s32(vminq_s32(nm, pm), vrev64q_s32(vmaxq_s32(nm, pm)));
}

#define TTN32_ZIP1_64(a, b) vreinterpretq_s32_s64(vzip1q_s64(vreinterpretq_s64_s32(a), vreinterpretq_s64_s32(b)))
#define TTN32_ZIP2_64(a, b) vreinterpretq_s32_s64(vzip2q_s64(vreinterpretq_s64_s32(a), vreinterpretq_s64_s32(b)))

#define TTN32_V_FINISH_PAIR(a, b, down) do { \
    int32x4_t tt_t0 = TTN32_ZIP1_64(a, b), tt_t1 = TTN32_ZIP2_64(a, b); \
    if (!(down)) { MINMAX32_N(tt_t0, tt_t1); } else { MINMAX32_N(tt_t1, tt_t0); } \
    int32x4_t tt_u0 = vtrn1q_s32(tt_t0, tt_t1), tt_u1 = vtrn2q_s32(tt_t0, tt_t1); \
    if (!(down)) { MINMAX32_N(tt_u0, tt_u1); } else { MINMAX32_N(tt_u1, tt_u0); } \
    (a) = vzip1q_s32(tt_u0, tt_u1); (b) = vzip2q_s32(tt_u0, tt_u1); \
} while (0)

static inline int32x4_t ttn32_load_tail(const int32_t *x, long long base, long long n) {
    static const uint8_t ramp[16] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
    static const int32_t off[4] = {0, 1, 2, 3};
    long long pos = n < base + 4 ? n : base + 4;
    uint8_t sh_bytes = (uint8_t)(4u * ((4u - ((uint32_t)pos & 3u)) & 3u));
    int32x4_t raw = LOAD32(x + pos - 4);
    uint8x16_t idx = vaddq_u8(vld1q_u8(ramp), vdupq_n_u8(sh_bytes));
    int32x4_t sh = vreinterpretq_s32_s8(vqtbl1q_s8(vreinterpretq_s8_s32(raw), idx));
    uint32x4_t mask = vcltq_s32(vaddq_s32(vdupq_n_s32((int32_t)base), vld1q_s32(off)), vdupq_n_s32((int32_t)pos));
    return vbslq_s32(mask, sh, vdupq_n_s32(INT32_MAX));
}

static inline void ttn32_store_tail(int32_t *x, long long base, long long n, int32x4_t v) {
    static const uint8_t ramp[16] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
    long long pos = n < base + 4 ? n : base + 4;
    uint8_t sh_bytes = (uint8_t)(4u * ((4u - ((uint32_t)pos & 3u)) & 3u));
    uint8x16_t idx = vsubq_u8(vld1q_u8(ramp), vdupq_n_u8(sh_bytes));
    int32x4_t sh = vreinterpretq_s32_s8(vqtbl1q_s8(vreinterpretq_s8_s32(v), idx));
    STORE32(x + pos - 4, sh);
}

#define TTN32_TRANSPOSE4(r0,r1,r2,r3) do { \
    int32x4_t tt_t0 = vtrn1q_s32(r0, r1), tt_t1 = vtrn2q_s32(r0, r1); \
    int32x4_t tt_t2 = vtrn1q_s32(r2, r3), tt_t3 = vtrn2q_s32(r2, r3); \
    r0 = TTN32_ZIP1_64(tt_t0, tt_t2); \
    r1 = TTN32_ZIP1_64(tt_t1, tt_t3); \
    r2 = TTN32_ZIP2_64(tt_t0, tt_t2); \
    r3 = TTN32_ZIP2_64(tt_t1, tt_t3); \
} while (0)

TTSORT_NOINLINE static void ttn32_sort_8(int32_t *x, int down) {
    int32x4_t v0 = LOAD32(x), v1 = LOAD32(x + 4);
    MINMAX32_N(v0, v1);
    ttn32_r1(&v0, &v1); MINMAX32_N(v0, v1);
    ttn32_r2(&v0, &v1); MINMAX32_N(v0, v1);
    int32x4_t o0 = vzip1q_s32(v0, v1), o1 = vzip2q_s32(v0, v1);
    if (!down) { STORE32(x, o0); STORE32(x + 4, o1); }
    else       { STORE32(x, rev4_i32(o1)); STORE32(x + 4, rev4_i32(o0)); }
}

"#;

const NEON_I32_TAIL: &str = r#"static void ttn32_vpm_finish_buf(int32_t *x, int32_t *tmp, long long M, int down) {
    ttn32_vpm_vsort(x, M);
    for (long long k = 0; k < M/2; k++) {
        int32x4_t vk = LOAD32(x + 4*k), vm = LOAD32(x + 4*(M-1-k));
        ttn32_r1(&vk, &vm);
        STORE32(x + 4*k, vk); STORE32(x + 4*(M-1-k), vm);
    }
    ttn32_vmerge_up(x, M);
    for (long long k = 0; k < M/2; k++) {
        int32x4_t vk = LOAD32(x + 4*k), vm = LOAD32(x + 4*(M-1-k));
        ttn32_r2(&vk, &vm);
        STORE32(tmp + 4*k, vk); STORE32(tmp + 4*(M-1-k), vm);
    }
    ttn32_vmerge_up(tmp, M);
    for (long long r = 0; r < M; r += 4) {
        int32x4_t r0=LOAD32(tmp+4*(r+0)), r1=LOAD32(tmp+4*(r+1)), r2=LOAD32(tmp+4*(r+2)), r3=LOAD32(tmp+4*(r+3));
        TTN32_TRANSPOSE4(r0, r1, r2, r3);
        if (!down) {
            STORE32(x+0*M+r, r0); STORE32(x+1*M+r, r1); STORE32(x+2*M+r, r2); STORE32(x+3*M+r, r3);
        } else {
            long long dr = M - 4 - r;
            STORE32(x+3*M+dr, rev4_i32(r0)); STORE32(x+2*M+dr, rev4_i32(r1));
            STORE32(x+1*M+dr, rev4_i32(r2)); STORE32(x+0*M+dr, rev4_i32(r3));
        }
    }
}

TTSORT_NOINLINE static void ttn32_vpm_leaf_small(int32_t *x, long long n, int down) {
    TTSORT_ALIGN64 int32_t tmp[512];
    ttn32_vpm_finish_buf(x, tmp, n >> 2, down);
}
TTSORT_NOINLINE static void ttn32_vpm_leaf_l1(int32_t *x, long long n, int down) {
    TTSORT_ALIGN64 int32_t tmp[4096];
    ttn32_vpm_finish_buf(x, tmp, n >> 2, down);
}

TTSORT_NOINLINE static void ttn32_V_8(int32_t *x, int down) {
    int32x4_t v0 = LOAD32(x), v1 = LOAD32(x + 4);
    if (!down) { MINMAX32_N(v0, v1); TTN32_V_FINISH_PAIR(v0, v1, 0); }
    else       { MINMAX32_N(v1, v0); TTN32_V_FINISH_PAIR(v0, v1, 1); }
    STORE32(x, v0); STORE32(x + 4, v1);
}

static void ttn32_V_pow2(int32_t *x, long long n, int down) {
    if (n <= 1) return;
    if (n == 2)  { if (!down) SCALAR_MINMAX32(x[0], x[1]); else SCALAR_MINMAX32(x[1], x[0]); return; }
    if (n == 4)  { int32x4_t v = ttn32_V_4_reg(LOAD32(x)); if (down) v = rev4_i32(v); STORE32(x, v); return; }
    if (n == 8)  { ttn32_V_8(x, down); return; }
    if (n == 16) { ttn32_V_16(x, down); return; }
    if (n == 32) { ttn32_V_32(x, down); return; }
    if (n == 64) { ttn32_V_64(x, down); return; }
    if (n == 128){
        if (!down) ttn32_3stage_8_up(x, 16, 16); else ttn32_3stage_8_down(x, 16);
        for (int i = 0; i < 8; i++) ttn32_V_16(x + 16*i, down);
        return;
    }
    if (n == 256){
        ttn32_2stage_4(x, 64, down);
        for (int i = 0; i < 4; i++) ttn32_V_64(x + 64*i, down);
        return;
    }
    if (n >= 32768) {
        long long p = n >> 2;
        ttn32_2stage_4(x, p, down);
        for (int i = 0; i < 4; i++) ttn32_V_pow2(x + p*i, p, down);
        return;
    }
    long long p = n >> 3;
    if (!down) ttn32_3stage_8_up(x, p, p); else ttn32_3stage_8_down(x, p);
    for (int i = 0; i < 8; i++) ttn32_V_pow2(x + p*i, p, down);
}

static void ttn32_sort_pow2(int32_t *x, long long n, int down) {
    if (n <= 1) return;
    if (n == 4)   { int32x4_t v = ttn32_sort_4_reg(LOAD32(x)); if (down) v = rev4_i32(v); STORE32(x, v); return; }
    if (n == 8)   { ttn32_sort_8(x, down); return; }
    if (n == 16)  { ttn32_sort_16(x, down); return; }
    if (n == 32)  { ttn32_sort_32(x, down); return; }
    if (n == 64)  { ttn32_sort_64(x, down); return; }
    if (n == 128) {
        ttn32_sort_64(x, !down);
        ttn32_sort_64(x + 64, down);
        ttn32_V_pow2(x, 128, down);
        return;
    }
    if (n <= 512) { ttn32_vpm_leaf_small(x, n, down); return; }
    if (n <= 4096){ ttn32_vpm_leaf_l1(x, n, down); return; }
    long long h = n >> 1;
    ttn32_sort_pow2(x, h, !down);
    ttn32_sort_pow2(x + h, h, down);
    ttn32_V_pow2(x, n, down);
}

static inline void ttn32_pad_in(int32_t *buf, const int32_t *x, long long n, long long cap) {
    int32x4_t inf = vdupq_n_s32(INT32_MAX);
    long long k = n & ~3LL;
    for (long long i = 0; i < k; i += 4) STORE32(buf + i, LOAD32(x + i));
    int32x4_t v = LOAD32(x + n - 4);
    int32x4_t tail;
    switch (n & 3) {
        case 1:  tail = vextq_s32(v, inf, 3); break;
        case 2:  tail = vextq_s32(v, inf, 2); break;
        case 3:  tail = vextq_s32(v, inf, 1); break;
        default: tail = inf; break;
    }
    STORE32(buf + k, tail);
    for (long long i = k + 4; i < cap; i += 4) STORE32(buf + i, inf);
}

static inline void ttn32_pad_out(int32_t *x, const int32_t *buf, long long n) {
    for (long long i = 0; i + 4 < n; i += 4) STORE32(x + i, LOAD32(buf + i));
    STORE32(x + n - 4, LOAD32(buf + n - 4));
}

static void ttn32_sort_3q2(int32_t *x, long long q) {
    long long r = q >> 2;
    ttn32_sort_pow2(x, 4 * r, 1);
    ttn32_sort_pow2(x + 4 * r, 2 * r, 0);
    ttn32_3stage_6_up(x, r, r);
    for (int i = 0; i < 6; i++) ttn32_V_pow2(x + i * r, r, 0);
}

TTSORT_NOINLINE static void ttn32_sort_pad(int32_t *x, long long n, long long cap) {
    TTSORT_ALIGN64 int32_t buf[1024];
    ttn32_pad_in(buf, x, n, cap);
    ttn32_sort_pow2(buf, cap, 0);
    ttn32_pad_out(x, buf, n);
}

void ttsort_neon_int32(int32_t *x, long long n) {
    if (n <= 1) return;
    if (!(n & (n - 1))) {
        switch (n) {
            case 2: ttsort_sort_small32(x, 2); return;
            case 4: STORE32(x, ttn32_sort_4_reg(LOAD32(x))); return;
            case 8: ttn32_sort_8(x, 0); return;
            case 16: ttn32_sort_16(x, 0); return;
            case 32: ttn32_sort_32(x, 0); return;
            case 64: ttn32_sort_64(x, 0); return;
            default: ttn32_sort_pow2(x, n, 0); return;
        }
    }
    if (n <= 7)   { ttsort_sort_small32(x, n); return; }
    if (n < 16)   { ttn32_sort_8to16(x, n); return; }
    if (n < 32)   { ttn32_sort_16to32(x, n); return; }
    if (n >= 48 && n < 64)   { ttn32_sort_32to64(x, n); return; }
    if (n >= 193 && n < 256) { ttn32_sort_pad(x, n, 256); return; }
    if (n >= 385 && n < 512) { ttn32_sort_pad(x, n, 512); return; }
    if (n >= 769 && n < 1024){ ttn32_sort_pad(x, n, 1024); return; }

    long long q = 32;
    while (q < n - q) q <<= 1;
    if (n == ((3 * q) >> 1)) {
        ttn32_sort_3q2(x, q);
        return;
    }
    if (n >= 512 && n <= ((7 * q) >> 2)) {
        long long m = (3 * q) >> 2;
        long long r = q >> 3;
        ttn32_sort_pow2(x, 4 * r, 0);
        ttn32_sort_pow2(x + 4 * r, 2 * r, 1);
        ttn32_3stage_6_down(x, r);
        for (int i = 0; i < 6; i++) ttn32_V_pow2(x + i * r, r, 1);
        ttsort_neon_int32(x + m, n - m);
    } else {
        ttn32_sort_pow2(x, q, 1);
        ttsort_neon_int32(x + q, n - q);
    }
    ttn32_V_sort(x, q, n);
}

void ttsort_neon_int32_down(int32_t *x, long long n) {
    if (n <= 1) return;
    if (!(n & (n - 1)) && n >= 4) { ttn32_sort_pow2(x, n, 1); return; }
    ttsort_neon_int32(x, n); ttn32_reverse(x, n);
}
void ttsort_neon_uint32(uint32_t *x, long long n) {
    if (n <= 1) return;
    uint32x4_t sign = vdupq_n_u32(0x80000000u);
    long long i = 0;
    for (; i + 4 <= n; i += 4) vst1q_u32(x+i, veorq_u32(vld1q_u32(x+i), sign));
    for (; i < n; i++) x[i] ^= 0x80000000u;
    ttsort_neon_int32((int32_t *)x, n);
    for (i = 0; i + 4 <= n; i += 4) vst1q_u32(x+i, veorq_u32(vld1q_u32(x+i), sign));
    for (; i < n; i++) x[i] ^= 0x80000000u;
}
void ttsort_neon_uint32_down(uint32_t *x, long long n) {
    if (n <= 1) return;
    ttsort_neon_uint32(x, n); ttn32_reverse((int32_t *)x, n);
}
static inline void ttn32_float_flip(float *x, long long n) {
    long long i = 0;
    for (; i + 4 <= n; i += 4) {
        int32x4_t v = LOAD32(x+i);
        uint32x4_t m = vshrq_n_u32(vreinterpretq_u32_s32(vshrq_n_s32(v, 31)), 1);
        STORE32(x+i, vreinterpretq_s32_u32(veorq_u32(vreinterpretq_u32_s32(v), m)));
    }
    ttsort_flip_f32_scalar(x, i, n);
}
void ttsort_neon_float32(float *x, long long n) {
    if (n <= 1) return;
    ttn32_float_flip(x, n); ttsort_neon_int32((int32_t *)x, n); ttn32_float_flip(x, n);
}
void ttsort_neon_float32_down(float *x, long long n) {
    if (n <= 1) return;
    ttsort_neon_float32(x, n); ttn32_reverse((int32_t *)x, n);
}

"#;

const NEON_I64_HEAD: &str = r#"/* int64x2 horizontal round, in-register leaves, and VPM-Sort */

static inline int64x2_t ttn64_V_2_reg(int64x2_t v) {
    int64x2_t p = rev2_i64(v);
    uint64x2_t m = vcgtq_s64(v, p);
    int64x2_t lo = vbslq_s64(m, p, v), hi = vbslq_s64(m, v, p);
    return vtrn1q_s64(lo, rev2_i64(hi));
}

static inline void ttn64_r1(int64x2_t *vk, int64x2_t *vm) {
    int64x2_t a = *vk, vp = rev2_i64(*vm);
    uint64x2_t m = vcgtq_s64(a, vp);
    int64x2_t lo = vbslq_s64(m, vp, a), hi = vbslq_s64(m, a, vp);
    *vk = vtrn1q_s64(lo, rev2_i64(hi));
    *vm = rev2_i64(vtrn1q_s64(hi, rev2_i64(lo)));
}

TTSORT_NOINLINE static void ttn64_sort_4(int64_t *x, int down) {
    int64x2_t v0 = LOAD64(x), v1 = LOAD64(x + 2);
    MINMAX64_N(v0, v1);
    ttn64_r1(&v0, &v1); MINMAX64_N(v0, v1);
    int64x2_t o0 = vtrn1q_s64(v0, v1), o1 = vtrn2q_s64(v0, v1);
    if (!down) { STORE64(x, o0); STORE64(x + 2, o1); }
    else       { STORE64(x, rev2_i64(o1)); STORE64(x + 2, rev2_i64(o0)); }
}

TTSORT_NOINLINE static void ttn64_sort_8(int64_t *x, int down) {
    int64x2_t v0 = LOAD64(x), v1 = LOAD64(x + 2), v2 = LOAD64(x + 4), v3 = LOAD64(x + 6);
    MINMAX64_N(v0, v1); MINMAX64_N(v2, v3); MINMAX64_N(v0, v2); MINMAX64_N(v1, v3); MINMAX64_N(v1, v2);
    ttn64_r1(&v0, &v3); ttn64_r1(&v1, &v2);
    MINMAX64_N(v0, v2); MINMAX64_N(v1, v3); MINMAX64_N(v0, v1); MINMAX64_N(v2, v3);
    int64x2_t a0 = vtrn1q_s64(v0, v1), a1 = vtrn2q_s64(v0, v1);
    int64x2_t b0 = vtrn1q_s64(v2, v3), b1 = vtrn2q_s64(v2, v3);
    if (!down) {
        STORE64(x, a0); STORE64(x + 2, b0); STORE64(x + 4, a1); STORE64(x + 6, b1);
    } else {
        STORE64(x, rev2_i64(b1)); STORE64(x + 2, rev2_i64(a1));
        STORE64(x + 4, rev2_i64(b0)); STORE64(x + 6, rev2_i64(a0));
    }
}

TTSORT_NOINLINE static void ttn64_sort_16(int64_t *x, int down) {
    int64x2_t v0=LOAD64(x+0), v1=LOAD64(x+2), v2=LOAD64(x+4), v3=LOAD64(x+6);
    int64x2_t v4=LOAD64(x+8), v5=LOAD64(x+10), v6=LOAD64(x+12), v7=LOAD64(x+14);
    MINMAX64_N(v0,v2); MINMAX64_N(v1,v3); MINMAX64_N(v4,v6); MINMAX64_N(v5,v7);
    MINMAX64_N(v0,v4); MINMAX64_N(v1,v5); MINMAX64_N(v2,v6); MINMAX64_N(v3,v7);
    MINMAX64_N(v0,v1); MINMAX64_N(v2,v3); MINMAX64_N(v4,v5); MINMAX64_N(v6,v7);
    MINMAX64_N(v2,v4); MINMAX64_N(v3,v5); MINMAX64_N(v1,v4); MINMAX64_N(v3,v6);
    MINMAX64_N(v1,v2); MINMAX64_N(v3,v4); MINMAX64_N(v5,v6);
    ttn64_r1(&v0,&v7); ttn64_r1(&v1,&v6); ttn64_r1(&v2,&v5); ttn64_r1(&v3,&v4);
    MINMAX64_N(v0,v4); MINMAX64_N(v1,v5); MINMAX64_N(v2,v6); MINMAX64_N(v3,v7);
    MINMAX64_N(v0,v2); MINMAX64_N(v1,v3); MINMAX64_N(v4,v6); MINMAX64_N(v5,v7);
    MINMAX64_N(v0,v1); MINMAX64_N(v2,v3); MINMAX64_N(v4,v5); MINMAX64_N(v6,v7);
    int64x2_t a0=vtrn1q_s64(v0,v1), a1=vtrn2q_s64(v0,v1);
    int64x2_t b0=vtrn1q_s64(v2,v3), b1=vtrn2q_s64(v2,v3);
    int64x2_t c0=vtrn1q_s64(v4,v5), c1=vtrn2q_s64(v4,v5);
    int64x2_t d0=vtrn1q_s64(v6,v7), d1=vtrn2q_s64(v6,v7);
    if (!down) {
        STORE64(x+0,a0); STORE64(x+2,b0); STORE64(x+4,c0); STORE64(x+6,d0);
        STORE64(x+8,a1); STORE64(x+10,b1); STORE64(x+12,c1); STORE64(x+14,d1);
    } else {
        STORE64(x+14,rev2_i64(a0)); STORE64(x+12,rev2_i64(b0));
        STORE64(x+10,rev2_i64(c0)); STORE64(x+8,rev2_i64(d0));
        STORE64(x+6,rev2_i64(a1));  STORE64(x+4,rev2_i64(b1));
        STORE64(x+2,rev2_i64(c1));  STORE64(x+0,rev2_i64(d1));
    }
}

"#;

const NEON_I64_TAIL: &str = r#"static void ttn64_vpm_finish_buf(int64_t *x, int64_t *tmp, long long M, int down) {
    ttn64_vpm_vsort(x, M);
    for (long long k = 0; k < M/2; k++) {
        int64x2_t vk = LOAD64(x + 2*k), vm = LOAD64(x + 2*(M-1-k));
        ttn64_r1(&vk, &vm);
        STORE64(tmp + 2*k, vk); STORE64(tmp + 2*(M-1-k), vm);
    }
    ttn64_vmerge_up(tmp, M);
    for (long long r = 0; r < M; r += 2) {
        int64x2_t r0 = LOAD64(tmp + 2*r), r1 = LOAD64(tmp + 2*(r+1));
        int64x2_t o0 = vtrn1q_s64(r0, r1), o1 = vtrn2q_s64(r0, r1);
        if (!down) {
            STORE64(x + 0*M + r, o0); STORE64(x + 1*M + r, o1);
        } else {
            long long dr = M - 2 - r;
            STORE64(x + 1*M + dr, rev2_i64(o0)); STORE64(x + 0*M + dr, rev2_i64(o1));
        }
    }
}

TTSORT_NOINLINE static void ttn64_vpm_leaf_small(int64_t *x, long long n, int down) {
    TTSORT_ALIGN64 int64_t tmp[256];
    ttn64_vpm_finish_buf(x, tmp, n >> 1, down);
}
TTSORT_NOINLINE static void ttn64_vpm_leaf_l1(int64_t *x, long long n, int down) {
    TTSORT_ALIGN64 int64_t tmp[2048];
    ttn64_vpm_finish_buf(x, tmp, n >> 1, down);
}

TTSORT_NOINLINE static void ttn64_V_4(int64_t *x, int down) {
    int64x2_t v0 = LOAD64(x), v1 = LOAD64(x + 2);
    if (!down) { MINMAX64_N(v0, v1); STORE64(x, ttn64_V_2_reg(v0)); STORE64(x + 2, ttn64_V_2_reg(v1)); }
    else       { MINMAX64_N(v1, v0); STORE64(x, rev2_i64(ttn64_V_2_reg(v0))); STORE64(x + 2, rev2_i64(ttn64_V_2_reg(v1))); }
}

TTSORT_NOINLINE static void ttn64_V_8(int64_t *x, int down) {
    int64x2_t v0 = LOAD64(x), v1 = LOAD64(x + 2), v2 = LOAD64(x + 4), v3 = LOAD64(x + 6);
    if (!down) {
        MINMAX64_N(v0, v2); MINMAX64_N(v1, v3); MINMAX64_N(v0, v1); MINMAX64_N(v2, v3);
        STORE64(x, ttn64_V_2_reg(v0)); STORE64(x + 2, ttn64_V_2_reg(v1));
        STORE64(x + 4, ttn64_V_2_reg(v2)); STORE64(x + 6, ttn64_V_2_reg(v3));
    } else {
        MINMAX64_N(v2, v0); MINMAX64_N(v3, v1); MINMAX64_N(v1, v0); MINMAX64_N(v3, v2);
        STORE64(x, rev2_i64(ttn64_V_2_reg(v0))); STORE64(x + 2, rev2_i64(ttn64_V_2_reg(v1)));
        STORE64(x + 4, rev2_i64(ttn64_V_2_reg(v2))); STORE64(x + 6, rev2_i64(ttn64_V_2_reg(v3)));
    }
}

TTSORT_NOINLINE static void ttn64_V_16(int64_t *x, int down) {
    int64x2_t v0=LOAD64(x+0), v1=LOAD64(x+2), v2=LOAD64(x+4), v3=LOAD64(x+6);
    int64x2_t v4=LOAD64(x+8), v5=LOAD64(x+10), v6=LOAD64(x+12), v7=LOAD64(x+14);
    if (!down) {
        MINMAX64_N(v0,v4); MINMAX64_N(v1,v5); MINMAX64_N(v2,v6); MINMAX64_N(v3,v7);
        MINMAX64_N(v0,v2); MINMAX64_N(v1,v3); MINMAX64_N(v4,v6); MINMAX64_N(v5,v7);
        MINMAX64_N(v0,v1); MINMAX64_N(v2,v3); MINMAX64_N(v4,v5); MINMAX64_N(v6,v7);
        STORE64(x+0, ttn64_V_2_reg(v0)); STORE64(x+2, ttn64_V_2_reg(v1));
        STORE64(x+4, ttn64_V_2_reg(v2)); STORE64(x+6, ttn64_V_2_reg(v3));
        STORE64(x+8, ttn64_V_2_reg(v4)); STORE64(x+10, ttn64_V_2_reg(v5));
        STORE64(x+12, ttn64_V_2_reg(v6)); STORE64(x+14, ttn64_V_2_reg(v7));
    } else {
        MINMAX64_N(v4,v0); MINMAX64_N(v5,v1); MINMAX64_N(v6,v2); MINMAX64_N(v7,v3);
        MINMAX64_N(v2,v0); MINMAX64_N(v3,v1); MINMAX64_N(v6,v4); MINMAX64_N(v7,v5);
        MINMAX64_N(v1,v0); MINMAX64_N(v3,v2); MINMAX64_N(v5,v4); MINMAX64_N(v7,v6);
        STORE64(x+0, rev2_i64(ttn64_V_2_reg(v0))); STORE64(x+2, rev2_i64(ttn64_V_2_reg(v1)));
        STORE64(x+4, rev2_i64(ttn64_V_2_reg(v2))); STORE64(x+6, rev2_i64(ttn64_V_2_reg(v3)));
        STORE64(x+8, rev2_i64(ttn64_V_2_reg(v4))); STORE64(x+10, rev2_i64(ttn64_V_2_reg(v5)));
        STORE64(x+12, rev2_i64(ttn64_V_2_reg(v6))); STORE64(x+14, rev2_i64(ttn64_V_2_reg(v7)));
    }
}

static void ttn64_V_pow2(int64_t *x, long long n, int down) {
    if (n <= 1) return;
    if (n == 2)  { if (!down) SCALAR_MINMAX64(x[0], x[1]); else SCALAR_MINMAX64(x[1], x[0]); return; }
    if (n == 4)  { ttn64_V_4(x, down); return; }
    if (n == 8)  { ttn64_V_8(x, down); return; }
    if (n == 16) { ttn64_V_16(x, down); return; }
    if (n == 32) { ttn64_1stage_2(x, 16, down); ttn64_V_16(x, down); ttn64_V_16(x + 16, down); return; }
    if (n == 64) { ttn64_2stage_4(x, 16, down); for (int i = 0; i < 4; i++) ttn64_V_16(x + 16*i, down); return; }
    if (n >= 16384) {
        long long p = n >> 2;
        ttn64_2stage_4(x, p, down);
        for (int i = 0; i < 4; i++) ttn64_V_pow2(x + p*i, p, down);
        return;
    }
    long long p = n >> 3;
    if (!down) ttn64_3stage_8_up(x, p, p); else ttn64_3stage_8_down(x, p);
    for (int i = 0; i < 8; i++) ttn64_V_pow2(x + p*i, p, down);
}

static void ttn64_sort_pow2(int64_t *x, long long n, int down) {
    if (n <= 1) return;
    if (n == 2)   { if (!down) SCALAR_MINMAX64(x[0], x[1]); else SCALAR_MINMAX64(x[1], x[0]); return; }
    if (n == 4)   { ttn64_sort_4(x, down); return; }
    if (n == 8)   { ttn64_sort_8(x, down); return; }
    if (n == 16)  { ttn64_sort_16(x, down); return; }
    if (n == 32)  { ttn64_sort_32(x, down); return; }
    if (n <= 256) { ttn64_vpm_leaf_small(x, n, down); return; }
    if (n <= 2048){ ttn64_vpm_leaf_l1(x, n, down); return; }
    long long h = n >> 1;
    ttn64_sort_pow2(x, h, !down);
    ttn64_sort_pow2(x + h, h, down);
    ttn64_V_pow2(x, n, down);
}

static inline void ttn64_pad_in(int64_t *buf, const int64_t *x, long long n, long long cap) {
    int64x2_t inf = vdupq_n_s64(INT64_MAX);
    long long k = n & ~1LL;
    for (long long i = 0; i < k; i += 2) STORE64(buf + i, LOAD64(x + i));
    STORE64(buf + k, (n & 1) ? vextq_s64(LOAD64(x + n - 2), inf, 1) : inf);
    for (long long i = k + 2; i < cap; i += 2) STORE64(buf + i, inf);
}

static inline void ttn64_pad_out(int64_t *x, const int64_t *buf, long long n) {
    for (long long i = 0; i + 2 < n; i += 2) STORE64(x + i, LOAD64(buf + i));
    STORE64(x + n - 2, LOAD64(buf + n - 2));
}

static void ttn64_sort_3q2(int64_t *x, long long q) {
    long long r = q >> 2;
    ttn64_sort_pow2(x, 4 * r, 1);
    ttn64_sort_pow2(x + 4 * r, 2 * r, 0);
    ttn64_3stage_6_up(x, r, r);
    for (int i = 0; i < 6; i++) ttn64_V_pow2(x + i * r, r, 0);
}

TTSORT_NOINLINE static void ttn64_sort_pad(int64_t *x, long long n, long long cap) {
    TTSORT_ALIGN64 int64_t buf[512];
    ttn64_pad_in(buf, x, n, cap);
    ttn64_sort_pow2(buf, cap, 0);
    ttn64_pad_out(x, buf, n);
}

void ttsort_neon_int64(int64_t *x, long long n) {
    if (n <= 1) return;
    if (!(n & (n - 1))) {
        switch (n) {
            case 2: ttsort_sort_small64(x, 2); return;
            case 4: ttn64_sort_4(x, 0); return;
            case 8: ttn64_sort_8(x, 0); return;
            case 16: ttn64_sort_16(x, 0); return;
            case 32: ttn64_sort_32(x, 0); return;
            default: ttn64_sort_pow2(x, n, 0); return;
        }
    }
    if (n <= 7)   { ttsort_sort_small64(x, n); return; }
    if (n < 16)   { ttn64_sort_pad(x, n, 16); return; }
    if (n < 32)   { ttn64_sort_pad(x, n, 32); return; }
    if (n >= 49 && n < 64)   { ttn64_sort_pad(x, n, 64); return; }
    if (n >= 97 && n < 128)  { ttn64_sort_pad(x, n, 128); return; }
    if (n >= 193 && n < 256) { ttn64_sort_pad(x, n, 256); return; }
    if (n >= 385 && n < 512) { ttn64_sort_pad(x, n, 512); return; }

    long long q = 16;
    while (q < n - q) q <<= 1;
    if (n == ((3 * q) >> 1)) {
        ttn64_sort_3q2(x, q);
        return;
    }
    if (n >= 256 && n <= ((7 * q) >> 2)) {
        long long m = (3 * q) >> 2;
        long long r = q >> 3;
        ttn64_sort_pow2(x, 4 * r, 0);
        ttn64_sort_pow2(x + 4 * r, 2 * r, 1);
        ttn64_3stage_6_down(x, r);
        for (int i = 0; i < 6; i++) ttn64_V_pow2(x + i * r, r, 1);
        ttsort_neon_int64(x + m, n - m);
    } else {
        ttn64_sort_pow2(x, q, 1);
        ttsort_neon_int64(x + q, n - q);
    }
    ttn64_V_sort(x, q, n);
}

void ttsort_neon_int64_down(int64_t *x, long long n) {
    if (n <= 1) return;
    if (!(n & (n - 1)) && n >= 2) { ttn64_sort_pow2(x, n, 1); return; }
    ttsort_neon_int64(x, n); ttn64_reverse(x, n);
}
void ttsort_neon_uint64(uint64_t *x, long long n) {
    if (n <= 1) return;
    uint64x2_t sign = vdupq_n_u64(0x8000000000000000ULL);
    long long i = 0;
    for (; i + 2 <= n; i += 2) vst1q_u64(x+i, veorq_u64(vld1q_u64(x+i), sign));
    for (; i < n; i++) x[i] ^= 0x8000000000000000ULL;
    ttsort_neon_int64((int64_t *)x, n);
    for (i = 0; i + 2 <= n; i += 2) vst1q_u64(x+i, veorq_u64(vld1q_u64(x+i), sign));
    for (; i < n; i++) x[i] ^= 0x8000000000000000ULL;
}
void ttsort_neon_uint64_down(uint64_t *x, long long n) {
    if (n <= 1) return;
    ttsort_neon_uint64(x, n); ttn64_reverse((int64_t *)x, n);
}
static inline void ttn64_float_flip(double *x, long long n) {
    long long i = 0;
    for (; i + 2 <= n; i += 2) {
        int64x2_t v = LOAD64(x+i);
        uint64x2_t m = vshrq_n_u64(vreinterpretq_u64_s64(vshrq_n_s64(v, 63)), 1);
        STORE64(x+i, vreinterpretq_s64_u64(veorq_u64(vreinterpretq_u64_s64(v), m)));
    }
    ttsort_flip_f64_scalar(x, i, n);
}
void ttsort_neon_float64(double *x, long long n) {
    if (n <= 1) return;
    ttn64_float_flip(x, n); ttsort_neon_int64((int64_t *)x, n); ttn64_float_flip(x, n);
}
void ttsort_neon_float64_down(double *x, long long n) {
    if (n <= 1) return;
    ttsort_neon_float64(x, n); ttn64_reverse((int64_t *)x, n);
}

"#;
