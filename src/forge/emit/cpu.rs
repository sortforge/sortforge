//! CPU SIMD and scalar codelet emitters: `avx2`, `avx512`, `neon`, `scalar-cpp`, and `scalar-rust`.

use std::fmt::Write as FmtWrite;

use super::parse::{NetworkKind, ParsedRecord, Simd1Layer, Simd2Step};
use super::{c_header, emit_half_ce_gates, format_liveness_cost, Avx2Mode, EmitOptions, EmitTarget};

// ============================================================================
// Shared Transposed Vertical SIMD & x86 Cayley Helpers
// ============================================================================

struct TransposedSpec {
    target: EmitTarget,
    lanes: usize,
    isa: &'static str,
    hdr: &'static str,
    ty: &'static str,
    min_fn: &'static str,
    max_fn: &'static str,
}

fn emit_transposed_simd(spec: TransposedSpec, rec: &ParsedRecord, fn_name: &str) -> Result<String, String> {
    let (live_gates, stats) = rec.effective_liveness()?;
    let prefix = format!("{}-way transposed vertical {} (ZERO shuffles!)", spec.lanes, spec.isa);
    let cost = format_liveness_cost(&prefix, &stats, &format!("{}/{}", spec.min_fn, spec.max_fn));
    let mut out = c_header(spec.target, rec, &cost);
    let _ = writeln!(
        out,
        "#pragma once\n#include <{}>\n#include <cstdint>\n\n\
         // Processes {} independent {}-element arrays in lockstep with ZERO cross-lane shuffles.\n\
         static inline void {fn_name}({} v[{}]) {{",
        spec.hdr, spec.lanes, rec.n, spec.ty, rec.n
    );
    emit_half_ce_gates(
        &mut out,
        &live_gates,
        |o, a, b| {
            let _ = writeln!(
                o,
                "    {{ {} lo = {}(v[{a}], v[{b}]), hi = {}(v[{a}], v[{b}]); v[{a}] = lo; v[{b}] = hi; }}",
                spec.ty, spec.min_fn, spec.max_fn
            );
        },
        |o, a, b| { let _ = writeln!(o, "    v[{a}] = {}(v[{a}], v[{b}]); // Half-CE min", spec.min_fn); },
        |o, a, b| { let _ = writeln!(o, "    v[{b}] = {}(v[{a}], v[{b}]); // Half-CE max", spec.max_fn); },
    );
    out.push_str("}\n");
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn emit_x86_cayley(
    target: EmitTarget,
    rec: &ParsedRecord,
    fn_name: &str,
    lanes: usize,
    isa: &str,
    ty: &str,
    min_fn: &str,
    max_fn: &str,
    steps: &[Simd2Step],
    emit_perm: impl Fn(&mut String, &str, &str, &[usize]),
    emit_blend: impl Fn(&mut String, u32),
) -> String {
    let lane_mask = (1u64 << lanes) - 1;
    let n_shfl = steps.iter().filter(|s| !(0..lanes).all(|i| s.r1_perm[i] == i)).count();
    let n_blends = steps.iter().filter(|s| (s.dir_mask & lane_mask) != 0).count();
    let blend_note = if n_blends == 0 {
        "0 blends (ZERO blends)".to_string()
    } else {
        format!("{n_blends} blends")
    };
    let cost = format!("2x{lanes} {isa} Cayley bus: {} rounds, {n_shfl} shuffles, {blend_note}", steps.len());
    let mut out = c_header(target, rec, &cost);
    let _ = writeln!(
        out,
        "#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n\
         static inline void {fn_name}({ty}& r0, {ty}& r1) {{"
    );
    for (ri, st) in steps.iter().enumerate() {
        let _ = writeln!(out, "    {{ // Round {ri}");
        emit_perm(&mut out, "p1", "r1", &st.r1_perm);
        let _ = writeln!(out, "        {ty} lo = {min_fn}(r0, p1), hi = {max_fn}(r0, p1);");
        let dm = (st.dir_mask & lane_mask) as u32;
        if dm == 0 {
            out.push_str("        r0 = lo; r1 = hi; // ZERO BLENDS!\n");
        } else {
            emit_blend(&mut out, dm);
        }
        out.push_str("    }\n");
    }
    out.push_str("}\n");
    out
}

fn join_usize(xs: &[usize], sep: &str) -> String {
    xs.iter().map(usize::to_string).collect::<Vec<_>>().join(sep)
}

// ============================================================================
// Target 6: `avx2` — Intel/AMD AVX2 256-bit SIMD C++
// ============================================================================

fn emit_avx2_perm8(out: &mut String, dst: &str, src: &str, perm: &[usize]) {
    debug_assert_eq!(perm.len(), 8);
    if (0..8).all(|i| perm[i] == i) {
        let _ = writeln!(out, "        __m256i {dst} = {src}; // identity (0 shuffles)");
    } else if (0..4).all(|i| perm[i] < 4 && perm[i + 4] == perm[i] + 4) {
        let imm8 = (perm[0] & 3) | ((perm[1] & 3) << 2) | ((perm[2] & 3) << 4) | ((perm[3] & 3) << 6);
        let _ = writeln!(out, "        __m256i {dst} = _mm256_shuffle_epi32({src}, 0x{imm8:02x}); // 1-cyc vpshufd");
    } else if perm == [4, 5, 6, 7, 0, 1, 2, 3] {
        let _ = writeln!(out, "        __m256i {dst} = _mm256_permute2x128_si256({src}, {src}, 0x01); // cross-128b swap");
    } else if (0..4).all(|i| perm[i] < 4) && (4..8).all(|i| (4..8).contains(&perm[i])) {
        let mut bytes = Vec::with_capacity(32);
        for (half, slice) in [&perm[0..4], &perm[4..8]].iter().enumerate() {
            for &lane in *slice {
                let base = ((lane - half * 4) * 4) as i32;
                bytes.extend((0..4).map(|b| (base + b).to_string()));
            }
        }
        let _ = writeln!(
            out,
            "        __m256i {dst} = _mm256_shuffle_epi8({src}, _mm256_setr_epi8({})); // 1-cyc intra-128b vpshufb",
            bytes.join(",")
        );
    } else {
        let _ = writeln!(
            out,
            "        __m256i {dst} = _mm256_permutevar8x32_epi32({src}, _mm256_setr_epi32({})); // vpermd",
            join_usize(perm, ", ")
        );
    }
}

fn emit_avx2_cayley(rec: &ParsedRecord, fn_name: &str, steps: &[Simd2Step]) -> String {
    let mut out = emit_x86_cayley(
        EmitTarget::Avx2, rec, fn_name, 8, "AVX2", "__m256i",
        "_mm256_min_epi32", "_mm256_max_epi32", steps, emit_avx2_perm8,
        |o, dm| {
            let _ = writeln!(
                o,
                "        r0 = _mm256_blend_epi32(lo, hi, 0x{dm:02x});\n\
                 \x20       r1 = _mm256_blend_epi32(hi, lo, 0x{dm:02x});"
            );
        },
    );
    if rec.task.to_ascii_lowercase().contains("top") {
        let _ = writeln!(
            out,
            "\n// Streaming Top-8 update: merges incoming 8-lane chunk into running top-8 register `top8`\n\
             static inline __m256i {fn_name}_stream_top8(__m256i top8, __m256i incoming8) {{\n\
             \x20   __m256i lo = incoming8, hi = top8; {fn_name}(lo, hi); return hi;\n}}"
        );
    }
    out
}

fn emit_avx2_1x8(rec: &ParsedRecord, fn_name: &str, layers: &[Simd1Layer]) -> String {
    let cost = format!("1x8 AVX2 single-register: D = {} layers", layers.len());
    let mut out = c_header(EmitTarget::Avx2, rec, &cost);
    let _ = writeln!(out, "#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\nstatic inline __m256i {fn_name}(__m256i v) {{");
    for (li, ly) in layers.iter().enumerate() {
        let _ = writeln!(out, "    {{ // Layer {li} ({})", ly.kind);
        emit_avx2_perm8(&mut out, "p", "v", &ly.perm);
        let _ = writeln!(
            out,
            "        __m256i lo = _mm256_min_epi32(v, p), hi = _mm256_max_epi32(v, p);\n\
             \x20       v = _mm256_blend_epi32(lo, hi, 0x{:02x});\n    }}",
            ly.blend_max_mask & 0xFF
        );
    }
    out.push_str("    return v;\n}\n");
    out
}

pub(super) fn emit_avx2(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
    const SPEC: TransposedSpec = TransposedSpec {
        target: EmitTarget::Avx2, lanes: 8, isa: "AVX2", hdr: "immintrin.h",
        ty: "__m256i", min_fn: "_mm256_min_epi32", max_fn: "_mm256_max_epi32",
    };
    match (opts.avx2_mode, &rec.kind) {
        (Avx2Mode::Auto | Avx2Mode::CayleyTop8, NetworkKind::Simd2Reg { lanes: 8, steps }) => {
            Ok(emit_avx2_cayley(rec, fn_name, steps))
        }
        (Avx2Mode::CayleyTop8, _) => Err(format!(
            "avx2 --avx2-mode cayley requires a 2x8 simd-2reg record (got model='{}', N={})",
            rec.model, rec.n
        )),
        (Avx2Mode::Auto | Avx2Mode::SingleReg1x8, NetworkKind::Simd1Reg { lanes: 8, layers }) => {
            Ok(emit_avx2_1x8(rec, fn_name, layers))
        }
        (Avx2Mode::SingleReg1x8, _) => Err(format!(
            "avx2 --avx2-mode 1x8 requires a 1x8 simd-1reg record (got model='{}', N={})",
            rec.model, rec.n
        )),
        (Avx2Mode::Auto | Avx2Mode::Transposed8, _) => emit_transposed_simd(SPEC, rec, fn_name),
    }
}

// ============================================================================
// Target 7: `avx512` — AVX-512 512-bit SIMD C++
// ============================================================================

fn emit_avx512_perm16(out: &mut String, dst: &str, src: &str, perm: &[usize]) {
    debug_assert_eq!(perm.len(), 16);
    if (0..16).all(|i| perm[i] == i) {
        let _ = writeln!(out, "        __m512i {dst} = {src}; // identity (0 shuffles)");
    } else if (0..4).all(|i| perm[i] < 4)
        && (0..4).all(|q| (0..4).all(|i| perm[4 * q + i] == 4 * q + perm[i]))
    {
        let imm8 = (perm[0] & 3) | ((perm[1] & 3) << 2) | ((perm[2] & 3) << 4) | ((perm[3] & 3) << 6);
        let _ = writeln!(out, "        __m512i {dst} = _mm512_shuffle_epi32({src}, (_MM_PERM_ENUM)0x{imm8:02x}); // 1-cyc vpshufd");
    } else if (0..4).all(|q| perm[4 * q].is_multiple_of(4) && (0..4).all(|i| perm[4 * q + i] == perm[4 * q] + i)) {
        let imm8 = (perm[0] / 4) | ((perm[4] / 4) << 2) | ((perm[8] / 4) << 4) | ((perm[12] / 4) << 6);
        let _ = writeln!(out, "        __m512i {dst} = _mm512_shuffle_i32x4({src}, {src}, 0x{imm8:02x}); // vshufi32x4");
    } else {
        let _ = writeln!(
            out,
            "        __m512i {dst} = _mm512_permutexvar_epi32(_mm512_setr_epi32({}), {src}); // vpermd",
            join_usize(perm, ",")
        );
    }
}

pub(super) fn emit_avx512(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
    const SPEC: TransposedSpec = TransposedSpec {
        target: EmitTarget::Avx512, lanes: 16, isa: "AVX-512", hdr: "immintrin.h",
        ty: "__m512i", min_fn: "_mm512_min_epi32", max_fn: "_mm512_max_epi32",
    };
    match &rec.kind {
        NetworkKind::Simd2Reg { lanes: 16, steps } => Ok(emit_x86_cayley(
            EmitTarget::Avx512, rec, fn_name, 16, "AVX-512", "__m512i",
            "_mm512_min_epi32", "_mm512_max_epi32", steps, emit_avx512_perm16,
            |o, dm| {
                let _ = writeln!(
                    o,
                    "        r0 = _mm512_mask_mov_epi32(lo, (__mmask16)0x{dm:04x}u, hi);\n\
                     \x20       r1 = _mm512_mask_mov_epi32(hi, (__mmask16)0x{dm:04x}u, lo);"
                );
            },
        )),
        NetworkKind::Simd1Reg { lanes: 16, layers } => {
            let cost = format!("1x16 AVX-512 masked Half-CE: D = {} layers, ZERO blends (_mm512_mask_min/max_epi32)", layers.len());
            let mut out = c_header(EmitTarget::Avx512, rec, &cost);
            let _ = writeln!(out, "#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\nstatic inline __m512i {fn_name}(__m512i v) {{");
            for (li, ly) in layers.iter().enumerate() {
                let k_min = ly.k_min.unwrap_or_else(|| ly.ces.iter().fold(0u32, |m, ce| m | (1u32 << ce.lo)));
                let k_max = ly.k_max.unwrap_or_else(|| ly.ces.iter().fold(0u32, |m, ce| m | (1u32 << ce.hi)));
                let _ = writeln!(out, "    {{ // Layer {li} ({}, k_min=0x{k_min:04x}, k_max=0x{k_max:04x})", ly.kind);
                emit_avx512_perm16(&mut out, "p", "v", &ly.perm);
                match (k_min != 0, k_max != 0) {
                    (true, true) => {
                        let _ = writeln!(
                            out,
                            "        __m512i t = _mm512_mask_min_epi32(v, (__mmask16)0x{k_min:04x}u, v, p);\n\
                             \x20       v = _mm512_mask_max_epi32(t, (__mmask16)0x{k_max:04x}u, v, p);"
                        );
                    }
                    (true, false) => { let _ = writeln!(out, "        v = _mm512_mask_min_epi32(v, (__mmask16)0x{k_min:04x}u, v, p); // masked Half-CE min"); }
                    (false, true) => { let _ = writeln!(out, "        v = _mm512_mask_max_epi32(v, (__mmask16)0x{k_max:04x}u, v, p); // masked Half-CE max"); }
                    (false, false) => {}
                }
                out.push_str("    }\n");
            }
            out.push_str("    return v;\n}\n");
            Ok(out)
        }
        NetworkKind::Avx512Vpermt2d { lanes: 16, layers } => {
            let cost = format!("2x16 AVX-512 vpermt2d chain: D = {} layers, ZERO blends (_mm512_permutex2var_epi32)", layers.len());
            let mut out = c_header(EmitTarget::Avx512, rec, &cost);
            let _ = writeln!(out, "#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\nstatic inline void {fn_name}(__m512i& r0, __m512i& r1) {{");
            let mut loc: [usize; 32] = core::array::from_fn(|i| i);

            for (li, ly) in layers.iter().enumerate() {
                let mut used = [false; 32];
                let (mut idx_a, mut idx_b, mut next_loc) = ([0usize; 16], [0usize; 16], [0usize; 32]);
                let mut slot = 0usize;
                for ce in &ly.ces {
                    used[ce.lo] = true;
                    used[ce.hi] = true;
                    idx_a[slot] = loc[ce.lo];
                    idx_b[slot] = loc[ce.hi];
                    next_loc[ce.lo] = slot;
                    next_loc[ce.hi] = 16 + slot;
                    slot += 1;
                }
                let k_cmp: u16 = if slot >= 16 { 0xFFFF } else { (1u16 << slot) - 1 };
                let mut pt = (0..32).filter(|&w| !used[w]);
                while slot < 16 {
                    if let Some(w0) = pt.next() {
                        idx_a[slot] = loc[w0];
                        next_loc[w0] = slot;
                    }
                    if let Some(w1) = pt.next() {
                        idx_b[slot] = loc[w1];
                        next_loc[w1] = 16 + slot;
                    } else {
                        idx_b[slot] = idx_a[slot];
                    }
                    slot += 1;
                }
                let _ = writeln!(
                    out,
                    "    {{ // Layer {li} ({}, {} CEs, active_mask=0x{k_cmp:04x})\n\
                     \x20       __m512i a = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);\n\
                     \x20       __m512i b = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);",
                    ly.kind, ly.ces.len(), join_usize(&idx_a, ","), join_usize(&idx_b, ",")
                );
                if k_cmp == 0xFFFF {
                    out.push_str("        r0 = _mm512_min_epi32(a, b); r1 = _mm512_max_epi32(a, b);\n    }\n");
                } else {
                    let _ = writeln!(
                        out,
                        "        r0 = _mm512_mask_min_epi32(a, (__mmask16)0x{k_cmp:04x}u, a, b);\n\
                         \x20       r1 = _mm512_mask_max_epi32(b, (__mmask16)0x{k_cmp:04x}u, a, b);\n    }}"
                    );
                }
                loc = next_loc;
            }
            if (0..32).any(|w| loc[w] != w) {
                let _ = writeln!(
                    out,
                    "    {{ // Final canonical wire order: r0=[0..15], r1=[16..31]\n\
                     \x20       __m512i out0 = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);\n\
                     \x20       __m512i out1 = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);\n\
                     \x20       r0 = out0; r1 = out1;\n    }}",
                    join_usize(&loc[..16], ","), join_usize(&loc[16..], ",")
                );
            }
            out.push_str("}\n");
            Ok(out)
        }
        _ => emit_transposed_simd(SPEC, rec, fn_name),
    }
}

// ============================================================================
// Target 8: `neon` — ARM64 AArch64 NEON C++
// ============================================================================

fn emit_neon_single_reg_op(out: &mut String, op: &str, max_regs: usize) -> bool {
    if op == "id" {
        return true;
    }
    let b = op.as_bytes();
    if b.len() >= 6 && b[0] == b'r' && b[2] == b'_' && b[1].is_ascii_digit() {
        let idx = (b[1] - b'0') as usize;
        if idx < max_regs {
            match &op[3..] {
                "rev64" => { let _ = writeln!(out, "    r{idx} = vrev64q_s32(r{idx});"); return true; }
                "ext1" | "ext2" | "ext3" => {
                    let _ = writeln!(out, "    r{idx} = vextq_s32(r{idx}, r{idx}, {});", &op[6..]);
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

pub(super) fn emit_neon(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
    const SPEC: TransposedSpec = TransposedSpec {
        target: EmitTarget::Neon, lanes: 4, isa: "ARM64 NEON", hdr: "arm_neon.h",
        ty: "int32x4_t", min_fn: "vminq_s32", max_fn: "vmaxq_s32",
    };
    match &rec.kind {
        NetworkKind::Neon2x4Bus { steps } => {
            let cost = format!("ARM64 NEON 2x4 bus: {} steps, ZERO blends (vminq/vmaxq/vext/vrev64/vtrn/vzip/vuzp)", steps.len());
            let mut out = c_header(EmitTarget::Neon, rec, &cost);
            let _ = writeln!(out, "#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\nstatic inline void {fn_name}(int32x4_t& r0, int32x4_t& r1) {{");
            for (si, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    // Step {si}: op={}", st.op);
                if !emit_neon_single_reg_op(&mut out, &st.op, 2) {
                    match st.op.as_str() {
                        "trn32" | "zip32" | "uzp32" => {
                            let s = &st.op[..3];
                            let _ = writeln!(out, "    {{ int32x4_t t0 = v{s}1q_s32(r0, r1), t1 = v{s}2q_s32(r0, r1); r0 = t0; r1 = t1; }}");
                        }
                        "trn64" => out.push_str(
                            "    { int64x2_t a = vreinterpretq_s64_s32(r0), b = vreinterpretq_s64_s32(r1);\n\
                             \x20     r0 = vreinterpretq_s32_s64(vtrn1q_s64(a, b)); r1 = vreinterpretq_s32_s64(vtrn2q_s64(a, b)); }\n",
                        ),
                        "ext1" | "ext2" | "ext3" => {
                            let k = &st.op[3..];
                            let _ = writeln!(out, "    {{ int32x4_t t0 = vextq_s32(r0, r1, {k}), t1 = vextq_s32(r1, r0, {k}); r0 = t0; r1 = t1; }}");
                        }
                        other => return Err(format!("unsupported NEON 2x4 op '{other}'")),
                    }
                }
                if st.minmax {
                    out.push_str("    { int32x4_t lo = vminq_s32(r0, r1), hi = vmaxq_s32(r0, r1); r0 = lo; r1 = hi; }\n");
                }
            }
            out.push_str("}\n");
            Ok(out)
        }
        NetworkKind::Neon4x4Bus { steps } => {
            let cost = format!("ARM64 NEON 4x4 bus: {} steps, ZERO blends (col_sort4 + vextq_s32/vrev64q_s32)", steps.len());
            let mut out = c_header(EmitTarget::Neon, rec, &cost);
            let _ = writeln!(
                out,
                "#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\n\
                 static inline void {fn_name}(int32x4_t& r0, int32x4_t& r1, int32x4_t& r2, int32x4_t& r3) {{\n\
                 \x20   auto col_sort4 = [](int32x4_t& a, int32x4_t& b, int32x4_t& c, int32x4_t& d) {{\n\
                 \x20       auto cs = [](int32x4_t& x, int32x4_t& y) {{ int32x4_t l = vminq_s32(x, y), h = vmaxq_s32(x, y); x = l; y = h; }};\n\
                 \x20       cs(a, c); cs(b, d); cs(a, b); cs(c, d); cs(b, c);\n\x20   }};"
            );
            for (si, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    // Step {si}: op={}", st.op);
                if !emit_neon_single_reg_op(&mut out, &st.op, 4) {
                    match st.op.as_str() {
                        "shear_0123" => out.push_str("    r1 = vextq_s32(r1, r1, 1); r2 = vextq_s32(r2, r2, 2); r3 = vextq_s32(r3, r3, 3);\n"),
                        "r1_ext2_max_and_r2_ext2_min" => out.push_str("    r1 = vmaxq_s32(r1, vextq_s32(r1, r1, 2)); r2 = vminq_s32(r2, vextq_s32(r2, r2, 2));\n"),
                        "r1_rev64_max_and_r2_rev64_min" => out.push_str("    r1 = vmaxq_s32(r1, vrev64q_s32(r1)); r2 = vminq_s32(r2, vrev64q_s32(r2));\n"),
                        other => return Err(format!("unsupported NEON 4x4 op '{other}'")),
                    }
                }
                if st.col_sort4 {
                    out.push_str("    col_sort4(r0, r1, r2, r3);\n");
                }
            }
            out.push_str("}\n");
            Ok(out)
        }
        NetworkKind::Simd2Reg { lanes: 4, steps } => {
            let cost = format!("ARM64 NEON 2x4 Cayley bus: {} rounds", steps.len());
            let mut out = c_header(EmitTarget::Neon, rec, &cost);
            let _ = writeln!(out, "#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\nstatic inline void {fn_name}(int32x4_t& r0, int32x4_t& r1) {{");
            for (ri, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    {{ // Round {ri}");
                let p = &st.r1_perm;
                match p.as_slice() {
                    [0, 1, 2, 3] => out.push_str("        int32x4_t p1 = r1;\n"),
                    [1, 0, 3, 2] => out.push_str("        int32x4_t p1 = vrev64q_s32(r1);\n"),
                    [1, 2, 3, 0] => out.push_str("        int32x4_t p1 = vextq_s32(r1, r1, 1);\n"),
                    [2, 3, 0, 1] => out.push_str("        int32x4_t p1 = vextq_s32(r1, r1, 2);\n"),
                    [3, 0, 1, 2] => out.push_str("        int32x4_t p1 = vextq_s32(r1, r1, 3);\n"),
                    [3, 2, 1, 0] => out.push_str("        int32x4_t p1 = vextq_s32(vrev64q_s32(r1), vrev64q_s32(r1), 2);\n"),
                    _ => {
                        let _ = writeln!(
                            out,
                            "        int32_t tmp[4]; vst1q_s32(tmp, r1);\n\
                             \x20       int32_t perm[4] = {{tmp[{}], tmp[{}], tmp[{}], tmp[{}]}}; int32x4_t p1 = vld1q_s32(perm);",
                            p[0], p[1], p[2], p[3]
                        );
                    }
                }
                let dm = (st.dir_mask & 0xF) as u32;
                out.push_str("        int32x4_t lo = vminq_s32(r0, p1), hi = vmaxq_s32(r0, p1);\n");
                if dm == 0 {
                    out.push_str("        r0 = lo; r1 = hi;\n    }\n");
                } else {
                    let mb: Vec<&str> = (0..4).map(|i| if (dm & (1 << i)) != 0 { "0xFFFFFFFFu" } else { "0u" }).collect();
                    let _ = writeln!(
                        out,
                        "        const uint32_t mb[4] = {{{}}}; uint32x4_t sel = vld1q_u32(mb);\n\
                         \x20       r0 = vbslq_s32(sel, hi, lo); r1 = vbslq_s32(sel, lo, hi);\n    }}",
                        mb.join(", ")
                    );
                }
            }
            out.push_str("}\n");
            Ok(out)
        }
        _ => emit_transposed_simd(SPEC, rec, fn_name),
    }
}

// ============================================================================
// Target 9A & 9B: `scalar-cpp` & `scalar-rust` (AlphaDev-style + Half-CE Pruning)
// ============================================================================

pub(super) fn emit_scalar_cpp(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("int32_t");
    let (live_gates, stats) = rec.effective_liveness()?;
    let mut out = c_header(EmitTarget::ScalarCpp, rec, &format_liveness_cost("", &stats, "branchless min/max ops"));
    let _ = writeln!(
        out,
        "#pragma once\n#include <cstdint>\n\ntemplate <typename T = {val_ty}>\nstatic inline void {fn_name}(T* __restrict v) {{"
    );
    emit_half_ce_gates(
        &mut out,
        &live_gates,
        |o, a, b| { let _ = writeln!(o, "    {{ const T a = v[{a}], b = v[{b}]; v[{a}] = (a < b) ? a : b; v[{b}] = (a < b) ? b : a; }}"); },
        |o, a, b| { let _ = writeln!(o, "    v[{a}] = (v[{a}] < v[{b}]) ? v[{a}] : v[{b}]; // Half-CE min"); },
        |o, a, b| { let _ = writeln!(o, "    v[{b}] = (v[{a}] < v[{b}]) ? v[{b}] : v[{a}]; // Half-CE max"); },
    );
    out.push_str("}\n");
    Ok(out)
}

pub(super) fn emit_scalar_rust(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("i32");
    let (live_gates, stats) = rec.effective_liveness()?;
    let mut out = c_header(EmitTarget::ScalarRust, rec, &format_liveness_cost("", &stats, "branchless min/max ops"));
    let _ = writeln!(out, "#[inline(always)]\npub fn {fn_name}(v: &mut [{val_ty}; {}]) {{", rec.n);
    emit_half_ce_gates(
        &mut out,
        &live_gates,
        |o, a, b| {
            let _ = writeln!(
                o,
                "    let (a, b) = (v[{a}], v[{b}]);\n    v[{a}] = if a < b {{ a }} else {{ b }};\n    v[{b}] = if a < b {{ b }} else {{ a }};"
            );
        },
        |o, a, b| { let _ = writeln!(o, "    v[{a}] = if v[{a}] < v[{b}] {{ v[{a}] }} else {{ v[{b}] }}; // Half-CE min"); },
        |o, a, b| { let _ = writeln!(o, "    v[{b}] = if v[{a}] < v[{b}] {{ v[{b}] }} else {{ v[{a}] }}; // Half-CE max"); },
    );
    out.push_str("}\n");
    Ok(out)
}
