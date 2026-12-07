//! CPU SIMD and scalar codelet emitters: `avx2`, `avx512`, `neon`, `scalar-cpp`, and `scalar-rust`.

use std::fmt::Write as FmtWrite;

use super::parse::{NetworkKind, ParsedRecord};
use super::{c_header, Avx2Mode, CeLiveness, EmitOptions, EmitTarget};

// ============================================================================
// Target 6: `avx2` — Intel/AMD AVX2 256-bit SIMD C++
//   1. Zero-Blend Cayley Top-8 / Streaming Top-8 (`simd-2reg`, lanes=8)
//   2. Single-register 1x8 cross-lane-minimal (`simd-1reg`, lanes=8)
//   3. Transposed 8-lane vertical networks (zero shuffles, Half-CE pruned!)
// ============================================================================

/// Emit optimal AVX2 8-lane 32-bit permutation instruction sequence for `perm[0..8]`.
fn emit_avx2_perm8(out: &mut String, dst: &str, src: &str, perm: &[usize], comment: &str) {
    debug_assert_eq!(perm.len(), 8);
    // 1. Identity
    if (0..8).all(|i| perm[i] == i) {
        let _ = writeln!(
            out,
            "    __m256i {dst} = {src}; // identity (0 shuffles){comment}"
        );
        return;
    }
    // 2. Uniform intra-128b `vpshufd` (1 cycle!)
    if (0..4).all(|i| perm[i] < 4 && perm[i + 4] == perm[i] + 4) {
        let imm8 =
            (perm[0] & 3) | ((perm[1] & 3) << 2) | ((perm[2] & 3) << 4) | ((perm[3] & 3) << 6);
        let _ = writeln!(
            out,
            "    __m256i {dst} = _mm256_shuffle_epi32({src}, 0x{imm8:02x}); // 1-cyc vpshufd{comment}"
        );
        return;
    }
    // 3. Exact 128-bit lane swap `[4,5,6,7,0,1,2,3]` -> `_mm256_permute2x128_si256`
    if perm == [4, 5, 6, 7, 0, 1, 2, 3] {
        let _ = writeln!(
            out,
            "    __m256i {dst} = _mm256_permute2x128_si256({src}, {src}, 0x01); // cross-128b swap{comment}"
        );
        return;
    }
    // 4. Non-uniform intra-128b (each half stays inside its own 128b lane) -> 1-cycle `vpshufb`!
    if (0..4).all(|i| perm[i] < 4) && (4..8).all(|i| perm[i] >= 4 && perm[i] < 8) {
        let mut bytes = Vec::with_capacity(32);
        for &lane_idx in &perm[0..4] {
            let base = (lane_idx * 4) as i32;
            for b in 0..4 {
                bytes.push(base + b);
            }
        }
        for &lane_idx in &perm[4..8] {
            let base = ((lane_idx - 4) * 4) as i32;
            for b in 0..4 {
                bytes.push(base + b);
            }
        }
        let byte_str: Vec<String> = bytes.iter().map(i32::to_string).collect();
        let _ = writeln!(
            out,
            "    __m256i {dst} = _mm256_shuffle_epi8({src}, _mm256_setr_epi8({})); // 1-cyc intra-128b vpshufb{comment}",
            byte_str.join(",")
        );
        return;
    }
    // 5. General cross-lane 8x32 `vpermd`
    let idx_str: Vec<String> = perm.iter().map(usize::to_string).collect();
    let _ = writeln!(
        out,
        "    __m256i {dst} = _mm256_permutevar8x32_epi32({src}, _mm256_setr_epi32({})); // vpermd{comment}",
        idx_str.join(", ")
    );
}

pub(super) fn emit_avx2(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let mut out = String::new();

    // Mode A: Zero-Blend Cayley Top-8 / Streaming Top-8 (`Simd2Reg`, lanes = 8)
    if opts.avx2_mode != Avx2Mode::Transposed8 {
        if let NetworkKind::Simd2Reg { lanes: 8, steps } = &rec.kind {
            let n_shfl = steps
                .iter()
                .filter(|s| !(0..8).all(|i| s.r1_perm[i] == i))
                .count();
            let n_blends = steps.iter().filter(|s| (s.dir_mask & 0xFF) != 0).count();
            let cost = format!(
                "2x8 AVX2 Cayley bus: {} rounds, {n_shfl} shuffles, {n_blends} blends",
                steps.len()
            );
            out.push_str(&c_header(EmitTarget::Avx2, rec, &cost));
            out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
            let _ = writeln!(
                out,
                "static inline void {fn_name}(__m256i& r0, __m256i& r1) {{"
            );
            for (ri, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    {{ // Round {ri}");
                emit_avx2_perm8(&mut out, "p1", "r1", &st.r1_perm, "");
                out.push_str(
                    "        __m256i lo = _mm256_min_epi32(r0, p1);\n\
                     \x20       __m256i hi = _mm256_max_epi32(r0, p1);\n",
                );
                let dm = (st.dir_mask & 0xFF) as u32;
                if dm == 0 {
                    out.push_str("        r0 = lo; r1 = hi; // ZERO BLENDS!\n");
                } else {
                    let _ = writeln!(
                        out,
                        "        r0 = _mm256_blend_epi32(lo, hi, 0x{dm:02x});\n\
                         \x20       r1 = _mm256_blend_epi32(hi, lo, 0x{dm:02x});"
                    );
                }
                out.push_str("    }\n");
            }
            out.push_str("}\n\n");
            // Streaming Top-8 convenience wrapper (r1 holds Top-8 largest; r0 holds Bottom-8 smallest)
            let _ = writeln!(
                out,
                "// Streaming Top-8 update: merges incoming 8-lane chunk into running top-8 register `top8`\n\
                 static inline __m256i {fn_name}_stream_top8(__m256i top8, __m256i incoming8) {{\n\
                 \x20   __m256i lo = incoming8, hi = top8;\n\
                 \x20   {fn_name}(lo, hi);\n\
                 \x20   return hi;\n\
                 }}\n"
            );
            return Ok(out);
        }

        // Mode B: Single-register 1x8 cross-lane-minimal (`Simd1Reg`, lanes = 8)
        if let NetworkKind::Simd1Reg { lanes: 8, layers } = &rec.kind {
            let cost = format!("1x8 AVX2 single-register: D = {} layers", layers.len());
            out.push_str(&c_header(EmitTarget::Avx2, rec, &cost));
            out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
            let _ = writeln!(out, "static inline __m256i {fn_name}(__m256i v) {{");
            for (li, ly) in layers.iter().enumerate() {
                let _ = writeln!(out, "    {{ // Layer {li} ({})", ly.kind);
                emit_avx2_perm8(&mut out, "p", "v", &ly.perm, "");
                let _ = writeln!(
                    out,
                    "        __m256i lo = _mm256_min_epi32(v, p);\n\
                     \x20       __m256i hi = _mm256_max_epi32(v, p);\n\
                     \x20       v = _mm256_blend_epi32(lo, hi, 0x{:02x});\n\
                     \x20   }}",
                    ly.blend_max_mask & 0xFF
                );
            }
            out.push_str("    return v;\n}\n");
            return Ok(out);
        }
    }

    // Mode C: Transposed 8-lane vertical AVX2 network (ZERO shuffles — Sort, Median, Sliding Window, PQC sntrup761!)
    let (live_gates, stats) = rec.effective_liveness();
    let cost = format!(
        "8-way transposed vertical AVX2 (ZERO shuffles!): F = {}, H = {} (2F+H = {} vpminsd/vpmaxsd, dead pruned = {}), D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.ops_2f_plus_h(),
        stats.dead_pruned_ces,
        stats.live_depth
    );
    out.push_str(&c_header(EmitTarget::Avx2, rec, &cost));
    out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
    let _ = writeln!(
        out,
        "// Processes 8 independent {}-element arrays in lockstep with ZERO cross-lane shuffles.\n\
         static inline void {fn_name}(__m256i v[{}]) {{",
        rec.n, rec.n
    );
    for g in &live_gates {
        let a = g.ce.lo;
        let b = g.ce.hi;
        match g.kind {
            CeLiveness::Full => {
                let _ = writeln!(
                    out,
                    "    {{ __m256i lo = _mm256_min_epi32(v[{a}], v[{b}]); \
                     __m256i hi = _mm256_max_epi32(v[{a}], v[{b}]); v[{a}] = lo; v[{b}] = hi; }}"
                );
            }
            CeLiveness::MinOnly => {
                let _ = writeln!(
                    out,
                    "    v[{a}] = _mm256_min_epi32(v[{a}], v[{b}]); // Half-CE min"
                );
            }
            CeLiveness::MaxOnly => {
                let _ = writeln!(
                    out,
                    "    v[{b}] = _mm256_max_epi32(v[{a}], v[{b}]); // Half-CE max"
                );
            }
            CeLiveness::Dead => {}
        }
    }
    out.push_str("}\n");
    Ok(out)
}

// ============================================================================
// Target 7: `avx512` — AVX-512 512-bit SIMD C++
//   1. Zero-Blend Cayley Top-16 (`simd-2reg`, lanes=16)
//   2. Zero-Blend Masked Half-CE `1x16` (`avx512-1reg-masked`)
//   3. Zero-Blend `vpermt2d` `2x16` (`avx512-2x16-vpermt2d`)
//   4. Transposed 16-lane vertical fallback (Half-CE pruned)
// ============================================================================

fn emit_avx512_perm16(out: &mut String, dst: &str, src: &str, perm: &[usize]) {
    debug_assert_eq!(perm.len(), 16);
    if (0..16).all(|i| perm[i] == i) {
        let _ = writeln!(
            out,
            "        __m512i {dst} = {src}; // identity (0 shuffles)"
        );
        return;
    }
    // Uniform intra-128b `vpshufd`
    if (0..4).all(|q| (0..4).all(|i| perm[4 * q + i] == 4 * q + perm[i]))
        && (0..4).all(|i| perm[i] < 4)
    {
        let imm8 =
            (perm[0] & 3) | ((perm[1] & 3) << 2) | ((perm[2] & 3) << 4) | ((perm[3] & 3) << 6);
        let _ = writeln!(
            out,
            "        __m512i {dst} = _mm512_shuffle_epi32({src}, (_MM_PERM_ENUM)0x{imm8:02x}); // 1-cyc vpshufd"
        );
        return;
    }
    // Pure 128-bit lane permutation -> `_mm512_shuffle_i32x4`
    let is_q128 = (0..4).all(|q| {
        let base = perm[4 * q];
        base % 4 == 0 && (0..4).all(|i| perm[4 * q + i] == base + i)
    });
    if is_q128 {
        let q0 = perm[0] / 4;
        let q1 = perm[4] / 4;
        let q2 = perm[8] / 4;
        let q3 = perm[12] / 4;
        let imm8 = q0 | (q1 << 2) | (q2 << 4) | (q3 << 6);
        let _ = writeln!(
            out,
            "        __m512i {dst} = _mm512_shuffle_i32x4({src}, {src}, 0x{imm8:02x}); // vshufi32x4"
        );
        return;
    }
    let idx_str: Vec<String> = perm.iter().map(usize::to_string).collect();
    let _ = writeln!(
        out,
        "        __m512i {dst} = _mm512_permutexvar_epi32(_mm512_setr_epi32({}), {src}); // vpermd",
        idx_str.join(",")
    );
}

pub(super) fn emit_avx512(
    rec: &ParsedRecord,
    fn_name: &str,
    _opts: &EmitOptions,
) -> Result<String, String> {
    let mut out = String::new();

    match &rec.kind {
        NetworkKind::Simd2Reg { lanes: 16, steps } => {
            let n_shfl = steps
                .iter()
                .filter(|s| !(0..16).all(|i| s.r1_perm[i] == i))
                .count();
            let cost = format!(
                "2x16 AVX-512 Cayley Top-16: {} rounds, {n_shfl} shuffles, ZERO blends",
                steps.len()
            );
            out.push_str(&c_header(EmitTarget::Avx512, rec, &cost));
            out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
            let _ = writeln!(
                out,
                "static inline void {fn_name}(__m512i& r0, __m512i& r1) {{"
            );
            for (ri, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    {{ // Round {ri}");
                emit_avx512_perm16(&mut out, "p1", "r1", &st.r1_perm);
                out.push_str(
                    "        __m512i lo = _mm512_min_epi32(r0, p1);\n\
                     \x20       __m512i hi = _mm512_max_epi32(r0, p1);\n",
                );
                let dm = (st.dir_mask & 0xFFFF) as u32;
                if dm == 0 {
                    out.push_str("        r0 = lo; r1 = hi; // ZERO BLENDS!\n");
                } else {
                    let _ = writeln!(
                        out,
                        "        r0 = _mm512_mask_mov_epi32(lo, (__mmask16)0x{dm:04x}u, hi);\n\
                         \x20       r1 = _mm512_mask_mov_epi32(hi, (__mmask16)0x{dm:04x}u, lo);"
                    );
                }
                out.push_str("    }\n");
            }
            out.push_str("}\n");
            return Ok(out);
        }

        NetworkKind::Simd1Reg { lanes: 16, layers } => {
            let cost = format!(
                "1x16 AVX-512 masked Half-CE: D = {} layers, ZERO blends (_mm512_mask_min/max_epi32)",
                layers.len()
            );
            out.push_str(&c_header(EmitTarget::Avx512, rec, &cost));
            out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
            let _ = writeln!(out, "static inline __m512i {fn_name}(__m512i v) {{");
            for (li, ly) in layers.iter().enumerate() {
                let k_min = ly.k_min.unwrap_or_else(|| {
                    let mut m = 0u32;
                    for ce in &ly.ces {
                        m |= 1u32 << ce.lo;
                    }
                    m
                });
                let k_max = ly.k_max.unwrap_or_else(|| {
                    let mut m = 0u32;
                    for ce in &ly.ces {
                        m |= 1u32 << ce.hi;
                    }
                    m
                });
                let _ = writeln!(
                    out,
                    "    {{ // Layer {li} ({}, k_min=0x{k_min:04x}, k_max=0x{k_max:04x})",
                    ly.kind
                );
                emit_avx512_perm16(&mut out, "p", "v", &ly.perm);
                if k_min != 0 && k_max != 0 {
                    let _ = writeln!(
                        out,
                        "        __m512i t = _mm512_mask_min_epi32(v, (__mmask16)0x{k_min:04x}u, v, p);\n\
                         \x20       v = _mm512_mask_max_epi32(t, (__mmask16)0x{k_max:04x}u, v, p);"
                    );
                } else if k_min != 0 {
                    let _ = writeln!(
                        out,
                        "        v = _mm512_mask_min_epi32(v, (__mmask16)0x{k_min:04x}u, v, p); // masked Half-CE min"
                    );
                } else if k_max != 0 {
                    let _ = writeln!(
                        out,
                        "        v = _mm512_mask_max_epi32(v, (__mmask16)0x{k_max:04x}u, v, p); // masked Half-CE max"
                    );
                }
                out.push_str("    }\n");
            }
            out.push_str("    return v;\n}\n");
            return Ok(out);
        }

        NetworkKind::Avx512Vpermt2d { lanes: 16, layers } => {
            // Exact wire-location tracker across `vpermt2d` (`_mm512_permutex2var_epi32`) rounds:
            // Each round gathers `lo` wires into `a` and `hi` wires into `b` via 2x `vpermt2d`,
            // applies vertical `vpminsd`/`vpmaxsd` (ZERO blends!), and tracks exact wire locations
            // so the next round gathers directly without redundant scatter-back!
            let cost = format!(
                "2x16 AVX-512 vpermt2d chain: D = {} layers, ZERO blends (_mm512_permutex2var_epi32)",
                layers.len()
            );
            out.push_str(&c_header(EmitTarget::Avx512, rec, &cost));
            out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
            let _ = writeln!(
                out,
                "static inline void {fn_name}(__m512i& r0, __m512i& r1) {{"
            );

            // `loc[w]` in 0..32: 0..16 => lane in r0, 16..32 => lane in r1.
            let mut loc: [usize; 32] = core::array::from_fn(|i| i);

            for (li, ly) in layers.iter().enumerate() {
                let mut used = [false; 32];
                for ce in &ly.ces {
                    used[ce.lo] = true;
                    used[ce.hi] = true;
                }
                let passthrough: Vec<usize> = (0..32).filter(|&w| !used[w]).collect();
                let mut idx_a = [0usize; 16];
                let mut idx_b = [0usize; 16];
                let mut next_loc = [0usize; 32];

                let mut slot = 0usize;
                for ce in &ly.ces {
                    idx_a[slot] = loc[ce.lo];
                    idx_b[slot] = loc[ce.hi];
                    next_loc[ce.lo] = slot; // min ends up in r0[slot]
                    next_loc[ce.hi] = 16 + slot; // max ends up in r1[slot]
                    slot += 1;
                }
                // Fill remaining slots with passthrough pairs (note: min(x,x)==x, max(y,y)==y,
                // wait — to preserve 2 distinct passthrough wires (p, q) in lane `slot`,
                // we only put same wire in both if 1 left, or use masked min/max!).
                let mut k_cmp: u16 = 0;
                for s in 0..slot {
                    k_cmp |= 1u16 << s;
                }
                let mut pt_iter = passthrough.into_iter();
                while slot < 16 {
                    if let Some(w0) = pt_iter.next() {
                        idx_a[slot] = loc[w0];
                        next_loc[w0] = slot;
                    }
                    if let Some(w1) = pt_iter.next() {
                        idx_b[slot] = loc[w1];
                        next_loc[w1] = 16 + slot;
                    } else {
                        idx_b[slot] = idx_a[slot];
                    }
                    slot += 1;
                }

                let a_str: Vec<String> = idx_a.iter().map(usize::to_string).collect();
                let b_str: Vec<String> = idx_b.iter().map(usize::to_string).collect();
                let _ = writeln!(
                    out,
                    "    {{ // Layer {li} ({}, {} CEs, active_mask=0x{k_cmp:04x})\n\
                     \x20       __m512i a = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);\n\
                     \x20       __m512i b = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);",
                    ly.kind,
                    ly.ces.len(),
                    a_str.join(","),
                    b_str.join(",")
                );
                if k_cmp == 0xFFFF {
                    out.push_str(
                        "        r0 = _mm512_min_epi32(a, b);\n\
                         \x20       r1 = _mm512_max_epi32(a, b);\n\
                         \x20   }\n",
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "        r0 = _mm512_mask_min_epi32(a, (__mmask16)0x{k_cmp:04x}u, a, b);\n\
                         \x20       r1 = _mm512_mask_max_epi32(b, (__mmask16)0x{k_cmp:04x}u, a, b);\n\
                         \x20   }}"
                    );
                }
                loc = next_loc;
            }

            // Final canonicalization back to wires 0..15 in r0, 16..31 in r1 (if needed)
            if (0..32).any(|w| loc[w] != w) {
                let s0: Vec<String> = (0..16).map(|w| loc[w].to_string()).collect();
                let s1: Vec<String> = (16..32).map(|w| loc[w].to_string()).collect();
                let _ = writeln!(
                    out,
                    "    {{ // Final canonical wire order: r0=[0..15], r1=[16..31]\n\
                     \x20       __m512i out0 = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);\n\
                     \x20       __m512i out1 = _mm512_permutex2var_epi32(r0, _mm512_setr_epi32({}), r1);\n\
                     \x20       r0 = out0; r1 = out1;\n\
                     \x20   }}",
                    s0.join(","),
                    s1.join(",")
                );
            }
            out.push_str("}\n");
            return Ok(out);
        }
        _ => {}
    }

    // Transposed 16-lane vertical AVX-512 fallback with Half-CE pruning
    let (live_gates, stats) = rec.effective_liveness();
    let cost = format!(
        "16-way transposed vertical AVX-512 (ZERO shuffles!): F = {}, H = {} (2F+H = {}, dead pruned = {}), D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.ops_2f_plus_h(),
        stats.dead_pruned_ces,
        stats.live_depth
    );
    out.push_str(&c_header(EmitTarget::Avx512, rec, &cost));
    out.push_str("#pragma once\n#include <immintrin.h>\n#include <cstdint>\n\n");
    let _ = writeln!(out, "static inline void {fn_name}(__m512i v[{}]) {{", rec.n);
    for g in &live_gates {
        let a = g.ce.lo;
        let b = g.ce.hi;
        match g.kind {
            CeLiveness::Full => {
                let _ = writeln!(
                    out,
                    "    {{ __m512i lo = _mm512_min_epi32(v[{a}], v[{b}]); \
                     __m512i hi = _mm512_max_epi32(v[{a}], v[{b}]); v[{a}] = lo; v[{b}] = hi; }}"
                );
            }
            CeLiveness::MinOnly => {
                let _ = writeln!(
                    out,
                    "    v[{a}] = _mm512_min_epi32(v[{a}], v[{b}]); // Half-CE min"
                );
            }
            CeLiveness::MaxOnly => {
                let _ = writeln!(
                    out,
                    "    v[{b}] = _mm512_max_epi32(v[{a}], v[{b}]); // Half-CE max"
                );
            }
            CeLiveness::Dead => {}
        }
    }
    out.push_str("}\n");
    Ok(out)
}

// ============================================================================
// Target 8: `neon` — ARM64 AArch64 NEON C++
// ============================================================================

pub(super) fn emit_neon(
    rec: &ParsedRecord,
    fn_name: &str,
    _opts: &EmitOptions,
) -> Result<String, String> {
    let mut out = String::new();

    match &rec.kind {
        NetworkKind::Neon2x4Bus { steps } => {
            let cost = format!(
                "ARM64 NEON 2x4 bus: {} steps, ZERO blends (vminq_s32/vmaxq_s32/vextq_s32/vrev64q_s32/vtrn/vzip/vuzp)",
                steps.len()
            );
            out.push_str(&c_header(EmitTarget::Neon, rec, &cost));
            out.push_str("#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\n");
            let _ = writeln!(
                out,
                "static inline void {fn_name}(int32x4_t& r0, int32x4_t& r1) {{"
            );
            for (si, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    // Step {si}: op={}", st.op);
                match st.op.as_str() {
                    "id" => {}
                    "r0_rev64" => out.push_str("    r0 = vrev64q_s32(r0);\n"),
                    "r1_rev64" => out.push_str("    r1 = vrev64q_s32(r1);\n"),
                    "r0_ext1" => out.push_str("    r0 = vextq_s32(r0, r0, 1);\n"),
                    "r0_ext2" => out.push_str("    r0 = vextq_s32(r0, r0, 2);\n"),
                    "r0_ext3" => out.push_str("    r0 = vextq_s32(r0, r0, 3);\n"),
                    "r1_ext1" => out.push_str("    r1 = vextq_s32(r1, r1, 1);\n"),
                    "r1_ext2" => out.push_str("    r1 = vextq_s32(r1, r1, 2);\n"),
                    "r1_ext3" => out.push_str("    r1 = vextq_s32(r1, r1, 3);\n"),
                    "trn32" => out.push_str(
                        "    { int32x4_t t0 = vtrn1q_s32(r0, r1); int32x4_t t1 = vtrn2q_s32(r0, r1); r0 = t0; r1 = t1; }\n",
                    ),
                    "zip32" => out.push_str(
                        "    { int32x4_t t0 = vzip1q_s32(r0, r1); int32x4_t t1 = vzip2q_s32(r0, r1); r0 = t0; r1 = t1; }\n",
                    ),
                    "uzp32" => out.push_str(
                        "    { int32x4_t t0 = vuzp1q_s32(r0, r1); int32x4_t t1 = vuzp2q_s32(r0, r1); r0 = t0; r1 = t1; }\n",
                    ),
                    "trn64" => out.push_str(
                        "    { int64x2_t a = vreinterpretq_s64_s32(r0), b = vreinterpretq_s64_s32(r1);\n\
                         \x20     r0 = vreinterpretq_s32_s64(vtrn1q_s64(a, b)); r1 = vreinterpretq_s32_s64(vtrn2q_s64(a, b)); }\n",
                    ),
                    "ext1" => out.push_str(
                        "    { int32x4_t t0 = vextq_s32(r0, r1, 1); int32x4_t t1 = vextq_s32(r1, r0, 1); r0 = t0; r1 = t1; }\n",
                    ),
                    "ext2" => out.push_str(
                        "    { int32x4_t t0 = vextq_s32(r0, r1, 2); int32x4_t t1 = vextq_s32(r1, r0, 2); r0 = t0; r1 = t1; }\n",
                    ),
                    "ext3" => out.push_str(
                        "    { int32x4_t t0 = vextq_s32(r0, r1, 3); int32x4_t t1 = vextq_s32(r1, r0, 3); r0 = t0; r1 = t1; }\n",
                    ),
                    other => {
                        return Err(format!("unsupported NEON 2x4 op '{other}'"));
                    }
                }
                if st.minmax {
                    out.push_str(
                        "    { int32x4_t lo = vminq_s32(r0, r1); int32x4_t hi = vmaxq_s32(r0, r1); r0 = lo; r1 = hi; }\n",
                    );
                }
            }
            out.push_str("}\n");
            return Ok(out);
        }

        NetworkKind::Neon4x4Bus { steps } => {
            let cost = format!(
                "ARM64 NEON 4x4 bus: {} steps, ZERO blends (col_sort4 + vextq_s32/vrev64q_s32)",
                steps.len()
            );
            out.push_str(&c_header(EmitTarget::Neon, rec, &cost));
            out.push_str("#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\n");
            let _ = writeln!(
                out,
                "static inline void {fn_name}(int32x4_t& r0, int32x4_t& r1, int32x4_t& r2, int32x4_t& r3) {{\n\
                 \x20   auto col_sort4 = [](int32x4_t& a, int32x4_t& b, int32x4_t& c, int32x4_t& d) {{\n\
                 \x20       int32x4_t l0 = vminq_s32(a, c), h0 = vmaxq_s32(a, c); a = l0; c = h0;\n\
                 \x20       int32x4_t l1 = vminq_s32(b, d), h1 = vmaxq_s32(b, d); b = l1; d = h1;\n\
                 \x20       int32x4_t l2 = vminq_s32(a, b), h2 = vmaxq_s32(a, b); a = l2; b = h2;\n\
                 \x20       int32x4_t l3 = vminq_s32(c, d), h3 = vmaxq_s32(c, d); c = l3; d = h3;\n\
                 \x20       int32x4_t l4 = vminq_s32(b, c), h4 = vmaxq_s32(b, c); b = l4; c = h4;\n\
                 \x20   }};"
            );
            for (si, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    // Step {si}: op={}", st.op);
                match st.op.as_str() {
                    "id" => {}
                    "r0_rev64" => out.push_str("    r0 = vrev64q_s32(r0);\n"),
                    "r1_rev64" => out.push_str("    r1 = vrev64q_s32(r1);\n"),
                    "r2_rev64" => out.push_str("    r2 = vrev64q_s32(r2);\n"),
                    "r3_rev64" => out.push_str("    r3 = vrev64q_s32(r3);\n"),
                    "r0_ext1" => out.push_str("    r0 = vextq_s32(r0, r0, 1);\n"),
                    "r0_ext2" => out.push_str("    r0 = vextq_s32(r0, r0, 2);\n"),
                    "r0_ext3" => out.push_str("    r0 = vextq_s32(r0, r0, 3);\n"),
                    "r1_ext1" => out.push_str("    r1 = vextq_s32(r1, r1, 1);\n"),
                    "r1_ext2" => out.push_str("    r1 = vextq_s32(r1, r1, 2);\n"),
                    "r1_ext3" => out.push_str("    r1 = vextq_s32(r1, r1, 3);\n"),
                    "r2_ext1" => out.push_str("    r2 = vextq_s32(r2, r2, 1);\n"),
                    "r2_ext2" => out.push_str("    r2 = vextq_s32(r2, r2, 2);\n"),
                    "r2_ext3" => out.push_str("    r2 = vextq_s32(r2, r2, 3);\n"),
                    "r3_ext1" => out.push_str("    r3 = vextq_s32(r3, r3, 1);\n"),
                    "r3_ext2" => out.push_str("    r3 = vextq_s32(r3, r3, 2);\n"),
                    "r3_ext3" => out.push_str("    r3 = vextq_s32(r3, r3, 3);\n"),
                    "shear_0123" => out.push_str(
                        "    r1 = vextq_s32(r1, r1, 1);\n\
                         \x20   r2 = vextq_s32(r2, r2, 2);\n\
                         \x20   r3 = vextq_s32(r3, r3, 3);\n",
                    ),
                    "r1_ext2_max_and_r2_ext2_min" => out.push_str(
                        "    r1 = vmaxq_s32(r1, vextq_s32(r1, r1, 2));\n\
                         \x20   r2 = vminq_s32(r2, vextq_s32(r2, r2, 2));\n",
                    ),
                    "r1_rev64_max_and_r2_rev64_min" => out.push_str(
                        "    r1 = vmaxq_s32(r1, vrev64q_s32(r1));\n\
                         \x20   r2 = vminq_s32(r2, vrev64q_s32(r2));\n",
                    ),
                    other => {
                        return Err(format!("unsupported NEON 4x4 op '{other}'"));
                    }
                }
                if st.col_sort4 {
                    out.push_str("    col_sort4(r0, r1, r2, r3);\n");
                }
            }
            out.push_str("}\n");
            return Ok(out);
        }

        NetworkKind::Simd2Reg { lanes: 4, steps } => {
            let cost = format!("ARM64 NEON 2x4 Cayley bus: {} rounds", steps.len());
            out.push_str(&c_header(EmitTarget::Neon, rec, &cost));
            out.push_str("#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\n");
            let _ = writeln!(
                out,
                "static inline void {fn_name}(int32x4_t& r0, int32x4_t& r1) {{"
            );
            for (ri, st) in steps.iter().enumerate() {
                let _ = writeln!(out, "    {{ // Round {ri}");
                let p = &st.r1_perm;
                match p.as_slice() {
                    [0, 1, 2, 3] => out.push_str("        int32x4_t p1 = r1;\n"),
                    [1, 0, 3, 2] => out.push_str("        int32x4_t p1 = vrev64q_s32(r1);\n"),
                    [1, 2, 3, 0] => out.push_str("        int32x4_t p1 = vextq_s32(r1, r1, 1);\n"),
                    [2, 3, 0, 1] => out.push_str("        int32x4_t p1 = vextq_s32(r1, r1, 2);\n"),
                    [3, 0, 1, 2] => out.push_str("        int32x4_t p1 = vextq_s32(r1, r1, 3);\n"),
                    [3, 2, 1, 0] => out.push_str(
                        "        int32x4_t p1 = vextq_s32(vrev64q_s32(r1), vrev64q_s32(r1), 2);\n",
                    ),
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
                if dm == 0 {
                    out.push_str(
                        "        int32x4_t lo = vminq_s32(r0, p1); int32x4_t hi = vmaxq_s32(r0, p1);\n\
                         \x20       r0 = lo; r1 = hi;\n",
                    );
                } else {
                    let m0 = if (dm & 1) != 0 { "0xFFFFFFFFu" } else { "0u" };
                    let m1 = if (dm & 2) != 0 { "0xFFFFFFFFu" } else { "0u" };
                    let m2 = if (dm & 4) != 0 { "0xFFFFFFFFu" } else { "0u" };
                    let m3 = if (dm & 8) != 0 { "0xFFFFFFFFu" } else { "0u" };
                    let _ = writeln!(
                        out,
                        "        int32x4_t lo = vminq_s32(r0, p1); int32x4_t hi = vmaxq_s32(r0, p1);\n\
                         \x20       const uint32_t mb[4] = {{{m0}, {m1}, {m2}, {m3}}};\n\
                         \x20       uint32x4_t sel = vld1q_u32(mb);\n\
                         \x20       r0 = vbslq_s32(sel, hi, lo); r1 = vbslq_s32(sel, lo, hi);"
                    );
                }
                out.push_str("    }\n");
            }
            out.push_str("}\n");
            return Ok(out);
        }
        _ => {}
    }

    // Transposed 4-lane vertical ARM64 NEON fallback with Half-CE pruning
    let (live_gates, stats) = rec.effective_liveness();
    let cost = format!(
        "4-way transposed vertical ARM64 NEON (ZERO shuffles!): F = {}, H = {} (2F+H = {}, dead pruned = {}), D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.ops_2f_plus_h(),
        stats.dead_pruned_ces,
        stats.live_depth
    );
    out.push_str(&c_header(EmitTarget::Neon, rec, &cost));
    out.push_str("#pragma once\n#include <arm_neon.h>\n#include <cstdint>\n\n");
    let _ = writeln!(
        out,
        "static inline void {fn_name}(int32x4_t v[{}]) {{",
        rec.n
    );
    for g in &live_gates {
        let a = g.ce.lo;
        let b = g.ce.hi;
        match g.kind {
            CeLiveness::Full => {
                let _ = writeln!(
                    out,
                    "    {{ int32x4_t lo = vminq_s32(v[{a}], v[{b}]); \
                     int32x4_t hi = vmaxq_s32(v[{a}], v[{b}]); v[{a}] = lo; v[{b}] = hi; }}"
                );
            }
            CeLiveness::MinOnly => {
                let _ = writeln!(
                    out,
                    "    v[{a}] = vminq_s32(v[{a}], v[{b}]); // Half-CE min"
                );
            }
            CeLiveness::MaxOnly => {
                let _ = writeln!(
                    out,
                    "    v[{b}] = vmaxq_s32(v[{a}], v[{b}]); // Half-CE max"
                );
            }
            CeLiveness::Dead => {}
        }
    }
    out.push_str("}\n");
    Ok(out)
}

// ============================================================================
// Target 9A & 9B: `scalar-cpp` & `scalar-rust` (AlphaDev-style + Half-CE Pruning)
// ============================================================================

pub(super) fn emit_scalar_cpp(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("int32_t");
    let (live_gates, stats) = rec.effective_liveness();
    let cost = format!(
        "F = {}, H = {} (H_min={}, H_max={}), dead pruned = {}, 2F+H = {} branchless min/max ops, D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.half_min_ces,
        stats.half_max_ces,
        stats.dead_pruned_ces,
        stats.ops_2f_plus_h(),
        stats.live_depth
    );
    let mut out = c_header(EmitTarget::ScalarCpp, rec, &cost);
    out.push_str("#pragma once\n#include <cstdint>\n\n");
    let _ = writeln!(
        out,
        "template <typename T = {val_ty}>\n\
         static inline void {fn_name}(T* __restrict v) {{"
    );
    for g in &live_gates {
        let a = g.ce.lo;
        let b = g.ce.hi;
        match g.kind {
            CeLiveness::Full => {
                let _ = writeln!(
                    out,
                    "    {{ const T a = v[{a}], b = v[{b}]; v[{a}] = (a < b) ? a : b; v[{b}] = (a < b) ? b : a; }}"
                );
            }
            CeLiveness::MinOnly => {
                let _ = writeln!(
                    out,
                    "    v[{a}] = (v[{a}] < v[{b}]) ? v[{a}] : v[{b}]; // Half-CE min"
                );
            }
            CeLiveness::MaxOnly => {
                let _ = writeln!(
                    out,
                    "    v[{b}] = (v[{a}] < v[{b}]) ? v[{b}] : v[{a}]; // Half-CE max"
                );
            }
            CeLiveness::Dead => {}
        }
    }
    out.push_str("}\n");
    Ok(out)
}

pub(super) fn emit_scalar_rust(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("i32");
    let (live_gates, stats) = rec.effective_liveness();
    let cost = format!(
        "F = {}, H = {} (H_min={}, H_max={}), dead pruned = {}, 2F+H = {} branchless min/max ops, D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.half_min_ces,
        stats.half_max_ces,
        stats.dead_pruned_ces,
        stats.ops_2f_plus_h(),
        stats.live_depth
    );
    let mut out = c_header(EmitTarget::ScalarRust, rec, &cost);
    let _ = writeln!(
        out,
        "#[inline(always)]\n\
         pub fn {fn_name}(v: &mut [{val_ty}; {}]) {{",
        rec.n
    );
    for g in &live_gates {
        let a = g.ce.lo;
        let b = g.ce.hi;
        match g.kind {
            CeLiveness::Full => {
                let _ = writeln!(
                    out,
                    "    let (a, b) = (v[{a}], v[{b}]);\n\
                     \x20   v[{a}] = if a < b {{ a }} else {{ b }};\n\
                     \x20   v[{b}] = if a < b {{ b }} else {{ a }};"
                );
            }
            CeLiveness::MinOnly => {
                let _ = writeln!(
                    out,
                    "    v[{a}] = if v[{a}] < v[{b}] {{ v[{a}] }} else {{ v[{b}] }}; // Half-CE min"
                );
            }
            CeLiveness::MaxOnly => {
                let _ = writeln!(
                    out,
                    "    v[{b}] = if v[{a}] < v[{b}] {{ v[{b}] }} else {{ v[{a}] }}; // Half-CE max"
                );
            }
            CeLiveness::Dead => {}
        }
    }
    out.push_str("}\n");
    Ok(out)
}
