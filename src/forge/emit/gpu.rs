//! GPU codelet emitters: `cuda-xor`, `cuda-dpx`, `triton`, `metal`, and `hip-wave64`.

use std::fmt::Write as FmtWrite;

use super::parse::{
    analyze_dpx_liveness, fuse_classical_to_dpx, DpxOp, NetworkKind, ParsedRecord, XorLayer,
};
use super::{c_header, py_header, CeLiveness, DirCe, DpxDataType, EmitOptions, EmitTarget};

/// Detect whether classical layers can be represented as Pure-XOR butterfly layers.
fn try_extract_xor_layers(n: usize, layers: &[Vec<DirCe>]) -> Option<Vec<XorLayer>> {
    if n == 0 || n > 64 || !n.is_power_of_two() {
        return None;
    }
    let mut out = Vec::with_capacity(layers.len());
    for ly in layers {
        if ly.is_empty() {
            continue;
        }
        let mask = ly[0].lo ^ ly[0].hi;
        if mask == 0 || mask >= n {
            return None;
        }
        let mut dir_mask = 0u64;
        let mut seen = 0u64;
        for &ce in ly {
            if (ce.lo ^ ce.hi) != mask {
                return None;
            }
            seen |= (1u64 << ce.lo) | (1u64 << ce.hi);
            dir_mask |= 1u64 << ce.hi;
        }
        // Only lossless Pure-XOR if every lane participates in the butterfly.
        let full_mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        if seen != full_mask {
            return None;
        }
        out.push(XorLayer { mask, dir_mask });
    }
    Some(out)
}

// ============================================================================
// Target 1: `cuda-xor` — NVIDIA CUDA Pure-XOR Warp Register Kernel
// ============================================================================

pub(super) fn emit_cuda_xor(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("float");
    let mut out = String::new();

    if let NetworkKind::WarpIlp {
        lanes,
        regs_per_lane,
        init_local_sort,
        init_local_desc,
        stages,
    } = &rec.kind
    {
        let total_shfl: usize = stages
            .iter()
            .map(|s| {
                if *regs_per_lane == 4 {
                    4
                } else if s.mode == "cross_slot_antipodal" {
                    2
                } else {
                    usize::from(s.m0 > 0) + usize::from(s.m1 > 0)
                }
            })
            .sum();
        let cost = format!(
            "{lanes} lanes x {regs_per_lane} regs/lane, {} ILP stages, {total_shfl} __shfl_xor_sync calls (dual-issue)",
            stages.len()
        );
        out.push_str(&c_header(EmitTarget::CudaXor, rec, &cost));
        out.push_str("#pragma once\n#include <cstdint>\n\n");
        let active_mask: u32 = if *lanes >= 32 {
            0xFFFF_FFFFu32
        } else {
            (1u32 << *lanes) - 1
        };

        if *regs_per_lane == 2 {
            if opts.with_indices {
                let _ = writeln!(
                    out,
                    "template <typename T = {val_ty}, typename IdxT = uint32_t>\n\
                     __device__ __forceinline__ void {fn_name}_kv(\n\
                     \x20   T& v0, IdxT& i0, T& v1, IdxT& i1, uint32_t lane, uint32_t mask = 0x{active_mask:08x}u) {{"
                );
            } else {
                let _ = writeln!(
                    out,
                    "template <typename T = {val_ty}>\n\
                     __device__ __forceinline__ void {fn_name}(\n\
                     \x20   T& v0, T& v1, uint32_t lane, uint32_t mask = 0x{active_mask:08x}u) {{"
                );
            }
            if *init_local_sort {
                out.push_str("    // Initial register-local Sort2 (0 shuffles)\n");
                emit_cuda_local_sort2(&mut out, *init_local_desc, opts.with_indices);
            }
            for (si, st) in stages.iter().enumerate() {
                if opts.annotate_ilp {
                    let _ = writeln!(
                        out,
                        "    // [ILP stage {si}: mode={}, m0={}, m1={} — dual-issue independent __shfl_xor_sync]",
                        st.mode, st.m0, st.m1
                    );
                }
                if st.mode == "cross_slot_antipodal" {
                    let _ = writeln!(
                        out,
                        "    {{ const T p0 = __shfl_xor_sync(mask, v1, {});\n\
                         \x20     const T p1 = __shfl_xor_sync(mask, v0, {});",
                        st.m0, st.m0
                    );
                    if opts.with_indices {
                        let _ = writeln!(
                            out,
                            "      const IdxT pi0 = __shfl_xor_sync(mask, i1, {});\n\
                             \x20     const IdxT pi1 = __shfl_xor_sync(mask, i0, {});",
                            st.m0, st.m0
                        );
                    }
                    emit_cuda_dir_select(
                        &mut out,
                        "v0",
                        "i0",
                        "p0",
                        "pi0",
                        st.dir0,
                        opts.with_indices,
                    );
                    emit_cuda_dir_select(
                        &mut out,
                        "v1",
                        "i1",
                        "p1",
                        "pi1",
                        st.dir1,
                        opts.with_indices,
                    );
                    out.push_str("    }\n");
                } else {
                    out.push_str("    {\n");
                    if st.m0 > 0 {
                        let _ = writeln!(
                            out,
                            "      const T p0 = __shfl_xor_sync(mask, v0, {});",
                            st.m0
                        );
                        if opts.with_indices {
                            let _ = writeln!(
                                out,
                                "      const IdxT pi0 = __shfl_xor_sync(mask, i0, {});",
                                st.m0
                            );
                        }
                    }
                    if st.m1 > 0 {
                        let _ = writeln!(
                            out,
                            "      const T p1 = __shfl_xor_sync(mask, v1, {});",
                            st.m1
                        );
                        if opts.with_indices {
                            let _ = writeln!(
                                out,
                                "      const IdxT pi1 = __shfl_xor_sync(mask, i1, {});",
                                st.m1
                            );
                        }
                    }
                    if st.m0 > 0 {
                        emit_cuda_dir_select(
                            &mut out,
                            "v0",
                            "i0",
                            "p0",
                            "pi0",
                            st.dir0,
                            opts.with_indices,
                        );
                    }
                    if st.m1 > 0 {
                        emit_cuda_dir_select(
                            &mut out,
                            "v1",
                            "i1",
                            "p1",
                            "pi1",
                            st.dir1,
                            opts.with_indices,
                        );
                    }
                    out.push_str("    }\n");
                }
                if st.post_local_sort {
                    emit_cuda_local_sort2(&mut out, st.post_local_desc, opts.with_indices);
                }
            }
            out.push_str("}\n");
            return Ok(out);
        }

        // 4-register-per-lane ILP schedule (N=128)
        let _ = writeln!(
            out,
            "template <typename T = {val_ty}>\n\
             __device__ __forceinline__ void {fn_name}(T v[4], uint32_t lane, uint32_t mask = 0x{active_mask:08x}u) {{"
        );
        for (si, st) in stages.iter().enumerate() {
            let _ = writeln!(
                out,
                "    // [ILP-4way stage {si}: mode={}, xor_mask={}, desc=\"{}\"]",
                st.mode, st.mask4, st.desc
            );
            let _ = writeln!(
                out,
                "    {{ const bool hi = ((lane & {}) != 0u);\n\
                 \x20     #pragma unroll\n\
                 \x20     for (int r = 0; r < 4; ++r) {{\n\
                 \x20         const T p = __shfl_xor_sync(mask, v[r], {});\n\
                 \x20         v[r] = hi ? ((p > v[r]) ? p : v[r]) : ((p < v[r]) ? p : v[r]);\n\
                 \x20     }}\n\
                 \x20   }}",
                st.mask4.max(1),
                st.mask4.max(1)
            );
        }
        out.push_str("}\n");
        return Ok(out);
    }

    let xor_layers = match &rec.kind {
        NetworkKind::WarpXor { lanes, layers } => {
            if *lanes > 32 {
                return Err(format!(
                    "record has {lanes} lanes (> 32 CUDA warp width); use `--target hip-wave64` for 64-lane wavefronts"
                ));
            }
            Some((*lanes, layers.clone()))
        }
        _ => {
            let layers = rec.classical_layers();
            try_extract_xor_layers(rec.n, &layers).map(|xl| (rec.n, xl))
        }
    };

    if let Some((lanes, layers)) = xor_layers {
        let active_mask: u32 = if lanes >= 32 {
            0xFFFF_FFFFu32
        } else {
            (1u32 << lanes) - 1
        };
        let cost = format!(
            "D = {} layers, {} __shfl_xor_sync calls ({} mode)",
            layers.len(),
            layers.len() * if opts.with_indices { 2 } else { 1 },
            if opts.with_indices {
                "(val, idx)"
            } else {
                "value-only SSA"
            }
        );
        out.push_str(&c_header(EmitTarget::CudaXor, rec, &cost));
        out.push_str("#pragma once\n#include <cstdint>\n\n");

        if opts.with_indices {
            let _ = writeln!(
                out,
                "template <typename T = {val_ty}, typename IdxT = uint32_t>\n\
                 __device__ __forceinline__ void {fn_name}_kv(\n\
                 \x20   T& val, IdxT& idx, uint32_t lane, uint32_t active_mask = 0x{active_mask:08x}u) {{"
            );
            for (li, ly) in layers.iter().enumerate() {
                if opts.annotate_ilp {
                    let _ = writeln!(
                        out,
                        "    // Layer {li}: xor_mask={} dir_mask=0x{:08x} (dual-issue val+idx shfl_xor)",
                        ly.mask, ly.dir_mask as u32
                    );
                }
                let _ = writeln!(
                    out,
                    "    {{\n\
                     \x20       const T p_val = __shfl_xor_sync(active_mask, val, {});\n\
                     \x20       const IdxT p_idx = __shfl_xor_sync(active_mask, idx, {});\n\
                     \x20       const bool take_max = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
                     \x20       const bool take_p = take_max ? (p_val > val) : (p_val < val);\n\
                     \x20       val = take_p ? p_val : val;\n\
                     \x20       idx = take_p ? p_idx : idx;\n\
                     \x20   }}",
                    ly.mask, ly.mask, ly.dir_mask as u32
                );
            }
            out.push_str("}\n");
        } else {
            let _ = writeln!(
                out,
                "template <typename T = {val_ty}>\n\
                 __device__ __forceinline__ T {fn_name}(\n\
                 \x20   T val, uint32_t lane, uint32_t active_mask = 0x{active_mask:08x}u) {{"
            );
            for (li, ly) in layers.iter().enumerate() {
                if opts.annotate_ilp {
                    let _ = writeln!(
                        out,
                        "    // Layer {li}: xor_mask={} dir_mask=0x{:08x} (1x __shfl_xor_sync + branchless select)",
                        ly.mask, ly.dir_mask as u32
                    );
                }
                let _ = writeln!(
                    out,
                    "    {{\n\
                     \x20       const T p = __shfl_xor_sync(active_mask, val, {});\n\
                     \x20       const bool take_max = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
                     \x20       val = take_max ? ((p > val) ? p : val) : ((p < val) ? p : val);\n\
                     \x20   }}",
                    ly.mask, ly.dir_mask as u32
                );
            }
            out.push_str("    return val;\n}\n");
        }
        return Ok(out);
    }

    // Fallback for non-XOR classical networks (N <= 32): general `__shfl_sync` partner table per layer.
    if rec.n > 32 {
        return Err(format!(
            "cuda-xor requires N <= 32 (got N = {}); use cuda-dpx or hip-wave64",
            rec.n
        ));
    }
    let layers = rec.classical_layers();
    let cost = format!(
        "D = {} layers (general __shfl_sync partner lowering, non-XOR topology)",
        layers.len()
    );
    out.push_str(&c_header(EmitTarget::CudaXor, rec, &cost));
    out.push_str("#pragma once\n#include <cstdint>\n\n");
    let _ = writeln!(
        out,
        "template <typename T = {val_ty}>\n\
         __device__ __forceinline__ T {fn_name}(T val, uint32_t lane, uint32_t active_mask = 0xFFFFFFFFu) {{"
    );
    for (li, ly) in layers.iter().enumerate() {
        let mut partner = [0u32; 32];
        for (i, slot) in partner.iter_mut().enumerate() {
            *slot = i as u32;
        }
        let mut max_mask = 0u32;
        for &ce in ly {
            partner[ce.lo] = ce.hi as u32;
            partner[ce.hi] = ce.lo as u32;
            max_mask |= 1u32 << ce.hi;
        }
        let tbl: Vec<String> = partner[..rec.n].iter().map(u32::to_string).collect();
        let _ = writeln!(
            out,
            "    {{ // Layer {li}\n\
             \x20       static constexpr uint8_t kPartner[{}] = {{{}}};\n\
             \x20       const T p = __shfl_sync(active_mask, val, kPartner[lane]);\n\
             \x20       const bool take_max = ((0x{max_mask:08x}u >> lane) & 1u) != 0u;\n\
             \x20       val = take_max ? ((p > val) ? p : val) : ((p < val) ? p : val);\n\
             \x20   }}",
            rec.n,
            tbl.join(", ")
        );
    }
    out.push_str("    return val;\n}\n");
    Ok(out)
}

fn emit_cuda_local_sort2(out: &mut String, desc_mask: u64, with_indices: bool) {
    if with_indices {
        let _ = writeln!(
            out,
            "    {{\n\
             \x20       const bool desc = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
             \x20       const bool swap = desc ? (v0 < v1) : (v0 > v1);\n\
             \x20       const T tv = swap ? v1 : v0; v1 = swap ? v0 : v1; v0 = tv;\n\
             \x20       const IdxT ti = swap ? i1 : i0; i1 = swap ? i0 : i1; i0 = ti;\n\
             \x20   }}",
            desc_mask as u32
        );
    } else {
        let _ = writeln!(
            out,
            "    {{\n\
             \x20       const T lo = (v0 < v1) ? v0 : v1;\n\
             \x20       const T hi = (v0 < v1) ? v1 : v0;\n\
             \x20       const bool desc = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
             \x20       v0 = desc ? hi : lo;\n\
             \x20       v1 = desc ? lo : hi;\n\
             \x20   }}",
            desc_mask as u32
        );
    }
}

fn emit_cuda_dir_select(
    out: &mut String,
    v: &str,
    idx: &str,
    p: &str,
    pi: &str,
    dir_mask: u64,
    with_indices: bool,
) {
    if with_indices {
        let _ = writeln!(
            out,
            "      {{ const bool hi = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
             \x20       const bool tp = hi ? ({p} > {v}) : ({p} < {v});\n\
             \x20       {v} = tp ? {p} : {v}; {idx} = tp ? {pi} : {idx}; }}",
            dir_mask as u32
        );
    } else {
        let _ = writeln!(
            out,
            "      {{ const bool hi = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
             \x20       {v} = hi ? (({p} > {v}) ? {p} : {v}) : (({p} < {v}) ? {p} : {v}); }}",
            dir_mask as u32
        );
    }
}

// ============================================================================
// Target 2: `cuda-dpx` — Hopper/Blackwell SM90+ DPX Sort3/Sort2
// ============================================================================

pub(super) fn emit_cuda_dpx(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let raw_layers: Vec<Vec<DpxOp>> = match &rec.kind {
        NetworkKind::Dpx { layers } => layers.clone(),
        _ => {
            let (gates, _) = rec.to_classical_gates();
            fuse_classical_to_dpx(rec.n, &gates)
        }
    };
    let (live_layers, s3, s2, insns) = analyze_dpx_liveness(rec.n, &raw_layers, &rec.live_outputs);

    let cost = format!(
        "D = {} layers, {}x Sort3 + {}x Sort2, live DPX insns = {} ({})",
        live_layers.len(),
        s3,
        s2,
        insns,
        opts.dpx_mode.label()
    );
    let mut out = c_header(EmitTarget::CudaDpx, rec, &cost);
    out.push_str(
        "#pragma once\n\
         #include <cstdint>\n\
         #include <cstring>\n\n\
         #ifndef __CUDACC__\n\
         #define SF_HD inline\n\
         #else\n\
         #define SF_HD __device__ __forceinline__\n\
         #endif\n\n",
    );

    // Emit DPX helper primitives for the chosen mode (guarded so multiple codelets compose cleanly).
    match opts.dpx_mode {
        DpxDataType::Int32 | DpxDataType::Float32Sortable => {
            out.push_str(
                "#ifndef SF_DPX_HELPERS_S32\n\
                 #define SF_DPX_HELPERS_S32\n\
                 SF_HD int32_t sf_min3_s32(int32_t a, int32_t b, int32_t c) {\n\
                 #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\
                 \x20   return __vimin3_s32(a, b, c);\n\
                 #else\n\
                 \x20   int32_t ab = (a < b) ? a : b; return (ab < c) ? ab : c;\n\
                 #endif\n\
                 }\n\
                 SF_HD int32_t sf_max3_s32(int32_t a, int32_t b, int32_t c) {\n\
                 #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\
                 \x20   return __vimax3_s32(a, b, c);\n\
                 #else\n\
                 \x20   int32_t ab = (a > b) ? a : b; return (ab > c) ? ab : c;\n\
                 #endif\n\
                 }\n\
                 SF_HD void sf_sort3_s32(int32_t& a, int32_t& b, int32_t& c) {\n\
                 \x20   const int32_t lo = sf_min3_s32(a, b, c); // VIMNMX3.MIN\n\
                 \x20   const int32_t hi = sf_max3_s32(a, b, c); // VIMNMX3.MAX\n\
                 \x20   const int32_t mid = (a ^ b ^ c) ^ (lo ^ hi); // 2x LOP3.LUT 0x96\n\
                 \x20   a = lo; b = mid; c = hi;\n\
                 }\n\
                 SF_HD void sf_sort2_s32(int32_t& a, int32_t& b) {\n\
                 \x20   const int32_t lo = (a < b) ? a : b; const int32_t hi = (a < b) ? b : a;\n\
                 \x20   a = lo; b = hi;\n\
                 }\n\
                 #endif // SF_DPX_HELPERS_S32\n\n",
            );
            if opts.dpx_mode == DpxDataType::Float32Sortable {
                out.push_str(
                    "#ifndef SF_DPX_HELPERS_F32\n\
                     #define SF_DPX_HELPERS_F32\n\
                     // Order-preserving IEEE-754 float <-> sortable int32 (2 ops in, 2 ops out)\n\
                     SF_HD int32_t sf_float_to_sortable_i32(float f) {\n\
                     \x20   int32_t u;\n\
                     #if defined(__CUDA_ARCH__)\n\
                     \x20   u = __float_as_int(f);\n\
                     #else\n\
                     \x20   std::memcpy(&u, &f, sizeof(u));\n\
                     #endif\n\
                     \x20   return u ^ ((u >> 31) & 0x7FFFFFFF);\n\
                     }\n\
                     SF_HD float sf_sortable_i32_to_float(int32_t u) {\n\
                     \x20   u ^= ((u >> 31) & 0x7FFFFFFF);\n\
                     #if defined(__CUDA_ARCH__)\n\
                     \x20   return __int_as_float(u);\n\
                     #else\n\
                     \x20   float f; std::memcpy(&f, &u, sizeof(f)); return f;\n\
                     #endif\n\
                     }\n\
                     #endif // SF_DPX_HELPERS_F32\n\n",
                );
            }
        }
        DpxDataType::Uint32 | DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16 => {
            out.push_str(
                "#ifndef SF_DPX_HELPERS_U32\n\
                 #define SF_DPX_HELPERS_U32\n\
                 SF_HD uint32_t sf_min3_u32(uint32_t a, uint32_t b, uint32_t c) {\n\
                 #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\
                 \x20   return __vimin3_u32(a, b, c);\n\
                 #else\n\
                 \x20   uint32_t ab = (a < b) ? a : b; return (ab < c) ? ab : c;\n\
                 #endif\n\
                 }\n\
                 SF_HD uint32_t sf_max3_u32(uint32_t a, uint32_t b, uint32_t c) {\n\
                 #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\
                 \x20   return __vimax3_u32(a, b, c);\n\
                 #else\n\
                 \x20   uint32_t ab = (a > b) ? a : b; return (ab > c) ? ab : c;\n\
                 #endif\n\
                 }\n\
                 SF_HD void sf_sort3_u32(uint32_t& a, uint32_t& b, uint32_t& c) {\n\
                 \x20   const uint32_t lo = sf_min3_u32(a, b, c);\n\
                 \x20   const uint32_t hi = sf_max3_u32(a, b, c);\n\
                 \x20   const uint32_t mid = (a ^ b ^ c) ^ (lo ^ hi);\n\
                 \x20   a = lo; b = mid; c = hi;\n\
                 }\n\
                 SF_HD void sf_sort2_u32(uint32_t& a, uint32_t& b) {\n\
                 \x20   const uint32_t lo = (a < b) ? a : b; const uint32_t hi = (a < b) ? b : a;\n\
                 \x20   a = lo; b = hi;\n\
                 }\n\
                 #endif // SF_DPX_HELPERS_U32\n\n",
            );
            if matches!(
                opts.dpx_mode,
                DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16
            ) {
                let (tag, guard) = if opts.dpx_mode == DpxDataType::PackedFp16Idx16 {
                    ("fp16", "SF_DPX_HELPERS_FP16_KV")
                } else {
                    ("bf16", "SF_DPX_HELPERS_BF16_KV")
                };
                let _ = writeln!(
                    out,
                    "#ifndef {guard}\n\
                     #define {guard}\n\
                     // Zero-payload-overhead packed ({tag} score, uint16_t idx) -> uint32_t\n\
                     SF_HD uint32_t sf_pack_{tag}_kv(uint16_t raw_bits, uint16_t idx) {{\n\
                     \x20   const uint16_t ord = (raw_bits & 0x8000u) ? static_cast<uint16_t>(~raw_bits)\n\
                     \x20                                             : static_cast<uint16_t>(raw_bits ^ 0x8000u);\n\
                     \x20   return (static_cast<uint32_t>(ord) << 16) | static_cast<uint32_t>(idx);\n\
                     }}\n\
                     SF_HD void sf_unpack_{tag}_kv(uint32_t kv, uint16_t& raw_bits, uint16_t& idx) {{\n\
                     \x20   const uint16_t ord = static_cast<uint16_t>(kv >> 16);\n\
                     \x20   raw_bits = (ord & 0x8000u) ? static_cast<uint16_t>(ord ^ 0x8000u)\n\
                     \x20                              : static_cast<uint16_t>(~ord);\n\
                     \x20   idx = static_cast<uint16_t>(kv & 0xFFFFu);\n\
                     }}\n\
                     #endif // {guard}\n"
                );
            }
        }
        DpxDataType::S16x2 => {
            out.push_str(
                "#ifndef SF_DPX_HELPERS_S16X2\n\
                 #define SF_DPX_HELPERS_S16X2\n\
                 // Dual-lane packed int16x2 DPX Sort3 (2 independent 16-bit streams per uint32_t!)\n\
                 SF_HD uint32_t sf_min3_s16x2(uint32_t a, uint32_t b, uint32_t c) {\n\
                 #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\
                 \x20   return __vimin3_s16x2(a, b, c);\n\
                 #else\n\
                 \x20   int16_t a0 = (int16_t)(a & 0xFFFFu), b0 = (int16_t)(b & 0xFFFFu), c0 = (int16_t)(c & 0xFFFFu);\n\
                 \x20   int16_t a1 = (int16_t)(a >> 16), b1 = (int16_t)(b >> 16), c1 = (int16_t)(c >> 16);\n\
                 \x20   int16_t m0 = (a0 < b0 ? (a0 < c0 ? a0 : c0) : (b0 < c0 ? b0 : c0));\n\
                 \x20   int16_t m1 = (a1 < b1 ? (a1 < c1 ? a1 : c1) : (b1 < c1 ? b1 : c1));\n\
                 \x20   return (uint32_t)(uint16_t)m0 | ((uint32_t)(uint16_t)m1 << 16);\n\
                 #endif\n\
                 }\n\
                 SF_HD uint32_t sf_max3_s16x2(uint32_t a, uint32_t b, uint32_t c) {\n\
                 #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\
                 \x20   return __vimax3_s16x2(a, b, c);\n\
                 #else\n\
                 \x20   int16_t a0 = (int16_t)(a & 0xFFFFu), b0 = (int16_t)(b & 0xFFFFu), c0 = (int16_t)(c & 0xFFFFu);\n\
                 \x20   int16_t a1 = (int16_t)(a >> 16), b1 = (int16_t)(b >> 16), c1 = (int16_t)(c >> 16);\n\
                 \x20   int16_t m0 = (a0 > b0 ? (a0 > c0 ? a0 : c0) : (b0 > c0 ? b0 : c0));\n\
                 \x20   int16_t m1 = (a1 > b1 ? (a1 > c1 ? a1 : c1) : (b1 > c1 ? b1 : c1));\n\
                 \x20   return (uint32_t)(uint16_t)m0 | ((uint32_t)(uint16_t)m1 << 16);\n\
                 #endif\n\
                 }\n\
                 SF_HD void sf_sort3_s16x2(uint32_t& a, uint32_t& b, uint32_t& c) {\n\
                 \x20   const uint32_t lo = sf_min3_s16x2(a, b, c);\n\
                 \x20   const uint32_t hi = sf_max3_s16x2(a, b, c);\n\
                 \x20   const uint32_t mid = (a ^ b ^ c) ^ (lo ^ hi);\n\
                 \x20   a = lo; b = mid; c = hi;\n\
                 }\n\
                 SF_HD void sf_sort2_s16x2(uint32_t& a, uint32_t& b) {\n\
                 \x20   const uint32_t lo = sf_min3_s16x2(a, b, b);\n\
                 \x20   const uint32_t hi = sf_max3_s16x2(a, b, b);\n\
                 \x20   a = lo; b = hi;\n\
                 }\n\
                 #endif // SF_DPX_HELPERS_S16X2\n\n",
            );
        }
    }

    let (reg_ty, suf) = match opts.dpx_mode {
        DpxDataType::Int32 | DpxDataType::Float32Sortable => ("int32_t", "s32"),
        DpxDataType::Uint32 | DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16 => {
            ("uint32_t", "u32")
        }
        DpxDataType::S16x2 => ("uint32_t", "s16x2"),
    };

    if opts.dpx_mode == DpxDataType::Float32Sortable {
        let _ = writeln!(out, "SF_HD void {fn_name}(float x[{}]) {{", rec.n);
        let _ = writeln!(
            out,
            "    int32_t v[{}];\n    for (int i = 0; i < {}; ++i) v[i] = sf_float_to_sortable_i32(x[i]);",
            rec.n, rec.n
        );
    } else if matches!(
        opts.dpx_mode,
        DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16
    ) {
        let tag = if opts.dpx_mode == DpxDataType::PackedFp16Idx16 {
            "fp16"
        } else {
            "bf16"
        };
        let _ = writeln!(
            out,
            "SF_HD void {fn_name}(uint16_t raw_scores[{}], uint16_t indices[{}]) {{",
            rec.n, rec.n
        );
        let _ = writeln!(
            out,
            "    uint32_t v[{}];\n    for (int i = 0; i < {}; ++i) v[i] = sf_pack_{tag}_kv(raw_scores[i], indices[i]);",
            rec.n, rec.n
        );
    } else {
        let _ = writeln!(out, "SF_HD void {fn_name}({reg_ty} v[{}]) {{", rec.n);
    }

    for (li, ly) in live_layers.iter().enumerate() {
        let _ = writeln!(out, "    // DPX Layer {li} ({} parallel gates)", ly.len());
        for g in ly {
            match g.op {
                DpxOp::Sort2(a, b) => match g.live_mask {
                    3 => {
                        let _ = writeln!(out, "    sf_sort2_{suf}(v[{a}], v[{b}]);");
                    }
                    1 => {
                        let _ = writeln!(
                            out,
                            "    v[{a}] = sf_min3_{suf}(v[{a}], v[{b}], v[{b}]); // Half-CE min"
                        );
                    }
                    2 => {
                        let _ = writeln!(
                            out,
                            "    v[{b}] = sf_max3_{suf}(v[{a}], v[{b}], v[{b}]); // Half-CE max"
                        );
                    }
                    _ => {}
                },
                DpxOp::Sort3(a, b, c) => match g.live_mask {
                    7 | 3 | 6 => {
                        let _ = writeln!(out, "    sf_sort3_{suf}(v[{a}], v[{b}], v[{c}]);");
                    }
                    1 => {
                        let _ = writeln!(
                            out,
                            "    v[{a}] = sf_min3_{suf}(v[{a}], v[{b}], v[{c}]); // 1-insn VIMNMX3 min3"
                        );
                    }
                    4 => {
                        let _ = writeln!(
                            out,
                            "    v[{c}] = sf_max3_{suf}(v[{a}], v[{b}], v[{c}]); // 1-insn VIMNMX3 max3"
                        );
                    }
                    5 => {
                        let _ = writeln!(
                            out,
                            "    {{ {reg_ty} lo = sf_min3_{suf}(v[{a}], v[{b}], v[{c}]); \
                             {reg_ty} hi = sf_max3_{suf}(v[{a}], v[{b}], v[{c}]); v[{a}] = lo; v[{c}] = hi; }} // 2-insn min3+max3"
                        );
                    }
                    2 => {
                        let _ = writeln!(
                            out,
                            "    {{ {reg_ty} lo = sf_min3_{suf}(v[{a}], v[{b}], v[{c}]); \
                             {reg_ty} hi = sf_max3_{suf}(v[{a}], v[{b}], v[{c}]); \
                             v[{b}] = (v[{a}] ^ v[{b}] ^ v[{c}]) ^ (lo ^ hi); }} // 3-insn med3"
                        );
                    }
                    _ => {}
                },
            }
        }
    }

    if opts.dpx_mode == DpxDataType::Float32Sortable {
        let _ = writeln!(
            out,
            "    for (int i = 0; i < {}; ++i) x[i] = sf_sortable_i32_to_float(v[i]);",
            rec.n
        );
    } else if matches!(
        opts.dpx_mode,
        DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16
    ) {
        let tag = if opts.dpx_mode == DpxDataType::PackedFp16Idx16 {
            "fp16"
        } else {
            "bf16"
        };
        let _ = writeln!(
            out,
            "    for (int i = 0; i < {}; ++i) sf_unpack_{tag}_kv(v[i], raw_scores[i], indices[i]);",
            rec.n
        );
    }
    out.push_str("}\n");
    Ok(out)
}

// ============================================================================
// Target 3: `triton` — OpenAI Triton (`@triton.jit`) Algebraic Lowering
// ============================================================================

pub(super) fn emit_triton(
    rec: &ParsedRecord,
    fn_name: &str,
    _opts: &EmitOptions,
) -> Result<String, String> {
    let mut out = String::new();

    // Check if Pure-XOR (or Wave64 / CAGRA / Half-Mirror Merge) -> algebraic reshape+split+minimum/maximum!
    let xor_layers = match &rec.kind {
        NetworkKind::WarpXor { lanes, layers } => Some((*lanes, layers.clone())),
        _ => {
            let layers = rec.classical_layers();
            try_extract_xor_layers(rec.n, &layers).map(|xl| (rec.n, xl))
        }
    };

    if let Some((lanes, layers)) = xor_layers {
        let cost = format!(
            "D = {} algebraic XOR-butterfly stages on N = {} lanes (zero warp-asm; pure tl.minimum/tl.maximum)",
            layers.len(),
            lanes
        );
        out.push_str(&py_header(EmitTarget::Triton, rec, &cost));
        out.push_str(
            "import triton\n\
             import triton.language as tl\n\n\n",
        );
        let _ = writeln!(
            out,
            "@triton.jit\n\
             def {fn_name}_xor_stage(x, xor_mask: tl.constexpr, dir_mask: tl.constexpr, N: tl.constexpr):\n\
             \x20   \"\"\"Algebraic XOR-butterfly lowering: pairs lane i with i ^ xor_mask.\"\"\"\n\
             \x20   idx = tl.arange(0, N)\n\
             \x20   partner = idx ^ xor_mask\n\
             \x20   # Gather partner via permutation reshape/gather (in Triton, lowered to warp shfl_xor)\n\
             \x20   p = tl.gather(x, partner, axis=0)\n\
             \x20   lo = tl.minimum(x, p)\n\
             \x20   hi = tl.maximum(x, p)\n\
             \x20   take_max = ((dir_mask >> idx) & 1) != 0\n\
             \x20   return tl.where(take_max, hi, lo)\n\n\n\
             @triton.jit\n\
             def {fn_name}(x):\n\
             \x20   \"\"\"Verified {lanes}-lane Triton network ({} stages).\"\"\"",
            layers.len()
        );
        for (li, ly) in layers.iter().enumerate() {
            let _ = writeln!(
                out,
                "    # Stage {li}: xor_mask={}, dir_mask=0x{:x}",
                ly.mask, ly.dir_mask
            );
            let _ = writeln!(
                out,
                "    x = {fn_name}_xor_stage(x, {}, 0x{:x}, {})",
                ly.mask, ly.dir_mask, lanes
            );
        }
        if !rec.live_outputs.is_empty() && rec.live_outputs.len() < lanes {
            let lo_start = *rec.live_outputs.iter().min().unwrap_or(&0);
            let lo_end = *rec.live_outputs.iter().max().unwrap_or(&(lanes - 1));
            let _ = writeln!(
                out,
                "    # Live outputs reside in lanes [{lo_start}..={lo_end}] (register-halving Top-K / Half-Mirror)"
            );
        }
        out.push_str("    return x\n");
        return Ok(out);
    }

    // Classical / Half-CE fallback in Triton (element-wise SSA registers with Half-CE pruning!)
    let (live_gates, stats) = rec.effective_liveness();
    let cost = format!(
        "F = {}, H = {} (2F+H = {}, dead pruned = {}), D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.ops_2f_plus_h(),
        stats.dead_pruned_ces,
        stats.live_depth
    );
    out.push_str(&py_header(EmitTarget::Triton, rec, &cost));
    out.push_str(
        "import triton\n\
         import triton.language as tl\n\n\n",
    );
    let args: Vec<String> = (0..rec.n).map(|i| format!("v{i}")).collect();
    let _ = writeln!(
        out,
        "@triton.jit\n\
         def {fn_name}({}):\n\
         \x20   \"\"\"Branchless Triton SSA comparator network with Half-CE dead-output pruning.\"\"\"",
        args.join(", ")
    );
    for g in &live_gates {
        let a = g.ce.lo;
        let b = g.ce.hi;
        match g.kind {
            CeLiveness::Full => {
                let _ = writeln!(
                    out,
                    "    v{a}, v{b} = tl.minimum(v{a}, v{b}), tl.maximum(v{a}, v{b})"
                );
            }
            CeLiveness::MinOnly => {
                let _ = writeln!(out, "    v{a} = tl.minimum(v{a}, v{b})  # Half-CE min");
            }
            CeLiveness::MaxOnly => {
                let _ = writeln!(out, "    v{b} = tl.maximum(v{a}, v{b})  # Half-CE max");
            }
            CeLiveness::Dead => {}
        }
    }
    let ret_wires: Vec<String> = if rec.live_outputs.is_empty() {
        args
    } else {
        rec.live_outputs.iter().map(|w| format!("v{w}")).collect()
    };
    let _ = writeln!(out, "    return {}", ret_wires.join(", "));
    Ok(out)
}

// ============================================================================
// Target 4: `metal` — Apple Silicon Metal Shading Language (32-lane SIMDgroup)
// ============================================================================

pub(super) fn emit_metal(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("float");
    let xor_layers = match &rec.kind {
        NetworkKind::WarpXor { lanes, layers } => {
            if *lanes > 32 {
                return Err(format!(
                    "Metal SIMDgroup width is 32 lanes (got {lanes}); use hip-wave64 for 64 lanes"
                ));
            }
            Some((*lanes, layers.clone()))
        }
        _ => {
            let layers = rec.classical_layers();
            try_extract_xor_layers(rec.n, &layers).map(|xl| (rec.n, xl))
        }
    };

    let mut out = String::new();
    if let Some((_lanes, layers)) = xor_layers {
        let cost = format!(
            "D = {} layers, {} simd_shuffle_xor calls (Apple Silicon 32-lane SIMDgroup)",
            layers.len(),
            layers.len() * if opts.with_indices { 2 } else { 1 }
        );
        out.push_str(&c_header(EmitTarget::Metal, rec, &cost));
        out.push_str("#include <metal_stdlib>\nusing namespace metal;\n\n");
        if opts.with_indices {
            let _ = writeln!(
                out,
                "template <typename T = {val_ty}, typename IdxT = uint>\n\
                 inline void {fn_name}_kv(thread T& val, thread IdxT& idx, uint lane) {{"
            );
            for (li, ly) in layers.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "    {{ // Layer {li}: mask={} dir_mask=0x{:08x}\n\
                     \x20       const T p_val = simd_shuffle_xor(val, {}u);\n\
                     \x20       const IdxT p_idx = simd_shuffle_xor(idx, {}u);\n\
                     \x20       const bool take_max = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
                     \x20       const bool take_p = take_max ? (p_val > val) : (p_val < val);\n\
                     \x20       val = take_p ? p_val : val;\n\
                     \x20       idx = take_p ? p_idx : idx;\n\
                     \x20   }}",
                    ly.mask, ly.dir_mask as u32, ly.mask, ly.mask, ly.dir_mask as u32
                );
            }
            out.push_str("}\n");
        } else {
            let _ = writeln!(
                out,
                "template <typename T = {val_ty}>\n\
                 inline T {fn_name}(T val, uint lane) {{"
            );
            for (li, ly) in layers.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "    {{ // Layer {li}: mask={} dir_mask=0x{:08x}\n\
                     \x20       const T p = simd_shuffle_xor(val, {}u);\n\
                     \x20       const bool take_max = ((0x{:08x}u >> lane) & 1u) != 0u;\n\
                     \x20       val = take_max ? max(val, p) : min(val, p);\n\
                     \x20   }}",
                    ly.mask, ly.dir_mask as u32, ly.mask, ly.dir_mask as u32
                );
            }
            out.push_str("    return val;\n}\n");
        }
        return Ok(out);
    }

    if rec.n > 32 {
        return Err(format!(
            "metal SIMDgroup target requires N <= 32 (got {})",
            rec.n
        ));
    }
    let layers = rec.classical_layers();
    let cost = format!(
        "D = {} layers (simd_shuffle general partner lowering)",
        layers.len()
    );
    out.push_str(&c_header(EmitTarget::Metal, rec, &cost));
    out.push_str("#include <metal_stdlib>\nusing namespace metal;\n\n");
    let _ = writeln!(
        out,
        "template <typename T = {val_ty}>\n\
         inline T {fn_name}(T val, uint lane) {{"
    );
    for (li, ly) in layers.iter().enumerate() {
        let mut partner = [0u32; 32];
        for (i, slot) in partner.iter_mut().enumerate() {
            *slot = i as u32;
        }
        let mut max_mask = 0u32;
        for &ce in ly {
            partner[ce.lo] = ce.hi as u32;
            partner[ce.hi] = ce.lo as u32;
            max_mask |= 1u32 << ce.hi;
        }
        let tbl: Vec<String> = partner[..rec.n].iter().map(u32::to_string).collect();
        let _ = writeln!(
            out,
            "    {{ // Layer {li}\n\
             \x20       constexpr ushort kPartner[{}] = {{{}}};\n\
             \x20       const T p = simd_shuffle(val, kPartner[lane]);\n\
             \x20       const bool take_max = ((0x{max_mask:08x}u >> lane) & 1u) != 0u;\n\
             \x20       val = take_max ? max(val, p) : min(val, p);\n\
             \x20   }}",
            rec.n,
            tbl.join(", ")
        );
    }
    out.push_str("    return val;\n}\n");
    Ok(out)
}

// ============================================================================
// Target 5: `hip-wave64` — AMD ROCm/HIP 64-lane Wavefront (CDNA / MI300X)
// ============================================================================

pub(super) fn emit_hip_wave64(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let val_ty = opts.value_type.as_deref().unwrap_or("float");
    let xor_layers = match &rec.kind {
        NetworkKind::WarpXor { lanes, layers } => {
            if *lanes > 64 {
                return Err(format!("hip-wave64 supports up to 64 lanes (got {lanes})"));
            }
            Some((*lanes, layers.clone()))
        }
        _ => {
            let layers = rec.classical_layers();
            try_extract_xor_layers(rec.n, &layers).map(|xl| (rec.n, xl))
        }
    };

    let (lanes, layers) = xor_layers.ok_or_else(|| {
        format!(
            "record '{}' is not a Pure-XOR 64-lane wavefront network; hip-wave64 expects Pure-XOR layers",
            rec.source_path
        )
    })?;
    let width = if lanes <= 32 { 32 } else { 64 };
    let cost = format!(
        "D = {} layers, {} __shfl_xor(..., {width}) calls (AMD CDNA / MI300X wave{width})",
        layers.len(),
        layers.len() * if opts.with_indices { 2 } else { 1 }
    );
    let mut out = c_header(EmitTarget::HipWave64, rec, &cost);
    out.push_str(
        "#pragma once\n\
         #include <cstdint>\n\
         #ifdef __HIPCC__\n\
         #include <hip/hip_runtime.h>\n\
         #define SF_HIP_DEV __device__ __forceinline__\n\
         #else\n\
         #define SF_HIP_DEV inline\n\
         #endif\n\n",
    );

    if opts.with_indices {
        let _ = writeln!(
            out,
            "template <typename T = {val_ty}, typename IdxT = uint32_t>\n\
             SF_HIP_DEV void {fn_name}_kv(T& val, IdxT& idx, uint32_t lane) {{"
        );
        for (li, ly) in layers.iter().enumerate() {
            let _ = writeln!(
                out,
                "    {{ // Layer {li}: mask={} dir_mask=0x{:016x}ULL\n\
                 \x20       const T p_val = __shfl_xor(val, {}, {width});\n\
                 \x20       const IdxT p_idx = __shfl_xor(idx, {}, {width});\n\
                 \x20       const bool take_max = ((0x{:016x}ULL >> lane) & 1ULL) != 0ULL;\n\
                 \x20       const bool take_p = take_max ? (p_val > val) : (p_val < val);\n\
                 \x20       val = take_p ? p_val : val;\n\
                 \x20       idx = take_p ? p_idx : idx;\n\
                 \x20   }}",
                ly.mask, ly.dir_mask, ly.mask, ly.mask, ly.dir_mask
            );
        }
        out.push_str("}\n");
    } else {
        let _ = writeln!(
            out,
            "template <typename T = {val_ty}>\n\
             SF_HIP_DEV T {fn_name}(T val, uint32_t lane) {{"
        );
        for (li, ly) in layers.iter().enumerate() {
            let _ = writeln!(
                out,
                "    {{ // Layer {li}: mask={} dir_mask=0x{:016x}ULL\n\
                 \x20       const T p = __shfl_xor(val, {}, {width});\n\
                 \x20       const bool take_max = ((0x{:016x}ULL >> lane) & 1ULL) != 0ULL;\n\
                 \x20       val = take_max ? ((p > val) ? p : val) : ((p < val) ? p : val);\n\
                 \x20   }}",
                ly.mask, ly.dir_mask, ly.mask, ly.dir_mask
            );
        }
        out.push_str("    return val;\n}\n");
    }
    Ok(out)
}
