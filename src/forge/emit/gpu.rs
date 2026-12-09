//! GPU codelet emitters: `cuda-xor`, `cuda-dpx`, `triton`, `metal`, and `hip-wave64`.

use std::fmt::Write as FmtWrite;

use super::parse::{
    analyze_dpx_liveness, fuse_classical_to_dpx, DpxOp, IlpStage, NetworkKind, ParsedRecord,
    XorLayer,
};
use super::{
    c_header, emit_half_ce_gates, format_liveness_cost, py_header, DirCe, DpxDataType,
    EmitOptions, EmitTarget,
};

fn try_extract_xor_layers(n: usize, layers: &[Vec<DirCe>]) -> Option<Vec<XorLayer>> {
    if n == 0 || n > 64 || !n.is_power_of_two() {
        return None;
    }
    let full_mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut out = Vec::with_capacity(layers.len());
    for ly in layers {
        if ly.is_empty() {
            continue;
        }
        let mask = ly[0].lo ^ ly[0].hi;
        if mask == 0 || mask >= n {
            return None;
        }
        let (mut dir_mask, mut seen) = (0u64, 0u64);
        for &ce in ly {
            if (ce.lo ^ ce.hi) != mask {
                return None;
            }
            seen |= (1u64 << ce.lo) | (1u64 << ce.hi);
            dir_mask |= 1u64 << ce.hi;
        }
        if seen != full_mask {
            return None;
        }
        out.push(XorLayer { mask, dir_mask });
    }
    Some(out)
}

fn extract_xor_layers(
    rec: &ParsedRecord,
    max_lanes: usize,
    overflow_msg: impl FnOnce(usize) -> String,
) -> Result<Option<(usize, Vec<XorLayer>)>, String> {
    match &rec.kind {
        NetworkKind::WarpXor { lanes, layers } => {
            if *lanes > max_lanes {
                return Err(overflow_msg(*lanes));
            }
            Ok(Some((*lanes, layers.clone())))
        }
        _ if rec.n > max_lanes => Ok(None),
        _ => Ok(try_extract_xor_layers(rec.n, &rec.classical_layers()?).map(|xl| (rec.n, xl))),
    }
}

const fn warp_active_mask(lanes: usize) -> u32 {
    if lanes >= 32 { 0xFFFF_FFFFu32 } else { (1u32 << lanes) - 1 }
}

// ============================================================================
// Shared Pure-XOR & General-Partner GPU Dialect Emitters (CUDA / Metal / HIP)
// ============================================================================

#[derive(Clone, Copy)]
enum GpuShfl {
    CudaSync,
    Metal,
    Hip(usize),
}

struct GpuXorDialect<'a> {
    target: EmitTarget,
    preamble: &'a str,
    qual: &'a str,
    idx_ty: &'a str,
    lane_ty: &'a str,
    ref_prefix: &'a str,
    shfl: GpuShfl,
    is_64bit: bool,
    use_minmax_fn: bool,
    cost_suffix: &'a str,
    shfl_label: &'a str,
}

impl<'a> GpuXorDialect<'a> {
    fn shfl_xor(&self, var: &str, mask: usize) -> String {
        match self.shfl {
            GpuShfl::CudaSync => format!("__shfl_xor_sync(active_mask, {var}, {mask})"),
            GpuShfl::Metal => format!("simd_shuffle_xor({var}, {mask}u)"),
            GpuShfl::Hip(w) => format!("__shfl_xor({var}, {mask}, {w})"),
        }
    }

    fn dir_expr(&self, dir_mask: u64) -> String {
        if self.is_64bit {
            format!("((0x{dir_mask:016x}ULL >> lane) & 1ULL) != 0ULL")
        } else {
            format!("((0x{:08x}u >> lane) & 1u) != 0u", dir_mask as u32)
        }
    }

    fn emit_fn_sig(
        &self,
        out: &mut String,
        fn_name: &str,
        val_ty: &str,
        with_indices: bool,
        extra_param: &str,
    ) {
        if with_indices {
            let _ = writeln!(
                out,
                "template <typename T = {val_ty}, typename IdxT = {}>\n\
                 {} void {fn_name}_kv({}T& val, {}IdxT& idx, {} lane{extra_param}) {{",
                self.idx_ty, self.qual, self.ref_prefix, self.ref_prefix, self.lane_ty
            );
        } else {
            let _ = writeln!(
                out,
                "template <typename T = {val_ty}>\n\
                 {} T {fn_name}(T val, {} lane{extra_param}) {{",
                self.qual, self.lane_ty
            );
        }
    }

    fn emit_select_body(&self, out: &mut String, indent: &str, dir_expr: &str, with_indices: bool) {
        if with_indices {
            let _ = writeln!(
                out,
                "{indent}const bool take_max = {dir_expr};\n\
                 {indent}const bool take_p = take_max ? (p_val > val) : (p_val < val);\n\
                 {indent}val = take_p ? p_val : val; idx = take_p ? p_idx : idx;"
            );
        } else {
            let sel = if self.use_minmax_fn {
                "take_max ? max(val, p) : min(val, p)"
            } else {
                "take_max ? ((p > val) ? p : val) : ((p < val) ? p : val)"
            };
            let _ = writeln!(
                out,
                "{indent}const bool take_max = {dir_expr};\n\
                 {indent}val = {sel};"
            );
        }
    }

    fn emit_xor(
        &self,
        rec: &ParsedRecord,
        fn_name: &str,
        opts: &EmitOptions,
        lanes: usize,
        layers: &[XorLayer],
    ) -> String {
        let val_ty = opts.value_type.as_deref().unwrap_or("float");
        let extra = match self.shfl {
            GpuShfl::CudaSync => format!(", uint32_t active_mask = 0x{:08x}u", warp_active_mask(lanes)),
            _ => String::new(),
        };
        let cost = format!(
            "D = {} layers, {} {} calls ({})",
            layers.len(),
            layers.len() * if opts.with_indices { 2 } else { 1 },
            self.shfl_label,
            self.cost_suffix
        );
        let mut out = c_header(self.target, rec, &cost);
        out.push_str(self.preamble);
        self.emit_fn_sig(&mut out, fn_name, val_ty, opts.with_indices, &extra);

        for (li, ly) in layers.iter().enumerate() {
            let _ = writeln!(out, "    {{ // Layer {li}: xor_mask={} dir_mask=0x{:x}", ly.mask, ly.dir_mask);
            if opts.with_indices {
                let _ = writeln!(
                    out,
                    "        const T p_val = {};\n        const IdxT p_idx = {};",
                    self.shfl_xor("val", ly.mask),
                    self.shfl_xor("idx", ly.mask)
                );
            } else {
                let _ = writeln!(out, "        const T p = {};", self.shfl_xor("val", ly.mask));
            }
            self.emit_select_body(&mut out, "        ", &self.dir_expr(ly.dir_mask), opts.with_indices);
            out.push_str("    }\n");
        }
        out.push_str(if opts.with_indices { "}\n" } else { "    return val;\n}\n" });
        out
    }

    fn emit_general_partner(
        &self,
        rec: &ParsedRecord,
        fn_name: &str,
        opts: &EmitOptions,
    ) -> Result<String, String> {
        if rec.n > 32 {
            return Err(format!(
                "{} requires N <= 32 (got N = {}); use cuda-dpx or hip-wave64",
                self.target.name(),
                rec.n
            ));
        }
        let val_ty = opts.value_type.as_deref().unwrap_or("float");
        let layers = rec.classical_layers()?;
        let is_cuda = matches!(self.shfl, GpuShfl::CudaSync);
        let (shfl_fn, tbl_decl) = if is_cuda {
            ("__shfl_sync", "static constexpr uint8_t")
        } else {
            ("simd_shuffle", "constexpr ushort")
        };
        let extra = if is_cuda {
            format!(", uint32_t active_mask = 0x{:08x}u", warp_active_mask(rec.n))
        } else {
            String::new()
        };
        let cost = format!(
            "D = {} layers (general {shfl_fn} partner lowering, non-XOR topology)",
            layers.len()
        );
        let mut out = c_header(self.target, rec, &cost);
        out.push_str(self.preamble);
        self.emit_fn_sig(&mut out, fn_name, val_ty, opts.with_indices, &extra);

        let shfl = |v: &str| {
            if is_cuda {
                format!("__shfl_sync(active_mask, {v}, src_lane)")
            } else {
                format!("simd_shuffle({v}, src_lane)")
            }
        };
        for (li, ly) in layers.iter().enumerate() {
            let mut partner: [u32; 32] = core::array::from_fn(|i| i as u32);
            let mut max_mask = 0u32;
            for &ce in ly {
                if ce.lo < rec.n && ce.hi < rec.n {
                    partner[ce.lo] = ce.hi as u32;
                    partner[ce.hi] = ce.lo as u32;
                    max_mask |= 1u32 << ce.hi;
                }
            }
            let tbl: Vec<String> = partner[..rec.n].iter().map(u32::to_string).collect();
            let _ = writeln!(
                out,
                "    {{ // Layer {li}\n\
                 \x20       {tbl_decl} kPartner[{}] = {{{}}};\n\
                 \x20       const {} src_lane = (lane < {}u) ? kPartner[lane] : lane;",
                rec.n,
                tbl.join(", "),
                self.lane_ty,
                rec.n
            );
            if opts.with_indices {
                let _ = writeln!(
                    out,
                    "        const T p_val = {};\n        const IdxT p_idx = {};",
                    shfl("val"),
                    shfl("idx")
                );
            } else {
                let _ = writeln!(out, "        const T p = {};", shfl("val"));
            }
            let _ = writeln!(out, "        if (lane < {}u) {{", rec.n);
            self.emit_select_body(
                &mut out,
                "            ",
                &format!("((0x{max_mask:08x}u >> lane) & 1u) != 0u"),
                opts.with_indices,
            );
            out.push_str("        }\n    }\n");
        }
        out.push_str(if opts.with_indices { "}\n" } else { "    return val;\n}\n" });
        Ok(out)
    }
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

    if let NetworkKind::WarpIlp {
        lanes,
        regs_per_lane,
        init_local_sort,
        init_local_desc,
        stages,
    } = &rec.kind
    {
        return emit_cuda_warp_ilp(
            rec, fn_name, opts, val_ty, *lanes, *regs_per_lane, *init_local_sort, *init_local_desc,
            stages,
        );
    }

    let dialect = GpuXorDialect {
        target: EmitTarget::CudaXor,
        preamble: "#pragma once\n#include <cstdint>\n\n",
        qual: "__device__ __forceinline__",
        idx_ty: "uint32_t",
        lane_ty: "uint32_t",
        ref_prefix: "",
        shfl: GpuShfl::CudaSync,
        is_64bit: false,
        use_minmax_fn: false,
        cost_suffix: if opts.with_indices { "(val, idx) mode" } else { "value-only SSA mode" },
        shfl_label: "__shfl_xor_sync",
    };

    if let Some((lanes, layers)) = extract_xor_layers(rec, 32, |l| {
        format!("record has {l} lanes (> 32 CUDA warp width); use `--target hip-wave64` for 64-lane wavefronts")
    })? {
        return Ok(dialect.emit_xor(rec, fn_name, opts, lanes, &layers));
    }

    dialect.emit_general_partner(rec, fn_name, opts)
}

#[allow(clippy::too_many_arguments)]
fn emit_cuda_warp_ilp(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
    val_ty: &str,
    lanes: usize,
    regs_per_lane: usize,
    init_local_sort: bool,
    init_local_desc: u64,
    stages: &[IlpStage],
) -> Result<String, String> {
    let total_shfl: usize = stages
        .iter()
        .map(|s| {
            if regs_per_lane == 4 {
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
    let mut out = c_header(EmitTarget::CudaXor, rec, &cost);
    out.push_str("#pragma once\n#include <cstdint>\n\n");
    let active_mask = warp_active_mask(lanes);
    let kv = opts.with_indices;

    match regs_per_lane {
        2 => {
            if kv {
                let _ = writeln!(
                    out,
                    "template <typename T = {val_ty}, typename IdxT = uint32_t>\n\
                     __device__ __forceinline__ void {fn_name}_kv(T& v0, IdxT& i0, T& v1, IdxT& i1, uint32_t lane, uint32_t mask = 0x{active_mask:08x}u) {{"
                );
            } else {
                let _ = writeln!(
                    out,
                    "template <typename T = {val_ty}>\n\
                     __device__ __forceinline__ void {fn_name}(T& v0, T& v1, uint32_t lane, uint32_t mask = 0x{active_mask:08x}u) {{"
                );
            }
            if init_local_sort {
                out.push_str("    // Initial register-local Sort2 (0 shuffles)\n");
                emit_cuda_local_sort2(&mut out, init_local_desc, kv);
            }
            for (si, st) in stages.iter().enumerate() {
                if opts.annotate_ilp {
                    let _ = writeln!(out, "    // [ILP stage {si}: mode={}, m0={}, m1={}]", st.mode, st.m0, st.m1);
                }
                out.push_str("    {\n");
                let pairs = if st.mode == "cross_slot_antipodal" {
                    [(st.m0, "v1", "i1", "p0", "pi0"), (st.m0, "v0", "i0", "p1", "pi1")]
                } else {
                    [(st.m0, "v0", "i0", "p0", "pi0"), (st.m1, "v1", "i1", "p1", "pi1")]
                };
                for (m, v, i, p, pi) in pairs {
                    if m > 0 {
                        let _ = writeln!(out, "      const T {p} = __shfl_xor_sync(mask, {v}, {m});");
                        if kv {
                            let _ = writeln!(out, "      const IdxT {pi} = __shfl_xor_sync(mask, {i}, {m});");
                        }
                    }
                }
                if st.mode == "cross_slot_antipodal" || st.m0 > 0 {
                    emit_cuda_dir_select(&mut out, "v0", "i0", "p0", "pi0", st.dir0, kv);
                }
                if st.mode == "cross_slot_antipodal" || st.m1 > 0 {
                    emit_cuda_dir_select(&mut out, "v1", "i1", "p1", "pi1", st.dir1, kv);
                }
                out.push_str("    }\n");
                if st.post_local_sort {
                    emit_cuda_local_sort2(&mut out, st.post_local_desc, kv);
                }
            }
            out.push_str("}\n");
            Ok(out)
        }
        4 => {
            // Paired lanes (lane, lane ^ xor_mask) ALWAYS take opposite directions via `lane > (lane ^ xor_mask)`,
            // and antipodal stages snapshot all 4 partner slots `v[3 - r]` before updating `v[r]`.
            let (tpl, sig, sort4_body, sort4_call) = if kv {
                (
                    format!("template <typename T = {val_ty}, typename IdxT = uint32_t>"),
                    format!("void {fn_name}_kv(T v[4], IdxT idx[4], uint32_t lane, uint32_t mask = 0x{active_mask:08x}u)"),
                    "auto sort4 = [](T a[4], IdxT k[4]) {\n\
                     \x20       auto cs = [&](int i, int j) {\n\
                     \x20           const bool sw = a[i] > a[j];\n\
                     \x20           const T tv = sw ? a[j] : a[i]; a[j] = sw ? a[i] : a[j]; a[i] = tv;\n\
                     \x20           const IdxT tk = sw ? k[j] : k[i]; k[j] = sw ? k[i] : k[j]; k[i] = tk;\n\
                     \x20       };\n\
                     \x20       cs(0, 2); cs(1, 3); cs(0, 1); cs(2, 3); cs(1, 2);\n\
                     \x20   };",
                    "sort4(v, idx);",
                )
            } else {
                (
                    format!("template <typename T = {val_ty}>"),
                    format!("void {fn_name}(T v[4], uint32_t lane, uint32_t mask = 0x{active_mask:08x}u)"),
                    "auto sort4 = [](T a[4]) {\n\
                     \x20       auto cs = [&](int i, int j) {\n\
                     \x20           const T lo = (a[i] < a[j]) ? a[i] : a[j];\n\
                     \x20           const T hi = (a[i] < a[j]) ? a[j] : a[i];\n\
                     \x20           a[i] = lo; a[j] = hi;\n\
                     \x20       };\n\
                     \x20       cs(0, 2); cs(1, 3); cs(0, 1); cs(2, 3); cs(1, 2);\n\
                     \x20   };",
                    "sort4(v);",
                )
            };
            let _ = writeln!(out, "{tpl}\n__device__ __forceinline__ {sig} {{\n    {sort4_body}\n    {sort4_call}");
            for (si, st) in stages.iter().enumerate() {
                if st.mask4 == 0 || st.mask4 >= lanes {
                    return Err(format!("invalid 4-way WarpIlp stage {si} mask {} for {lanes} lanes", st.mask4));
                }
                let m = st.mask4;
                let src_r = if st.mode.contains("antipodal") { "3 - r" } else { "r" };
                let _ = writeln!(
                    out,
                    "    {{ // [ILP-4way stage {si}: mode={}, xor_mask={m}, desc=\"{}\"]\n\
                     \x20       const bool hi = lane > (lane ^ {m}u);\n\
                     \x20       T p[4];{}",
                    st.mode,
                    st.desc,
                    if kv { " IdxT pi[4];" } else { "" }
                );
                let _ = writeln!(
                    out,
                    "        #pragma unroll\n\
                     \x20       for (int r = 0; r < 4; ++r) {{ p[r] = __shfl_xor_sync(mask, v[{src_r}], {m});{} }}\n\
                     \x20       #pragma unroll\n\
                     \x20       for (int r = 0; r < 4; ++r) {{ {} }}\n\
                     \x20   }}",
                    if kv { format!(" pi[r] = __shfl_xor_sync(mask, idx[{src_r}], {m});") } else { String::new() },
                    if kv {
                        "const bool tp = hi ? (p[r] > v[r]) : (p[r] < v[r]); v[r] = tp ? p[r] : v[r]; idx[r] = tp ? pi[r] : idx[r];"
                    } else {
                        "v[r] = hi ? ((p[r] > v[r]) ? p[r] : v[r]) : ((p[r] < v[r]) ? p[r] : v[r]);"
                    }
                );
                if m == 1 || st.post_local_sort {
                    let _ = writeln!(out, "    {sort4_call}");
                }
            }
            out.push_str("}\n");
            Ok(out)
        }
        other => Err(format!("unsupported WarpIlp regs_per_lane = {other} (expected 2 or 4)")),
    }
}

fn emit_cuda_local_sort2(out: &mut String, desc_mask: u64, with_indices: bool) {
    let dm = desc_mask as u32;
    if with_indices {
        let _ = writeln!(
            out,
            "    {{ const bool desc = ((0x{dm:08x}u >> lane) & 1u) != 0u;\n\
             \x20     const bool sw = desc ? (v0 < v1) : (v0 > v1);\n\
             \x20     const T tv = sw ? v1 : v0; v1 = sw ? v0 : v1; v0 = tv;\n\
             \x20     const IdxT ti = sw ? i1 : i0; i1 = sw ? i0 : i1; i0 = ti; }}"
        );
    } else {
        let _ = writeln!(
            out,
            "    {{ const T lo = (v0 < v1) ? v0 : v1, hi = (v0 < v1) ? v1 : v0;\n\
             \x20     const bool desc = ((0x{dm:08x}u >> lane) & 1u) != 0u;\n\
             \x20     v0 = desc ? hi : lo; v1 = desc ? lo : hi; }}"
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
    let dm = dir_mask as u32;
    if with_indices {
        let _ = writeln!(
            out,
            "      {{ const bool hi = ((0x{dm:08x}u >> lane) & 1u) != 0u;\n\
             \x20       const bool tp = hi ? ({p} > {v}) : ({p} < {v});\n\
             \x20       {v} = tp ? {p} : {v}; {idx} = tp ? {pi} : {idx}; }}"
        );
    } else {
        let _ = writeln!(
            out,
            "      {{ const bool hi = ((0x{dm:08x}u >> lane) & 1u) != 0u;\n\
             \x20       {v} = hi ? (({p} > {v}) ? {p} : {v}) : (({p} < {v}) ? {p} : {v}); }}"
        );
    }
}

// ============================================================================
// Target 2: `cuda-dpx` — Hopper/Blackwell SM90+ DPX Sort3/Sort2
// ============================================================================

fn emit_dpx_helpers(out: &mut String, guard: &str, c_ty: &str, suf: &str, s16x2: bool) {
    let _ = writeln!(out, "#ifndef {guard}\n#define {guard}");
    for (op_name, cmp) in [("min", "<"), ("max", ">")] {
        let fallback = if s16x2 {
            format!(
                "int16_t a0=(int16_t)(a&0xFFFFu),b0=(int16_t)(b&0xFFFFu),c0=(int16_t)(c&0xFFFFu);\n\
                 \x20   int16_t a1=(int16_t)(a>>16),b1=(int16_t)(b>>16),c1=(int16_t)(c>>16);\n\
                 \x20   int16_t m0=(a0{cmp}b0?(a0{cmp}c0?a0:c0):(b0{cmp}c0?b0:c0));\n\
                 \x20   int16_t m1=(a1{cmp}b1?(a1{cmp}c1?a1:c1):(b1{cmp}c1?b1:c1));\n\
                 \x20   return (uint32_t)(uint16_t)m0 | ((uint32_t)(uint16_t)m1 << 16);"
            )
        } else {
            format!("{c_ty} ab = (a {cmp} b) ? a : b; return (ab {cmp} c) ? ab : c;")
        };
        let _ = writeln!(
            out,
            "SF_HD {c_ty} sf_{op_name}3_{suf}({c_ty} a, {c_ty} b, {c_ty} c) {{\n\
             #if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900\n\x20   return __vi{op_name}3_{suf}(a, b, c);\n\
             #else\n\x20   {fallback}\n#endif\n}}"
        );
    }
    let sort2_body = if s16x2 {
        format!("const {c_ty} lo = sf_min3_{suf}(a, b, b), hi = sf_max3_{suf}(a, b, b); a = lo; b = hi;")
    } else {
        format!("const {c_ty} lo = (a < b) ? a : b, hi = (a < b) ? b : a; a = lo; b = hi;")
    };
    let _ = writeln!(
        out,
        "SF_HD void sf_sort3_{suf}({c_ty}& a, {c_ty}& b, {c_ty}& c) {{\n\
         \x20   const {c_ty} lo = sf_min3_{suf}(a, b, c), hi = sf_max3_{suf}(a, b, c);\n\
         \x20   const {c_ty} mid = (a ^ b ^ c) ^ (lo ^ hi); a = lo; b = mid; c = hi;\n}}\n\
         SF_HD void sf_sort2_{suf}({c_ty}& a, {c_ty}& b) {{ {sort2_body} }}\n\
         #endif // {guard}\n"
    );
}

pub(super) fn emit_cuda_dpx(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let raw_layers = match &rec.kind {
        NetworkKind::Dpx { layers } => layers.clone(),
        _ => fuse_classical_to_dpx(rec.n, &rec.to_classical_gates()?.0),
    };
    let (live_layers, s3, s2, insns) = analyze_dpx_liveness(rec.n, &raw_layers, &rec.live_outputs);
    let cost = format!(
        "D = {} layers, {s3}x Sort3 + {s2}x Sort2, live DPX insns = {insns} ({})",
        live_layers.len(),
        opts.dpx_mode.label()
    );
    let mut out = c_header(EmitTarget::CudaDpx, rec, &cost);
    out.push_str(
        "#pragma once\n#include <cstdint>\n#include <cstring>\n\n\
         #ifndef __CUDACC__\n#define SF_HD inline\n#else\n#define SF_HD __device__ __forceinline__\n#endif\n\n",
    );

    match opts.dpx_mode {
        DpxDataType::Int32 | DpxDataType::Float32Sortable => {
            emit_dpx_helpers(&mut out, "SF_DPX_HELPERS_S32", "int32_t", "s32", false);
            if opts.dpx_mode == DpxDataType::Float32Sortable {
                out.push_str(
                    "#ifndef SF_DPX_HELPERS_F32\n#define SF_DPX_HELPERS_F32\n\
                     SF_HD int32_t sf_float_to_sortable_i32(float f) {\n\
                     \x20   int32_t u;\n#if defined(__CUDA_ARCH__)\n\x20   u = __float_as_int(f);\n\
                     #else\n\x20   std::memcpy(&u, &f, sizeof(u));\n#endif\n\
                     \x20   return u ^ ((u >> 31) & 0x7FFFFFFF);\n}\n\
                     SF_HD float sf_sortable_i32_to_float(int32_t u) {\n\
                     \x20   u ^= ((u >> 31) & 0x7FFFFFFF);\n#if defined(__CUDA_ARCH__)\n\x20   return __int_as_float(u);\n\
                     #else\n\x20   float f; std::memcpy(&f, &u, sizeof(f)); return f;\n#endif\n}\n\
                     #endif // SF_DPX_HELPERS_F32\n\n",
                );
            }
        }
        DpxDataType::Uint32 | DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16 => {
            emit_dpx_helpers(&mut out, "SF_DPX_HELPERS_U32", "uint32_t", "u32", false);
            if let Some((tag, guard)) = match opts.dpx_mode {
                DpxDataType::PackedFp16Idx16 => Some(("fp16", "SF_DPX_HELPERS_FP16_KV")),
                DpxDataType::PackedBf16Idx16 => Some(("bf16", "SF_DPX_HELPERS_BF16_KV")),
                _ => None,
            } {
                let _ = writeln!(
                    out,
                    "#ifndef {guard}\n#define {guard}\n\
                     SF_HD uint32_t sf_pack_{tag}_kv(uint16_t raw_bits, uint16_t idx) {{\n\
                     \x20   const uint16_t ord = (raw_bits & 0x8000u) ? static_cast<uint16_t>(~raw_bits) : static_cast<uint16_t>(raw_bits ^ 0x8000u);\n\
                     \x20   return (static_cast<uint32_t>(ord) << 16) | static_cast<uint32_t>(idx);\n}}\n\
                     SF_HD void sf_unpack_{tag}_kv(uint32_t kv, uint16_t& raw_bits, uint16_t& idx) {{\n\
                     \x20   const uint16_t ord = static_cast<uint16_t>(kv >> 16);\n\
                     \x20   raw_bits = (ord & 0x8000u) ? static_cast<uint16_t>(ord ^ 0x8000u) : static_cast<uint16_t>(~ord);\n\
                     \x20   idx = static_cast<uint16_t>(kv & 0xFFFFu);\n}}\n#endif // {guard}\n"
                );
            }
        }
        DpxDataType::S16x2 => {
            emit_dpx_helpers(&mut out, "SF_DPX_HELPERS_S16X2", "uint32_t", "s16x2", true);
        }
    }

    let (reg_ty, suf) = match opts.dpx_mode {
        DpxDataType::Int32 | DpxDataType::Float32Sortable => ("int32_t", "s32"),
        DpxDataType::Uint32 | DpxDataType::PackedFp16Idx16 | DpxDataType::PackedBf16Idx16 => ("uint32_t", "u32"),
        DpxDataType::S16x2 => ("uint32_t", "s16x2"),
    };
    let packed_tag = match opts.dpx_mode {
        DpxDataType::PackedFp16Idx16 => Some("fp16"),
        DpxDataType::PackedBf16Idx16 => Some("bf16"),
        _ => None,
    };

    if opts.dpx_mode == DpxDataType::Float32Sortable {
        let _ = writeln!(
            out,
            "SF_HD void {fn_name}(float x[{}]) {{\n\
             \x20   int32_t v[{}]; for (int i = 0; i < {}; ++i) v[i] = sf_float_to_sortable_i32(x[i]);",
            rec.n, rec.n, rec.n
        );
    } else if let Some(tag) = packed_tag {
        let _ = writeln!(
            out,
            "SF_HD void {fn_name}(uint16_t raw_scores[{}], uint16_t indices[{}]) {{\n\
             \x20   uint32_t v[{}]; for (int i = 0; i < {}; ++i) v[i] = sf_pack_{tag}_kv(raw_scores[i], indices[i]);",
            rec.n, rec.n, rec.n, rec.n
        );
    } else {
        let _ = writeln!(out, "SF_HD void {fn_name}({reg_ty} v[{}]) {{", rec.n);
    }

    for (li, ly) in live_layers.iter().enumerate() {
        let _ = writeln!(out, "    // DPX Layer {li} ({} parallel gates)", ly.len());
        for g in ly {
            match g.op {
                DpxOp::Sort2(a, b) => match g.live_mask {
                    3 => { let _ = writeln!(out, "    sf_sort2_{suf}(v[{a}], v[{b}]);"); }
                    1 => { let _ = writeln!(out, "    v[{a}] = sf_min3_{suf}(v[{a}], v[{b}], v[{b}]); // Half-CE min"); }
                    2 => { let _ = writeln!(out, "    v[{b}] = sf_max3_{suf}(v[{a}], v[{b}], v[{b}]); // Half-CE max"); }
                    _ => {}
                },
                DpxOp::Sort3(a, b, c) => match g.live_mask {
                    7 | 3 | 6 => { let _ = writeln!(out, "    sf_sort3_{suf}(v[{a}], v[{b}], v[{c}]);"); }
                    1 => { let _ = writeln!(out, "    v[{a}] = sf_min3_{suf}(v[{a}], v[{b}], v[{c}]); // 1-insn VIMNMX3 min3"); }
                    4 => { let _ = writeln!(out, "    v[{c}] = sf_max3_{suf}(v[{a}], v[{b}], v[{c}]); // 1-insn VIMNMX3 max3"); }
                    5 => {
                        let _ = writeln!(
                            out,
                            "    {{ {reg_ty} lo = sf_min3_{suf}(v[{a}], v[{b}], v[{c}]), hi = sf_max3_{suf}(v[{a}], v[{b}], v[{c}]); v[{a}] = lo; v[{c}] = hi; }} // 2-insn min3+max3"
                        );
                    }
                    2 => {
                        let _ = writeln!(
                            out,
                            "    {{ {reg_ty} lo = sf_min3_{suf}(v[{a}], v[{b}], v[{c}]), hi = sf_max3_{suf}(v[{a}], v[{b}], v[{c}]); v[{b}] = (v[{a}] ^ v[{b}] ^ v[{c}]) ^ (lo ^ hi); }} // 4-insn med3 (VIMNMX3 min/max + 2x LOP3.LUT 0x96)"
                        );
                    }
                    _ => {}
                },
            }
        }
    }

    if opts.dpx_mode == DpxDataType::Float32Sortable {
        let _ = writeln!(out, "    for (int i = 0; i < {}; ++i) x[i] = sf_sortable_i32_to_float(v[i]);", rec.n);
    } else if let Some(tag) = packed_tag {
        let _ = writeln!(out, "    for (int i = 0; i < {}; ++i) sf_unpack_{tag}_kv(v[i], raw_scores[i], indices[i]);", rec.n);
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
    if let Some((lanes, layers)) = extract_xor_layers(rec, 64, |l| {
        format!("triton XOR lowering supports up to 64 lanes (got {l})")
    })? {
        let cost = format!(
            "D = {} algebraic XOR-butterfly stages on N = {lanes} lanes (pure tl.minimum/tl.maximum)",
            layers.len()
        );
        let mut out = py_header(EmitTarget::Triton, rec, &cost);
        out.push_str("import triton\nimport triton.language as tl\n\n\n");
        let split64 = lanes > 32;
        // Always use unsigned 32-bit shifts in [0, 31] (zero int32 shift-by->=32 UB and zero int64 overflow).
        let (params, mask_body) = if split64 {
            (
                "dir_lo: tl.constexpr, dir_hi: tl.constexpr",
                "    in_hi = u_idx >= 32\n\
                 \x20   shift = tl.where(in_hi, u_idx - 32, u_idx)\n\
                 \x20   m_lo = tl.full([N], dir_lo, dtype=tl.uint32)\n\
                 \x20   m_hi = tl.full([N], dir_hi, dtype=tl.uint32)\n\
                 \x20   take_max = tl.where(in_hi, (m_hi >> shift) & 1, (m_lo >> shift) & 1) != 0",
            )
        } else {
            (
                "dir_lo: tl.constexpr",
                "    m_lo = tl.full([N], dir_lo, dtype=tl.uint32)\n\
                 \x20   take_max = ((m_lo >> u_idx) & 1) != 0",
            )
        };
        let _ = writeln!(
            out,
            "@triton.jit\n\
             def {fn_name}_xor_stage(x, xor_mask: tl.constexpr, {params}, N: tl.constexpr):\n\
             \x20   \"\"\"Algebraic XOR-butterfly lowering: pairs lane i with i ^ xor_mask.\"\"\"\n\
             \x20   idx = tl.arange(0, N)\n\
             \x20   p = tl.gather(x, idx ^ xor_mask, axis=0)\n\
             \x20   lo, hi = tl.minimum(x, p), tl.maximum(x, p)\n\
             \x20   u_idx = idx.to(tl.uint32)\n\
             {mask_body}\n\
             \x20   return tl.where(take_max, hi, lo)\n\n\n\
             @triton.jit\n\
             def {fn_name}(x):\n\
             \x20   \"\"\"Verified {lanes}-lane Triton network ({} stages).\"\"\"",
            layers.len()
        );
        for (li, ly) in layers.iter().enumerate() {
            let (lo32, hi32) = ((ly.dir_mask & 0xFFFF_FFFF) as u32, (ly.dir_mask >> 32) as u32);
            if split64 {
                let _ = writeln!(
                    out,
                    "    x = {fn_name}_xor_stage(x, {}, 0x{lo32:08x}, 0x{hi32:08x}, {lanes})  # Stage {li}",
                    ly.mask
                );
            } else {
                let _ = writeln!(
                    out,
                    "    x = {fn_name}_xor_stage(x, {}, 0x{lo32:08x}, {lanes})  # Stage {li}",
                    ly.mask
                );
            }
        }
        if !rec.live_outputs.is_empty() && rec.live_outputs.len() < lanes {
            let lo_s = *rec.live_outputs.iter().min().unwrap_or(&0);
            let lo_e = *rec.live_outputs.iter().max().unwrap_or(&(lanes - 1));
            let _ = writeln!(out, "    # Live outputs reside in lanes [{lo_s}..={lo_e}]");
        }
        out.push_str("    return x\n");
        return Ok(out);
    }

    let (live_gates, stats) = rec.effective_liveness()?;
    let cost = format_liveness_cost("", &stats, "tl.minimum/tl.maximum ops");
    let mut out = py_header(EmitTarget::Triton, rec, &cost);
    out.push_str("import triton\nimport triton.language as tl\n\n\n");
    let args: Vec<String> = (0..rec.n).map(|i| format!("v{i}")).collect();
    let _ = writeln!(
        out,
        "@triton.jit\ndef {fn_name}({}):\n\
         \x20   \"\"\"Branchless Triton SSA comparator network with Half-CE dead-output pruning.\"\"\"",
        args.join(", ")
    );
    emit_half_ce_gates(
        &mut out,
        &live_gates,
        |o, a, b| { let _ = writeln!(o, "    v{a}, v{b} = tl.minimum(v{a}, v{b}), tl.maximum(v{a}, v{b})"); },
        |o, a, b| { let _ = writeln!(o, "    v{a} = tl.minimum(v{a}, v{b})  # Half-CE min"); },
        |o, a, b| { let _ = writeln!(o, "    v{b} = tl.maximum(v{a}, v{b})  # Half-CE max"); },
    );
    let ret: Vec<String> = if rec.live_outputs.is_empty() {
        args
    } else {
        rec.live_outputs.iter().map(|w| format!("v{w}")).collect()
    };
    let _ = writeln!(out, "    return {}", ret.join(", "));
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
    let dialect = GpuXorDialect {
        target: EmitTarget::Metal,
        preamble: "#include <metal_stdlib>\nusing namespace metal;\n\n",
        qual: "inline",
        idx_ty: "uint",
        lane_ty: "uint",
        ref_prefix: "thread ",
        shfl: GpuShfl::Metal,
        is_64bit: false,
        use_minmax_fn: true,
        cost_suffix: "Apple Silicon 32-lane SIMDgroup",
        shfl_label: "simd_shuffle_xor",
    };

    if let Some((lanes, layers)) = extract_xor_layers(rec, 32, |l| {
        format!("Metal SIMDgroup width is 32 lanes (got {l}); use hip-wave64 for 64 lanes")
    })? {
        return Ok(dialect.emit_xor(rec, fn_name, opts, lanes, &layers));
    }

    dialect.emit_general_partner(rec, fn_name, opts)
}

// ============================================================================
// Target 5: `hip-wave64` — AMD ROCm/HIP 64-lane Wavefront (CDNA / MI300X)
// ============================================================================

pub(super) fn emit_hip_wave64(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
    let (lanes, layers) = extract_xor_layers(rec, 64, |l| {
        format!("hip-wave64 supports up to 64 lanes (got {l})")
    })?
    .ok_or_else(|| {
        format!(
            "record '{}' is not a Pure-XOR 64-lane wavefront network; hip-wave64 expects Pure-XOR layers",
            rec.source_path
        )
    })?;
    let width = if lanes <= 32 { 32 } else { 64 };
    let cost_suffix = format!("AMD CDNA / MI300X wave{width}");
    let shfl_label = format!("__shfl_xor(..., {width})");
    let dialect = GpuXorDialect {
        target: EmitTarget::HipWave64,
        preamble: "#pragma once\n#include <cstdint>\n\
                   #ifdef __HIPCC__\n#include <hip/hip_runtime.h>\n#define SF_HIP_DEV __device__ __forceinline__\n\
                   #else\n#define SF_HIP_DEV inline\n#endif\n\n",
        qual: "SF_HIP_DEV",
        idx_ty: "uint32_t",
        lane_ty: "uint32_t",
        ref_prefix: "",
        shfl: GpuShfl::Hip(width),
        is_64bit: true,
        use_minmax_fn: false,
        cost_suffix: &cost_suffix,
        shfl_label: &shfl_label,
    };
    Ok(dialect.emit_xor(rec, fn_name, opts, lanes, &layers))
}
