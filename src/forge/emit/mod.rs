//! Universal Verified Codelet Compiler (`sortforge emit`).
//!
//! Compiles any verified `sortforge` JSON network record (`optimal_sort`, `world_records`,
//! `dpx`, `warp/cagra`, `warp/ilp`, `wave64`, `stream`, `tier`, `crossbar`, `oblivious`,
//! `ckks`, `window`, `pqc`) into drop-in hardware & cryptographic codelets across
//! **11 target families (13 concrete targets)**:
//! `cuda-xor`, `cuda-dpx`, `triton`, `metal`, `hip-wave64`, `avx2`, `avx512`, `neon`,
//! `scalar-cpp`, `scalar-rust`, `tfhe-rs`, `ckks-heir`, and `mp-spdz`.

mod cpu;
mod crypto;
mod gpu;
mod parse;

use std::fs;

use self::parse::ParsedRecord;

// ============================================================================
// Public Target & Options API
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EmitTarget {
    CudaXor,
    CudaDpx,
    Triton,
    Metal,
    HipWave64,
    Avx2,
    Avx512,
    Neon,
    ScalarCpp,
    ScalarRust,
    TfheRs,
    CkksHeir,
    MpSpdz,
}

impl EmitTarget {
    pub const ALL: &'static [EmitTarget] = &[
        Self::CudaXor, Self::CudaDpx, Self::Triton, Self::Metal, Self::HipWave64, Self::Avx2,
        Self::Avx512, Self::Neon, Self::ScalarCpp, Self::ScalarRust, Self::TfheRs, Self::CkksHeir,
        Self::MpSpdz,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::CudaXor => "cuda-xor",
            Self::CudaDpx => "cuda-dpx",
            Self::Triton => "triton",
            Self::Metal => "metal",
            Self::HipWave64 => "hip-wave64",
            Self::Avx2 => "avx2",
            Self::Avx512 => "avx512",
            Self::Neon => "neon",
            Self::ScalarCpp => "scalar-cpp",
            Self::ScalarRust => "scalar-rust",
            Self::TfheRs => "tfhe-rs",
            Self::CkksHeir => "ckks-heir",
            Self::MpSpdz => "mp-spdz",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "cuda-xor" | "cuda_xor" | "cuda" | "warp" => Ok(Self::CudaXor),
            "cuda-dpx" | "cuda_dpx" | "dpx" => Ok(Self::CudaDpx),
            "triton" => Ok(Self::Triton),
            "metal" | "msl" => Ok(Self::Metal),
            "hip-wave64" | "hip_wave64" | "hip" | "wave64" | "rocm" => Ok(Self::HipWave64),
            "avx2" => Ok(Self::Avx2),
            "avx512" | "avx-512" | "avx_512" => Ok(Self::Avx512),
            "neon" | "aarch64" | "arm64" => Ok(Self::Neon),
            "scalar-cpp" | "scalar_cpp" | "cpp" | "c++" => Ok(Self::ScalarCpp),
            "scalar-rust" | "scalar_rust" | "rust" | "rs" => Ok(Self::ScalarRust),
            "tfhe-rs" | "tfhe_rs" | "tfhe" => Ok(Self::TfheRs),
            "ckks-heir" | "ckks_heir" | "ckks" | "heir" | "mlir" => Ok(Self::CkksHeir),
            "mp-spdz" | "mp_spdz" | "mpspdz" | "spdz" => Ok(Self::MpSpdz),
            other => Err(format!(
                "unknown emit target '{other}' (expected one of: cuda-xor, cuda-dpx, triton, metal, \
                 hip-wave64, avx2, avx512, neon, scalar-cpp, scalar-rust, tfhe-rs, ckks-heir, mp-spdz)"
            )),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DpxDataType {
    Int32,
    Uint32,
    Float32Sortable,
    PackedFp16Idx16,
    PackedBf16Idx16,
    S16x2,
}

impl DpxDataType {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "i32" | "int32" | "int32_t" => Ok(Self::Int32),
            "u32" | "uint32" | "uint32_t" => Ok(Self::Uint32),
            "f32" | "float" | "float32" | "sortable-float" => Ok(Self::Float32Sortable),
            "fp16-kv" | "f16-kv" | "fp16_idx16" | "half-kv" => Ok(Self::PackedFp16Idx16),
            "bf16-kv" | "bf16_idx16" => Ok(Self::PackedBf16Idx16),
            "s16x2" | "i16x2" => Ok(Self::S16x2),
            other => Err(format!(
                "unknown DPX data mode '{other}' (expected: i32, u32, f32, fp16-kv, bf16-kv, s16x2)"
            )),
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Int32 => "int32_t",
            Self::Uint32 => "uint32_t",
            Self::Float32Sortable => "float (IEEE-754 order-preserving bitcast)",
            Self::PackedFp16Idx16 => "packed (fp16 score, uint16_t idx) in uint32_t",
            Self::PackedBf16Idx16 => "packed (bf16 score, uint16_t idx) in uint32_t",
            Self::S16x2 => "s16x2 dual-lane packed int16x2",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Avx2Mode {
    Auto,
    CayleyTop8,
    Transposed8,
    SingleReg1x8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CkksFormat {
    Both,
    HeirMlir,
    OpenFhePython,
}

#[derive(Clone, Debug)]
pub struct EmitOptions {
    pub fn_name: Option<String>,
    pub value_type: Option<String>,
    pub with_indices: bool,
    pub dpx_mode: DpxDataType,
    pub avx2_mode: Avx2Mode,
    pub ckks_format: CkksFormat,
    pub live_outputs: Option<Vec<usize>>,
    pub annotate_ilp: bool,
}

impl Default for EmitOptions {
    fn default() -> Self {
        Self {
            fn_name: None,
            value_type: None,
            with_indices: false,
            dpx_mode: DpxDataType::Int32,
            avx2_mode: Avx2Mode::Auto,
            ckks_format: CkksFormat::Both,
            live_outputs: None,
            annotate_ilp: true,
        }
    }
}

pub fn emit_codelet(target: EmitTarget, json_path: &str, opts: EmitOptions) -> Result<String, String> {
    let json_src =
        fs::read_to_string(json_path).map_err(|e| format!("failed to read '{json_path}': {e}"))?;
    emit_codelet_from_str(target, &json_src, json_path, opts)
}

pub fn emit_codelet_from_str(
    target: EmitTarget,
    json_src: &str,
    source_label: &str,
    opts: EmitOptions,
) -> Result<String, String> {
    let mut rec = parse::parse_record(json_src, source_label)?;
    if let Some(ref live) = opts.live_outputs {
        rec.override_live_outputs(live.clone());
    }
    let fn_name = opts
        .fn_name
        .clone()
        .unwrap_or_else(|| sanitize_ident(&rec.default_stem));

    match target {
        EmitTarget::CudaXor => gpu::emit_cuda_xor(&rec, &fn_name, &opts),
        EmitTarget::CudaDpx => gpu::emit_cuda_dpx(&rec, &fn_name, &opts),
        EmitTarget::Triton => gpu::emit_triton(&rec, &fn_name, &opts),
        EmitTarget::Metal => gpu::emit_metal(&rec, &fn_name, &opts),
        EmitTarget::HipWave64 => gpu::emit_hip_wave64(&rec, &fn_name, &opts),
        EmitTarget::Avx2 => cpu::emit_avx2(&rec, &fn_name, &opts),
        EmitTarget::Avx512 => cpu::emit_avx512(&rec, &fn_name, &opts),
        EmitTarget::Neon => cpu::emit_neon(&rec, &fn_name, &opts),
        EmitTarget::ScalarCpp => cpu::emit_scalar_cpp(&rec, &fn_name, &opts),
        EmitTarget::ScalarRust => cpu::emit_scalar_rust(&rec, &fn_name, &opts),
        EmitTarget::TfheRs => crypto::emit_tfhe_rs(&rec, &fn_name, &opts),
        EmitTarget::CkksHeir => crypto::emit_ckks_heir(&rec, &fn_name, &opts),
        EmitTarget::MpSpdz => crypto::emit_mp_spdz(&rec, &fn_name, &opts),
    }
}

// ============================================================================
// Unified Comparator Network IR + Half-CE Backward Liveness Analyzer
// ============================================================================

/// Directed comparator: wire `lo` receives `min(w[lo], w[hi])`, wire `hi` receives `max(w[lo], w[hi])`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DirCe {
    pub lo: usize,
    pub hi: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CeLiveness {
    Full,
    MinOnly,
    MaxOnly,
    Dead,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnnotatedCe {
    pub ce: DirCe,
    pub kind: CeLiveness,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct LivenessStats {
    pub total_input_ces: usize,
    pub full_ces: usize,
    pub half_min_ces: usize,
    pub half_max_ces: usize,
    pub dead_pruned_ces: usize,
    pub live_depth: usize,
}

impl LivenessStats {
    pub const fn half_ces(&self) -> usize {
        self.half_min_ces + self.half_max_ces
    }
    pub const fn live_ces(&self) -> usize {
        self.full_ces + self.half_ces()
    }
    pub const fn ops_2f_plus_h(&self) -> usize {
        2 * self.full_ces + self.half_ces()
    }
}

fn sanitize_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for (idx, ch) in s.chars().enumerate() {
        let c = if ch.is_ascii_alphanumeric() || ch == '_' {
            ch.to_ascii_lowercase()
        } else {
            '_'
        };
        if idx == 0 && c.is_ascii_digit() {
            out.push_str("sf_");
        }
        out.push(c);
    }
    if out.is_empty() { "sortforge_net".into() } else { out }
}

// ============================================================================
// Shared Provenance Header & Half-CE Emission Helpers
// ============================================================================

fn emit_header(p: &str, target: EmitTarget, rec: &ParsedRecord, cost: &str) -> String {
    format!(
        "{p} ============================================================================\n\
         {p} Generated by `sortforge emit --target {}`\n\
         {p} Source : {} ({})\n\
         {p} Task   : {} | Model: {} | N = {}\n\
         {p} Cost   : {cost}\n\
         {p} Proof  : {}\n\
         {p} ============================================================================\n",
        target.name(), rec.source_path, rec.name, rec.task, rec.model, rec.n, rec.proof
    )
}

fn c_header(target: EmitTarget, rec: &ParsedRecord, cost: &str) -> String {
    emit_header("//", target, rec, cost)
}

fn py_header(target: EmitTarget, rec: &ParsedRecord, cost: &str) -> String {
    emit_header("#", target, rec, cost)
}

fn format_liveness_cost(prefix: &str, stats: &LivenessStats, op_unit: &str) -> String {
    if prefix.is_empty() {
        format!(
            "F = {}, H = {} (H_min={}, H_max={}), dead pruned = {}, 2F+H = {} {op_unit}, D = {}",
            stats.full_ces, stats.half_ces(), stats.half_min_ces, stats.half_max_ces,
            stats.dead_pruned_ces, stats.ops_2f_plus_h(), stats.live_depth
        )
    } else {
        format!(
            "{prefix}: F = {}, H = {} (2F+H = {} {op_unit}, dead pruned = {}), D = {}",
            stats.full_ces, stats.half_ces(), stats.ops_2f_plus_h(),
            stats.dead_pruned_ces, stats.live_depth
        )
    }
}

fn emit_half_ce_gates(
    out: &mut String,
    gates: &[AnnotatedCe],
    mut emit_full: impl FnMut(&mut String, usize, usize),
    mut emit_min: impl FnMut(&mut String, usize, usize),
    mut emit_max: impl FnMut(&mut String, usize, usize),
) {
    for g in gates {
        match g.kind {
            CeLiveness::Full => emit_full(out, g.ce.lo, g.ce.hi),
            CeLiveness::MinOnly => emit_min(out, g.ce.lo, g.ce.hi),
            CeLiveness::MaxOnly => emit_max(out, g.ce.lo, g.ce.hi),
            CeLiveness::Dead => {}
        }
    }
}

// ============================================================================
// Unit Tests (Liveness, Exact Algebra, Functional Lowering, All 13 Targets)
// ============================================================================

