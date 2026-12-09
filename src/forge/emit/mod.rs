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

#[cfg(test)]
pub use self::parse::analyze_half_ce_liveness;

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

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::crypto::decompose_ckks_layers;
    use super::parse::{analyze_dpx_liveness, parse_record, split_annotated_layers, DpxOp};
    use super::*;

    fn eval_classical(n: usize, gates: &[AnnotatedCe], input: &[i32]) -> Vec<i32> {
        let mut v = input.to_vec();
        assert_eq!(v.len(), n);
        for g in gates {
            let (a, b) = (v[g.ce.lo], v[g.ce.hi]);
            match g.kind {
                CeLiveness::Full => { v[g.ce.lo] = a.min(b); v[g.ce.hi] = a.max(b); }
                CeLiveness::MinOnly => v[g.ce.lo] = a.min(b),
                CeLiveness::MaxOnly => v[g.ce.hi] = a.max(b),
                CeLiveness::Dead => {}
            }
        }
        v
    }

    fn eval_dir(n: usize, gates: &[DirCe], input: &[i32]) -> Vec<i32> {
        let mut v = input.to_vec();
        for g in gates {
            let (a, b) = (v[g.lo], v[g.hi]);
            v[g.lo] = a.min(b);
            v[g.hi] = a.max(b);
        }
        assert_eq!(v.len(), n);
        v
    }

    fn rand_vec(seed: &mut u64, n: usize, binary: bool) -> Vec<i32> {
        (0..n)
            .map(|_| {
                *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                if binary { ((*seed >> 63) & 1) as i32 } else { ((*seed >> 40) as i32) % 100 }
            })
            .collect()
    }

    #[test]
    fn test_half_ce_liveness_and_window_functional() {
        // 1. halfce_median_11: explicit_kinds honored, WAR-free depth, exhaustive 2^11 0-1 check
        let p11 = "experimental/records/crossbar/halfce_median_11.json";
        if Path::new(p11).exists() {
            let rec = parse_record(&fs::read_to_string(p11).unwrap(), p11).unwrap();
            let (ann, st) = rec.effective_liveness().unwrap();
            assert_eq!((rec.n, st.full_ces, st.half_ces(), st.ops_2f_plus_h(), st.dead_pruned_ces), (11, 18, 10, 46, 0));
            assert_eq!(st.live_depth, split_annotated_layers(11, &ann).len());
            for x in 0u32..(1u32 << 11) {
                let inp: Vec<i32> = (0..11).map(|i| ((x >> i) & 1) as i32).collect();
                assert_eq!(eval_classical(11, &ann, &inp)[5], i32::from(x.count_ones() >= 6));
            }
        }

        // 2. 1D_W11_2new & 2D_3x3 exhaustive 64-state 0-1 verification
        let pw11 = "experimental/records/window/1D_W11_2new_L5_D3.json";
        if Path::new(pw11).exists() {
            let rec = parse_record(&fs::read_to_string(pw11).unwrap(), pw11).unwrap();
            let (ann, st) = rec.effective_liveness().unwrap();
            assert_eq!((st.full_ces, st.half_ces(), st.ops_2f_plus_h(), st.live_depth), (1, 4, 6, 3));
            assert_eq!(st.live_depth, split_annotated_layers(11, &ann).len());
        }
        let p2d = "experimental/records/window/2D_3x3_L10_D5.json";
        if Path::new(p2d).exists() {
            let rec = parse_record(&fs::read_to_string(p2d).unwrap(), p2d).unwrap();
            let (ann, st) = rec.effective_liveness().unwrap();
            assert_eq!((st.full_ces, st.half_ces(), st.ops_2f_plus_h()), (2, 8, 12));
            assert_eq!(st.live_depth, split_annotated_layers(9, &ann).len());
            let runs = [[0, 0, 0], [0, 0, 1], [0, 1, 1], [1, 1, 1]];
            for r0 in runs {
                for r1 in runs {
                    for r2 in runs {
                        let inp: Vec<i32> = r0.into_iter().chain(r1).chain(r2).collect();
                        let mut sorted = inp.clone();
                        sorted.sort();
                        assert_eq!(eval_classical(9, &ann, &inp)[4], sorted[4]);
                    }
                }
            }
        }

        // 3. Dead-gate pruning + WAR hazard depth check
        let gates = [
            DirCe { lo: 0, hi: 1 }, DirCe { lo: 2, hi: 3 }, DirCe { lo: 0, hi: 2 },
            DirCe { lo: 1, hi: 3 }, DirCe { lo: 1, hi: 2 },
        ];
        let (ann, st) = analyze_half_ce_liveness(4, &gates, &[0]);
        assert_eq!((st.dead_pruned_ces, st.full_ces, st.half_min_ces, st.ops_2f_plus_h()), (2, 0, 3, 3));
        assert_eq!(st.live_depth, split_annotated_layers(4, &ann).len());
        for x in 0u32..16 {
            let inp: Vec<i32> = (0..4).map(|i| ((x >> i) & 1) as i32).collect();
            assert_eq!(eval_classical(4, &ann, &inp)[0], *inp.iter().min().unwrap());
        }
        let (war_ann, war_st) = analyze_half_ce_liveness(3, &[DirCe { lo: 0, hi: 1 }, DirCe { lo: 1, hi: 2 }], &[0, 1]);
        assert_eq!(war_st.live_depth, 2);
        assert_eq!(war_st.live_depth, split_annotated_layers(3, &war_ann).len());
    }

    #[test]
    fn test_functional_lowering_sort_ilp_simd2_neon() {
        let mut seed = 0xCAFE_BABE_1234_5678u64;

        // Sort_10 exhaustive 2^10
        let p_s10 = "data/optimal_sort/Sort_10_29_8.json";
        if Path::new(p_s10).exists() {
            let (gates, _) = parse_record(&fs::read_to_string(p_s10).unwrap(), p_s10).unwrap().to_classical_gates().unwrap();
            for x in 0u32..(1u32 << 10) {
                let inp: Vec<i32> = (0..10).map(|i| ((x >> i) & 1) as i32).collect();
                let mut want = inp.clone(); want.sort();
                assert_eq!(eval_dir(10, &gates, &inp), want);
            }
        }

        // ilp_16x2_sort32_S10
        let p_ilp2 = "experimental/records/warp/ilp/ilp_16x2_sort32_S10.json";
        if Path::new(p_ilp2).exists() {
            let (gates, _) = parse_record(&fs::read_to_string(p_ilp2).unwrap(), p_ilp2).unwrap().to_classical_gates().unwrap();
            for t in 0..250 {
                let inp = rand_vec(&mut seed, 32, t < 125);
                let mut want = inp.clone(); want.sort();
                assert_eq!(eval_dir(32, &gates, &inp), want);
            }
        }

        // ilp_32x4_topk8_S8 (non-empty 4-way lowering + fixed CUDA emitter)
        let p_ilp4 = "experimental/records/warp/ilp/ilp_32x4_topk8_S8.json";
        if Path::new(p_ilp4).exists() {
            let (gates, _) = parse_record(&fs::read_to_string(p_ilp4).unwrap(), p_ilp4).unwrap().to_classical_gates().unwrap();
            assert!(!gates.is_empty());
            for t in 0..160 {
                let inp = rand_vec(&mut seed, 128, t < 80);
                let out = eval_dir(128, &gates, &inp);
                let mut want = inp.clone(); want.sort();
                let (mut b8, mut t8) = (out[..8].to_vec(), out[120..128].to_vec());
                b8.sort(); t8.sort();
                assert_eq!(b8, want[..8]);
                assert_eq!(t8, want[120..128]);
            }
            let cuda = emit_codelet(EmitTarget::CudaXor, p_ilp4, EmitOptions::default()).unwrap();
            assert!(!cuda.contains("(lane &") && cuda.contains("lane > (lane ^") && cuda.contains("v[3 - r]"));
        }

        // simd2_2x8_topk8_r8_1cross + neon_4x4_topk8_p4 + neon_4x4_median_p8 + neon_2x4_median_p6 (Half-CE!)
        for path in [
            "experimental/records/tier/simd2_2x8_topk8_r8_1cross.json",
            "experimental/records/crossbar/neon_4x4_topk8_p4.json",
        ] {
            if !Path::new(path).exists() { continue; }
            let (ann, _) = parse_record(&fs::read_to_string(path).unwrap(), path).unwrap().effective_liveness().unwrap();
            for t in 0..300 {
                let inp = rand_vec(&mut seed, 16, t < 150);
                let mut want = inp.clone(); want.sort();
                let mut got8 = eval_classical(16, &ann, &inp)[..8].to_vec();
                got8.sort();
                assert_eq!(got8, want[..8], "Top-8 mismatch on {path}");
            }
        }
        let p_n4_med = "experimental/records/crossbar/neon_4x4_median_p8.json";
        if Path::new(p_n4_med).exists() {
            let (ann, _) = parse_record(&fs::read_to_string(p_n4_med).unwrap(), p_n4_med).unwrap().effective_liveness().unwrap();
            for x in (0u32..(1u32 << 16)).step_by(29) {
                let inp: Vec<i32> = (0..16).map(|i| ((x >> i) & 1) as i32).collect();
                let mut want = inp.clone(); want.sort();
                let out = eval_classical(16, &ann, &inp);
                assert_eq!([out[7], out[8]], [want[7], want[8]]);
            }
        }
        let p_n2_med = "experimental/records/crossbar/neon_2x4_median_p6.json";
        if Path::new(p_n2_med).exists() {
            let (ann, _) = parse_record(&fs::read_to_string(p_n2_med).unwrap(), p_n2_med).unwrap().effective_liveness().unwrap();
            for x in 0u32..256 {
                let inp: Vec<i32> = (0..8).map(|i| ((x >> i) & 1) as i32).collect();
                let mut want = inp.clone(); want.sort();
                let out = eval_classical(8, &ann, &inp);
                let mut got = [out[3], out[4]]; got.sort();
                assert_eq!(got, [want[3], want[4]]);
            }
        }
    }

    #[test]
    fn test_triton64_gpu_guards_dpx_med3_and_avx2_modes() {
        let p_w64 = "experimental/records/wave64/W64_MMerge_16x4_Top4_D10.json";
        if Path::new(p_w64).exists() {
            let tr = emit_codelet(EmitTarget::Triton, p_w64, EmitOptions::default()).unwrap();
            assert!(!tr.contains(">> idx") && tr.contains("dtype=tl.uint32") && tr.contains("dir_hi"));
        }
        let p_s10 = "data/optimal_sort/Sort_10_29_8.json";
        if Path::new(p_s10).exists() {
            let cu = emit_codelet(EmitTarget::CudaXor, p_s10, EmitOptions::default()).unwrap();
            assert!(cu.contains("lane < 10u") && cu.contains("0x000003ffu"));
            let cu_kv = emit_codelet(EmitTarget::CudaXor, p_s10, EmitOptions { with_indices: true, ..Default::default() }).unwrap();
            assert!(cu_kv.contains("p_idx"));
            assert!(emit_codelet(EmitTarget::Metal, p_s10, EmitOptions::default()).unwrap().contains("lane < 10u"));
            assert!(emit_codelet(EmitTarget::Avx2, p_s10, EmitOptions { avx2_mode: Avx2Mode::CayleyTop8, ..Default::default() }).is_err());
            assert!(emit_codelet(EmitTarget::Avx2, p_s10, EmitOptions { avx2_mode: Avx2Mode::SingleReg1x8, ..Default::default() }).is_err());
        }
        // DPX med3 is 4 insns (VIMNMX3 min+max + 2x LOP3.LUT)
        assert_eq!(analyze_dpx_liveness(3, &[vec![DpxOp::Sort3(0, 1, 2)]], &[1]).3, 4);
        // Bounds validation rejects OOB wires & bad perm length cleanly
        assert!(parse_record(r#"{"N": 4, "nw": [[0, 99]]}"#, "bad.json").is_err());
        assert!(parse_record(r#"{"model": "simd-2reg", "lanes": 4, "steps": [{"r1_perm": [0, 1, 2]}]}"#, "bad.json").is_err());
        // Non-topk Simd2Reg must not emit `_stream_top8`
        let s2 = r#"{"model": "simd-2reg", "lanes": 8, "task": "sort", "steps": [{"r1_perm": [0,1,2,3,4,5,6,7], "dir_mask": "0x0"}]}"#;
        assert!(!emit_codelet_from_str(EmitTarget::Avx2, s2, "s2.json", EmitOptions::default()).unwrap().contains("_stream_top8"));
    }

    #[test]
    fn test_ckks_swap_delta_exact_on_median_16() {
        let path = "experimental/records/ckks/Median_16_D8_R24_L50.json";
        if !Path::new(path).exists() {
            return;
        }
        let rec = parse_record(&fs::read_to_string(path).unwrap(), path).unwrap();
        let (ckks_layers, total_rots, _) = decompose_ckks_layers(&rec.classical_layers().unwrap());
        assert_eq!((ckks_layers.len(), total_rots), (8, 24));
        let code = emit_codelet(EmitTarget::CkksHeir, path, EmitOptions::default()).unwrap();
        assert!(code.contains("@ckks_eval_step") && code.contains("eval_step(diff)"));

        let mut seed = 0x1234_5678_9abc_def1u64;
        for _ in 0..200 {
            let mut x = [0.0f64; 16];
            for slot in &mut x {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                *slot = ((seed >> 40) as i32 % 17 - 8) as f64 * 0.25;
            }
            let mut sorted = x;
            sorted.sort_by(|a, b| a.total_cmp(b));
            let mut cur = x;
            for groups in &ckks_layers {
                let layer_in = cur;
                for grp in groups {
                    let d = grp.stride;
                    let mut swap_d = [0.0f64; 16];
                    for &i in &grp.asc_lo {
                        let diff = layer_in[i] - layer_in[(i + d) % 16];
                        swap_d[i] = if diff >= 0.0 { diff } else { 0.0 };
                    }
                    for &i in &grp.desc_lo {
                        let diff = layer_in[i] - layer_in[(i + d) % 16];
                        swap_d[i] = if diff < 0.0 { diff } else { 0.0 };
                    }
                    for i in 0..16 {
                        cur[i] = cur[i] - swap_d[i] + swap_d[(i + 16 - d) % 16];
                    }
                }
            }
            let mut med_pair = [cur[7], cur[8]];
            med_pair.sort_by(|a, b| a.total_cmp(b));
            assert_eq!(med_pair, [sorted[7], sorted[8]]);
        }
    }

    #[test]
    fn test_emit_all_13_targets_and_dpx_modes() {
        let cases: &[(EmitTarget, &str)] = &[
            (EmitTarget::CudaXor, "experimental/records/warp/cagra/N16_Stream_Q8B8_Top4_in_8_D3.json"),
            (EmitTarget::CudaXor, "experimental/records/warp/ilp/ilp_16x2_sort32_S10.json"),
            (EmitTarget::CudaXor, "experimental/records/warp/ilp/ilp_32x4_topk8_S8.json"),
            (EmitTarget::CudaDpx, "experimental/records/dpx/Median_9_D3_I28.json"),
            (EmitTarget::Triton, "experimental/records/wave64/W64_MMerge_16x4_Top4_D10.json"),
            (EmitTarget::Metal, "experimental/records/warp/cagra/N16_Stream_Q8B8_Top4_in_8_D3.json"),
            (EmitTarget::HipWave64, "experimental/records/wave64/W64_MMerge_16x4_Top4_D10.json"),
            (EmitTarget::Avx2, "experimental/records/tier/simd2_2x8_topk8_r8_1cross.json"),
            (EmitTarget::Avx2, "experimental/records/tier/simd1_L8_sort_d6_c1.json"),
            (EmitTarget::Avx2, "data/optimal_sort/Sort_10_29_8.json"),
            (EmitTarget::Avx512, "experimental/records/tier/simd2_2x16_topk16_r16_3cross.json"),
            (EmitTarget::Avx512, "experimental/records/crossbar/avx512_1x16_median_d10_c3.json"),
            (EmitTarget::Avx512, "experimental/records/crossbar/avx512_2x16_sort32_d14_vpermt2d.json"),
            (EmitTarget::Neon, "experimental/records/crossbar/neon_2x4_median_p6.json"),
            (EmitTarget::Neon, "experimental/records/crossbar/neon_4x4_topk8_p4.json"),
            (EmitTarget::ScalarCpp, "experimental/records/crossbar/halfce_median_11.json"),
            (EmitTarget::ScalarRust, "experimental/records/crossbar/halfce_median_11.json"),
            (EmitTarget::TfheRs, "experimental/records/crossbar/halfce_median_11.json"),
            (EmitTarget::CkksHeir, "experimental/records/ckks/Median_16_D8_R24_L50.json"),
            (EmitTarget::MpSpdz, "experimental/records/crossbar/halfce_median_11.json"),
        ];
        for &(target, path) in cases {
            if !Path::new(path).exists() { continue; }
            let code = emit_codelet(target, path, EmitOptions::default())
                .unwrap_or_else(|e| panic!("failed emitting {target:?} for {path}: {e}"));
            assert!(code.contains("Generated by `sortforge emit") && code.len() > 120);
        }
        let dpx = "experimental/records/dpx/Median_9_D3_I28.json";
        if Path::new(dpx).exists() {
            for mode in [
                DpxDataType::Int32, DpxDataType::Uint32, DpxDataType::Float32Sortable,
                DpxDataType::PackedFp16Idx16, DpxDataType::PackedBf16Idx16, DpxDataType::S16x2,
            ] {
                let code = emit_codelet(EmitTarget::CudaDpx, dpx, EmitOptions { dpx_mode: mode, ..Default::default() }).unwrap();
                assert!(code.contains("sf_"));
            }
        }
    }

    #[test]
    fn test_emit_corpus_all_records() {
        fn walk(dir: &Path, ok: &mut usize) {
            for ent in fs::read_dir(dir).unwrap().flatten() {
                let p = ent.path();
                if p.is_dir() {
                    walk(&p, ok);
                } else if p.extension().and_then(|s| s.to_str()) == Some("json") {
                    let s = p.to_str().unwrap();
                    if s.contains("summary") || s.contains("results") || s.contains("/llm_gpu/") || p.metadata().unwrap().len() > 200_000 {
                        continue;
                    }
                    let tgt = if s.contains("/dpx/") {
                        EmitTarget::CudaDpx
                    } else if s.contains("/ckks/") {
                        EmitTarget::CkksHeir
                    } else if s.contains("/wave64/")
                        || (s.contains("/stream/")
                            && (s.contains("4x16") || s.contains("4x32") || s.contains("8x16") || s.contains("Q32") || s.contains("4x8pB32")))
                    {
                        EmitTarget::HipWave64
                    } else if s.contains("/warp/") || s.contains("/stream/") {
                        EmitTarget::CudaXor
                    } else if s.contains("/oblivious/") {
                        EmitTarget::TfheRs
                    } else {
                        EmitTarget::ScalarCpp
                    };
                    match emit_codelet(tgt, s, EmitOptions::default()) {
                        Ok(code) => { assert!(code.len() > 40, "empty codelet for {s}"); *ok += 1; }
                        Err(e) if e.contains("unrecognized sortforge JSON schema") => {}
                        Err(e) => panic!("emit failed on {s}: {e}"),
                    }
                }
            }
        }
        let mut count = 0usize;
        walk(Path::new("records"), &mut count);
        walk(Path::new("data"), &mut count);
        walk(Path::new("experimental/records"), &mut count);
        assert!(count >= 600, "expected >=600 emitted records, got {count}");
    }
}
