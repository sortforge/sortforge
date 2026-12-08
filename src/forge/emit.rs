//! Universal Verified Codelet Compiler (`sortforge emit`) — Pillar 6C.
//!
//! Compiles any verified `sortforge` JSON network record (`optimal_sort`, `world_records`,
//! `dpx`, `warp/cagra`, `warp/ilp`, `wave64`, `stream`, `tier`, `crossbar`, `oblivious`,
//! `ckks`, `window`, `pqc`) into production, drop-in hardware & cryptographic codelets across
//! **11 target families (13 concrete targets)**:
//!
//! 1. `cuda-xor`    — NVIDIA CUDA Pure-XOR warp register kernel (`__shfl_xor_sync`, val & KV, ILP)
//! 2. `cuda-dpx` — NVIDIA Hopper/Blackwell (`sm_90+`) DPX `Sort3`/`Sort2` (`VIMNMX3` + `LOP3.LUT 0x96`,
//!    `int32`, `uint32`, IEEE-754 sortable `float`, packed `(fp16/bf16, uint16)` KV, `s16x2`)
//! 3. `triton` — OpenAI Triton (`@triton.jit`) algebraic lowering for `tl.topk` / `tl.sort` / Half-Mirror
//! 4. `metal` — Apple Silicon Metal Shading Language (`simd_shuffle_xor`, 32-lane SIMDgroup)
//! 5. `hip-wave64` — AMD ROCm/HIP 64-lane wavefront (`__shfl_xor(..., 64)`) for CDNA / MI300X
//! 6. `avx2` — Intel/AMD AVX2 256-bit SIMD (Zero-Blend Cayley Top-8, `1x8` minimal cross-lane,
//!    and zero-shuffle 8-lane transposed vertical networks)
//! 7. `avx512` — AVX-512 512-bit SIMD (Zero-Blend Cayley Top-16, masked `_mm512_mask_min_epi32`
//!    zero-blend Half-CE `1x16`, and `vpermt2d` `2x16` chains)
//! 8. `neon` — ARM64 AArch64 NEON (`vminq_s32`/`vmaxq_s32`/`vrev64q_s32`/`vextq_s32`/`vtrn`/`vzip`/`vuzp`)
//! 9. `scalar-cpp` / `scalar-rust` — AlphaDev-style branchless C++ & Rust with automatic Half-CE dead-output pruning
//! 10. `tfhe-rs` — Rust `tfhe::FheUint` codelet with automatic Half-CE dead-output pruning & exact CMUX accounting
//! 11. `ckks-heir` & `mp-spdz` — Constant-stride CKKS (Google HEIR MLIR `tensor_ext.rotate` + fused single-`EvalSign`
//!     AND OpenFHE/Lattigo Python) + MP-SPDZ Python Half-CE `cond_swap`/`min`/`max`
//!
//! Includes an exact **backward Half-CE dead-output liveness analyzer** that classifies every
//! comparator into `Full`, `MinOnly`, `MaxOnly`, or `Dead` and prunes dead gates completely.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as FmtWrite;
use std::fs;
use std::path::Path;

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
        EmitTarget::CudaXor,
        EmitTarget::CudaDpx,
        EmitTarget::Triton,
        EmitTarget::Metal,
        EmitTarget::HipWave64,
        EmitTarget::Avx2,
        EmitTarget::Avx512,
        EmitTarget::Neon,
        EmitTarget::ScalarCpp,
        EmitTarget::ScalarRust,
        EmitTarget::TfheRs,
        EmitTarget::CkksHeir,
        EmitTarget::MpSpdz,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            EmitTarget::CudaXor => "cuda-xor",
            EmitTarget::CudaDpx => "cuda-dpx",
            EmitTarget::Triton => "triton",
            EmitTarget::Metal => "metal",
            EmitTarget::HipWave64 => "hip-wave64",
            EmitTarget::Avx2 => "avx2",
            EmitTarget::Avx512 => "avx512",
            EmitTarget::Neon => "neon",
            EmitTarget::ScalarCpp => "scalar-cpp",
            EmitTarget::ScalarRust => "scalar-rust",
            EmitTarget::TfheRs => "tfhe-rs",
            EmitTarget::CkksHeir => "ckks-heir",
            EmitTarget::MpSpdz => "mp-spdz",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "cuda-xor" | "cuda_xor" | "cuda" | "warp" => Ok(EmitTarget::CudaXor),
            "cuda-dpx" | "cuda_dpx" | "dpx" => Ok(EmitTarget::CudaDpx),
            "triton" => Ok(EmitTarget::Triton),
            "metal" | "msl" => Ok(EmitTarget::Metal),
            "hip-wave64" | "hip_wave64" | "hip" | "wave64" | "rocm" => Ok(EmitTarget::HipWave64),
            "avx2" => Ok(EmitTarget::Avx2),
            "avx512" | "avx-512" | "avx_512" => Ok(EmitTarget::Avx512),
            "neon" | "aarch64" | "arm64" => Ok(EmitTarget::Neon),
            "scalar-cpp" | "scalar_cpp" | "cpp" | "c++" => Ok(EmitTarget::ScalarCpp),
            "scalar-rust" | "scalar_rust" | "rust" | "rs" => Ok(EmitTarget::ScalarRust),
            "tfhe-rs" | "tfhe_rs" | "tfhe" => Ok(EmitTarget::TfheRs),
            "ckks-heir" | "ckks_heir" | "ckks" | "heir" | "mlir" => Ok(EmitTarget::CkksHeir),
            "mp-spdz" | "mp_spdz" | "mpspdz" | "spdz" => Ok(EmitTarget::MpSpdz),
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
            "i32" | "int32" | "int32_t" => Ok(DpxDataType::Int32),
            "u32" | "uint32" | "uint32_t" => Ok(DpxDataType::Uint32),
            "f32" | "float" | "float32" | "sortable-float" => Ok(DpxDataType::Float32Sortable),
            "fp16-kv" | "f16-kv" | "fp16_idx16" | "half-kv" => Ok(DpxDataType::PackedFp16Idx16),
            "bf16-kv" | "bf16_idx16" => Ok(DpxDataType::PackedBf16Idx16),
            "s16x2" | "i16x2" => Ok(DpxDataType::S16x2),
            other => Err(format!(
                "unknown DPX data mode '{other}' (expected: i32, u32, f32, fp16-kv, bf16-kv, s16x2)"
            )),
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            DpxDataType::Int32 => "int32_t",
            DpxDataType::Uint32 => "uint32_t",
            DpxDataType::Float32Sortable => "float (IEEE-754 order-preserving bitcast)",
            DpxDataType::PackedFp16Idx16 => "packed (fp16 score, uint16_t idx) in uint32_t",
            DpxDataType::PackedBf16Idx16 => "packed (bf16 score, uint16_t idx) in uint32_t",
            DpxDataType::S16x2 => "s16x2 dual-lane packed int16x2",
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

/// Top-level entry point: reads `json_path`, parses any verified `sortforge` JSON format,
/// runs automatic Half-CE dead-output liveness analysis where applicable, and emits a
/// ready-to-compile codelet for `target`.
pub fn emit_codelet(
    target: EmitTarget,
    json_path: &str,
    opts: EmitOptions,
) -> Result<String, String> {
    let json_src =
        fs::read_to_string(json_path).map_err(|e| format!("failed to read '{json_path}': {e}"))?;
    emit_codelet_from_str(target, &json_src, json_path, opts)
}

/// Same as [`emit_codelet`], operating on an in-memory JSON string and a provenance label.
pub fn emit_codelet_from_str(
    target: EmitTarget,
    json_src: &str,
    source_label: &str,
    opts: EmitOptions,
) -> Result<String, String> {
    let mut rec = parse_record(json_src, source_label)?;
    if let Some(ref live) = opts.live_outputs {
        rec.live_outputs = live.clone();
    }
    let fn_name = opts
        .fn_name
        .clone()
        .unwrap_or_else(|| sanitize_ident(&rec.default_stem));

    match target {
        EmitTarget::CudaXor => emit_cuda_xor(&rec, &fn_name, &opts),
        EmitTarget::CudaDpx => emit_cuda_dpx(&rec, &fn_name, &opts),
        EmitTarget::Triton => emit_triton(&rec, &fn_name, &opts),
        EmitTarget::Metal => emit_metal(&rec, &fn_name, &opts),
        EmitTarget::HipWave64 => emit_hip_wave64(&rec, &fn_name, &opts),
        EmitTarget::Avx2 => emit_avx2(&rec, &fn_name, &opts),
        EmitTarget::Avx512 => emit_avx512(&rec, &fn_name, &opts),
        EmitTarget::Neon => emit_neon(&rec, &fn_name, &opts),
        EmitTarget::ScalarCpp => emit_scalar_cpp(&rec, &fn_name, &opts),
        EmitTarget::ScalarRust => emit_scalar_rust(&rec, &fn_name, &opts),
        EmitTarget::TfheRs => emit_tfhe_rs(&rec, &fn_name, &opts),
        EmitTarget::CkksHeir => emit_ckks_heir(&rec, &fn_name, &opts),
        EmitTarget::MpSpdz => emit_mp_spdz(&rec, &fn_name, &opts),
    }
}

// ============================================================================
// Minimal Zero-Dependency JSON Parser
// ============================================================================

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn as_obj(&self) -> Option<&[(String, JsonVal)]> {
        if let JsonVal::Obj(entries) = self {
            Some(entries)
        } else {
            None
        }
    }

    fn get(&self, key: &str) -> Option<&JsonVal> {
        self.as_obj()?
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    fn as_str(&self) -> Option<&str> {
        if let JsonVal::Str(s) = self {
            Some(s.as_str())
        } else {
            None
        }
    }

    fn as_bool(&self) -> Option<bool> {
        if let JsonVal::Bool(b) = self {
            Some(*b)
        } else {
            None
        }
    }

    fn as_usize(&self) -> Option<usize> {
        match self {
            JsonVal::Int(i) if *i >= 0 => Some(*i as usize),
            JsonVal::Float(f) if *f >= 0.0 && (*f - f.trunc()).abs() < 1e-9 => Some(*f as usize),
            _ => None,
        }
    }

    fn as_u64_hex_or_int(&self) -> Option<u64> {
        match self {
            JsonVal::Int(i) if *i >= 0 => Some(*i as u64),
            JsonVal::Str(s) => {
                let t = s.trim();
                if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                    u64::from_str_radix(hex, 16).ok()
                } else {
                    t.parse::<u64>().ok()
                }
            }
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[JsonVal]> {
        if let JsonVal::Arr(a) = self {
            Some(a.as_slice())
        } else {
            None
        }
    }

    fn as_usize_vec(&self) -> Option<Vec<usize>> {
        let arr = self.as_arr()?;
        let mut out = Vec::with_capacity(arr.len());
        for v in arr {
            out.push(v.as_usize()?);
        }
        Some(out)
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        let ch = self
            .peek()
            .ok_or_else(|| "unexpected EOF in JSON".to_string())?;
        match ch {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_str().map(JsonVal::Str),
            b't' => self.expect_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.expect_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.expect_lit(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_num(),
            other => Err(format!(
                "unexpected byte '{}' at offset {}",
                other as char, self.pos
            )),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(format!("expected '\"' at offset {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| "unterminated JSON escape".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err("truncated \\u escape".into());
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| "invalid utf8 in \\u".to_string())?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| "invalid hex in \\u".to_string())?;
                            self.pos += 4;
                            if let Some(c) = char::from_u32(code) {
                                out.push(c);
                            }
                        }
                        other => out.push(other as char),
                    }
                }
                _ => out.push(b as char),
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let mut is_float = false;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'0'..=b'9' => self.pos += 1,
                b'.' | b'e' | b'E' | b'+' | b'-' => {
                    is_float = true;
                    self.pos += 1;
                }
                _ => break,
            }
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid utf8 in JSON number".to_string())?;
        if !is_float {
            if let Ok(i) = slice.parse::<i64>() {
                return Ok(JsonVal::Int(i));
            }
        }
        let f = slice
            .parse::<f64>()
            .map_err(|e| format!("invalid JSON number '{slice}': {e}"))?;
        Ok(JsonVal::Float(f))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!(
                    "expected ':' after key '{k}' at offset {}",
                    self.pos
                ));
            }
            self.pos += 1;
            let v = self.parse_value()?;
            entries.push((k, v));
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser::new(src);
    p.parse_value()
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

    /// Exact scalar `min`/`max` or FHE CMUX count (`2*F + H`).
    pub const fn ops_2f_plus_h(&self) -> usize {
        2 * self.full_ces + self.half_ces()
    }
}

/// Automatic backward dead-output Half-CE liveness analyzer.
///
/// Given a sequence of directed comparators `gates` on `n` wires and a slice of live output
/// wire indices `live_outputs` (if empty, all `0..n` wires are treated as live), computes
/// exact liveness (`Full`, `MinOnly`, `MaxOnly`, `Dead`) for every gate and omits `Dead` gates.
pub fn analyze_half_ce_liveness(
    n: usize,
    gates: &[DirCe],
    live_outputs: &[usize],
) -> (Vec<AnnotatedCe>, LivenessStats) {
    let mut live = vec![false; n];
    if live_outputs.is_empty() {
        live.fill(true);
    } else {
        for &w in live_outputs {
            if w < n {
                live[w] = true;
            }
        }
    }

    let mut kinds = vec![CeLiveness::Dead; gates.len()];
    for (idx, &g) in gates.iter().enumerate().rev() {
        let need_lo = g.lo < n && live[g.lo];
        let need_hi = g.hi < n && live[g.hi];
        let kind = match (need_lo, need_hi) {
            (true, true) => CeLiveness::Full,
            (true, false) => CeLiveness::MinOnly,
            (false, true) => CeLiveness::MaxOnly,
            (false, false) => CeLiveness::Dead,
        };
        kinds[idx] = kind;
        if kind != CeLiveness::Dead {
            if g.lo < n {
                live[g.lo] = true;
            }
            if g.hi < n {
                live[g.hi] = true;
            }
        }
    }

    let mut stats = LivenessStats {
        total_input_ces: gates.len(),
        ..LivenessStats::default()
    };
    let mut surviving = Vec::with_capacity(gates.len());
    for (&ce, kind) in gates.iter().zip(kinds) {
        match kind {
            CeLiveness::Full => {
                stats.full_ces += 1;
                surviving.push(AnnotatedCe { ce, kind });
            }
            CeLiveness::MinOnly => {
                stats.half_min_ces += 1;
                surviving.push(AnnotatedCe { ce, kind });
            }
            CeLiveness::MaxOnly => {
                stats.half_max_ces += 1;
                surviving.push(AnnotatedCe { ce, kind });
            }
            CeLiveness::Dead => {
                stats.dead_pruned_ces += 1;
            }
        }
    }
    stats.live_depth = compute_annotated_depth(n, &surviving);
    (surviving, stats)
}

fn compute_annotated_depth(n: usize, gates: &[AnnotatedCe]) -> usize {
    let mut wl = vec![0usize; n];
    let mut max_d = 0usize;
    for g in gates {
        if g.ce.lo >= n || g.ce.hi >= n {
            continue;
        }
        let d = wl[g.ce.lo].max(wl[g.ce.hi]) + 1;
        match g.kind {
            CeLiveness::Full => {
                wl[g.ce.lo] = d;
                wl[g.ce.hi] = d;
            }
            CeLiveness::MinOnly => {
                wl[g.ce.lo] = d;
            }
            CeLiveness::MaxOnly => {
                wl[g.ce.hi] = d;
            }
            CeLiveness::Dead => {}
        }
        max_d = max_d.max(d);
    }
    max_d
}

fn split_annotated_layers(n: usize, gates: &[AnnotatedCe]) -> Vec<Vec<AnnotatedCe>> {
    let mut layers: Vec<Vec<AnnotatedCe>> = Vec::new();
    let mut wl = vec![0usize; n];
    for &g in gates {
        if g.ce.lo >= n || g.ce.hi >= n {
            continue;
        }
        let ly = wl[g.ce.lo].max(wl[g.ce.hi]);
        if layers.len() <= ly {
            layers.resize_with(ly + 1, Vec::new);
        }
        layers[ly].push(g);
        // Reserve both wires in the layer so parallel emitters never alias a read/write.
        wl[g.ce.lo] = ly + 1;
        wl[g.ce.hi] = ly + 1;
    }
    layers
}

fn split_dir_layers(n: usize, gates: &[DirCe]) -> Vec<Vec<DirCe>> {
    let mut layers: Vec<Vec<DirCe>> = Vec::new();
    let mut wl = vec![0usize; n];
    for &g in gates {
        if g.lo >= n || g.hi >= n {
            continue;
        }
        let ly = wl[g.lo].max(wl[g.hi]);
        if layers.len() <= ly {
            layers.resize_with(ly + 1, Vec::new);
        }
        layers[ly].push(g);
        wl[g.lo] = ly + 1;
        wl[g.hi] = ly + 1;
    }
    layers
}

// ============================================================================
// Multi-Format Record Structures & Parser
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DpxOp {
    Sort2(usize, usize),
    Sort3(usize, usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct XorLayer {
    mask: usize,
    /// Bit `lane` == 1 iff `lane` takes `max(v[lane], v[lane ^ mask])`, else `min`.
    dir_mask: u64,
}

#[derive(Clone, Debug)]
struct IlpStage {
    mode: String,
    m0: usize,
    m1: usize,
    dir0: u64,
    dir1: u64,
    post_local_sort: bool,
    post_local_desc: u64,
    mask4: usize,
    desc: String,
}

#[derive(Clone, Debug)]
struct Simd1Layer {
    kind: String,
    perm: Vec<usize>,
    blend_max_mask: u32,
    k_min: Option<u32>,
    k_max: Option<u32>,
    ces: Vec<DirCe>,
}

#[derive(Clone, Debug)]
struct Simd2Step {
    r1_perm: Vec<usize>,
    dir_mask: u64,
}

#[derive(Clone, Debug)]
struct Vpermt2dLayer {
    kind: String,
    ces: Vec<DirCe>,
}

#[derive(Clone, Debug)]
struct NeonBusStep {
    op: String,
    minmax: bool,
    perm: Vec<usize>,
}

#[derive(Clone, Debug)]
struct Neon4x4Step {
    op: String,
    col_sort4: bool,
    perm: Vec<usize>,
}

#[derive(Clone, Debug)]
enum NetworkKind {
    Classical {
        gates: Vec<DirCe>,
        layers: Vec<Vec<DirCe>>,
        explicit_kinds: Option<Vec<CeLiveness>>,
    },
    Dpx {
        layers: Vec<Vec<DpxOp>>,
    },
    WarpXor {
        lanes: usize,
        layers: Vec<XorLayer>,
    },
    WarpIlp {
        lanes: usize,
        regs_per_lane: usize,
        init_local_sort: bool,
        init_local_desc: u64,
        stages: Vec<IlpStage>,
    },
    Simd1Reg {
        lanes: usize,
        layers: Vec<Simd1Layer>,
    },
    Simd2Reg {
        lanes: usize,
        steps: Vec<Simd2Step>,
    },
    Avx512Vpermt2d {
        lanes: usize,
        layers: Vec<Vpermt2dLayer>,
    },
    Neon2x4Bus {
        steps: Vec<NeonBusStep>,
    },
    Neon4x4Bus {
        steps: Vec<Neon4x4Step>,
    },
}

#[derive(Clone, Debug)]
struct ParsedRecord {
    source_path: String,
    default_stem: String,
    name: String,
    task: String,
    model: String,
    proof: String,
    n: usize,
    live_outputs: Vec<usize>,
    kind: NetworkKind,
}

impl ParsedRecord {
    /// Lower any parsed record kind into classical directed comparator layers for universal targeting.
    fn to_classical_gates(&self) -> (Vec<DirCe>, Option<Vec<CeLiveness>>) {
        match &self.kind {
            NetworkKind::Classical {
                gates,
                explicit_kinds,
                ..
            } => (gates.clone(), explicit_kinds.clone()),
            NetworkKind::Dpx { layers } => {
                let mut out = Vec::new();
                for ly in layers {
                    for &op in ly {
                        match op {
                            DpxOp::Sort2(a, b) => out.push(DirCe { lo: a, hi: b }),
                            DpxOp::Sort3(a, b, c) => {
                                out.push(DirCe { lo: a, hi: b });
                                out.push(DirCe { lo: b, hi: c });
                                out.push(DirCe { lo: a, hi: b });
                            }
                        }
                    }
                }
                (out, None)
            }
            NetworkKind::WarpXor { lanes, layers } => {
                let mut out = Vec::new();
                for ly in layers {
                    for i in 0..*lanes {
                        let j = i ^ ly.mask;
                        if i < j && j < *lanes {
                            let i_hi = ((ly.dir_mask >> i) & 1) != 0;
                            let j_hi = ((ly.dir_mask >> j) & 1) != 0;
                            if i_hi != j_hi {
                                if j_hi {
                                    out.push(DirCe { lo: i, hi: j });
                                } else {
                                    out.push(DirCe { lo: j, hi: i });
                                }
                            }
                        }
                    }
                }
                (out, None)
            }
            NetworkKind::WarpIlp {
                lanes,
                regs_per_lane,
                init_local_sort,
                init_local_desc,
                stages,
            } => {
                let mut out = Vec::new();
                if *regs_per_lane == 2 {
                    if *init_local_sort {
                        for i in 0..*lanes {
                            if ((*init_local_desc >> i) & 1) != 0 {
                                out.push(DirCe {
                                    lo: 2 * i + 1,
                                    hi: 2 * i,
                                });
                            } else {
                                out.push(DirCe {
                                    lo: 2 * i,
                                    hi: 2 * i + 1,
                                });
                            }
                        }
                    }
                    for st in stages {
                        if st.mode == "cross_slot_antipodal" {
                            if st.m0 > 0 {
                                for i in 0..*lanes {
                                    let j = i ^ st.m0;
                                    if i < j && j < *lanes {
                                        let i0_hi = ((st.dir0 >> i) & 1) != 0;
                                        if i0_hi {
                                            out.push(DirCe {
                                                lo: 2 * j + 1,
                                                hi: 2 * i,
                                            });
                                        } else {
                                            out.push(DirCe {
                                                lo: 2 * i,
                                                hi: 2 * j + 1,
                                            });
                                        }
                                        let i1_hi = ((st.dir1 >> i) & 1) != 0;
                                        if i1_hi {
                                            out.push(DirCe {
                                                lo: 2 * j,
                                                hi: 2 * i + 1,
                                            });
                                        } else {
                                            out.push(DirCe {
                                                lo: 2 * i + 1,
                                                hi: 2 * j,
                                            });
                                        }
                                    }
                                }
                            }
                        } else {
                            if st.m0 > 0 {
                                for i in 0..*lanes {
                                    let j = i ^ st.m0;
                                    if i < j && j < *lanes {
                                        if ((st.dir0 >> j) & 1) != 0 {
                                            out.push(DirCe {
                                                lo: 2 * i,
                                                hi: 2 * j,
                                            });
                                        } else {
                                            out.push(DirCe {
                                                lo: 2 * j,
                                                hi: 2 * i,
                                            });
                                        }
                                    }
                                }
                            }
                            if st.m1 > 0 {
                                for i in 0..*lanes {
                                    let j = i ^ st.m1;
                                    if i < j && j < *lanes {
                                        if ((st.dir1 >> j) & 1) != 0 {
                                            out.push(DirCe {
                                                lo: 2 * i + 1,
                                                hi: 2 * j + 1,
                                            });
                                        } else {
                                            out.push(DirCe {
                                                lo: 2 * j + 1,
                                                hi: 2 * i + 1,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        if st.post_local_sort {
                            for i in 0..*lanes {
                                if ((st.post_local_desc >> i) & 1) != 0 {
                                    out.push(DirCe {
                                        lo: 2 * i + 1,
                                        hi: 2 * i,
                                    });
                                } else {
                                    out.push(DirCe {
                                        lo: 2 * i,
                                        hi: 2 * i + 1,
                                    });
                                }
                            }
                        }
                    }
                }
                (out, None)
            }
            NetworkKind::Simd1Reg { layers, .. } => {
                let mut out = Vec::new();
                for ly in layers {
                    out.extend_from_slice(&ly.ces);
                }
                (out, None)
            }
            NetworkKind::Simd2Reg { lanes, steps } => {
                // Track logical wire locations through the r1 permutation bus so any target
                // (scalar-cpp, tfhe-rs, etc.) can execute the exact equivalent CE network!
                let mut out = Vec::new();
                let r0_wire: Vec<usize> = (0..*lanes).collect();
                let mut r1_wire: Vec<usize> = (*lanes..(2 * *lanes)).collect();
                for st in steps {
                    let prev_r1 = r1_wire.clone();
                    for i in 0..*lanes {
                        r1_wire[i] = prev_r1[st.r1_perm[i]];
                    }
                    for i in 0..*lanes {
                        let a = r0_wire[i];
                        let b = r1_wire[i];
                        if ((st.dir_mask >> i) & 1) != 0 {
                            out.push(DirCe { lo: b, hi: a });
                        } else {
                            out.push(DirCe { lo: a, hi: b });
                        }
                    }
                }
                // Note: outputs live at r0_wire[0..lanes] and r1_wire[0..lanes].
                (out, None)
            }
            NetworkKind::Avx512Vpermt2d { layers, .. } => {
                let mut out = Vec::new();
                for ly in layers {
                    out.extend_from_slice(&ly.ces);
                }
                (out, None)
            }
            NetworkKind::Neon2x4Bus { steps } => {
                // Track wire permutation through the 2x4 NEON bus.
                let mut loc: Vec<usize> = (0..8).collect();
                let mut out = Vec::new();
                for st in steps {
                    let prev = loc.clone();
                    for i in 0..8 {
                        loc[i] = prev[st.perm[i]];
                    }
                    if st.minmax {
                        for i in 0..4 {
                            out.push(DirCe {
                                lo: loc[i],
                                hi: loc[i + 4],
                            });
                        }
                    }
                }
                (out, None)
            }
            NetworkKind::Neon4x4Bus { steps } => {
                let mut loc: Vec<usize> = (0..16).collect();
                let mut out = Vec::new();
                for st in steps {
                    if st.perm.len() == 16 {
                        let prev = loc.clone();
                        for i in 0..16 {
                            loc[i] = prev[st.perm[i]];
                        }
                    }
                    if st.col_sort4 {
                        // Optimal 5-CE Sort4 per column (0,1,2,3) -> (0,2),(1,3),(0,1),(2,3),(1,2)
                        for &(r_a, r_b) in &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)] {
                            for lane in 0..4 {
                                out.push(DirCe {
                                    lo: loc[4 * r_a + lane],
                                    hi: loc[4 * r_b + lane],
                                });
                            }
                        }
                    }
                }
                (out, None)
            }
        }
    }

    fn classical_layers(&self) -> Vec<Vec<DirCe>> {
        if let NetworkKind::Classical { layers, .. } = &self.kind {
            if !layers.is_empty() {
                return layers.clone();
            }
        }
        let (gates, _) = self.to_classical_gates();
        split_dir_layers(self.n, &gates)
    }

    fn effective_liveness(&self) -> (Vec<AnnotatedCe>, LivenessStats) {
        let (gates, explicit) = self.to_classical_gates();
        if let Some(exp) = explicit {
            if self.live_outputs.is_empty() && exp.len() == gates.len() {
                let mut stats = LivenessStats {
                    total_input_ces: gates.len(),
                    ..LivenessStats::default()
                };
                let mut out = Vec::with_capacity(gates.len());
                for (&ce, &kind) in gates.iter().zip(&exp) {
                    match kind {
                        CeLiveness::Full => {
                            stats.full_ces += 1;
                            out.push(AnnotatedCe { ce, kind });
                        }
                        CeLiveness::MinOnly => {
                            stats.half_min_ces += 1;
                            out.push(AnnotatedCe { ce, kind });
                        }
                        CeLiveness::MaxOnly => {
                            stats.half_max_ces += 1;
                            out.push(AnnotatedCe { ce, kind });
                        }
                        CeLiveness::Dead => stats.dead_pruned_ces += 1,
                    }
                }
                stats.live_depth = compute_annotated_depth(self.n, &out);
                return (out, stats);
            }
        }
        analyze_half_ce_liveness(self.n, &gates, &self.live_outputs)
    }
}

fn parse_record(json_src: &str, source_label: &str) -> Result<ParsedRecord, String> {
    let root = parse_json(json_src)?;
    if root.as_obj().is_none() {
        return Err(format!(
            "record '{source_label}' root must be a JSON object (summary arrays are not single codelets)"
        ));
    }

    let stem = Path::new(source_label)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("sortforge_net")
        .to_string();

    let name = root
        .get("name")
        .and_then(JsonVal::as_str)
        .map(str::to_string)
        .unwrap_or_else(|| stem.clone());

    let model = root
        .get("model")
        .and_then(JsonVal::as_str)
        .unwrap_or("")
        .to_string();

    let task = root
        .get("task")
        .and_then(JsonVal::as_str)
        .map(str::to_string)
        .unwrap_or_else(|| infer_task_from_stem(&stem));

    let proof = root
        .get("proof_type")
        .or_else(|| root.get("proof"))
        .or_else(|| root.get("proof_method"))
        .or_else(|| root.get("verified"))
        .or_else(|| root.get("guarantee"))
        .and_then(JsonVal::as_str)
        .unwrap_or("verified sortforge record")
        .to_string();

    let k = root
        .get("k")
        .or_else(|| root.get("k_out"))
        .and_then(JsonVal::as_usize);

    let lanes_opt = root.get("lanes").and_then(JsonVal::as_usize);
    let n_opt = root
        .get("N")
        .or_else(|| root.get("n"))
        .and_then(JsonVal::as_usize)
        .or(lanes_opt);

    let mut live_outputs = root
        .get("output_wires")
        .or_else(|| root.get("keep_lanes"))
        .or_else(|| root.get("keep_wires"))
        .and_then(JsonVal::as_usize_vec)
        .unwrap_or_default();

    if live_outputs.is_empty() {
        if let Some(mid) = root
            .get("middle_third_wires")
            .and_then(JsonVal::as_usize_vec)
        {
            if mid.len() == 2 && mid[0] <= mid[1] {
                live_outputs = (mid[0]..=mid[1]).collect();
            }
        }
    }

    // 1. NEON 2x4 bus
    if model == "neon-2x4-bus" {
        let steps_arr = root
            .get("steps")
            .and_then(JsonVal::as_arr)
            .ok_or("missing steps in neon-2x4-bus JSON")?;
        let mut steps = Vec::with_capacity(steps_arr.len());
        for st in steps_arr {
            let op = st
                .get("op")
                .and_then(JsonVal::as_str)
                .unwrap_or("id")
                .to_string();
            let minmax = st.get("minmax").and_then(JsonVal::as_bool).unwrap_or(true);
            let perm = st
                .get("perm")
                .and_then(JsonVal::as_usize_vec)
                .ok_or("missing perm in neon-2x4-bus step")?;
            steps.push(NeonBusStep { op, minmax, perm });
        }
        let n = n_opt.unwrap_or(8);
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model,
            proof,
            n,
            live_outputs,
            kind: NetworkKind::Neon2x4Bus { steps },
        });
    }

    // 1b. NEON 4x4 bus (`records/crossbar/neon_4x4_*.json`)
    if model == "neon-4x4-bus" {
        if let Some(steps_arr) = root.get("steps").and_then(JsonVal::as_arr) {
            let mut steps = Vec::with_capacity(steps_arr.len());
            for st in steps_arr {
                let op = st
                    .get("op")
                    .and_then(JsonVal::as_str)
                    .unwrap_or("id")
                    .to_string();
                let col_sort4 = st
                    .get("col_sort4")
                    .and_then(JsonVal::as_bool)
                    .unwrap_or(true);
                let perm = st
                    .get("perm")
                    .and_then(JsonVal::as_usize_vec)
                    .unwrap_or_else(|| (0..16).collect());
                steps.push(Neon4x4Step {
                    op,
                    col_sort4,
                    perm,
                });
            }
            let n = n_opt.unwrap_or(16);
            if live_outputs.is_empty() {
                live_outputs = infer_live_outputs(n, &task, k, &stem);
            }
            return Ok(ParsedRecord {
                source_path: source_label.to_string(),
                default_stem: stem,
                name,
                task,
                model,
                proof,
                n,
                live_outputs,
                kind: NetworkKind::Neon4x4Bus { steps },
            });
        }
    }

    // 2. AVX-512 2x16 vpermt2d
    if model == "avx512-2x16-vpermt2d" {
        let lanes = lanes_opt.unwrap_or(16);
        let n = n_opt.unwrap_or(lanes * 2);
        let layers_arr = root
            .get("layers")
            .and_then(JsonVal::as_arr)
            .ok_or("missing layers in avx512-2x16-vpermt2d JSON")?;
        let mut layers = Vec::with_capacity(layers_arr.len());
        for ly in layers_arr {
            let kind = ly
                .get("kind")
                .and_then(JsonVal::as_str)
                .unwrap_or("vpermt2d")
                .to_string();
            let ces = parse_ce_pair_list(
                ly.get("ces")
                    .ok_or("missing ces in avx512-2x16-vpermt2d layer")?,
            )?;
            layers.push(Vpermt2dLayer { kind, ces });
        }
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model,
            proof,
            n,
            live_outputs,
            kind: NetworkKind::Avx512Vpermt2d { lanes, layers },
        });
    }

    // 3. SIMD 1-register (`simd-1reg` AVX2 or `avx512-1reg-masked` AVX-512)
    if model == "simd-1reg" || model == "avx512-1reg-masked" {
        let lanes = lanes_opt.unwrap_or(8);
        let n = n_opt.unwrap_or(lanes);
        let layers_arr = root
            .get("layers")
            .and_then(JsonVal::as_arr)
            .ok_or("missing layers in simd-1reg JSON")?;
        let mut layers = Vec::with_capacity(layers_arr.len());
        for ly in layers_arr {
            let kind = ly
                .get("kind")
                .and_then(JsonVal::as_str)
                .unwrap_or("vpermd")
                .to_string();
            let perm = ly
                .get("perm")
                .and_then(JsonVal::as_usize_vec)
                .ok_or("missing perm in simd-1reg layer")?;
            let blend_max_mask = ly
                .get("blend_max_mask")
                .and_then(JsonVal::as_u64_hex_or_int)
                .unwrap_or(0) as u32;
            let k_min = ly
                .get("k_min")
                .and_then(JsonVal::as_u64_hex_or_int)
                .map(|v| v as u32);
            let k_max = ly
                .get("k_max")
                .and_then(JsonVal::as_u64_hex_or_int)
                .map(|v| v as u32);
            let ces = ly
                .get("ces")
                .map(parse_ce_pair_list)
                .transpose()?
                .unwrap_or_default();
            layers.push(Simd1Layer {
                kind,
                perm,
                blend_max_mask,
                k_min,
                k_max,
                ces,
            });
        }
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model,
            proof,
            n,
            live_outputs,
            kind: NetworkKind::Simd1Reg { lanes, layers },
        });
    }

    // 4. SIMD 2-register (`simd-2reg` Cayley Top-8 / Top-16 / 2x4)
    if model == "simd-2reg" {
        let lanes = lanes_opt.unwrap_or(8);
        let n = n_opt.unwrap_or(lanes * 2);
        let steps_arr = root
            .get("steps")
            .and_then(JsonVal::as_arr)
            .ok_or("missing steps in simd-2reg JSON")?;
        let mut steps = Vec::with_capacity(steps_arr.len());
        for st in steps_arr {
            let r1_perm = st
                .get("r1_perm")
                .and_then(JsonVal::as_usize_vec)
                .ok_or("missing r1_perm in simd-2reg step")?;
            let dir_mask = st
                .get("dir_mask")
                .and_then(JsonVal::as_u64_hex_or_int)
                .unwrap_or(0);
            steps.push(Simd2Step { r1_perm, dir_mask });
        }
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model,
            proof,
            n,
            live_outputs,
            kind: NetworkKind::Simd2Reg { lanes, steps },
        });
    }

    // 5. Dual-issue Warp ILP (`dual-issue-warp-ilp`, `dual-issue-warp-ilp-4way`)
    if let Some(stages_arr) = root.get("stages").and_then(JsonVal::as_arr) {
        let lanes = lanes_opt.unwrap_or(16);
        let regs_per_lane = root
            .get("regs_per_lane")
            .and_then(JsonVal::as_usize)
            .unwrap_or(2);
        let n = n_opt.unwrap_or(lanes * regs_per_lane);
        let init_local_sort = root
            .get("init_local_sort")
            .and_then(JsonVal::as_bool)
            .unwrap_or(false);
        let init_local_desc = root
            .get("init_local_desc")
            .and_then(JsonVal::as_u64_hex_or_int)
            .unwrap_or(0);
        let mut stages = Vec::with_capacity(stages_arr.len());
        for st in stages_arr {
            stages.push(IlpStage {
                mode: st
                    .get("mode")
                    .and_then(JsonVal::as_str)
                    .unwrap_or("same_slot_parallel")
                    .to_string(),
                m0: st.get("m0").and_then(JsonVal::as_usize).unwrap_or(0),
                m1: st.get("m1").and_then(JsonVal::as_usize).unwrap_or(0),
                dir0: st
                    .get("dir0")
                    .and_then(JsonVal::as_u64_hex_or_int)
                    .unwrap_or(0),
                dir1: st
                    .get("dir1")
                    .and_then(JsonVal::as_u64_hex_or_int)
                    .unwrap_or(0),
                post_local_sort: st
                    .get("post_local_sort")
                    .and_then(JsonVal::as_bool)
                    .unwrap_or(false),
                post_local_desc: st
                    .get("post_local_desc")
                    .and_then(JsonVal::as_u64_hex_or_int)
                    .unwrap_or(0),
                mask4: st.get("mask").and_then(JsonVal::as_usize).unwrap_or(0),
                desc: st
                    .get("desc")
                    .and_then(JsonVal::as_str)
                    .unwrap_or("")
                    .to_string(),
            });
        }
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model,
            proof,
            n,
            live_outputs,
            kind: NetworkKind::WarpIlp {
                lanes,
                regs_per_lane,
                init_local_sort,
                init_local_desc,
                stages,
            },
        });
    }

    // 6. Explicit Half-CE `ops` format (`records/crossbar/halfce_*.json`)
    if let Some(ops_arr) = root.get("ops").and_then(JsonVal::as_arr) {
        if ops_arr.first().and_then(JsonVal::as_obj).is_some() {
            let mut gates = Vec::with_capacity(ops_arr.len());
            let mut kinds = Vec::with_capacity(ops_arr.len());
            let mut max_w = 0usize;
            for op in ops_arr {
                let i = op
                    .get("i")
                    .and_then(JsonVal::as_usize)
                    .ok_or("missing i in ops entry")?;
                let j = op
                    .get("j")
                    .and_then(JsonVal::as_usize)
                    .ok_or("missing j in ops entry")?;
                let mode = op.get("mode").and_then(JsonVal::as_str).unwrap_or("full");
                let kind = match mode {
                    "min_only" | "min" => CeLiveness::MinOnly,
                    "max_only" | "max" => CeLiveness::MaxOnly,
                    _ => CeLiveness::Full,
                };
                max_w = max_w.max(i).max(j);
                gates.push(DirCe { lo: i, hi: j });
                kinds.push(kind);
            }
            let n = n_opt.unwrap_or(max_w + 1);
            let layers = split_dir_layers(n, &gates);
            if live_outputs.is_empty() {
                live_outputs = infer_live_outputs(n, &task, k, &stem);
            }
            return Ok(ParsedRecord {
                source_path: source_label.to_string(),
                default_stem: stem,
                name,
                task,
                model: if model.is_empty() {
                    "scalar-halfce".into()
                } else {
                    model
                },
                proof,
                n,
                live_outputs,
                kind: NetworkKind::Classical {
                    gates,
                    layers,
                    explicit_kinds: Some(kinds),
                },
            });
        }
    }

    // 7. Pure-XOR (`xor_layers` or `layers` of `{mask, dir_mask}` objects)
    if let Some(xl) = root.get("xor_layers").and_then(JsonVal::as_arr) {
        let layers = parse_xor_layers(xl)?;
        let n = n_opt.unwrap_or(32);
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model: if model.is_empty() {
                "pure-xor".into()
            } else {
                model
            },
            proof,
            n,
            live_outputs,
            kind: NetworkKind::WarpXor { lanes: n, layers },
        });
    }

    if let Some(ly_arr) = root.get("layers").and_then(JsonVal::as_arr) {
        if ly_arr.first().and_then(|v| v.get("mask")).is_some() {
            let layers = parse_xor_layers(ly_arr)?;
            let n = n_opt.unwrap_or(32);
            if live_outputs.is_empty() {
                live_outputs = infer_live_outputs(n, &task, k, &stem);
            }
            return Ok(ParsedRecord {
                source_path: source_label.to_string(),
                default_stem: stem,
                name,
                task,
                model: if model.is_empty() {
                    "pure-xor".into()
                } else {
                    model
                },
                proof,
                n,
                live_outputs,
                kind: NetworkKind::WarpXor { lanes: n, layers },
            });
        }

        // Check if DPX (contains 3-tuples or `sort3` / `backend == "dpx"` key)
        let has_sort3_key = root.get("sort3").is_some()
            || root
                .get("sort3_gates")
                .and_then(JsonVal::as_usize)
                .unwrap_or(0)
                > 0
            || root.get("backend").and_then(JsonVal::as_str) == Some("dpx");
        let has_triple = ly_arr.iter().any(|ly| {
            ly.as_arr().is_some_and(|gates| {
                gates
                    .iter()
                    .any(|g| g.as_arr().is_some_and(|t| t.len() == 3))
            })
        });

        if has_sort3_key || has_triple {
            let mut dpx_layers = Vec::with_capacity(ly_arr.len());
            let mut max_w = 0usize;
            for ly in ly_arr {
                let g_arr = ly.as_arr().ok_or("expected array in DPX layers")?;
                let mut ops = Vec::with_capacity(g_arr.len());
                for g in g_arr {
                    let ws = g
                        .as_usize_vec()
                        .ok_or("expected wire indices in DPX gate")?;
                    for &w in &ws {
                        max_w = max_w.max(w);
                    }
                    match ws.as_slice() {
                        [a, b] => ops.push(DpxOp::Sort2(*a, *b)),
                        [a, b, c] => ops.push(DpxOp::Sort3(*a, *b, *c)),
                        _ => return Err(format!("unsupported DPX gate arity {}", ws.len())),
                    }
                }
                dpx_layers.push(ops);
            }
            let n = n_opt.unwrap_or(max_w + 1);
            if live_outputs.is_empty() {
                live_outputs = infer_live_outputs(n, &task, k, &stem);
            }
            return Ok(ParsedRecord {
                source_path: source_label.to_string(),
                default_stem: stem,
                name,
                task,
                model: if model.is_empty() {
                    "dpx-sm90".into()
                } else {
                    model
                },
                proof,
                n,
                live_outputs,
                kind: NetworkKind::Dpx { layers: dpx_layers },
            });
        }

        // Compact constant-stride CKKS format (`{"stride": d, "active_lo": "0x...", "flip_lo": "0x..."}`)
        if ly_arr.first().and_then(|v| v.get("stride")).is_some() {
            let mut layers = Vec::with_capacity(ly_arr.len());
            let mut gates = Vec::new();
            let mut max_w = 0usize;
            for ly in ly_arr {
                let d = ly
                    .get("stride")
                    .and_then(JsonVal::as_usize)
                    .ok_or("missing stride in CKKS stride layer")?;
                let active = ly
                    .get("active_lo")
                    .and_then(JsonVal::as_u64_hex_or_int)
                    .ok_or("missing active_lo in CKKS stride layer")?;
                let flip = ly
                    .get("flip_lo")
                    .and_then(JsonVal::as_u64_hex_or_int)
                    .unwrap_or(0);
                let mut pairs = Vec::new();
                let mut m = active;
                while m != 0 {
                    let i = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let j = i + d;
                    max_w = max_w.max(j);
                    let ce = if ((flip >> i) & 1) != 0 {
                        DirCe { lo: j, hi: i }
                    } else {
                        DirCe { lo: i, hi: j }
                    };
                    pairs.push(ce);
                    gates.push(ce);
                }
                layers.push(pairs);
            }
            let n = n_opt.unwrap_or(max_w + 1);
            if live_outputs.is_empty() {
                live_outputs = infer_live_outputs(n, &task, k, &stem);
            }
            return Ok(ParsedRecord {
                source_path: source_label.to_string(),
                default_stem: stem,
                name,
                task,
                model: if model.is_empty() {
                    "ckks-stride".into()
                } else {
                    model
                },
                proof,
                n,
                live_outputs,
                kind: NetworkKind::Classical {
                    gates,
                    layers,
                    explicit_kinds: None,
                },
            });
        }

        // Classical layered format (CKKS, stream CE, or layer objects with `"ces": [[a,b], ...]`)
        let mut layers = Vec::with_capacity(ly_arr.len());
        let mut gates = Vec::new();
        let mut max_w = 0usize;
        for ly in ly_arr {
            let pairs = if let Some(ces_val) = ly.get("ces") {
                parse_ce_pair_list(ces_val)?
            } else {
                parse_ce_pair_list(ly)?
            };
            for &ce in &pairs {
                max_w = max_w.max(ce.lo).max(ce.hi);
                gates.push(ce);
            }
            layers.push(pairs);
        }
        let n = n_opt.unwrap_or(max_w + 1);
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model: if model.is_empty() {
                "layered-ce".into()
            } else {
                model
            },
            proof,
            n,
            live_outputs,
            kind: NetworkKind::Classical {
                gates,
                layers,
                explicit_kinds: None,
            },
        });
    }

    // 8. Standard flat `nw` format (`optimal_sort`, `world_records`, `baselines`, `oblivious`, `pqc`, `window`)
    if let Some(nw_val) = root.get("nw") {
        let gates = parse_ce_pair_list(nw_val)?;
        let max_w = gates.iter().map(|g| g.lo.max(g.hi)).max().unwrap_or(0);
        let n = n_opt.unwrap_or(max_w + 1);
        let layers = split_dir_layers(n, &gates);
        let explicit_kinds = root.get("op_kinds").and_then(JsonVal::as_arr).map(|arr| {
            arr.iter()
                .map(|v| match v.as_str().unwrap_or("F") {
                    "min" | "min_only" => CeLiveness::MinOnly,
                    "max" | "max_only" => CeLiveness::MaxOnly,
                    _ => CeLiveness::Full,
                })
                .collect()
        });
        if live_outputs.is_empty() {
            live_outputs = infer_live_outputs(n, &task, k, &stem);
        }
        return Ok(ParsedRecord {
            source_path: source_label.to_string(),
            default_stem: stem,
            name,
            task,
            model: if model.is_empty() {
                "classical-ce".into()
            } else {
                model
            },
            proof,
            n,
            live_outputs,
            kind: NetworkKind::Classical {
                gates,
                layers,
                explicit_kinds,
            },
        });
    }

    Err(format!(
        "unrecognized sortforge JSON schema in '{source_label}' (expected one of: nw, layers, xor_layers, stages, steps, ops)"
    ))
}

fn parse_ce_pair_list(val: &JsonVal) -> Result<Vec<DirCe>, String> {
    let arr = val.as_arr().ok_or("expected array of [a, b] pairs")?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let pair = item.as_usize_vec().ok_or("expected [a, b] integer pair")?;
        if pair.len() != 2 {
            return Err(format!(
                "expected 2-element comparator pair, got {}",
                pair.len()
            ));
        }
        out.push(DirCe {
            lo: pair[0],
            hi: pair[1],
        });
    }
    Ok(out)
}

fn parse_xor_layers(arr: &[JsonVal]) -> Result<Vec<XorLayer>, String> {
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let mask = item
            .get("mask")
            .and_then(JsonVal::as_usize)
            .ok_or("missing mask in XOR layer")?;
        let dir_mask = item
            .get("dir_mask")
            .and_then(JsonVal::as_u64_hex_or_int)
            .ok_or("missing dir_mask in XOR layer")?;
        out.push(XorLayer { mask, dir_mask });
    }
    Ok(out)
}

fn infer_task_from_stem(stem: &str) -> String {
    let low = stem.to_ascii_lowercase();
    if low.contains("median") || low.starts_with("med_") {
        "median".into()
    } else if low.contains("byztrim") || low.contains("trimmed") {
        "trimmed".into()
    } else if low.contains("stopk") || low.contains("sortedtop") {
        "sorted_topk".into()
    } else if low.contains("topk") || low.contains("top") {
        "topk".into()
    } else if low.contains("halver") {
        "halver".into()
    } else {
        "sort".into()
    }
}

fn infer_live_outputs(n: usize, task: &str, k: Option<usize>, stem: &str) -> Vec<usize> {
    let low = task.to_ascii_lowercase();
    if low == "median" || low.starts_with("med") {
        if n % 2 == 1 {
            return vec![n / 2];
        } else if n >= 2 {
            return vec![n / 2 - 1, n / 2];
        }
    }
    if let Some(kk) = k {
        if kk > 0 && kk < n && (low.contains("mmerge") || low.contains("top")) {
            if stem.to_ascii_lowercase().contains("w64_") {
                return ((n - kk)..n).collect();
            }
            // Check tier / halfce convention: smallest in 0..k vs largest in (n-k)..n
            if low.contains("topk") && !low.contains("mmerge") {
                return (0..kk).collect();
            }
            return ((n - kk)..n).collect();
        }
    }
    // Check stem like `halfce_topk4_8` or `TopK4_16`
    let stem_low = stem.to_ascii_lowercase();
    if let Some(rest) = stem_low.strip_prefix("halfce_topk") {
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(kk) = digits.parse::<usize>() {
            if kk > 0 && kk < n {
                return ((n - kk)..n).collect();
            }
        }
    }
    Vec::new() // empty => all wires live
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
    if out.is_empty() {
        "sortforge_net".into()
    } else {
        out
    }
}

// ============================================================================
// Provenance Header Helpers
// ============================================================================

fn c_header(target: EmitTarget, rec: &ParsedRecord, cost_summary: &str) -> String {
    format!(
        "// ============================================================================\n\
         // Generated by `sortforge emit --target {}`\n\
         // Source : {} ({})\n\
         // Task   : {} | Model: {} | N = {}\n\
         // Cost   : {}\n\
         // Proof  : {}\n\
         // ============================================================================\n",
        target.name(),
        rec.source_path,
        rec.name,
        rec.task,
        rec.model,
        rec.n,
        cost_summary,
        rec.proof
    )
}

fn py_header(target: EmitTarget, rec: &ParsedRecord, cost_summary: &str) -> String {
    format!(
        "# ============================================================================\n\
         # Generated by `sortforge emit --target {}`\n\
         # Source : {} ({})\n\
         # Task   : {} | Model: {} | N = {}\n\
         # Cost   : {}\n\
         # Proof  : {}\n\
         # ============================================================================\n",
        target.name(),
        rec.source_path,
        rec.name,
        rec.task,
        rec.model,
        rec.n,
        cost_summary,
        rec.proof
    )
}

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

fn emit_cuda_xor(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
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

/// Peephole-fuse consecutive 3-wire classical sorting triplets into DPX `Sort3` gates.
fn fuse_classical_to_dpx(n: usize, gates: &[DirCe]) -> Vec<Vec<DpxOp>> {
    let mut ops = Vec::new();
    let mut i = 0;
    while i < gates.len() {
        if i + 2 < gates.len() {
            let g0 = gates[i];
            let g1 = gates[i + 1];
            let g2 = gates[i + 2];
            if g0.lo < g0.hi && g1.lo < g1.hi && g2.lo < g2.hi && g0 == g2 && g0.hi == g1.lo {
                ops.push(DpxOp::Sort3(g0.lo, g0.hi, g1.hi));
                i += 3;
                continue;
            }
        }
        ops.push(DpxOp::Sort2(gates[i].lo, gates[i].hi));
        i += 1;
    }
    // Schedule into parallel DPX layers
    let mut layers: Vec<Vec<DpxOp>> = Vec::new();
    let mut wl = vec![0usize; n];
    for op in ops {
        let ly = match op {
            DpxOp::Sort2(a, b) => wl[a].max(wl[b]),
            DpxOp::Sort3(a, b, c) => wl[a].max(wl[b]).max(wl[c]),
        };
        if layers.len() <= ly {
            layers.resize_with(ly + 1, Vec::new);
        }
        layers[ly].push(op);
        match op {
            DpxOp::Sort2(a, b) => {
                wl[a] = ly + 1;
                wl[b] = ly + 1;
            }
            DpxOp::Sort3(a, b, c) => {
                wl[a] = ly + 1;
                wl[b] = ly + 1;
                wl[c] = ly + 1;
            }
        }
    }
    layers
}

#[derive(Clone, Copy)]
struct DpxLiveGate {
    op: DpxOp,
    /// Bit 0 = wire 0 live, bit 1 = wire 1 live, bit 2 = wire 2 live.
    live_mask: u8,
}

fn analyze_dpx_liveness(
    n: usize,
    layers: &[Vec<DpxOp>],
    live_outputs: &[usize],
) -> (Vec<Vec<DpxLiveGate>>, usize, usize, usize) {
    let mut live = vec![false; n];
    if live_outputs.is_empty() {
        live.fill(true);
    } else {
        for &w in live_outputs {
            if w < n {
                live[w] = true;
            }
        }
    }
    let mut ann: Vec<Vec<DpxLiveGate>> = vec![Vec::new(); layers.len()];
    let mut s3_count = 0usize;
    let mut s2_count = 0usize;
    let mut total_insns = 0usize;

    for (li, ly) in layers.iter().enumerate().rev() {
        let mut out_ly = Vec::new();
        for &op in ly.iter().rev() {
            match op {
                DpxOp::Sort2(a, b) => {
                    let m = u8::from(live[a]) | (u8::from(live[b]) << 1);
                    if m != 0 {
                        live[a] = true;
                        live[b] = true;
                        s2_count += 1;
                        total_insns += if m == 3 { 2 } else { 1 };
                        out_ly.push(DpxLiveGate { op, live_mask: m });
                    }
                }
                DpxOp::Sort3(a, b, c) => {
                    let m = u8::from(live[a]) | (u8::from(live[b]) << 1) | (u8::from(live[c]) << 2);
                    if m != 0 {
                        live[a] = true;
                        live[b] = true;
                        live[c] = true;
                        s3_count += 1;
                        total_insns += match m {
                            1 | 4 => 1,     // single VIMNMX3 min3 or max3
                            5 => 2,         // min3 + max3
                            2 => 3,         // median-of-3 (min3 + max3 + LOP3)
                            3 | 6 | 7 => 4, // full Sort3 (VIMNMX3 min/max + 2x LOP3.LUT 0x96)
                            _ => 0,
                        };
                        out_ly.push(DpxLiveGate { op, live_mask: m });
                    }
                }
            }
        }
        out_ly.reverse();
        ann[li] = out_ly;
    }
    ann.retain(|ly| !ly.is_empty());
    (ann, s3_count, s2_count, total_insns)
}

fn emit_cuda_dpx(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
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

fn emit_triton(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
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

fn emit_metal(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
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

fn emit_hip_wave64(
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

fn emit_avx2(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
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

fn emit_avx512(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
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

fn emit_neon(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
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

fn emit_scalar_cpp(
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

fn emit_scalar_rust(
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

// ============================================================================
// Target 10: `tfhe-rs` — Rust `tfhe::FheUint` with Automatic Half-CE Pruning
// ============================================================================

fn emit_tfhe_rs(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
    let (live_gates, stats) = rec.effective_liveness();
    let naive_cmux = 2 * stats.total_input_ces;
    let opt_cmux = stats.ops_2f_plus_h();
    let saved_pct = if naive_cmux > 0 {
        100.0 * (naive_cmux.saturating_sub(opt_cmux) as f64) / (naive_cmux as f64)
    } else {
        0.0
    };
    let cost = format!(
        "F = {}, H = {} (H_min={}, H_max={}), 2F+H = {} CMUXes (vs naive 2L={naive_cmux}, -{saved_pct:.1}%), \
         PBS cmps = {}, dead pruned = {}, D = {}",
        stats.full_ces,
        stats.half_ces(),
        stats.half_min_ces,
        stats.half_max_ces,
        opt_cmux,
        stats.live_ces(),
        stats.dead_pruned_ces,
        stats.live_depth
    );
    let mut out = c_header(EmitTarget::TfheRs, rec, &cost);
    out.push_str(
        "// Drop-in TFHE-rs trait abstraction: works directly with `tfhe::FheUint8/16/32/64`!\n\
         // Full-CE uses 1 homomorphic comparison (`fhe_lt`) + 2 CMUXes (`fhe_select`).\n\
         // Half-CE uses 1 homomorphic comparison + 1 CMUX (`fhe_min` / `fhe_max`), pruning dead outputs.\n\n\
         pub trait FheOrderOps: Sized {\n\
         \x20   type Bool;\n\
         \x20   fn fhe_lt(&self, other: &Self) -> Self::Bool;\n\
         \x20   fn fhe_select(cond: &Self::Bool, if_true: &Self, if_false: &Self) -> Self;\n\
         \x20   fn fhe_min(&self, other: &Self) -> Self {\n\
         \x20       let lt = self.fhe_lt(other);\n\
         \x20       Self::fhe_select(&lt, self, other)\n\
         \x20   }\n\
         \x20   fn fhe_max(&self, other: &Self) -> Self {\n\
         \x20       let lt = self.fhe_lt(other);\n\
         \x20       Self::fhe_select(&lt, other, self)\n\
         \x20   }\n\
         }\n\n\
         #[cfg(feature = \"tfhe\")]\n\
         impl<Id: tfhe::FheUintId> FheOrderOps for tfhe::FheUint<Id> {\n\
         \x20   type Bool = tfhe::FheBool;\n\
         \x20   fn fhe_lt(&self, other: &Self) -> Self::Bool {\n\
         \x20       use tfhe::prelude::FheOrd;\n\
         \x20       self.lt(other)\n\
         \x20   }\n\
         \x20   fn fhe_select(cond: &Self::Bool, if_true: &Self, if_false: &Self) -> Self {\n\
         \x20       use tfhe::prelude::IfThenElse;\n\
         \x20       cond.select(if_true, if_false)\n\
         \x20   }\n\
         }\n\n",
    );

    let layers = split_annotated_layers(rec.n, &live_gates);
    let _ = writeln!(
        out,
        "pub fn {fn_name}<T: FheOrderOps>(v: &mut [T; {}]) {{",
        rec.n
    );
    for (li, ly) in layers.iter().enumerate() {
        let _ = writeln!(
            out,
            "    // Layer {li} ({} parallel homomorphic gates)",
            ly.len()
        );
        for g in ly {
            let a = g.ce.lo;
            let b = g.ce.hi;
            match g.kind {
                CeLiveness::Full => {
                    let _ = writeln!(
                        out,
                        "    {{\n\
                         \x20       let lt = v[{a}].fhe_lt(&v[{b}]);\n\
                         \x20       let lo = T::fhe_select(&lt, &v[{a}], &v[{b}]);\n\
                         \x20       let hi = T::fhe_select(&lt, &v[{b}], &v[{a}]);\n\
                         \x20       v[{a}] = lo;\n\
                         \x20       v[{b}] = hi;\n\
                         \x20   }}"
                    );
                }
                CeLiveness::MinOnly => {
                    let _ = writeln!(
                        out,
                        "    v[{a}] = v[{a}].fhe_min(&v[{b}]); // Half-CE min (1 CMUX saved)"
                    );
                }
                CeLiveness::MaxOnly => {
                    let _ = writeln!(
                        out,
                        "    v[{b}] = v[{a}].fhe_max(&v[{b}]); // Half-CE max (1 CMUX saved)"
                    );
                }
                CeLiveness::Dead => {}
            }
        }
    }
    out.push_str("}\n");
    Ok(out)
}

// ============================================================================
// Target 11A: `ckks-heir` — Google HEIR MLIR + OpenFHE/Lattigo Python
// ============================================================================

struct CkksStrideGroup {
    stride: usize,
    asc_lo: Vec<usize>,
    desc_lo: Vec<usize>,
}

fn decompose_ckks_layers(
    layers: &[Vec<DirCe>],
) -> (Vec<Vec<CkksStrideGroup>>, usize, BTreeSet<usize>) {
    let mut out_layers = Vec::with_capacity(layers.len());
    let mut total_rots = 0usize;
    let mut keys = BTreeSet::new();

    for ly in layers {
        let mut by_stride: BTreeMap<usize, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
        for &ce in ly {
            let d = ce.lo.abs_diff(ce.hi);
            let entry = by_stride.entry(d).or_default();
            if ce.lo < ce.hi {
                entry.0.push(ce.lo);
            } else {
                entry.1.push(ce.hi);
            }
        }
        let mut groups = Vec::with_capacity(by_stride.len());
        for (stride, (mut asc_lo, mut desc_lo)) in by_stride {
            asc_lo.sort_unstable();
            desc_lo.sort_unstable();
            total_rots += 2; // rot(+d) and rot(-d)
            keys.insert(stride);
            groups.push(CkksStrideGroup {
                stride,
                asc_lo,
                desc_lo,
            });
        }
        if !groups.is_empty() {
            out_layers.push(groups);
        }
    }
    (out_layers, total_rots, keys)
}

fn dense_mask_f64(n: usize, active: &[usize]) -> String {
    let mut mask = vec!["0.0"; n];
    for &idx in active {
        if idx < n {
            mask[idx] = "1.0";
        }
    }
    format!("[{}]", mask.join(", "))
}

fn emit_ckks_heir(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
    let layers = rec.classical_layers();
    let (ckks_layers, total_rots, distinct_keys) = decompose_ckks_layers(&layers);
    let depth = ckks_layers.len();
    let cost = format!(
        "D = {depth} EvalSign depth, R = {total_rots} Galois rotations, |K| = {} distinct keys (±d)",
        distinct_keys.len() * 2
    );

    let mut out = String::new();

    if matches!(opts.ckks_format, CkksFormat::HeirMlir | CkksFormat::Both) {
        out.push_str(&c_header(EmitTarget::CkksHeir, rec, &cost));
        let n = rec.n;
        let _ = writeln!(
            out,
            "// Google HEIR MLIR constant-stride CKKS lowering (tensor_ext.rotate + fused single-EvalSign)\n\
             module {{\n\
             \x20 func.func private @ckks_eval_sign(%diff: tensor<{n}xf64>) -> tensor<{n}xf64>\n\n\
             \x20 func.func @{fn_name}(%x0: tensor<{n}xf64>) -> tensor<{n}xf64> {{"
        );
        let mut cur = "%x0".to_string();
        let mut tmp_id = 0usize;
        for (li, groups) in ckks_layers.iter().enumerate() {
            let _ = writeln!(
                out,
                "    // ---- Layer {li}: {} stride group(s), {} rotations, +1 EvalSign depth ----",
                groups.len(),
                groups.len() * 2
            );
            let mut acc_cur = cur.clone();
            for grp in groups {
                let d = grp.stride;
                let neg_d = n - (d % n);
                let id = tmp_id;
                tmp_id += 1;
                let _ = writeln!(
                    out,
                    "    %c_pos_{id} = arith.constant {d} : index\n\
                     \x20   %c_neg_{id} = arith.constant {neg_d} : index\n\
                     \x20   %rot_{id} = tensor_ext.rotate {cur}, %c_pos_{id} : tensor<{n}xf64>, index\n\
                     \x20   %diff_{id} = arith.subf {cur}, %rot_{id} : tensor<{n}xf64>\n\
                     \x20   %sgn_{id} = func.call @ckks_eval_sign(%diff_{id}) : (tensor<{n}xf64>) -> tensor<{n}xf64>\n\
                     \x20   %delta_{id} = arith.mulf %sgn_{id}, %diff_{id} : tensor<{n}xf64>"
                );
                let swap_var = if grp.desc_lo.is_empty() {
                    let m_asc = dense_mask_f64(n, &grp.asc_lo);
                    let _ = writeln!(
                        out,
                        "    %masc_{id} = arith.constant dense<{m_asc}> : tensor<{n}xf64>\n\
                         \x20   %swap_{id} = arith.mulf %masc_{id}, %delta_{id} : tensor<{n}xf64>"
                    );
                    format!("%swap_{id}")
                } else if grp.asc_lo.is_empty() {
                    let m_desc = dense_mask_f64(n, &grp.desc_lo);
                    let _ = writeln!(
                        out,
                        "    %ddesc_{id} = arith.subf %diff_{id}, %delta_{id} : tensor<{n}xf64>\n\
                         \x20   %mdesc_{id} = arith.constant dense<{m_desc}> : tensor<{n}xf64>\n\
                         \x20   %swap_{id} = arith.mulf %mdesc_{id}, %ddesc_{id} : tensor<{n}xf64>"
                    );
                    format!("%swap_{id}")
                } else {
                    let m_asc = dense_mask_f64(n, &grp.asc_lo);
                    let m_desc = dense_mask_f64(n, &grp.desc_lo);
                    let _ = writeln!(
                        out,
                        "    %masc_{id} = arith.constant dense<{m_asc}> : tensor<{n}xf64>\n\
                         \x20   %mdesc_{id} = arith.constant dense<{m_desc}> : tensor<{n}xf64>\n\
                         \x20   %ddesc_{id} = arith.subf %diff_{id}, %delta_{id} : tensor<{n}xf64>\n\
                         \x20   %sa_{id} = arith.mulf %masc_{id}, %delta_{id} : tensor<{n}xf64>\n\
                         \x20   %sd_{id} = arith.mulf %mdesc_{id}, %ddesc_{id} : tensor<{n}xf64>\n\
                         \x20   %swap_{id} = arith.addf %sa_{id}, %sd_{id} : tensor<{n}xf64>"
                    );
                    format!("%swap_{id}")
                };
                let _ = writeln!(
                    out,
                    "    %swap_r_{id} = tensor_ext.rotate {swap_var}, %c_neg_{id} : tensor<{n}xf64>, index\n\
                     \x20   %sub_{id} = arith.subf {acc_cur}, {swap_var} : tensor<{n}xf64>\n\
                     \x20   %nxt_{id} = arith.addf %sub_{id}, %swap_r_{id} : tensor<{n}xf64>"
                );
                acc_cur = format!("%nxt_{id}");
            }
            cur = acc_cur;
        }
        let _ = writeln!(
            out,
            "    return {cur} : tensor<{n}xf64>\n\
             \x20 }}\n\
             }}\n"
        );
    }

    if matches!(
        opts.ckks_format,
        CkksFormat::OpenFhePython | CkksFormat::Both
    ) {
        if opts.ckks_format == CkksFormat::Both {
            out.push_str("\n// --- BEGIN OPENFHE / LATTIGO PYTHON ---\n");
        }
        let mut py = String::new();
        py.push_str(&py_header(EmitTarget::CkksHeir, rec, &cost));
        let _ = writeln!(
            py,
            "def {fn_name}_ckks(ct, rot_left, rot_right, eval_sign, mask_mul, add, sub, mul):\n\
             \x20   \"\"\"\n\
             \x20   Constant-stride CKKS OpenFHE/Lattigo codelet.\n\
             \x20   N = {}, Depth D = {depth}, Rotations R = {total_rots}, Distinct Keys = {}.\n\
             \x20   \"\"\"\n\
             \x20   N = {}\n\
             \x20   cur = ct",
            rec.n,
            distinct_keys.len() * 2,
            rec.n
        );
        for (li, groups) in ckks_layers.iter().enumerate() {
            let _ = writeln!(py, "    # Layer {li}: {} stride group(s)", groups.len());
            py.push_str("    layer_in = cur\n");
            for grp in groups {
                let d = grp.stride;
                let _ = writeln!(
                    py,
                    "    # Stride d={d} (asc={}, desc={})",
                    grp.asc_lo.len(),
                    grp.desc_lo.len()
                );
                let _ = writeln!(
                    py,
                    "    rot_pos = rot_left(layer_in, {d})\n\
                     \x20   diff = sub(layer_in, rot_pos)\n\
                     \x20   sgn = eval_sign(diff)\n\
                     \x20   delta = mul(sgn, diff)"
                );
                if grp.desc_lo.is_empty() {
                    let _ = writeln!(py, "    swap_d = mask_mul(delta, {:?}, N)", grp.asc_lo);
                } else if grp.asc_lo.is_empty() {
                    let _ = writeln!(
                        py,
                        "    swap_d = mask_mul(sub(diff, delta), {:?}, N)",
                        grp.desc_lo
                    );
                } else {
                    let _ = writeln!(
                        py,
                        "    swap_d = add(mask_mul(delta, {:?}, N), mask_mul(sub(diff, delta), {:?}, N))",
                        grp.asc_lo, grp.desc_lo
                    );
                }
                let _ = writeln!(
                    py,
                    "    cur = add(sub(cur, swap_d), rot_right(swap_d, {d}))"
                );
            }
        }
        py.push_str("    return cur\n");

        if opts.ckks_format == CkksFormat::Both {
            for line in py.lines() {
                let _ = writeln!(out, "// {line}");
            }
            out.push_str("// --- END OPENFHE / LATTIGO PYTHON ---\n");
        } else {
            out.push_str(&py);
        }
    }

    Ok(out)
}

// ============================================================================
// Target 11B: `mp-spdz` — MP-SPDZ Oblivious MPC Python (`Compiler/library.py`)
// ============================================================================

fn emit_mp_spdz(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
    let (live_gates, stats) = rec.effective_liveness();
    let layers = split_annotated_layers(rec.n, &live_gates);
    let cost = format!(
        "D = {} communication rounds, F = {}, H = {} (2F+H = {} naive muxes; {} oblivious mults with linear hi=a+b-lo), dead pruned = {}",
        layers.len(),
        stats.full_ces,
        stats.half_ces(),
        stats.ops_2f_plus_h(),
        stats.live_ces(),
        stats.dead_pruned_ces
    );
    let mut out = py_header(EmitTarget::MpSpdz, rec, &cost);
    out.push_str(
        "from Compiler.types import sint, sfix\n\n\n\
         def _cond_swap(a, b):\n\
         \x20   \"\"\"1 secret comparison + 1 oblivious if_else + free linear subtraction (hi = a + b - lo).\"\"\"\n\
         \x20   c = a < b\n\
         \x20   lo = c.if_else(a, b)\n\
         \x20   hi = a + b - lo\n\
         \x20   return lo, hi\n\n\n\
         def _half_min(a, b):\n\
         \x20   return (a < b).if_else(a, b)\n\n\n\
         def _half_max(a, b):\n\
         \x20   return (a < b).if_else(b, a)\n\n\n",
    );
    let _ = writeln!(
        out,
        "def {fn_name}(v):\n\
         \x20   \"\"\"Oblivious MP-SPDZ comparator network (N={}, {} rounds, Half-CE pruned).\"\"\"\n\
         \x20   assert len(v) == {}\n\
         \x20   v = list(v)",
        rec.n,
        layers.len(),
        rec.n
    );
    for (li, ly) in layers.iter().enumerate() {
        let _ = writeln!(
            out,
            "    # Round {li}: {} independent comparisons (1 parallel MPC round)",
            ly.len()
        );
        for g in ly {
            let a = g.ce.lo;
            let b = g.ce.hi;
            match g.kind {
                CeLiveness::Full => {
                    let _ = writeln!(out, "    v[{a}], v[{b}] = _cond_swap(v[{a}], v[{b}])");
                }
                CeLiveness::MinOnly => {
                    let _ = writeln!(out, "    v[{a}] = _half_min(v[{a}], v[{b}])  # Half-CE min");
                }
                CeLiveness::MaxOnly => {
                    let _ = writeln!(out, "    v[{b}] = _half_max(v[{a}], v[{b}])  # Half-CE max");
                }
                CeLiveness::Dead => {}
            }
        }
    }
    if !rec.live_outputs.is_empty() && rec.live_outputs.len() < rec.n {
        let _ = writeln!(out, "    # Live output indices: {:?}", rec.live_outputs);
    }
    out.push_str("    return v\n");
    Ok(out)
}

// ============================================================================
// Thorough Unit Tests (Liveness, Exact Algebra, Multi-Format Parsing, All 13 Targets)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn eval_classical(n: usize, gates: &[AnnotatedCe], input: &[i32]) -> Vec<i32> {
        let mut v = input.to_vec();
        assert_eq!(v.len(), n);
        for g in gates {
            let a = v[g.ce.lo];
            let b = v[g.ce.hi];
            match g.kind {
                CeLiveness::Full => {
                    v[g.ce.lo] = a.min(b);
                    v[g.ce.hi] = a.max(b);
                }
                CeLiveness::MinOnly => v[g.ce.lo] = a.min(b),
                CeLiveness::MaxOnly => v[g.ce.hi] = a.max(b),
                CeLiveness::Dead => {}
            }
        }
        v
    }

    #[test]
    fn test_half_ce_liveness_exact_median_11() {
        let path = "records/crossbar/halfce_median_11.json";
        if !Path::new(path).exists() {
            return;
        }
        let src = fs::read_to_string(path).unwrap();
        let rec = parse_record(&src, path).unwrap();
        assert_eq!(rec.n, 11);
        assert_eq!(rec.live_outputs, vec![5]);
        let (gates, _) = rec.to_classical_gates();
        let (ann, stats) = analyze_half_ce_liveness(11, &gates, &[5]);
        assert_eq!(stats.full_ces, 18);
        assert_eq!(stats.half_ces(), 10);
        assert_eq!(stats.ops_2f_plus_h(), 46);
        assert_eq!(stats.dead_pruned_ces, 0);

        // Exhaustive 2^11 = 2048 0-1 verification!
        for x in 0u32..(1u32 << 11) {
            let inp: Vec<i32> = (0..11).map(|i| ((x >> i) & 1) as i32).collect();
            let out = eval_classical(11, &ann, &inp);
            let want_med = i32::from(x.count_ones() >= 6);
            assert_eq!(out[5], want_med, "median mismatch on x={x:#x}");
        }
    }

    #[test]
    fn test_half_ce_pruning_window_record() {
        let path = "records/window/1D_W11_2new_L5_D3.json";
        if !Path::new(path).exists() {
            return;
        }
        let src = fs::read_to_string(path).unwrap();
        let rec = parse_record(&src, path).unwrap();
        let (_, stats) = rec.effective_liveness();
        assert_eq!(stats.full_ces, 1);
        assert_eq!(stats.half_ces(), 4);
        assert_eq!(stats.ops_2f_plus_h(), 6);
    }

    #[test]
    fn test_half_ce_prunes_dead_gates() {
        // 4-wire sort network, but only wire 0 (minimum) is live -> gates touching only {1,2,3} at the end become dead!
        let gates = vec![
            DirCe { lo: 0, hi: 1 },
            DirCe { lo: 2, hi: 3 },
            DirCe { lo: 0, hi: 2 },
            DirCe { lo: 1, hi: 3 }, // dead for wire 0!
            DirCe { lo: 1, hi: 2 }, // dead for wire 0!
        ];
        let (ann, stats) = analyze_half_ce_liveness(4, &gates, &[0]);
        assert_eq!(stats.dead_pruned_ces, 2);
        assert_eq!(stats.full_ces, 0);
        assert_eq!(stats.half_min_ces, 3);
        assert_eq!(stats.ops_2f_plus_h(), 3);
        for x in 0u32..16 {
            let inp: Vec<i32> = (0..4).map(|i| ((x >> i) & 1) as i32).collect();
            let out = eval_classical(4, &ann, &inp);
            let want_min = *inp.iter().min().unwrap();
            assert_eq!(out[0], want_min);
        }
    }

    #[test]
    fn test_ckks_swap_delta_exact_on_median_16() {
        let path = "records/ckks/Median_16_D8_R24_L50.json";
        if !Path::new(path).exists() {
            return;
        }
        let src = fs::read_to_string(path).unwrap();
        let rec = parse_record(&src, path).unwrap();
        let layers = rec.classical_layers();
        let (ckks_layers, total_rots, _) = decompose_ckks_layers(&layers);
        assert_eq!(ckks_layers.len(), 8);
        assert_eq!(total_rots, 24);

        // Verify exact CKKS swap_delta algebra on 200 pseudo-random float vectors (including ties & negatives)!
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
                        let sgn = if diff >= 0.0 { 1.0 } else { 0.0 };
                        swap_d[i] = sgn * diff;
                    }
                    for &i in &grp.desc_lo {
                        let diff = layer_in[i] - layer_in[(i + d) % 16];
                        let sgn = if diff >= 0.0 { 1.0 } else { 0.0 };
                        swap_d[i] = (1.0 - sgn) * diff;
                    }
                    for i in 0..16 {
                        cur[i] = cur[i] - swap_d[i] + swap_d[(i + 16 - d) % 16];
                    }
                }
            }
            // Median_16 puts the two middle elements at wires 7 and 8 (in ascending order or set-equal)
            let mut med_pair = [cur[7], cur[8]];
            med_pair.sort_by(|a, b| a.total_cmp(b));
            assert_eq!(med_pair, [sorted[7], sorted[8]]);
        }
    }

    #[test]
    fn test_emit_all_13_targets_smoke() {
        let cases: &[(EmitTarget, &str)] = &[
            (
                EmitTarget::CudaXor,
                "records/warp/cagra/N16_Stream_Q8B8_Top4_in_8_D3.json",
            ),
            (
                EmitTarget::CudaXor,
                "records/warp/ilp/ilp_16x2_sort32_S10.json",
            ),
            (EmitTarget::CudaDpx, "records/dpx/Median_9_D3_I28.json"),
            (
                EmitTarget::Triton,
                "records/wave64/W64_MMerge_16x4_Top4_D10.json",
            ),
            (
                EmitTarget::Metal,
                "records/warp/cagra/N16_Stream_Q8B8_Top4_in_8_D3.json",
            ),
            (
                EmitTarget::HipWave64,
                "records/wave64/W64_MMerge_16x4_Top4_D10.json",
            ),
            (
                EmitTarget::Avx2,
                "records/tier/simd2_2x8_topk8_r8_1cross.json",
            ),
            (EmitTarget::Avx2, "records/tier/simd1_L8_sort_d6_c1.json"),
            (EmitTarget::Avx2, "records/optimal_sort/Sort_10_29_8.json"),
            (
                EmitTarget::Avx512,
                "records/tier/simd2_2x16_topk16_r16_3cross.json",
            ),
            (
                EmitTarget::Avx512,
                "records/crossbar/avx512_1x16_median_d10_c3.json",
            ),
            (
                EmitTarget::Avx512,
                "records/crossbar/avx512_2x16_sort32_d14_vpermt2d.json",
            ),
            (EmitTarget::Neon, "records/crossbar/neon_2x4_median_p6.json"),
            (EmitTarget::Neon, "records/crossbar/neon_4x4_topk8_p4.json"),
            (
                EmitTarget::ScalarCpp,
                "records/crossbar/halfce_median_11.json",
            ),
            (
                EmitTarget::ScalarRust,
                "records/crossbar/halfce_median_11.json",
            ),
            (EmitTarget::TfheRs, "records/crossbar/halfce_median_11.json"),
            (
                EmitTarget::CkksHeir,
                "records/ckks/Median_16_D8_R24_L50.json",
            ),
            (EmitTarget::MpSpdz, "records/crossbar/halfce_median_11.json"),
        ];

        for &(target, path) in cases {
            if !Path::new(path).exists() {
                continue;
            }
            let code = emit_codelet(target, path, EmitOptions::default())
                .unwrap_or_else(|e| panic!("failed emitting {:?} for {path}: {e}", target));
            assert!(
                code.contains("Generated by `sortforge emit"),
                "missing provenance header for {:?}",
                target
            );
            assert!(
                code.len() > 120,
                "codelet unexpectedly short for {:?}",
                target
            );
        }
    }

    #[test]
    fn test_dpx_all_modes_emit() {
        let path = "records/dpx/Median_9_D3_I28.json";
        if !Path::new(path).exists() {
            return;
        }
        for mode in [
            DpxDataType::Int32,
            DpxDataType::Uint32,
            DpxDataType::Float32Sortable,
            DpxDataType::PackedFp16Idx16,
            DpxDataType::PackedBf16Idx16,
            DpxDataType::S16x2,
        ] {
            let opts = EmitOptions {
                dpx_mode: mode,
                ..Default::default()
            };
            let code = emit_codelet(EmitTarget::CudaDpx, path, opts).unwrap();
            assert!(
                code.contains("sf_"),
                "missing helper for DPX mode {:?}",
                mode
            );
        }
    }
}
