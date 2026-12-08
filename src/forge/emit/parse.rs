//! Zero-dependency JSON parser, multi-format record IR, and backward Half-CE & DPX liveness analysis.

use std::path::Path;

use super::{AnnotatedCe, CeLiveness, DirCe, LivenessStats};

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
// Half-CE Backward Liveness Analyzer
// ============================================================================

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

pub(super) fn split_annotated_layers(n: usize, gates: &[AnnotatedCe]) -> Vec<Vec<AnnotatedCe>> {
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
pub(super) enum DpxOp {
    Sort2(usize, usize),
    Sort3(usize, usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct XorLayer {
    pub(super) mask: usize,
    /// Bit `lane` == 1 iff `lane` takes `max(v[lane], v[lane ^ mask])`, else `min`.
    pub(super) dir_mask: u64,
}

#[derive(Clone, Debug)]
pub(super) struct IlpStage {
    pub(super) mode: String,
    pub(super) m0: usize,
    pub(super) m1: usize,
    pub(super) dir0: u64,
    pub(super) dir1: u64,
    pub(super) post_local_sort: bool,
    pub(super) post_local_desc: u64,
    pub(super) mask4: usize,
    pub(super) desc: String,
}

#[derive(Clone, Debug)]
pub(super) struct Simd1Layer {
    pub(super) kind: String,
    pub(super) perm: Vec<usize>,
    pub(super) blend_max_mask: u32,
    pub(super) k_min: Option<u32>,
    pub(super) k_max: Option<u32>,
    pub(super) ces: Vec<DirCe>,
}

#[derive(Clone, Debug)]
pub(super) struct Simd2Step {
    pub(super) r1_perm: Vec<usize>,
    pub(super) dir_mask: u64,
}

#[derive(Clone, Debug)]
pub(super) struct Vpermt2dLayer {
    pub(super) kind: String,
    pub(super) ces: Vec<DirCe>,
}

#[derive(Clone, Debug)]
pub(super) struct NeonBusStep {
    pub(super) op: String,
    pub(super) minmax: bool,
    pub(super) perm: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(super) struct Neon4x4Step {
    pub(super) op: String,
    pub(super) col_sort4: bool,
    pub(super) perm: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(super) enum NetworkKind {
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
pub(super) struct ParsedRecord {
    pub(super) source_path: String,
    pub(super) default_stem: String,
    pub(super) name: String,
    pub(super) task: String,
    pub(super) model: String,
    pub(super) proof: String,
    pub(super) n: usize,
    pub(super) live_outputs: Vec<usize>,
    pub(super) kind: NetworkKind,
}

impl ParsedRecord {
    /// Lower any parsed record kind into classical directed comparator layers for universal targeting.
    pub(super) fn to_classical_gates(&self) -> (Vec<DirCe>, Option<Vec<CeLiveness>>) {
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

    pub(super) fn classical_layers(&self) -> Vec<Vec<DirCe>> {
        if let NetworkKind::Classical { layers, .. } = &self.kind {
            if !layers.is_empty() {
                return layers.clone();
            }
        }
        let (gates, _) = self.to_classical_gates();
        split_dir_layers(self.n, &gates)
    }

    pub(super) fn effective_liveness(&self) -> (Vec<AnnotatedCe>, LivenessStats) {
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

pub(super) fn parse_record(json_src: &str, source_label: &str) -> Result<ParsedRecord, String> {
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

    // 2. AVX-512 2x16 vpermt2d (with explicit layer schedule; otherwise falls through to `nw`)
    if model == "avx512-2x16-vpermt2d" && root.get("layers").is_some() {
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

// ============================================================================
// Classical-to-DPX Peephole Fusion & Backward DPX Sort3/Sort2 Liveness
// ============================================================================

/// Peephole-fuse consecutive 3-wire classical sorting triplets into DPX `Sort3` gates.
pub(super) fn fuse_classical_to_dpx(n: usize, gates: &[DirCe]) -> Vec<Vec<DpxOp>> {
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
pub(super) struct DpxLiveGate {
    pub(super) op: DpxOp,
    /// Bit 0 = wire 0 live, bit 1 = wire 1 live, bit 2 = wire 2 live.
    pub(super) live_mask: u8,
}

pub(super) fn analyze_dpx_liveness(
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
