//! Multi-format record IR, bounds-checked JSON parsing, and backward Half-CE & DPX liveness analysis.

use std::path::Path;

use crate::json::{parse_json, JsonVal};

use super::{AnnotatedCe, CeLiveness, DirCe, LivenessStats};

const fn ce(lo: usize, hi: usize) -> DirCe {
    DirCe { lo, hi }
}

// ============================================================================
// Half-CE Backward Liveness Analyzer & Layer Scheduler
// ============================================================================

fn build_annotated_stats(
    n: usize,
    gates: &[DirCe],
    kinds: &[CeLiveness],
) -> (Vec<AnnotatedCe>, LivenessStats) {
    let mut stats = LivenessStats {
        total_input_ces: gates.len(),
        ..LivenessStats::default()
    };
    let mut surviving = Vec::with_capacity(gates.len());
    for (&ce, &kind) in gates.iter().zip(kinds) {
        match kind {
            CeLiveness::Full => stats.full_ces += 1,
            CeLiveness::MinOnly => stats.half_min_ces += 1,
            CeLiveness::MaxOnly => stats.half_max_ces += 1,
            CeLiveness::Dead => {
                stats.dead_pruned_ces += 1;
                continue;
            }
        }
        surviving.push(AnnotatedCe { ce, kind });
    }
    stats.live_depth = compute_annotated_depth(n, &surviving);
    (surviving, stats)
}

/// Automatic backward dead-output Half-CE liveness analyzer.
///
/// Classifies each comparator into `Full`, `MinOnly`, `MaxOnly`, or `Dead` (omitting `Dead` gates).
/// If `live_outputs` is empty, all `0..n` wires are treated as live.
pub fn analyze_half_ce_liveness(
    n: usize,
    gates: &[DirCe],
    live_outputs: &[usize],
) -> (Vec<AnnotatedCe>, LivenessStats) {
    let mut live = vec![live_outputs.is_empty(); n];
    for &w in live_outputs {
        if w < n {
            live[w] = true;
        }
    }

    let mut kinds = vec![CeLiveness::Dead; gates.len()];
    for (idx, &g) in gates.iter().enumerate().rev() {
        let kind = match (g.lo < n && live[g.lo], g.hi < n && live[g.hi]) {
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

    build_annotated_stats(n, gates, &kinds)
}

fn compute_annotated_depth(n: usize, gates: &[AnnotatedCe]) -> usize {
    let mut wl = vec![0usize; n];
    let mut max_d = 0usize;
    for g in gates {
        if g.kind == CeLiveness::Dead || g.ce.lo >= n || g.ce.hi >= n {
            continue;
        }
        // Reserve both wires so reported depth matches `split_annotated_layers` with zero WAR hazards.
        let d = wl[g.ce.lo].max(wl[g.ce.hi]) + 1;
        wl[g.ce.lo] = d;
        wl[g.ce.hi] = d;
        max_d = max_d.max(d);
    }
    max_d
}

fn schedule_layers<T: Copy>(
    n: usize,
    items: &[T],
    wires: impl Fn(T) -> Option<(usize, usize)>,
) -> Vec<Vec<T>> {
    let mut layers: Vec<Vec<T>> = Vec::new();
    let mut wl = vec![0usize; n];
    for &item in items {
        let Some((a, b)) = wires(item) else { continue };
        if a >= n || b >= n {
            continue;
        }
        let ly = wl[a].max(wl[b]);
        if layers.len() <= ly {
            layers.resize_with(ly + 1, Vec::new);
        }
        layers[ly].push(item);
        wl[a] = ly + 1;
        wl[b] = ly + 1;
    }
    layers
}

pub(super) fn split_annotated_layers(n: usize, gates: &[AnnotatedCe]) -> Vec<Vec<AnnotatedCe>> {
    schedule_layers(n, gates, |g| {
        (g.kind != CeLiveness::Dead).then_some((g.ce.lo, g.ce.hi))
    })
}

fn split_dir_layers(n: usize, gates: &[DirCe]) -> Vec<Vec<DirCe>> {
    schedule_layers(n, gates, |g| Some((g.lo, g.hi)))
}

// ============================================================================
// Multi-Format Record Structures & Classical Lowering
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
    pub(super) perm: Option<Vec<usize>>,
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

fn push_local_sort2(out: &mut Vec<DirCe>, lanes: usize, desc_mask: u64) {
    for i in 0..lanes {
        let (a, b) = (2 * i, 2 * i + 1);
        out.push(if ((desc_mask >> i) & 1) != 0 { ce(b, a) } else { ce(a, b) });
    }
}

fn push_local_sort4(out: &mut Vec<DirCe>, base: usize) {
    for &(a, b) in &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)] {
        out.push(ce(base + a, base + b));
    }
}

fn push_xor_slot_ces(out: &mut Vec<DirCe>, lanes: usize, slot: usize, mask: usize, dir: u64) {
    if mask == 0 {
        return;
    }
    for i in 0..lanes {
        let j = i ^ mask;
        if i < j && j < lanes {
            let (wi, wj) = (2 * i + slot, 2 * j + slot);
            out.push(if ((dir >> j) & 1) != 0 { ce(wi, wj) } else { ce(wj, wi) });
        }
    }
}

fn neon4x4_perm_from_op(op: &str) -> Option<Vec<usize>> {
    let mut loc: Vec<usize> = (0..16).collect();
    if op == "id" {
        return Some(loc);
    }
    if op == "shear_0123" {
        for r in 1..4 {
            loc[4 * r..4 * r + 4].rotate_left(r);
        }
        return Some(loc);
    }
    let b = op.as_bytes();
    if b.len() >= 6 && b[0] == b'r' && (b'0'..=b'3').contains(&b[1]) && b[2] == b'_' {
        let row = &mut loc[4 * (b[1] - b'0') as usize..][..4];
        match &op[3..] {
            "rev64" => {
                row.swap(0, 1);
                row.swap(2, 3);
                return Some(loc);
            }
            "ext1" => { row.rotate_left(1); return Some(loc); }
            "ext2" => { row.rotate_left(2); return Some(loc); }
            "ext3" => { row.rotate_left(3); return Some(loc); }
            _ => {}
        }
    }
    None
}

fn apply_perm(loc: &mut [usize], perm: &[usize]) {
    let prev = loc.to_vec();
    for (slot, &src) in perm.iter().enumerate() {
        loc[slot] = prev[src];
    }
}

/// Relabel wires by `final_loc^{-1}` so logical output slot `s` lands directly on physical wire `s`,
/// keeping Half-CE `live_outputs` pruning and all classical backends exact.
fn relabel_to_logical_outputs(n: usize, gates: &mut [DirCe], final_loc: &[usize]) -> Result<(), String> {
    if final_loc.len() != n {
        return Err(format!("wire permutation length {} != N ({n})", final_loc.len()));
    }
    let mut inv = vec![usize::MAX; n];
    for (slot, &wire) in final_loc.iter().enumerate() {
        if wire >= n || inv[wire] != usize::MAX {
            return Err(format!("non-bijective wire permutation in classical lowering (N={n})"));
        }
        inv[wire] = slot;
    }
    for g in gates {
        g.lo = inv[g.lo];
        g.hi = inv[g.hi];
    }
    Ok(())
}

impl ParsedRecord {
    pub(super) fn override_live_outputs(&mut self, live: Vec<usize>) {
        self.live_outputs = live;
        if let NetworkKind::Classical { explicit_kinds, .. } = &mut self.kind {
            *explicit_kinds = None;
        }
    }

    /// Lower any parsed record kind into classical directed comparator layers for universal targeting.
    pub(super) fn to_classical_gates(&self) -> Result<(Vec<DirCe>, Option<Vec<CeLiveness>>), String> {
        match &self.kind {
            NetworkKind::Classical { gates, explicit_kinds, .. } => {
                Ok((gates.clone(), explicit_kinds.clone()))
            }
            NetworkKind::Dpx { layers } => {
                let mut out = Vec::new();
                for ly in layers {
                    for &op in ly {
                        match op {
                            DpxOp::Sort2(a, b) => out.push(ce(a, b)),
                            DpxOp::Sort3(a, b, c) => out.extend_from_slice(&[ce(a, b), ce(b, c), ce(a, b)]),
                        }
                    }
                }
                Ok((out, None))
            }
            NetworkKind::WarpXor { lanes, layers } => {
                let mut out = Vec::new();
                for ly in layers {
                    for i in 0..*lanes {
                        let j = i ^ ly.mask;
                        if i < j && j < *lanes {
                            let (i_hi, j_hi) = (((ly.dir_mask >> i) & 1) != 0, ((ly.dir_mask >> j) & 1) != 0);
                            if i_hi != j_hi {
                                out.push(if j_hi { ce(i, j) } else { ce(j, i) });
                            }
                        }
                    }
                }
                Ok((out, None))
            }
            NetworkKind::WarpIlp {
                lanes,
                regs_per_lane,
                init_local_sort,
                init_local_desc,
                stages,
            } => {
                let mut out = Vec::new();
                match *regs_per_lane {
                    2 => {
                        if *init_local_sort {
                            push_local_sort2(&mut out, *lanes, *init_local_desc);
                        }
                        for st in stages {
                            if st.mode == "cross_slot_antipodal" && st.m0 > 0 {
                                for i in 0..*lanes {
                                    let j = i ^ st.m0;
                                    if i < j && j < *lanes {
                                        let (i0, i1, j0, j1) = (2 * i, 2 * i + 1, 2 * j, 2 * j + 1);
                                        out.push(if ((st.dir0 >> i) & 1) != 0 { ce(j1, i0) } else { ce(i0, j1) });
                                        out.push(if ((st.dir1 >> i) & 1) != 0 { ce(j0, i1) } else { ce(i1, j0) });
                                    }
                                }
                            } else if st.mode != "cross_slot_antipodal" {
                                push_xor_slot_ces(&mut out, *lanes, 0, st.m0, st.dir0);
                                push_xor_slot_ces(&mut out, *lanes, 1, st.m1, st.dir1);
                            }
                            if st.post_local_sort {
                                push_local_sort2(&mut out, *lanes, st.post_local_desc);
                            }
                        }
                        Ok((out, None))
                    }
                    4 => {
                        for i in 0..*lanes {
                            push_local_sort4(&mut out, 4 * i);
                        }
                        for st in stages {
                            if st.mask4 == 0 || st.mask4 >= *lanes {
                                return Err(format!(
                                    "invalid 4-way WarpIlp stage mask {} for {lanes} lanes",
                                    st.mask4
                                ));
                            }
                            let antipodal = st.mode.contains("antipodal");
                            for i in 0..*lanes {
                                let j = i ^ st.mask4;
                                if i < j && j < *lanes {
                                    for r in 0..4 {
                                        let pr = if antipodal { 3 - r } else { r };
                                        out.push(ce(4 * i + r, 4 * j + pr));
                                    }
                                }
                            }
                            if st.mask4 == 1 || st.post_local_sort {
                                for i in 0..*lanes {
                                    push_local_sort4(&mut out, 4 * i);
                                }
                            }
                        }
                        Ok((out, None))
                    }
                    other => Err(format!(
                        "unsupported WarpIlp regs_per_lane={other} for classical lowering"
                    )),
                }
            }
            NetworkKind::Simd1Reg { layers, .. } => {
                Ok((layers.iter().flat_map(|ly| ly.ces.iter().copied()).collect(), None))
            }
            NetworkKind::Avx512Vpermt2d { layers, .. } => {
                Ok((layers.iter().flat_map(|ly| ly.ces.iter().copied()).collect(), None))
            }
            NetworkKind::Simd2Reg { lanes, steps } => {
                let mut loc: Vec<usize> = (0..(2 * *lanes)).collect();
                let mut out = Vec::new();
                for st in steps {
                    apply_perm(&mut loc[*lanes..], &st.r1_perm);
                    for i in 0..*lanes {
                        let (a, b) = (loc[i], loc[*lanes + i]);
                        out.push(if ((st.dir_mask >> i) & 1) != 0 { ce(b, a) } else { ce(a, b) });
                    }
                }
                relabel_to_logical_outputs(2 * *lanes, &mut out, &loc)?;
                Ok((out, None))
            }
            NetworkKind::Neon2x4Bus { steps } => {
                let mut loc: Vec<usize> = (0..8).collect();
                let mut out = Vec::new();
                for st in steps {
                    apply_perm(&mut loc, &st.perm);
                    if st.minmax {
                        for i in 0..4 {
                            out.push(ce(loc[i], loc[i + 4]));
                        }
                    }
                }
                relabel_to_logical_outputs(8, &mut out, &loc)?;
                Ok((out, None))
            }
            NetworkKind::Neon4x4Bus { steps } => {
                let mut loc: Vec<usize> = (0..16).collect();
                let mut out = Vec::new();
                for st in steps {
                    if let Some(ref p) = st.perm {
                        apply_perm(&mut loc, p);
                    } else if let Some(p) = neon4x4_perm_from_op(&st.op) {
                        apply_perm(&mut loc, &p);
                    } else if st.op == "r1_ext2_max_and_r2_ext2_min" {
                        out.extend_from_slice(&[
                            ce(loc[4], loc[6]),
                            ce(loc[5], loc[7]),
                            ce(loc[8], loc[10]),
                            ce(loc[9], loc[11]),
                        ]);
                    } else if st.op == "r1_rev64_max_and_r2_rev64_min" {
                        out.extend_from_slice(&[ce(loc[6], loc[7]), ce(loc[8], loc[9])]);
                    } else {
                        return Err(format!(
                            "unsupported NEON 4x4 op '{}' for classical lowering",
                            st.op
                        ));
                    }
                    if st.col_sort4 {
                        for &(ra, rb) in &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)] {
                            for lane in 0..4 {
                                out.push(ce(loc[4 * ra + lane], loc[4 * rb + lane]));
                            }
                        }
                    }
                }
                relabel_to_logical_outputs(16, &mut out, &loc)?;
                Ok((out, None))
            }
        }
    }

    pub(super) fn classical_layers(&self) -> Result<Vec<Vec<DirCe>>, String> {
        if let NetworkKind::Classical { layers, .. } = &self.kind {
            if !layers.is_empty() {
                return Ok(layers.clone());
            }
        }
        let (gates, _) = self.to_classical_gates()?;
        Ok(split_dir_layers(self.n, &gates))
    }

    pub(super) fn effective_liveness(&self) -> Result<(Vec<AnnotatedCe>, LivenessStats), String> {
        let (gates, explicit) = self.to_classical_gates()?;
        if let Some(exp) = explicit {
            if exp.len() == gates.len() {
                return Ok(build_annotated_stats(self.n, &gates, &exp));
            }
        }
        Ok(analyze_half_ce_liveness(self.n, &gates, &self.live_outputs))
    }
}

// ============================================================================
// Bounds-Checked JSON Record Parser
// ============================================================================

fn j_str<'a>(v: &'a JsonVal, k: &str, def: &'a str) -> &'a str {
    v.get(k).and_then(JsonVal::as_str).unwrap_or(def)
}
fn j_usize(v: &JsonVal, k: &str) -> Option<usize> {
    v.get(k).and_then(JsonVal::as_usize)
}
fn j_u64(v: &JsonVal, k: &str) -> Option<u64> {
    v.get(k).and_then(JsonVal::as_u64_hex_or_int)
}
fn j_bool(v: &JsonVal, k: &str, def: bool) -> bool {
    v.get(k).and_then(JsonVal::as_bool).unwrap_or(def)
}

fn validate_perm(perm: &[usize], expected: usize, ctx: &str) -> Result<(), String> {
    if perm.len() != expected {
        return Err(format!("{ctx}: expected perm length {expected}, got {}", perm.len()));
    }
    if let Some(&bad) = perm.iter().find(|&&v| v >= expected) {
        return Err(format!("{ctx}: perm index {bad} out of bounds (len={expected})"));
    }
    Ok(())
}

fn validate_ces(gates: &[DirCe], n: usize, ctx: &str) -> Result<(), String> {
    for &g in gates {
        if g.lo >= n || g.hi >= n {
            return Err(format!("{ctx}: comparator [{}, {}] out of bounds for N={n}", g.lo, g.hi));
        }
    }
    Ok(())
}

fn validate_dpx_layers(layers: &[Vec<DpxOp>], n: usize) -> Result<(), String> {
    for ly in layers {
        for &op in ly {
            match op {
                DpxOp::Sort2(a, b) if a >= n || b >= n => {
                    return Err(format!("DPX Sort2({a}, {b}) out of bounds for N={n}"));
                }
                DpxOp::Sort3(a, b, c) if a >= n || b >= n || c >= n => {
                    return Err(format!("DPX Sort3({a}, {b}, {c}) out of bounds for N={n}"));
                }
                _ => {}
            }
        }
    }
    Ok(())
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
    let name = j_str(&root, "name", &stem).to_string();
    let model_raw = j_str(&root, "model", "").to_string();
    let task = root
        .get("task")
        .and_then(JsonVal::as_str)
        .map(str::to_string)
        .unwrap_or_else(|| infer_task_from_stem(&stem));
    let proof = ["proof_type", "proof", "proof_method", "verified", "guarantee"]
        .iter()
        .find_map(|k| root.get(k).and_then(JsonVal::as_str))
        .unwrap_or("verified sortforge record")
        .to_string();
    let k = j_usize(&root, "k").or_else(|| j_usize(&root, "k_out"));
    let lanes_opt = j_usize(&root, "lanes");
    let n_opt = j_usize(&root, "N").or_else(|| j_usize(&root, "n")).or(lanes_opt);

    let mut live_outputs = ["output_wires", "keep_lanes", "keep_wires"]
        .iter()
        .find_map(|key| root.get(key).and_then(JsonVal::as_usize_vec))
        .unwrap_or_default();
    if live_outputs.is_empty() {
        if let Some(mid) = root.get("middle_third_wires").and_then(JsonVal::as_usize_vec) {
            if mid.len() == 2 && mid[0] <= mid[1] {
                live_outputs = (mid[0]..=mid[1]).collect();
            }
        }
    }

    let (n, default_model, kind) = if model_raw == "neon-2x4-bus" {
        let steps_arr = root.get("steps").and_then(JsonVal::as_arr).ok_or("missing steps in neon-2x4-bus JSON")?;
        let mut steps = Vec::with_capacity(steps_arr.len());
        for st in steps_arr {
            let perm = st.get("perm").and_then(JsonVal::as_usize_vec).ok_or("missing perm in neon-2x4-bus step")?;
            validate_perm(&perm, 8, "neon-2x4-bus")?;
            steps.push(NeonBusStep {
                op: j_str(st, "op", "id").into(),
                minmax: j_bool(st, "minmax", true),
                perm,
            });
        }
        (n_opt.unwrap_or(8), "neon-2x4-bus", NetworkKind::Neon2x4Bus { steps })
    } else if model_raw == "neon-4x4-bus" && root.get("steps").and_then(JsonVal::as_arr).is_some() {
        let steps_arr = root.get("steps").and_then(JsonVal::as_arr).unwrap();
        let mut steps = Vec::with_capacity(steps_arr.len());
        for st in steps_arr {
            let perm = match st.get("perm") {
                Some(v) => {
                    let p = v.as_usize_vec().ok_or("invalid perm in neon-4x4-bus step")?;
                    validate_perm(&p, 16, "neon-4x4-bus")?;
                    Some(p)
                }
                None => None,
            };
            steps.push(Neon4x4Step {
                op: j_str(st, "op", "id").into(),
                col_sort4: j_bool(st, "col_sort4", true),
                perm,
            });
        }
        (n_opt.unwrap_or(16), "neon-4x4-bus", NetworkKind::Neon4x4Bus { steps })
    } else if model_raw == "avx512-2x16-vpermt2d" && root.get("layers").is_some() {
        let lanes = lanes_opt.unwrap_or(16);
        let n = n_opt.unwrap_or(lanes * 2);
        let layers_arr = root.get("layers").and_then(JsonVal::as_arr).ok_or("missing layers in avx512-2x16-vpermt2d JSON")?;
        let mut layers = Vec::with_capacity(layers_arr.len());
        for ly in layers_arr {
            let ces = parse_ce_pair_list(ly.get("ces").ok_or("missing ces in avx512-2x16-vpermt2d layer")?)?;
            validate_ces(&ces, n, "avx512-2x16-vpermt2d")?;
            layers.push(Vpermt2dLayer { kind: j_str(ly, "kind", "vpermt2d").into(), ces });
        }
        (n, "avx512-2x16-vpermt2d", NetworkKind::Avx512Vpermt2d { lanes, layers })
    } else if model_raw == "simd-1reg" || model_raw == "avx512-1reg-masked" {
        let lanes = lanes_opt.unwrap_or(8);
        let n = n_opt.unwrap_or(lanes);
        let layers_arr = root.get("layers").and_then(JsonVal::as_arr).ok_or("missing layers in simd-1reg JSON")?;
        let mut layers = Vec::with_capacity(layers_arr.len());
        for ly in layers_arr {
            let perm = ly.get("perm").and_then(JsonVal::as_usize_vec).ok_or("missing perm in simd-1reg layer")?;
            validate_perm(&perm, lanes, "simd-1reg")?;
            let ces = ly.get("ces").map(parse_ce_pair_list).transpose()?.unwrap_or_default();
            validate_ces(&ces, n, "simd-1reg")?;
            layers.push(Simd1Layer {
                kind: j_str(ly, "kind", "vpermd").into(),
                perm,
                blend_max_mask: j_u64(ly, "blend_max_mask").unwrap_or(0) as u32,
                k_min: j_u64(ly, "k_min").map(|v| v as u32),
                k_max: j_u64(ly, "k_max").map(|v| v as u32),
                ces,
            });
        }
        (n, "simd-1reg", NetworkKind::Simd1Reg { lanes, layers })
    } else if model_raw == "simd-2reg" {
        let lanes = lanes_opt.unwrap_or(8);
        let n = n_opt.unwrap_or(lanes * 2);
        let steps_arr = root.get("steps").and_then(JsonVal::as_arr).ok_or("missing steps in simd-2reg JSON")?;
        let mut steps = Vec::with_capacity(steps_arr.len());
        for st in steps_arr {
            let r1_perm = st.get("r1_perm").and_then(JsonVal::as_usize_vec).ok_or("missing r1_perm in simd-2reg step")?;
            validate_perm(&r1_perm, lanes, "simd-2reg")?;
            steps.push(Simd2Step { r1_perm, dir_mask: j_u64(st, "dir_mask").unwrap_or(0) });
        }
        (n, "simd-2reg", NetworkKind::Simd2Reg { lanes, steps })
    } else if let Some(stages_arr) = root.get("stages").and_then(JsonVal::as_arr) {
        let lanes = lanes_opt.unwrap_or(16);
        let regs_per_lane = j_usize(&root, "regs_per_lane").unwrap_or(2);
        let n = n_opt.unwrap_or(lanes * regs_per_lane);
        let stages = stages_arr
            .iter()
            .map(|st| IlpStage {
                mode: j_str(st, "mode", "same_slot_parallel").into(),
                m0: j_usize(st, "m0").unwrap_or(0),
                m1: j_usize(st, "m1").unwrap_or(0),
                dir0: j_u64(st, "dir0").unwrap_or(0),
                dir1: j_u64(st, "dir1").unwrap_or(0),
                post_local_sort: j_bool(st, "post_local_sort", false),
                post_local_desc: j_u64(st, "post_local_desc").unwrap_or(0),
                mask4: j_usize(st, "mask").unwrap_or(0),
                desc: j_str(st, "desc", "").into(),
            })
            .collect();
        (
            n,
            "dual-issue-warp-ilp",
            NetworkKind::WarpIlp {
                lanes,
                regs_per_lane,
                init_local_sort: j_bool(&root, "init_local_sort", false),
                init_local_desc: j_u64(&root, "init_local_desc").unwrap_or(0),
                stages,
            },
        )
    } else if let Some(ops_arr) = root
        .get("ops")
        .and_then(JsonVal::as_arr)
        .filter(|arr| arr.first().and_then(JsonVal::as_obj).is_some())
    {
        let mut gates = Vec::with_capacity(ops_arr.len());
        let mut kinds = Vec::with_capacity(ops_arr.len());
        let mut max_w = 0usize;
        for op in ops_arr {
            let i = j_usize(op, "i").ok_or("missing i in ops entry")?;
            let j = j_usize(op, "j").ok_or("missing j in ops entry")?;
            max_w = max_w.max(i).max(j);
            gates.push(ce(i, j));
            kinds.push(match j_str(op, "mode", "full") {
                "min_only" | "min" => CeLiveness::MinOnly,
                "max_only" | "max" => CeLiveness::MaxOnly,
                _ => CeLiveness::Full,
            });
        }
        let n = n_opt.unwrap_or(max_w + 1);
        validate_ces(&gates, n, "scalar-halfce")?;
        let layers = split_dir_layers(n, &gates);
        (n, "scalar-halfce", NetworkKind::Classical { gates, layers, explicit_kinds: Some(kinds) })
    } else if let Some(xl) = root.get("xor_layers").and_then(JsonVal::as_arr).or_else(|| {
        let arr = root.get("layers").and_then(JsonVal::as_arr)?;
        arr.first()?.get("mask").is_some().then_some(arr)
    }) {
        let layers = parse_xor_layers(xl)?;
        let n = n_opt.unwrap_or(32);
        (n, "pure-xor", NetworkKind::WarpXor { lanes: n, layers })
    } else if let Some(ly_arr) = root.get("layers").and_then(JsonVal::as_arr) {
        let has_sort3 = root.get("sort3").is_some()
            || j_usize(&root, "sort3_gates").unwrap_or(0) > 0
            || j_str(&root, "backend", "") == "dpx"
            || ly_arr.iter().any(|ly| {
                ly.as_arr().is_some_and(|gs| gs.iter().any(|g| g.as_arr().is_some_and(|t| t.len() == 3)))
            });

        if has_sort3 {
            let mut dpx_layers = Vec::with_capacity(ly_arr.len());
            let mut max_w = 0usize;
            for ly in ly_arr {
                let mut ops = Vec::new();
                for g in ly.as_arr().ok_or("expected array in DPX layers")? {
                    let ws = g.as_usize_vec().ok_or("expected wire indices in DPX gate")?;
                    max_w = ws.iter().copied().fold(max_w, usize::max);
                    match ws.as_slice() {
                        [a, b] => ops.push(DpxOp::Sort2(*a, *b)),
                        [a, b, c] => ops.push(DpxOp::Sort3(*a, *b, *c)),
                        _ => return Err(format!("unsupported DPX gate arity {}", ws.len())),
                    }
                }
                dpx_layers.push(ops);
            }
            let n = n_opt.unwrap_or(max_w + 1);
            validate_dpx_layers(&dpx_layers, n)?;
            (n, "dpx-sm90", NetworkKind::Dpx { layers: dpx_layers })
        } else if ly_arr.first().and_then(|v| v.get("stride")).is_some() {
            let mut layers = Vec::with_capacity(ly_arr.len());
            let mut gates = Vec::new();
            let mut max_w = 0usize;
            for ly in ly_arr {
                let d = j_usize(ly, "stride").ok_or("missing stride in CKKS stride layer")?;
                let mut m = j_u64(ly, "active_lo").ok_or("missing active_lo in CKKS stride layer")?;
                let flip = j_u64(ly, "flip_lo").unwrap_or(0);
                let mut pairs = Vec::new();
                while m != 0 {
                    let i = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let j = i + d;
                    max_w = max_w.max(j);
                    let g = if ((flip >> i) & 1) != 0 { ce(j, i) } else { ce(i, j) };
                    pairs.push(g);
                    gates.push(g);
                }
                layers.push(pairs);
            }
            let n = n_opt.unwrap_or(max_w + 1);
            validate_ces(&gates, n, "ckks-stride")?;
            (n, "ckks-stride", NetworkKind::Classical { gates, layers, explicit_kinds: None })
        } else {
            let mut layers = Vec::with_capacity(ly_arr.len());
            let mut gates = Vec::new();
            let mut max_w = 0usize;
            for ly in ly_arr {
                let pairs = parse_ce_pair_list(ly.get("ces").unwrap_or(ly))?;
                for &g in &pairs {
                    max_w = max_w.max(g.lo).max(g.hi);
                    gates.push(g);
                }
                layers.push(pairs);
            }
            let n = n_opt.unwrap_or(max_w + 1);
            validate_ces(&gates, n, "layered-ce")?;
            (n, "layered-ce", NetworkKind::Classical { gates, layers, explicit_kinds: None })
        }
    } else if let Some(nw_val) = root.get("nw") {
        let gates = parse_ce_pair_list(nw_val)?;
        let n = n_opt.unwrap_or_else(|| gates.iter().map(|g| g.lo.max(g.hi)).max().unwrap_or(0) + 1);
        validate_ces(&gates, n, "classical-ce")?;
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
        (n, "classical-ce", NetworkKind::Classical { gates, layers, explicit_kinds })
    } else {
        return Err(format!(
            "unrecognized sortforge JSON schema in '{source_label}' (expected one of: nw, layers, xor_layers, stages, steps, ops)"
        ));
    };

    if live_outputs.is_empty() {
        live_outputs = infer_live_outputs(n, &task, k, &stem);
    }

    Ok(ParsedRecord {
        source_path: source_label.to_string(),
        default_stem: stem,
        name,
        task,
        model: if model_raw.is_empty() { default_model.into() } else { model_raw },
        proof,
        n,
        live_outputs,
        kind,
    })
}

fn parse_ce_pair_list(val: &JsonVal) -> Result<Vec<DirCe>, String> {
    let arr = val.as_arr().ok_or("expected array of [a, b] pairs")?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let pair = item.as_usize_vec().ok_or("expected [a, b] integer pair")?;
        if pair.len() != 2 {
            return Err(format!("expected 2-element comparator pair, got {}", pair.len()));
        }
        out.push(ce(pair[0], pair[1]));
    }
    Ok(out)
}

fn parse_xor_layers(arr: &[JsonVal]) -> Result<Vec<XorLayer>, String> {
    arr.iter()
        .map(|item| {
            Ok(XorLayer {
                mask: j_usize(item, "mask").ok_or("missing mask in XOR layer")?,
                dir_mask: j_u64(item, "dir_mask").ok_or("missing dir_mask in XOR layer")?,
            })
        })
        .collect()
}

fn infer_task_from_stem(stem: &str) -> String {
    let low = stem.to_ascii_lowercase();
    if low.contains("median") || low.starts_with("med_") {
        "median"
    } else if low.contains("byztrim") || low.contains("trimmed") {
        "trimmed"
    } else if low.contains("stopk") || low.contains("sortedtop") {
        "sorted_topk"
    } else if low.contains("topk") || low.contains("top") {
        "topk"
    } else if low.contains("halver") {
        "halver"
    } else {
        "sort"
    }
    .into()
}

fn infer_live_outputs(n: usize, task: &str, k: Option<usize>, stem: &str) -> Vec<usize> {
    let low = task.to_ascii_lowercase();
    if low == "median" || low.starts_with("med") {
        return if n % 2 == 1 {
            vec![n / 2]
        } else if n >= 2 {
            vec![n / 2 - 1, n / 2]
        } else {
            Vec::new()
        };
    }
    if let Some(kk) = k.filter(|&kk| kk > 0 && kk < n) {
        if low.contains("mmerge") || low.contains("top") {
            if !stem.to_ascii_lowercase().contains("w64_")
                && low.contains("topk")
                && !low.contains("mmerge")
            {
                return (0..kk).collect();
            }
            return ((n - kk)..n).collect();
        }
    }
    if let Some(rest) = stem.to_ascii_lowercase().strip_prefix("halfce_topk") {
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(kk) = digits.parse::<usize>() {
            if kk > 0 && kk < n {
                return ((n - kk)..n).collect();
            }
        }
    }
    Vec::new()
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
            let (g0, g1, g2) = (gates[i], gates[i + 1], gates[i + 2]);
            if g0.lo < g0.hi && g1.lo < g1.hi && g2.lo < g2.hi && g0 == g2 && g0.hi == g1.lo {
                ops.push(DpxOp::Sort3(g0.lo, g0.hi, g1.hi));
                i += 3;
                continue;
            }
        }
        ops.push(DpxOp::Sort2(gates[i].lo, gates[i].hi));
        i += 1;
    }
    let mut layers: Vec<Vec<DpxOp>> = Vec::new();
    let mut wl = vec![0usize; n];
    for op in ops {
        let ly = match op {
            DpxOp::Sort2(a, b) if a < n && b < n => wl[a].max(wl[b]),
            DpxOp::Sort3(a, b, c) if a < n && b < n && c < n => wl[a].max(wl[b]).max(wl[c]),
            _ => continue,
        };
        if layers.len() <= ly {
            layers.resize_with(ly + 1, Vec::new);
        }
        layers[ly].push(op);
        match op {
            DpxOp::Sort2(a, b) => { wl[a] = ly + 1; wl[b] = ly + 1; }
            DpxOp::Sort3(a, b, c) => { wl[a] = ly + 1; wl[b] = ly + 1; wl[c] = ly + 1; }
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
    let mut live = vec![live_outputs.is_empty(); n];
    for &w in live_outputs {
        if w < n {
            live[w] = true;
        }
    }
    let mut ann = vec![Vec::new(); layers.len()];
    let (mut s3_count, mut s2_count, mut total_insns) = (0usize, 0usize, 0usize);

    for (li, ly) in layers.iter().enumerate().rev() {
        let mut out_ly = Vec::new();
        for &op in ly.iter().rev() {
            match op {
                DpxOp::Sort2(a, b) if a < n && b < n => {
                    let m = u8::from(live[a]) | (u8::from(live[b]) << 1);
                    if m != 0 {
                        live[a] = true;
                        live[b] = true;
                        s2_count += 1;
                        total_insns += if m == 3 { 2 } else { 1 };
                        out_ly.push(DpxLiveGate { op, live_mask: m });
                    }
                }
                DpxOp::Sort3(a, b, c) if a < n && b < n && c < n => {
                    let m = u8::from(live[a]) | (u8::from(live[b]) << 1) | (u8::from(live[c]) << 2);
                    if m != 0 {
                        live[a] = true;
                        live[b] = true;
                        live[c] = true;
                        s3_count += 1;
                        total_insns += match m {
                            1 | 4 => 1,         // single VIMNMX3 min3 or max3
                            5 => 2,             // min3 + max3
                            2 | 3 | 6 | 7 => 4, // VIMNMX3 min3 + max3 + 2x LOP3.LUT 0x96
                            _ => 0,
                        };
                        out_ly.push(DpxLiveGate { op, live_mask: m });
                    }
                }
                _ => {}
            }
        }
        out_ly.reverse();
        ann[li] = out_ly;
    }
    ann.retain(|ly| !ly.is_empty());
    (ann, s3_count, s2_count, total_insns)
}
