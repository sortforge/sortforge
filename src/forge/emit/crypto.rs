//! Encrypted (FHE) and MPC codelet emitters: `tfhe-rs`, `ckks-heir`, and `mp-spdz`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as FmtWrite;

use super::parse::{split_annotated_layers, ParsedRecord};
use super::{
    c_header, emit_half_ce_gates, format_liveness_cost, py_header, CkksFormat, DirCe, EmitOptions,
    EmitTarget,
};

// ============================================================================
// Target 10: `tfhe-rs` — Rust `tfhe::FheUint` with Automatic Half-CE Pruning
// ============================================================================

pub(super) fn emit_tfhe_rs(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
    let (live_gates, stats) = rec.effective_liveness()?;
    let naive_cmux = 2 * stats.total_input_ces;
    let saved_pct = if naive_cmux > 0 {
        100.0 * (naive_cmux.saturating_sub(stats.ops_2f_plus_h()) as f64) / (naive_cmux as f64)
    } else {
        0.0
    };
    let cost = format!(
        "{}, PBS cmps = {} (vs naive 2L={naive_cmux}, -{saved_pct:.1}%)",
        format_liveness_cost("", &stats, "CMUXes"),
        stats.live_ces()
    );
    let mut out = c_header(EmitTarget::TfheRs, rec, &cost);
    out.push_str(
        "// Drop-in TFHE-rs trait abstraction: works directly with `tfhe::FheUint8/16/32/64`!\n\
         // Full-CE: 1 homomorphic cmp (`fhe_lt`) + 2 CMUXes; Half-CE: 1 cmp + 1 CMUX (`fhe_min`/`fhe_max`).\n\n\
         pub trait FheOrderOps: Sized {\n\
         \x20   type Bool;\n\
         \x20   fn fhe_lt(&self, other: &Self) -> Self::Bool;\n\
         \x20   fn fhe_select(cond: &Self::Bool, if_true: &Self, if_false: &Self) -> Self;\n\
         \x20   fn fhe_min(&self, other: &Self) -> Self { let lt = self.fhe_lt(other); Self::fhe_select(&lt, self, other) }\n\
         \x20   fn fhe_max(&self, other: &Self) -> Self { let lt = self.fhe_lt(other); Self::fhe_select(&lt, other, self) }\n\
         }\n\n\
         #[cfg(feature = \"tfhe\")]\n\
         impl<Id: tfhe::FheUintId> FheOrderOps for tfhe::FheUint<Id> {\n\
         \x20   type Bool = tfhe::FheBool;\n\
         \x20   fn fhe_lt(&self, other: &Self) -> Self::Bool { use tfhe::prelude::FheOrd; self.lt(other) }\n\
         \x20   fn fhe_select(cond: &Self::Bool, a: &Self, b: &Self) -> Self { use tfhe::prelude::IfThenElse; cond.select(a, b) }\n\
         }\n\n",
    );

    let layers = split_annotated_layers(rec.n, &live_gates);
    let _ = writeln!(out, "pub fn {fn_name}<T: FheOrderOps>(v: &mut [T; {}]) {{", rec.n);
    for (li, ly) in layers.iter().enumerate() {
        let _ = writeln!(out, "    // Layer {li} ({} parallel homomorphic gates)", ly.len());
        emit_half_ce_gates(
            &mut out,
            ly,
            |o, a, b| {
                let _ = writeln!(
                    o,
                    "    {{ let lt = v[{a}].fhe_lt(&v[{b}]);\n\
                     \x20     let lo = T::fhe_select(&lt, &v[{a}], &v[{b}]);\n\
                     \x20     let hi = T::fhe_select(&lt, &v[{b}], &v[{a}]);\n\
                     \x20     v[{a}] = lo; v[{b}] = hi; }}"
                );
            },
            |o, a, b| { let _ = writeln!(o, "    v[{a}] = v[{a}].fhe_min(&v[{b}]); // Half-CE min (1 CMUX saved)"); },
            |o, a, b| { let _ = writeln!(o, "    v[{b}] = v[{a}].fhe_max(&v[{b}]); // Half-CE max (1 CMUX saved)"); },
        );
    }
    out.push_str("}\n");
    Ok(out)
}

// ============================================================================
// Target 11A: `ckks-heir` — Google HEIR MLIR + OpenFHE/Lattigo Python
// ============================================================================

pub(super) struct CkksStrideGroup {
    pub(super) stride: usize,
    pub(super) asc_lo: Vec<usize>,
    pub(super) desc_lo: Vec<usize>,
}

pub(super) fn decompose_ckks_layers(layers: &[Vec<DirCe>]) -> (Vec<Vec<CkksStrideGroup>>, usize, BTreeSet<usize>) {
    let mut out_layers = Vec::with_capacity(layers.len());
    let mut total_rots = 0usize;
    let mut keys = BTreeSet::new();
    for ly in layers {
        let mut by_stride: BTreeMap<usize, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
        for &ce in ly {
            let d = ce.lo.abs_diff(ce.hi);
            if d == 0 {
                continue;
            }
            let entry = by_stride.entry(d).or_default();
            if ce.lo < ce.hi { entry.0.push(ce.lo); } else { entry.1.push(ce.hi); }
        }
        let mut groups = Vec::with_capacity(by_stride.len());
        for (stride, (mut asc_lo, mut desc_lo)) in by_stride {
            asc_lo.sort_unstable();
            desc_lo.sort_unstable();
            total_rots += 2;
            keys.insert(stride);
            groups.push(CkksStrideGroup { stride, asc_lo, desc_lo });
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

pub(super) fn emit_ckks_heir(rec: &ParsedRecord, fn_name: &str, opts: &EmitOptions) -> Result<String, String> {
    if rec.n == 0 {
        return Err("ckks-heir requires N > 0".into());
    }
    let layers = rec.classical_layers()?;
    let (ckks_layers, total_rots, distinct_keys) = decompose_ckks_layers(&layers);
    let depth = ckks_layers.len();
    let cost = format!(
        "D = {depth} EvalStep depth, R = {total_rots} Galois rotations, |K| = {} distinct keys (±d)",
        distinct_keys.len() * 2
    );
    let mut out = String::new();
    let n = rec.n;

    if matches!(opts.ckks_format, CkksFormat::HeirMlir | CkksFormat::Both) {
        out.push_str(&c_header(EmitTarget::CkksHeir, rec, &cost));
        let _ = writeln!(
            out,
            "// Google HEIR MLIR constant-stride CKKS lowering (tensor_ext.rotate + fused single-EvalStep)\n\
             // Contract: @ckks_eval_step(%diff) returns the unit step in {{0.0, 1.0}} (1.0 iff diff >= 0,\n\
             // i.e. 0.5 * (1.0 + EvalSign(diff)) when wrapping a standard [-1, +1] CKKS EvalSign).\n\
             module {{\n\
             \x20 func.func private @ckks_eval_step(%diff: tensor<{n}xf64>) -> tensor<{n}xf64>\n\n\
             \x20 func.func @{fn_name}(%x0: tensor<{n}xf64>) -> tensor<{n}xf64> {{"
        );
        let mut cur = "%x0".to_string();
        let mut tmp_id = 0usize;
        for (li, groups) in ckks_layers.iter().enumerate() {
            let _ = writeln!(out, "    // ---- Layer {li}: {} stride group(s), {} rotations ----", groups.len(), groups.len() * 2);
            let mut acc = cur.clone();
            for grp in groups {
                let d = grp.stride % n;
                if d == 0 {
                    continue;
                }
                let neg_d = (n - d) % n;
                let id = tmp_id;
                tmp_id += 1;
                let _ = writeln!(
                    out,
                    "    %c_pos_{id} = arith.constant {d} : index\n\
                     \x20   %c_neg_{id} = arith.constant {neg_d} : index\n\
                     \x20   %rot_{id} = tensor_ext.rotate {cur}, %c_pos_{id} : tensor<{n}xf64>, index\n\
                     \x20   %diff_{id} = arith.subf {cur}, %rot_{id} : tensor<{n}xf64>\n\
                     \x20   %step_{id} = func.call @ckks_eval_step(%diff_{id}) : (tensor<{n}xf64>) -> tensor<{n}xf64>\n\
                     \x20   %delta_{id} = arith.mulf %step_{id}, %diff_{id} : tensor<{n}xf64>"
                );
                let has_asc = !grp.asc_lo.is_empty();
                let has_desc = !grp.desc_lo.is_empty();
                if has_asc {
                    let _ = writeln!(out, "    %masc_{id} = arith.constant dense<{}> : tensor<{n}xf64>", dense_mask_f64(n, &grp.asc_lo));
                }
                if has_desc {
                    let _ = writeln!(
                        out,
                        "    %ddesc_{id} = arith.subf %diff_{id}, %delta_{id} : tensor<{n}xf64>\n\
                         \x20   %mdesc_{id} = arith.constant dense<{}> : tensor<{n}xf64>",
                        dense_mask_f64(n, &grp.desc_lo)
                    );
                }
                match (has_asc, has_desc) {
                    (true, false) => { let _ = writeln!(out, "    %swap_{id} = arith.mulf %masc_{id}, %delta_{id} : tensor<{n}xf64>"); }
                    (false, true) => { let _ = writeln!(out, "    %swap_{id} = arith.mulf %mdesc_{id}, %ddesc_{id} : tensor<{n}xf64>"); }
                    (true, true) => {
                        let _ = writeln!(
                            out,
                            "    %sa_{id} = arith.mulf %masc_{id}, %delta_{id} : tensor<{n}xf64>\n\
                             \x20   %sd_{id} = arith.mulf %mdesc_{id}, %ddesc_{id} : tensor<{n}xf64>\n\
                             \x20   %swap_{id} = arith.addf %sa_{id}, %sd_{id} : tensor<{n}xf64>"
                        );
                    }
                    (false, false) => continue,
                }
                let _ = writeln!(
                    out,
                    "    %swap_r_{id} = tensor_ext.rotate %swap_{id}, %c_neg_{id} : tensor<{n}xf64>, index\n\
                     \x20   %sub_{id} = arith.subf {acc}, %swap_{id} : tensor<{n}xf64>\n\
                     \x20   %nxt_{id} = arith.addf %sub_{id}, %swap_r_{id} : tensor<{n}xf64>"
                );
                acc = format!("%nxt_{id}");
            }
            cur = acc;
        }
        let _ = writeln!(out, "    return {cur} : tensor<{n}xf64>\n  }}\n}}\n");
    }

    if matches!(opts.ckks_format, CkksFormat::OpenFhePython | CkksFormat::Both) {
        if opts.ckks_format == CkksFormat::Both {
            out.push_str("\n// --- BEGIN OPENFHE / LATTIGO PYTHON ---\n");
        }
        let mut py = py_header(EmitTarget::CkksHeir, rec, &cost);
        let _ = writeln!(
            py,
            "def {fn_name}_ckks(ct, rot_left, rot_right, eval_step, mask_mul, add, sub, mul):\n\
             \x20   \"\"\"Constant-stride CKKS codelet (N={n}, D={depth}, R={total_rots}, |K|={}).\n\
             \x20   Contract: `eval_step(diff)` MUST return unit step in {{0.0, 1.0}} (1.0 iff diff >= 0).\n\
             \x20   For standard [-1, +1] EvalSign, pass `lambda d: 0.5 * (1.0 + eval_sign(d))`.\"\"\"\n\
             \x20   N = {n}\n    cur = ct",
            distinct_keys.len() * 2
        );
        for (li, groups) in ckks_layers.iter().enumerate() {
            let _ = writeln!(py, "    # Layer {li}: {} stride group(s)\n    layer_in = cur", groups.len());
            for grp in groups {
                let d = grp.stride % n;
                if d == 0 {
                    continue;
                }
                let _ = writeln!(
                    py,
                    "    rot_pos = rot_left(layer_in, {d})\n\
                     \x20   diff = sub(layer_in, rot_pos)\n\
                     \x20   delta = mul(eval_step(diff), diff)"
                );
                let swap_expr = match (grp.asc_lo.is_empty(), grp.desc_lo.is_empty()) {
                    (false, true) => format!("mask_mul(delta, {:?}, N)", grp.asc_lo),
                    (true, false) => format!("mask_mul(sub(diff, delta), {:?}, N)", grp.desc_lo),
                    (false, false) => format!(
                        "add(mask_mul(delta, {:?}, N), mask_mul(sub(diff, delta), {:?}, N))",
                        grp.asc_lo, grp.desc_lo
                    ),
                    (true, true) => continue,
                };
                let _ = writeln!(
                    py,
                    "    swap_d = {swap_expr}\n    cur = add(sub(cur, swap_d), rot_right(swap_d, {d}))"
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

pub(super) fn emit_mp_spdz(rec: &ParsedRecord, fn_name: &str, _opts: &EmitOptions) -> Result<String, String> {
    let (live_gates, stats) = rec.effective_liveness()?;
    let layers = split_annotated_layers(rec.n, &live_gates);
    let cost = format!(
        "D = {} communication rounds, {}, {} oblivious mults with linear hi=a+b-lo",
        layers.len(),
        format_liveness_cost("", &stats, "naive muxes"),
        stats.live_ces()
    );
    let mut out = py_header(EmitTarget::MpSpdz, rec, &cost);
    out.push_str(
        "from Compiler.types import sint, sfix\n\n\n\
         def _cond_swap(a, b):\n\
         \x20   \"\"\"1 secret cmp + 1 oblivious if_else + free linear subtraction (hi = a + b - lo).\"\"\"\n\
         \x20   lo = (a < b).if_else(a, b)\n\
         \x20   return lo, a + b - lo\n\n\n\
         def _half_min(a, b): return (a < b).if_else(a, b)\n\
         def _half_max(a, b): return (a < b).if_else(b, a)\n\n\n",
    );
    let _ = writeln!(
        out,
        "def {fn_name}(v):\n\
         \x20   \"\"\"Oblivious MP-SPDZ comparator network (N={}, {} rounds, Half-CE pruned).\"\"\"\n\
         \x20   assert len(v) == {}\n    v = list(v)",
        rec.n, layers.len(), rec.n
    );
    for (li, ly) in layers.iter().enumerate() {
        let _ = writeln!(out, "    # Round {li}: {} independent comparisons (1 parallel MPC round)", ly.len());
        emit_half_ce_gates(
            &mut out,
            ly,
            |o, a, b| { let _ = writeln!(o, "    v[{a}], v[{b}] = _cond_swap(v[{a}], v[{b}])"); },
            |o, a, b| { let _ = writeln!(o, "    v[{a}] = _half_min(v[{a}], v[{b}])  # Half-CE min"); },
            |o, a, b| { let _ = writeln!(o, "    v[{b}] = _half_max(v[{a}], v[{b}])  # Half-CE max"); },
        );
    }
    if !rec.live_outputs.is_empty() && rec.live_outputs.len() < rec.n {
        let _ = writeln!(out, "    # Live output indices: {:?}", rec.live_outputs);
    }
    out.push_str("    return v\n");
    Ok(out)
}
