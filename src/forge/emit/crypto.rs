//! Encrypted (FHE) and MPC codelet emitters: `tfhe-rs`, `ckks-heir`, and `mp-spdz`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as FmtWrite;

use super::parse::{split_annotated_layers, ParsedRecord};
use super::{c_header, py_header, CeLiveness, CkksFormat, DirCe, EmitOptions, EmitTarget};

// ============================================================================
// Target 10: `tfhe-rs` — Rust `tfhe::FheUint` with Automatic Half-CE Pruning
// ============================================================================

pub(super) fn emit_tfhe_rs(
    rec: &ParsedRecord,
    fn_name: &str,
    _opts: &EmitOptions,
) -> Result<String, String> {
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

pub(super) struct CkksStrideGroup {
    pub(super) stride: usize,
    pub(super) asc_lo: Vec<usize>,
    pub(super) desc_lo: Vec<usize>,
}

pub(super) fn decompose_ckks_layers(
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

pub(super) fn emit_ckks_heir(
    rec: &ParsedRecord,
    fn_name: &str,
    opts: &EmitOptions,
) -> Result<String, String> {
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

pub(super) fn emit_mp_spdz(
    rec: &ParsedRecord,
    fn_name: &str,
    _opts: &EmitOptions,
) -> Result<String, String> {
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
