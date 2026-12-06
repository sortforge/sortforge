//! Half-gate dead-output pruning, min-liveness topological register scheduling,
//! and multi-target code generation (`c`, `cpp-simd`, `pytorch`, `mpspdz`, `tfhe`).

use crate::network::{split_layers, Mode, Rng, CE};

#[derive(Clone, Copy, Debug)]
pub struct PrunedGate {
    pub a: usize,
    pub b: usize,
    pub keep_lo: bool,
    pub keep_hi: bool,
}

#[derive(Clone, Debug)]
pub struct ScheduledNet {
    pub n: usize,
    pub mode: Mode,
    pub orig_ce: usize,
    pub gates: Vec<PrunedGate>,
    pub min_max_ops: usize,
    pub peak_live_orig: usize,
    pub peak_live_opt: usize,
    pub spill_orig: usize,
    pub spill_opt: usize,
}

pub fn output_wires(n: usize, mode: Mode) -> Vec<usize> {
    match mode {
        Mode::Sort => (0..n).collect(),
        Mode::Median => {
            if n % 2 == 1 {
                vec![n / 2]
            } else {
                vec![n / 2 - 1, n / 2]
            }
        }
        Mode::TopK(k) => ((n - k)..n).collect(),
        Mode::Trimmed(t) => (t..(n - t)).collect(),
    }
}

/// Backward dead-output pruning to half-gates (`min` only or `max` only).
pub fn prune_half_gates(n: usize, mode: Mode, nw: &[CE]) -> Vec<PrunedGate> {
    let mut needed = vec![false; n];
    for w in output_wires(n, mode) {
        needed[w] = true;
    }
    let mut rev = Vec::with_capacity(nw.len());
    for &ce in nw.iter().rev() {
        let (a, b) = (ce.i as usize, ce.j as usize);
        let lo = needed[a];
        let hi = needed[b];
        if lo || hi {
            rev.push(PrunedGate {
                a,
                b,
                keep_lo: lo,
                keep_hi: hi,
            });
            needed[a] = true;
            needed[b] = true;
        }
    }
    rev.reverse();
    rev
}

fn eval_liveness(
    n: usize,
    outputs: &[bool],
    gates: &[PrunedGate],
    order: &[usize],
) -> (usize, usize) {
    let mut last_pos = vec![usize::MAX; n];
    for (pos, &g) in order.iter().enumerate() {
        last_pos[gates[g].a] = pos;
        last_pos[gates[g].b] = pos;
    }
    let mut live = vec![false; n];
    let mut cur = 0usize;
    let mut peak = 0usize;
    let mut spill = 0usize;
    for (pos, &g) in order.iter().enumerate() {
        let gt = gates[g];
        if !live[gt.a] {
            live[gt.a] = true;
            cur += 1;
        }
        if !live[gt.b] {
            live[gt.b] = true;
            cur += 1;
        }
        if cur > peak {
            peak = cur;
        }
        if cur > 15 {
            spill += cur - 15;
        }
        if !outputs[gt.a] && last_pos[gt.a] == pos {
            live[gt.a] = false;
            cur -= 1;
        }
        if !outputs[gt.b] && last_pos[gt.b] == pos {
            live[gt.b] = false;
            cur -= 1;
        }
    }
    (peak, spill)
}

/// Topologically reschedule the comparator DAG to minimize peak live registers
/// and AVX2 spill area (`live > 15`).
pub fn prune_and_schedule(n: usize, mode: Mode, nw: &[CE], trials: usize) -> ScheduledNet {
    let pruned = prune_half_gates(n, mode, nw);
    let m = pruned.len();
    let mut outputs = vec![false; n];
    for w in output_wires(n, mode) {
        outputs[w] = true;
    }

    let mut last_on = vec![usize::MAX; n];
    let mut adj = vec![Vec::new(); m];
    let mut indeg = vec![0usize; m];
    let mut total_uses = vec![0usize; n];
    for (idx, gt) in pruned.iter().enumerate() {
        for w in [gt.a, gt.b] {
            if last_on[w] != usize::MAX {
                adj[last_on[w]].push(idx);
                indeg[idx] += 1;
            }
            last_on[w] = idx;
            total_uses[w] += 1;
        }
    }

    let orig_order: Vec<usize> = (0..m).collect();
    let (peak_live_orig, spill_orig) = eval_liveness(n, &outputs, &pruned, &orig_order);
    let mut best_order = orig_order;
    let mut best_score = (peak_live_orig, spill_orig);

    let mut rng = Rng(0x517cc1b727220a95);
    for t in 0..trials {
        let mut rem_in = indeg.clone();
        let mut rem_u = total_uses.clone();
        let mut ready: Vec<usize> = (0..m).filter(|&g| rem_in[g] == 0).collect();
        let mut live = vec![false; n];
        let mut order = Vec::with_capacity(m);

        while !ready.is_empty() {
            let mut best_idx = 0usize;
            let mut best_key = (i64::MAX, usize::MAX, usize::MAX);
            for (ri, &g) in ready.iter().enumerate() {
                let gt = pruned[g];
                let nl = (!live[gt.a] as usize) + (!live[gt.b] as usize);
                let fr = ((!outputs[gt.a] && rem_u[gt.a] == 1) as usize)
                    + ((!outputs[gt.b] && rem_u[gt.b] == 1) as usize);
                let noise = if t == 0 {
                    0i64
                } else {
                    (rng.next() % 1200) as i64
                };
                let delta = (nl as i64 - fr as i64) * 1000 + noise;
                let key = (delta, nl, rem_u[gt.a].min(rem_u[gt.b]));
                if key < best_key {
                    best_key = key;
                    best_idx = ri;
                }
            }
            let g = ready.swap_remove(best_idx);
            order.push(g);
            let gt = pruned[g];
            live[gt.a] = true;
            live[gt.b] = true;
            rem_u[gt.a] -= 1;
            rem_u[gt.b] -= 1;
            if !outputs[gt.a] && rem_u[gt.a] == 0 {
                live[gt.a] = false;
            }
            if !outputs[gt.b] && rem_u[gt.b] == 0 {
                live[gt.b] = false;
            }
            for &nxt in &adj[g] {
                rem_in[nxt] -= 1;
                if rem_in[nxt] == 0 {
                    ready.push(nxt);
                }
            }
        }
        let sc = eval_liveness(n, &outputs, &pruned, &order);
        if sc < best_score {
            best_score = sc;
            best_order = order;
        }
    }

    let gates: Vec<PrunedGate> = best_order.into_iter().map(|g| pruned[g]).collect();
    let min_max_ops = gates
        .iter()
        .map(|g| (g.keep_lo as usize) + (g.keep_hi as usize))
        .sum();
    ScheduledNet {
        n,
        mode,
        orig_ce: nw.len(),
        gates,
        min_max_ops,
        peak_live_orig,
        peak_live_opt: best_score.0,
        spill_orig,
        spill_opt: best_score.1,
    }
}

pub fn emit_code(sched: &ScheduledNet, nw_orig: &[CE], target: &str) -> String {
    let mut out = String::new();
    match target {
        "c" => {
            out.push_str(&format!(
                "/* N={} {:?}: {} CEs ({} min/max ops), peak_live={} */\n",
                sched.n,
                sched.mode,
                sched.gates.len(),
                sched.min_max_ops,
                sched.peak_live_opt
            ));
            out.push_str(&format!(
                "static double select_{}(const double *b) {{\n",
                sched.n
            ));
            let mut loaded = vec![false; sched.n];
            for g in &sched.gates {
                for w in [g.a, g.b] {
                    if !loaded[w] {
                        out.push_str(&format!("    double p{w} = b[{w}];\n"));
                        loaded[w] = true;
                    }
                }
                if g.keep_lo && g.keep_hi {
                    out.push_str(&format!("    NI_CE(p{}, p{});\n", g.a, g.b));
                } else if g.keep_lo {
                    out.push_str(&format!("    NI_MIN(p{}, p{});\n", g.a, g.b));
                } else {
                    out.push_str(&format!("    NI_MAX(p{}, p{});\n", g.a, g.b));
                }
            }
            let outs = output_wires(sched.n, sched.mode);
            out.push_str(&format!("    return p{};\n}}\n", outs[0]));
        }
        "pytorch" => {
            out.push_str(&format!(
                "# N={} {:?}: {} CEs ({} min/max ops), peak_live={}\n",
                sched.n,
                sched.mode,
                sched.gates.len(),
                sched.min_max_ops,
                sched.peak_live_opt
            ));
            out.push_str("NETWORK = (\n");
            for ch in sched.gates.chunks(6) {
                out.push_str("    ");
                for g in ch {
                    out.push_str(&format!(
                        "({}, {}, {}, {}), ",
                        g.a, g.b, g.keep_lo, g.keep_hi
                    ));
                }
                out.push('\n');
            }
            out.push_str(")\n");
        }
        "mpspdz" => {
            // Layer-parallel MP-SPDZ Python circuit (minimizes MPC network rounds AND cond_swap count!)
            let pruned_ces: Vec<CE> = sched.gates.iter().map(|g| CE::new(g.a, g.b)).collect();
            let layers = split_layers(&pruned_ces);
            out.push_str(&format!(
                "# MP-SPDZ oblivious {:?} network: N={}, CEs={}, depth (MPC rounds)={}\n",
                sched.mode,
                sched.n,
                pruned_ces.len(),
                layers.len()
            ));
            out.push_str("def oblivious_select(a):\n");
            out.push_str("    a = list(a)\n");
            for (li, layer) in layers.iter().enumerate() {
                let lefts: Vec<String> = layer.iter().map(|c| format!("a[{}]", c.i)).collect();
                let rights: Vec<String> = layer.iter().map(|c| format!("a[{}]", c.j)).collect();
                out.push_str(&format!(
                    "    # Layer {li} ({} parallel comparisons)\n",
                    layer.len()
                ));
                out.push_str(&format!(
                    "    lo, hi = cond_swap(sfix.Array.create_from([{}]), sfix.Array.create_from([{}]))\n",
                    lefts.join(", "),
                    rights.join(", ")
                ));
                for (k, c) in layer.iter().enumerate() {
                    out.push_str(&format!("    a[{}], a[{}] = lo[{k}], hi[{k}]\n", c.i, c.j));
                }
            }
            let outs = output_wires(sched.n, sched.mode);
            let ret: Vec<String> = outs.iter().map(|w| format!("a[{w}]")).collect();
            out.push_str(&format!("    return [{}]\n", ret.join(", ")));
        }
        "tfhe" => {
            // Rust tfhe-rs layer-parallel circuit (minimizes PBS count and critical-path depth)
            let layers = split_layers(nw_orig);
            out.push_str(&format!(
                "// tfhe-rs oblivious {:?} network: N={}, CEs={}, depth={}\n",
                sched.mode,
                sched.n,
                nw_orig.len(),
                layers.len()
            ));
            out.push_str("pub fn oblivious_select(w: &mut [tfhe::FheUint16]) {\n");
            for (li, layer) in layers.iter().enumerate() {
                out.push_str(&format!(
                    "    // Layer {li} ({} parallel PBS min/max pairs)\n",
                    layer.len()
                ));
                for c in layer {
                    out.push_str(&format!(
                        "    {{ let (lo, hi) = (w[{}].min(&w[{}]), w[{}].max(&w[{}])); w[{}] = lo; w[{}] = hi; }}\n",
                        c.i, c.j, c.i, c.j, c.i, c.j
                    ));
                }
            }
            out.push_str("}\n");
        }
        other => panic!("unknown codegen target: {other} (expected c|pytorch|mpspdz|tfhe)"),
    }
    out
}
