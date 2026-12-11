//! Joint Pareto Periodic-Template SAT/SA Synthesizer & Register-Pebble Scheduler (`periodic-forge`).
//!
//! Optimizes the joint hardware Pareto frontier **`(C, R_live, step_depth, global_depth)`** for
//! periodic merge cleanup templates `F(g, d)` and finite leaf kernels (`M_4(4)`, `Sort_16`):
//!
//! 1. **Exact Streaming Schedule Optimizer (`optimize_streaming_schedule`):**
//!    Computes valid lag vectors `lags[0..C]` preserving every cross-block wire dependency of
//!    `instantiate_f(g, R, net)` for all `R >= 0`, minimizes `carry` and `peak_live` (with lazy
//!    load, eager store, and topological intra-step reordering), and reports exact `step_depth`
//!    and `global_depth`.
//! 2. **Layered SAT-CEGIS Periodic Synthesizer (`synthesize_periodic_sat`):**
//!    Encodes `D` wire-disjoint periodic layers over candidate `PGate(u, s)` with `s % g != 0`
//!    and `(u + s) / g <= max_delta` into CaDiCaL, refines against counterexample monotone
//!    profiles `d >= z_0 >= ... >= z_{g-1} = 0` on `g * d` wires, and extracts the non-dominated
//!    `(C, R_live, step_depth, carry)` Pareto skyline.
//! 3. **Joint-Objective Simulated Annealing (`synthesize_periodic_sa`):**
//!    Bit-parallel 64-way SWAR SA for larger `(g, d)` such as `F(8, 8)` (`C <= 36`,
//!    `R_live <= 28`), jointly minimizing failures, `C`, `R_live`, and `step_depth`.
//! 4. **Register-Pebble Scheduler (`schedule_pebble`):**
//!    Finds zero-reload topological schedules (`peak_live <= K`) when feasible (e.g. `M_4(4)` at
//!    `R_live = 13`), or Belady-optimal minimum-eviction array-slot schedules (`peak_live <= K`,
//!    zero stack spills) for full sorters such as `Sort_16`.

use crate::forge::common::low_mask_u64;
use crate::forge::periodic::{
    compute_depth_pairs, instantiate_f, sigma, verify_periodic_exhaustive, PGate,
};
use crate::network::Rng;
use crate::sat::{FLit, Sat};
use std::fmt;
use std::time::{Duration, Instant};

/// Exact streaming execution metrics and schedule for a periodic network `F(g, d)`.
#[derive(Clone, Debug)]
pub struct StreamingSchedule {
    pub g: usize,
    pub gates: Vec<PGate>,
    pub lags: Vec<i32>,
    pub step_order: Vec<usize>,
    pub carry: usize,
    pub peak_live: usize,
    pub step_depth: usize,
    pub global_depth: usize,
    pub sigma: usize,
    pub max_delta: usize,
    pub spans: Vec<usize>,
}

impl StreamingSchedule {
    /// Format the template gates as compact `(u,s),(u,s),...` text.
    pub fn format_gates(&self) -> String {
        self.gates
            .iter()
            .map(|gt| format!("({},{})", gt.u, gt.s))
            .collect::<Vec<_>>()
            .join(",")
    }
}

impl fmt::Display for StreamingSchedule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "g={} C={} peak_live={} carry={} step_d={} glob_d={} sigma={} max_delta={} spans={:?} lags={:?} step_order={:?} gates=[{}]",
            self.g,
            self.gates.len(),
            self.peak_live,
            self.carry,
            self.step_depth,
            self.global_depth,
            self.sigma,
            self.max_delta,
            self.spans,
            self.lags,
            self.step_order,
            self.format_gates(),
        )
    }
}

/// Minimum required lag difference `lag[j] - lag[i]` so periodic gate `a` (earlier) and `b`
/// (later) preserve wire order on every block `k1, k2 >= 0`, or `None` if their endpoints never
/// collide modulo `g`.
fn min_lag_diff(g: usize, a: PGate, b: PGate) -> Option<i32> {
    let gi = g as i32;
    let e1 = [a.u as i32, (a.u + a.s) as i32];
    let e2 = [b.u as i32, (b.u + b.s) as i32];
    let mut req: Option<i32> = None;
    for &x1 in &e1 {
        for &x2 in &e2 {
            if (x2 - x1).rem_euclid(gi) == 0 {
                let d = (x2 - x1).div_euclid(gi);
                req = Some(req.map_or(d, |old| old.max(d)));
            }
        }
    }
    req
}

/// Verify that `lags` preserves EVERY cross-block wire dependency `i < j` for ALL `k1, k2 >= 0`.
pub fn verify_lags_preserve_deps(g: usize, gates: &[PGate], lags: &[i32]) -> bool {
    let c = gates.len();
    if lags.len() != c {
        return false;
    }
    for i in 0..c {
        for j in (i + 1)..c {
            if let Some(req) = min_lag_diff(g, gates[i], gates[j]) {
                if lags[j] - lags[i] < req {
                    return false;
                }
            }
        }
    }
    true
}

/// Compact wire-dependency DAG shared by both streaming intra-step reordering and pebble scheduling.
struct WireDag {
    preds: Vec<usize>,
    succs: Vec<Vec<usize>>,
    wire_uses: Vec<usize>,
}

impl WireDag {
    fn build(num_wires: usize, pairs: &[(usize, usize)]) -> Self {
        let m = pairs.len();
        let mut preds = vec![0usize; m];
        let mut succs = vec![Vec::new(); m];
        let mut last_on = vec![None::<usize>; num_wires];
        let mut wire_uses = vec![0usize; num_wires];

        for (idx, &(a, b)) in pairs.iter().enumerate() {
            wire_uses[a] += 1;
            wire_uses[b] += 1;
            for w in [a, b] {
                if let Some(p) = last_on[w] {
                    if !succs[p].contains(&idx) {
                        succs[p].push(idx);
                        preds[idx] += 1;
                    }
                }
                last_on[w] = Some(idx);
            }
        }
        Self {
            preds,
            succs,
            wire_uses,
        }
    }

    /// Generate one register-pressure-minimizing topological order of `pairs`.
    /// Wires with `init_live[w] == true` start resident; wires with `can_free[w] == true` are
    /// released immediately after their last use.
    fn greedy_topo_order(
        &self,
        pairs: &[(usize, usize)],
        init_live: &[bool],
        can_free: &[bool],
        rng: &mut Rng,
        deterministic: bool,
    ) -> (Vec<usize>, usize) {
        let m = pairs.len();
        let mut indeg = self.preds.clone();
        let mut ready: Vec<usize> = (0..m).filter(|&i| indeg[i] == 0).collect();
        let mut rem = self.wire_uses.clone();
        let mut live = init_live.to_vec();
        let mut live_cnt = live.iter().filter(|&&b| b).count();
        let mut peak = live_cnt;
        let mut order = Vec::with_capacity(m);

        while !ready.is_empty() {
            let mut best_pos = 0usize;
            let mut best_sc = (i32::MAX, i32::MAX, 0u64);
            for (pos, &gi_idx) in ready.iter().enumerate() {
                let (a, b) = pairs[gi_idx];
                let add = (!live[a] as i32) + (!live[b] as i32);
                let free = ((rem[a] == 1 && can_free[a]) as i32)
                    + ((rem[b] == 1 && can_free[b]) as i32);
                let tie = if deterministic {
                    gi_idx as u64
                } else {
                    rng.next()
                };
                let sc = (add - 2 * free, add, tie);
                if sc < best_sc {
                    best_sc = sc;
                    best_pos = pos;
                }
            }
            let pick = ready.swap_remove(best_pos);
            order.push(pick);
            let (a, b) = pairs[pick];
            for w in [a, b] {
                if !live[w] {
                    live[w] = true;
                    live_cnt += 1;
                }
            }
            peak = peak.max(live_cnt);
            for w in [a, b] {
                rem[w] -= 1;
                if rem[w] == 0 && can_free[w] && live[w] {
                    live[w] = false;
                    live_cnt -= 1;
                }
            }
            for &nx in &self.succs[pick] {
                indeg[nx] -= 1;
                if indeg[nx] == 0 {
                    ready.push(nx);
                }
            }
        }
        (order, peak)
    }
}

/// Evaluate exact `(peak_live, carry, step_depth, spans, step_order)` for a given valid lag vector
/// using flat dense wire indexing (zero hash maps).
fn eval_lags_with_order(
    g: usize,
    gates: &[PGate],
    lags: &[i32],
    try_reorder: bool,
) -> (usize, usize, usize, Vec<usize>, Vec<usize>) {
    let c = gates.len();
    if c == 0 {
        return (0, 0, 0, vec![0; g], Vec::new());
    }
    let gi = g as i32;
    let mut first_rel = vec![i32::MAX; g];
    let mut last_rel = vec![i32::MIN; g];
    let mut raw_wires: Vec<(i32, i32)> = Vec::with_capacity(c);
    let mut min_w = i32::MAX;
    let mut max_w = i32::MIN;

    for (i, gt) in gates.iter().enumerate() {
        let a = gt.u as i32 - gi * lags[i];
        let b = a + gt.s as i32;
        raw_wires.push((a, b));
        min_w = min_w.min(a).min(b);
        max_w = max_w.max(a).max(b);
        for &w in &[a, b] {
            let m = w.div_euclid(gi);
            let r = w.rem_euclid(gi) as usize;
            let rel = -m;
            first_rel[r] = first_rel[r].min(rel);
            last_rel[r] = last_rel[r].max(rel);
        }
    }

    // Include any carried wire coordinates so flat indices cover every resident wire in step 0.
    for r in 0..g {
        if first_rel[r] <= last_rel[r] {
            let w_lo = -last_rel[r] * gi + r as i32;
            let w_hi = -first_rel[r] * gi + r as i32;
            min_w = min_w.min(w_lo);
            max_w = max_w.max(w_hi);
        }
    }

    let nw = (max_w - min_w + 1) as usize;
    let to_idx = |w: i32| (w - min_w) as usize;

    let mut spans = vec![0usize; g];
    let mut init_live = vec![false; nw];
    let mut can_free = vec![false; nw];
    let mut carry = 0usize;
    for r in 0..g {
        if first_rel[r] <= last_rel[r] {
            spans[r] = (last_rel[r] - first_rel[r]) as usize;
            for rel in (first_rel[r] + 1)..=last_rel[r] {
                let w = -rel * gi + r as i32;
                init_live[to_idx(w)] = true;
                carry += 1;
            }
            let exit_w = -last_rel[r] * gi + r as i32;
            can_free[to_idx(exit_w)] = true;
        }
    }

    let step_pairs: Vec<(usize, usize)> = raw_wires
        .iter()
        .map(|&(a, b)| (to_idx(a), to_idx(b)))
        .collect();

    // Exact intra-step depth (invariant under topological reordering of commuting gates)
    let mut dep = vec![0usize; nw];
    let mut step_depth = 0usize;
    for &(ia, ib) in &step_pairs {
        let d = dep[ia].max(dep[ib]) + 1;
        dep[ia] = d;
        dep[ib] = d;
        step_depth = step_depth.max(d);
    }

    // Evaluate peak_live along default order 0..c
    let mut rem = vec![0usize; nw];
    for &(ia, ib) in &step_pairs {
        rem[ia] += 1;
        rem[ib] += 1;
    }
    let mut live = init_live.clone();
    let mut live_cnt = carry;
    let mut best_peak = live_cnt;
    for &(ia, ib) in &step_pairs {
        for w in [ia, ib] {
            if !live[w] {
                live[w] = true;
                live_cnt += 1;
            }
        }
        best_peak = best_peak.max(live_cnt);
        for w in [ia, ib] {
            rem[w] -= 1;
            if rem[w] == 0 && can_free[w] && live[w] {
                live[w] = false;
                live_cnt -= 1;
            }
        }
    }
    let mut best_order: Vec<usize> = (0..c).collect();

    if try_reorder && c > 1 {
        let dag = WireDag::build(nw, &step_pairs);
        let mut rng = Rng::new(0x5eed_cafe_1234_5678);
        let trials = if c <= 16 { 12 } else { 40 };
        for trial in 0..trials {
            let (order, peak) =
                dag.greedy_topo_order(&step_pairs, &init_live, &can_free, &mut rng, trial == 0);
            if peak < best_peak {
                best_peak = peak;
                best_order = order;
            }
        }
    }

    (best_peak, carry, step_depth, spans, best_order)
}

/// Optimize the streaming lag vector and intra-step gate order to minimize
/// `(peak_live, carry, step_depth)`.
pub fn optimize_streaming_schedule(g: usize, gates: &[PGate]) -> StreamingSchedule {
    let c = gates.len();
    let mut in_edges = vec![Vec::new(); c];
    let mut out_edges = vec![Vec::new(); c];
    for i in 0..c {
        for j in (i + 1)..c {
            if let Some(w) = min_lag_diff(g, gates[i], gates[j]) {
                out_edges[i].push((j, w));
                in_edges[j].push((i, w));
            }
        }
    }

    // Earliest feasible lag schedule (longest path in DAG)
    let mut lags = vec![0i32; c];
    for j in 0..c {
        for &(i, w) in &in_edges[j] {
            if lags[j] < lags[i] + w {
                lags[j] = lags[i] + w;
            }
        }
    }

    // Coordinate descent on lags minimizing (peak_live, carry, step_depth)
    let mut best = eval_lags_with_order(g, gates, &lags, false);
    let mut improved = true;
    while improved {
        improved = false;
        for i in 0..c {
            let lo = in_edges[i]
                .iter()
                .map(|&(p, w)| lags[p] + w)
                .max()
                .unwrap_or(lags[i] - 4);
            let hi = out_edges[i]
                .iter()
                .map(|&(ch, w)| lags[ch] - w)
                .min()
                .unwrap_or(lags[i] + 4);
            let orig = lags[i];
            let mut best_v = orig;
            for v in lo.max(orig - 4)..=hi.min(orig + 4) {
                lags[i] = v;
                let sc = eval_lags_with_order(g, gates, &lags, false);
                if (sc.0, sc.1, sc.2) < (best.0, best.1, best.2) {
                    best = sc;
                    best_v = v;
                    improved = true;
                }
            }
            lags[i] = best_v;
        }
    }

    // Normalize lags so min == 0
    if let Some(&ml) = lags.iter().min() {
        for x in &mut lags {
            *x -= ml;
        }
    }
    debug_assert!(verify_lags_preserve_deps(g, gates, &lags));

    // Final topological reorder pass on the optimal lag vector
    let (peak_live, carry, step_depth, spans, step_order) =
        eval_lags_with_order(g, gates, &lags, true);
    let r_probe = (2 * g).max(16);
    let inst = instantiate_f(g, r_probe, gates);
    let global_depth = compute_depth_pairs(g * r_probe, &inst);
    let sig = sigma(g, gates);
    let max_delta = gates.iter().map(|gt| gt.delta(g)).max().unwrap_or(0);

    StreamingSchedule {
        g,
        gates: gates.to_vec(),
        lags,
        step_order,
        carry,
        peak_live,
        step_depth,
        global_depth,
        sigma: sig,
        max_delta,
        spans,
    }
}

/// Enumerate all normalized monotone profiles `d >= z_0 >= z_1 >= ... >= z_{g-1} = 0` with `z_0 >= 2`.
pub fn enum_monotone_profiles(g: usize, d: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = vec![0usize; g];
    fn dfs(idx: usize, max_v: usize, g: usize, cur: &mut [usize], out: &mut Vec<Vec<usize>>) {
        if idx == g - 1 {
            cur[idx] = 0;
            if cur[0] >= 2 {
                out.push(cur.to_vec());
            }
            return;
        }
        for v in 0..=max_v {
            cur[idx] = v;
            dfs(idx + 1, v, g, cur, out);
        }
    }
    dfs(0, d, g, &mut cur, &mut out);
    out
}

struct SwarChunk {
    base: usize,
    vmask: u64,
    in_p: Vec<u64>,
    exp_p: Vec<u64>,
}

/// Pre-packed 64-way SWAR profile evaluator for `F(g, d)` on `W = g * d` wires.
pub struct SwarProfiles {
    pub g: usize,
    pub w: usize,
    pub total: usize,
    pub profiles: Vec<Vec<usize>>,
    chunks: Vec<SwarChunk>,
}

impl SwarProfiles {
    pub fn build(g: usize, d: usize) -> Self {
        let w = g * d;
        let profiles = enum_monotone_profiles(g, d);
        let total = profiles.len();
        let mut chunks = Vec::with_capacity(total.div_ceil(64));
        let mut base = 0usize;
        while base < total {
            let cnt = (total - base).min(64);
            let mut in_p = vec![0u64; w];
            let mut exp_p = vec![0u64; w];
            for (lane, prof) in profiles[base..(base + cnt)].iter().enumerate() {
                let bit = 1u64 << lane;
                let mut ztot = 0usize;
                for (c, &zc) in prof.iter().enumerate() {
                    ztot += zc;
                    for r in zc..d {
                        in_p[r * g + c] |= bit;
                    }
                }
                for slot in exp_p.iter_mut().skip(ztot) {
                    *slot |= bit;
                }
            }
            chunks.push(SwarChunk {
                base,
                vmask: low_mask_u64(cnt),
                in_p,
                exp_p,
            });
            base += cnt;
        }
        Self {
            g,
            w,
            total,
            profiles,
            chunks,
        }
    }

    #[inline]
    fn eval_chunk(&self, net: &[PGate], chunk: &SwarChunk, wires: &mut [u64]) -> u64 {
        wires.copy_from_slice(&chunk.in_p);
        for &gt in net {
            let mut pos = gt.u;
            while pos + gt.s < self.w {
                let b = pos + gt.s;
                let x = wires[pos];
                let y = wires[b];
                wires[pos] = x & y;
                wires[b] = x | y;
                pos += self.g;
            }
        }
        let mut bad = 0u64;
        for i in 0..self.w {
            bad |= wires[i] ^ chunk.exp_p[i];
        }
        bad & chunk.vmask
    }

    /// Count total failing monotone profiles using 64-way SWAR with a caller-owned scratch buffer.
    pub fn count_fails_with_buf(&self, net: &[PGate], wires: &mut [u64]) -> usize {
        debug_assert_eq!(wires.len(), self.w);
        let mut fails = 0usize;
        for chunk in &self.chunks {
            fails += self.eval_chunk(net, chunk, wires).count_ones() as usize;
        }
        fails
    }

    /// Count total failing monotone profiles using 64-way SWAR.
    pub fn count_fails(&self, net: &[PGate]) -> usize {
        let mut wires = vec![0u64; self.w];
        self.count_fails_with_buf(net, &mut wires)
    }

    /// Find up to `max_cex` failing profile indices.
    pub fn find_cex(&self, net: &[PGate], max_cex: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut wires = vec![0u64; self.w];
        for chunk in &self.chunks {
            let mut bad = self.eval_chunk(net, chunk, &mut wires);
            while bad != 0 {
                let lane = bad.trailing_zeros() as usize;
                bad &= bad - 1;
                out.push(chunk.base + lane);
                if out.len() >= max_cex {
                    return out;
                }
            }
        }
        out
    }
}

/// Configuration for layered SAT-CEGIS periodic template synthesis.
#[derive(Clone, Debug)]
pub struct PeriodicSatConfig {
    pub g: usize,
    pub d: usize,
    pub depth: usize,
    pub max_gates: Option<usize>,
    pub max_delta: usize,
    pub max_solutions: usize,
    pub timeout_sec: u64,
}

/// Configuration for joint-objective simulated annealing periodic template synthesis.
#[derive(Clone, Debug)]
pub struct PeriodicSaConfig {
    pub g: usize,
    pub d: usize,
    pub max_delta: usize,
    pub target_peak: usize,
    pub timeout_sec: u64,
    pub seed: u64,
}

/// Candidate wire-disjoint periodic gates `PGate(u, s)` with `s % g != 0` and `delta <= max_delta`.
fn candidate_pgates(g: usize, d: usize, max_delta: usize) -> Vec<PGate> {
    let w = g * d;
    let mut cands = Vec::new();
    for u in 0..g {
        for delta in 0..=max_delta {
            for r in 0..g {
                if r == u {
                    continue;
                }
                let tgt = delta * g + r;
                if tgt <= u || tgt >= w {
                    continue;
                }
                if delta == 0 && r < u {
                    continue;
                }
                cands.push(PGate::new(u, tgt - u));
            }
        }
    }
    cands
}

/// Synthesize wire-disjoint layered periodic templates `F(g, d)` of exact parallel depth `<= depth`,
/// enumerating up to `max_solutions` models and returning valid schedules.
pub fn synthesize_periodic_sat(cfg: &PeriodicSatConfig) -> Vec<StreamingSchedule> {
    let g = cfg.g;
    let d = cfg.d;
    let w = g * d;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    let swar = SwarProfiles::build(g, d);
    let cands = candidate_pgates(g, d, cfg.max_delta);

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    let mut g_var = vec![vec![0i32; cands.len()]; cfg.depth];
    let mut all_g = Vec::with_capacity(cfg.depth * cands.len());

    let mut res_inc = vec![Vec::new(); g];
    for (ci, &gt) in cands.iter().enumerate() {
        res_inc[gt.u].push(ci);
        res_inc[(gt.u + gt.s) % g].push(ci);
    }

    let mut wire_inc: Vec<Vec<(usize, bool, usize)>> = vec![Vec::new(); w];
    for (ci, &gt) in cands.iter().enumerate() {
        let mut pos = gt.u;
        while pos + gt.s < w {
            let b = pos + gt.s;
            wire_inc[pos].push((ci, false, b));
            wire_inc[b].push((ci, true, pos));
            pos += g;
        }
    }

    let mut idle_res = vec![vec![0i32; g]; cfg.depth];
    for l in 0..cfg.depth {
        for slot in &mut g_var[l] {
            let v = sat.new_var();
            *slot = v;
            all_g.push(v);
        }
        // In each layer l, every residue r in 0..g participates in at most one periodic gate.
        for r in 0..g {
            let id = sat.new_var();
            idle_res[l][r] = id;
            let mut ws = Vec::with_capacity(1 + res_inc[r].len());
            ws.push(id);
            for &ci in &res_inc[r] {
                ws.push(g_var[l][ci]);
            }
            sat.encode_exactly_one(&ws);
        }
        // Symmetry breaking: no identical gate in consecutive layers.
        if l > 0 {
            for ci in 0..cands.len() {
                sat.add_clause(&[-g_var[l - 1][ci], -g_var[l][ci]]);
            }
        }
    }

    if let Some(max_c) = cfg.max_gates {
        if max_c < all_g.len() {
            let col = sat.build_sinz_counter(&all_g, max_c + 1);
            if col.len() > max_c {
                sat.add_clause(&[-col[max_c]]);
            }
        }
    }

    let add_profile = |sat: &mut Sat, prof: &[usize]| {
        let mut ztot = 0usize;
        let mut cur = vec![FLit::False; w];
        for (c, &zc) in prof.iter().enumerate() {
            ztot += zc;
            for r in zc..d {
                cur[r * g + c] = FLit::True;
            }
        }
        for l in 0..cfg.depth {
            let mut nxt = Vec::with_capacity(w);
            for wire in 0..w {
                if wire_inc[wire].is_empty() {
                    nxt.push(cur[wire]);
                    continue;
                }
                let nv = FLit::Lit(sat.new_var());
                let r = wire % g;
                sat.encode_imp_eq(FLit::Lit(idle_res[l][r]), nv, cur[wire]);
                for &ci in &res_inc[r] {
                    let gv = FLit::Lit(g_var[l][ci]);
                    if let Some(&(_, is_hi, other)) =
                        wire_inc[wire].iter().find(|&&(c_idx, _, _)| c_idx == ci)
                    {
                        if !is_hi {
                            sat.encode_imp_and(gv, nv, cur[wire], cur[other]);
                        } else {
                            sat.encode_imp_or(gv, nv, cur[other], cur[wire]);
                        }
                    } else {
                        sat.encode_imp_eq(gv, nv, cur[wire]);
                    }
                }
                nxt.push(nv);
            }
            cur = nxt;
        }
        for (wire, &lit) in cur.iter().enumerate() {
            sat.add_fclause(&[if wire < ztot { lit.neg() } else { lit }]);
        }
    };

    let seed_indices: Vec<usize> = if swar.total <= 64 {
        (0..swar.total).collect()
    } else {
        let mut s = Vec::new();
        let step = (swar.total / 48).max(1);
        for idx in (0..swar.total).step_by(step) {
            s.push(idx);
        }
        for (idx, p) in swar.profiles.iter().enumerate() {
            if p[0] == d && (p[1] == 0 || p[g - 2] == d) {
                s.push(idx);
            }
        }
        s.sort_unstable();
        s.dedup();
        s
    };
    for &idx in &seed_indices {
        add_profile(&mut sat, &swar.profiles[idx]);
    }

    let mut found: Vec<StreamingSchedule> = Vec::new();
    let mut iters = 0usize;
    let mut total_ex = seed_indices.len();

    while found.len() < cfg.max_solutions {
        let now = Instant::now();
        if now >= deadline {
            eprintln!(
                "[periodic-sat F({g},{d}) D={} dmax={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex, found={})",
                cfg.depth,
                cfg.max_delta,
                t0.elapsed().as_secs_f64(),
                found.len()
            );
            break;
        }
        sat.set_timeout_ms(deadline.saturating_duration_since(now).as_millis().max(1) as u64);
        let res = sat.solve();
        iters += 1;
        if res == 20 {
            eprintln!(
                "[periodic-sat F({g},{d}) D={} dmax={}] EXHAUSTED/UNSAT in {:.2}s ({iters} iters, {total_ex} ex, found={})",
                cfg.depth,
                cfg.max_delta,
                t0.elapsed().as_secs_f64(),
                found.len()
            );
            break;
        }
        if res != 10 {
            break;
        }

        let mut net = Vec::new();
        let mut block = Vec::new();
        for layer_vars in &g_var {
            for (&gv, &gt) in layer_vars.iter().zip(cands.iter()) {
                if sat.val_true(gv) {
                    net.push(gt);
                    block.push(-gv);
                }
            }
        }

        let cex = swar.find_cex(&net, 16);
        if cex.is_empty() {
            debug_assert_eq!(verify_periodic_exhaustive(g, d, &net), 0);
            let sched = optimize_streaming_schedule(g, &net);
            eprintln!(
                "[periodic-sat F({g},{d}) D={}] FOUND #{}: C={} peak_live={} carry={} step_d={} glob_d={} sigma={} max_delta={}",
                cfg.depth,
                found.len() + 1,
                sched.gates.len(),
                sched.peak_live,
                sched.carry,
                sched.step_depth,
                sched.global_depth,
                sched.sigma,
                sched.max_delta
            );
            found.push(sched);
            sat.add_clause(&block);
        } else {
            for idx in cex {
                add_profile(&mut sat, &swar.profiles[idx]);
                total_ex += 1;
            }
        }
    }

    found
}

/// Filter a collection of `StreamingSchedule`s to the non-dominated Pareto skyline
/// over `(C, peak_live, step_depth, carry)`.
pub fn pareto_skyline(schedules: Vec<StreamingSchedule>) -> Vec<StreamingSchedule> {
    let mut keep: Vec<StreamingSchedule> = Vec::new();
    for s in schedules {
        let key_s = (s.gates.len(), s.peak_live, s.step_depth, s.carry);
        let dominated = keep.iter().any(|k| {
            k.gates.len() <= key_s.0
                && k.peak_live <= key_s.1
                && k.step_depth <= key_s.2
                && k.carry <= key_s.3
        });
        if dominated {
            continue;
        }
        keep.retain(|k| {
            !(key_s.0 <= k.gates.len()
                && key_s.1 <= k.peak_live
                && key_s.2 <= k.step_depth
                && key_s.3 <= k.carry)
        });
        keep.push(s);
    }
    keep.sort_by_key(|s| (s.gates.len(), s.peak_live, s.step_depth, s.carry));
    keep
}

/// Joint-objective SA search for larger `(g, d)` periodic templates (e.g. low-lag `F(8, 8)` with
/// `peak_live <= 28`).
pub fn synthesize_periodic_sa(
    cfg: &PeriodicSaConfig,
    seed_net: &[PGate],
) -> Option<StreamingSchedule> {
    let g = cfg.g;
    let d = cfg.d;
    let swar = SwarProfiles::build(g, d);
    let cands = candidate_pgates(g, d, cfg.max_delta);
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    let mut rng = Rng::new(cfg.seed);
    let mut wires_buf = vec![0u64; swar.w];

    let mut cur: Vec<PGate> = seed_net
        .iter()
        .map(|&gt| {
            let del = gt.delta(g).min(cfg.max_delta);
            let r = (gt.u + gt.s) % g;
            let tgt = del * g + r;
            if tgt > gt.u && r != gt.u {
                PGate::new(gt.u, tgt - gt.u)
            } else {
                cands[rng.usize(cands.len())]
            }
        })
        .collect();

    let eval_energy = |net: &[PGate], buf: &mut [u64]| -> (usize, StreamingSchedule, f64) {
        let fails = swar.count_fails_with_buf(net, buf);
        let sched = optimize_streaming_schedule(g, net);
        let over_peak = sched.peak_live.saturating_sub(cfg.target_peak);
        let e = (fails as f64) * 100.0
            + (over_peak as f64) * 8.0
            + (sched.peak_live as f64) * 0.5
            + (sched.step_depth as f64) * 0.3
            + (net.len() as f64) * 0.4;
        (fails, sched, e)
    };

    let (init_fails, init_sched, mut cur_energy) = eval_energy(&cur, &mut wires_buf);
    let mut best_valid: Option<StreamingSchedule> = if init_fails == 0 {
        Some(init_sched)
    } else {
        None
    };

    let mut step = 0u64;
    let total_sec = cfg.timeout_sec.max(1) as f64;
    while Instant::now() < deadline {
        step += 1;
        let frac = (t0.elapsed().as_secs_f64() / total_sec).clamp(0.0, 1.0);
        let temp = 8.0 * (1.0 - frac).powi(2) + 0.05;

        let mut cand = cur.clone();
        let mv = rng.usize(10);
        if mv < 5 {
            let idx = rng.usize(cand.len());
            cand[idx] = cands[rng.usize(cands.len())];
        } else if mv < 8 {
            let i = rng.usize(cand.len());
            let j = rng.usize(cand.len());
            cand.swap(i, j);
        } else if mv == 8 && cand.len() > 2 * g {
            let idx = rng.usize(cand.len());
            cand.remove(idx);
        } else if cand.len() < seed_net.len() + 4 {
            let idx = rng.usize(cand.len() + 1);
            cand.insert(idx, cands[rng.usize(cands.len())]);
        }

        let (fails, sched, energy) = eval_energy(&cand, &mut wires_buf);
        let accept = energy <= cur_energy || {
            let p = ((cur_energy - energy) / temp).exp();
            (rng.next() as f64 / u64::MAX as f64) < p
        };
        if accept {
            cur = cand;
            cur_energy = energy;
            if fails == 0 {
                let is_better = match &best_valid {
                    None => true,
                    Some(b) => {
                        (sched.peak_live, sched.gates.len(), sched.step_depth)
                            < (b.peak_live, b.gates.len(), b.step_depth)
                    }
                };
                if is_better {
                    eprintln!(
                        "[periodic-sa F({g},{d}) step={step}] VALID: C={} peak_live={} carry={} step_d={} glob_d={} max_delta={}",
                        sched.gates.len(),
                        sched.peak_live,
                        sched.carry,
                        sched.step_depth,
                        sched.global_depth,
                        sched.max_delta
                    );
                    best_valid = Some(sched);
                }
            }
        }
    }

    best_valid
}

/// Operation in a register-bounded pebble execution schedule (zero stack spills).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PebbleOp {
    Load { reg: usize, wire: usize },
    Store { reg: usize, wire: usize },
    MinMax { ra: usize, rb: usize, wa: usize, wb: usize },
}

/// Complete pebble-scheduled execution plan for an `n`-wire comparator network in `num_regs` registers.
#[derive(Clone, Debug)]
pub struct PebblePlan {
    pub n: usize,
    pub num_regs: usize,
    pub peak_live: usize,
    pub loads: usize,
    pub stores: usize,
    pub evictions: usize,
    pub gate_order: Vec<usize>,
    pub ops: Vec<PebbleOp>,
}

impl fmt::Display for PebblePlan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "N={} K={} peak_live={} loads={} stores={} evictions={} CEs={}",
            self.n,
            self.num_regs,
            self.peak_live,
            self.loads,
            self.stores,
            self.evictions,
            self.gate_order.len(),
        )
    }
}

/// Synthesize a register-bounded schedule for `nw` on `n` wires in `<= num_regs` registers.
/// Uses Belady furthest-next-use eviction to array slots `x[wire]` only when zero-reload is impossible.
pub fn schedule_pebble(n: usize, nw: &[(usize, usize)], num_regs: usize, trials: usize) -> PebblePlan {
    let g = nw.len();
    let dag = WireDag::build(n, nw);

    let simulate = |order: &[usize]| -> PebblePlan {
        let mut next_use = vec![vec![usize::MAX; n]; g + 1];
        for t in (0..g).rev() {
            next_use[t] = next_use[t + 1].clone();
            let (a, b) = nw[order[t]];
            next_use[t][a] = t;
            next_use[t][b] = t;
        }
        let mut reg_of: Vec<Option<usize>> = vec![None; n];
        let mut wire_in: Vec<Option<usize>> = vec![None; num_regs];
        let mut dirty = vec![false; n];
        let mut ops = Vec::new();
        let mut loads = 0usize;
        let mut stores = 0usize;
        let mut evictions = 0usize;
        let mut peak_live = 0usize;
        let mut live_cnt = 0usize;

        for (t, &gidx) in order.iter().enumerate() {
            let (wa, wb) = nw[gidx];
            for &w in &[wa, wb] {
                if reg_of[w].is_none() {
                    let r = if let Some(fr) = wire_in.iter().position(|x| x.is_none()) {
                        live_cnt += 1;
                        fr
                    } else {
                        let mut victim_r = 0usize;
                        let mut best_nu = 0usize;
                        for (ri, opt_w) in wire_in.iter().enumerate() {
                            if let Some(vw) = *opt_w {
                                if vw == wa || vw == wb {
                                    continue;
                                }
                                let nu = next_use[t + 1][vw];
                                if nu >= best_nu {
                                    best_nu = nu;
                                    victim_r = ri;
                                }
                            }
                        }
                        let vw = wire_in[victim_r].unwrap();
                        if dirty[vw] {
                            ops.push(PebbleOp::Store {
                                reg: victim_r,
                                wire: vw,
                            });
                            stores += 1;
                        }
                        if next_use[t + 1][vw] != usize::MAX {
                            evictions += 1;
                        }
                        reg_of[vw] = None;
                        wire_in[victim_r] = None;
                        victim_r
                    };
                    ops.push(PebbleOp::Load { reg: r, wire: w });
                    loads += 1;
                    reg_of[w] = Some(r);
                    wire_in[r] = Some(w);
                    dirty[w] = false;
                }
            }
            peak_live = peak_live.max(live_cnt);
            let ra = reg_of[wa].unwrap();
            let rb = reg_of[wb].unwrap();
            ops.push(PebbleOp::MinMax { ra, rb, wa, wb });
            dirty[wa] = true;
            dirty[wb] = true;
            for &w in &[wa, wb] {
                if next_use[t + 1][w] == usize::MAX {
                    let r = reg_of[w].unwrap();
                    ops.push(PebbleOp::Store { reg: r, wire: w });
                    stores += 1;
                    reg_of[w] = None;
                    wire_in[r] = None;
                    dirty[w] = false;
                    live_cnt -= 1;
                }
            }
        }
        for (ri, opt_w) in wire_in.iter().enumerate() {
            if let Some(w) = *opt_w {
                if dirty[w] {
                    ops.push(PebbleOp::Store { reg: ri, wire: w });
                    stores += 1;
                }
            }
        }
        PebblePlan {
            n,
            num_regs,
            peak_live,
            loads,
            stores,
            evictions,
            gate_order: order.to_vec(),
            ops,
        }
    };

    let init_live = vec![false; n];
    let can_free = vec![true; n];
    let mut best = simulate(&(0..g).collect::<Vec<_>>());
    let mut rng = Rng::new(0xdead_beef_9876_5432);

    for trial in 0..trials {
        let (order, _) = dag.greedy_topo_order(nw, &init_live, &can_free, &mut rng, trial == 0);
        let plan = simulate(&order);
        if (plan.evictions, plan.loads + plan.stores, plan.peak_live)
            < (best.evictions, best.loads + best.stores, best.peak_live)
        {
            best = plan;
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::forge::periodic::{build_promoted_f, F4_4, M4_Q2_4_25, SORT_16_60};

    fn exec_pebble_plan(plan: &PebblePlan, mem: &mut [i32]) {
        assert_eq!(mem.len(), plan.n);
        let mut regs = vec![0i32; plan.num_regs];
        for op in &plan.ops {
            match *op {
                PebbleOp::Load { reg, wire } => regs[reg] = mem[wire],
                PebbleOp::Store { reg, wire } => mem[wire] = regs[reg],
                PebbleOp::MinMax { ra, rb, .. } => {
                    let a = regs[ra];
                    let b = regs[rb];
                    regs[ra] = a.min(b);
                    regs[rb] = a.max(b);
                }
            }
        }
    }

    #[test]
    fn f4_4_depth4_streaming_schedule_verified() {
        // Depth-4 F(4,4) discovered by periodic-forge SAT-CEGIS and shipped in ttsort v0.2
        let f4_4_d4 = [
            PGate::new(2, 6),
            PGate::new(3, 6),
            PGate::new(1, 3),
            PGate::new(3, 3),
            PGate::new(2, 2),
            PGate::new(3, 2),
            PGate::new(1, 1),
            PGate::new(3, 1),
        ];
        let swar = SwarProfiles::build(4, 4);
        assert_eq!(swar.count_fails(&f4_4_d4), 0);
        assert!(swar.find_cex(&f4_4_d4, 4).is_empty());

        let sched = optimize_streaming_schedule(4, &f4_4_d4);
        assert!(verify_lags_preserve_deps(4, &sched.gates, &sched.lags));
        assert_eq!(sched.gates.len(), 8);
        assert_eq!(sched.peak_live, 7);
        assert_eq!(sched.carry, 3);
        assert_eq!(sched.step_depth, 4);
        assert_eq!(sched.global_depth, 4);
        assert!(sched.to_string().contains("step_d=4"));
    }

    #[test]
    fn f8_8_built_in_schedule_preserves_deps() {
        let f8_8 = build_promoted_f(8, 8);
        let swar = SwarProfiles::build(8, 8);
        assert_eq!(swar.count_fails(&f8_8), 0);
        let sched = optimize_streaming_schedule(8, &f8_8);
        assert!(verify_lags_preserve_deps(8, &sched.gates, &sched.lags));
        assert_eq!(sched.g, 8);
        assert_eq!(sched.step_order.len(), sched.gates.len());
    }

    #[test]
    fn pareto_skyline_filters_dominated_schedules() {
        let s_d5 = optimize_streaming_schedule(4, F4_4);
        let f4_4_d4 = [
            PGate::new(2, 6),
            PGate::new(3, 6),
            PGate::new(1, 3),
            PGate::new(3, 3),
            PGate::new(2, 2),
            PGate::new(3, 2),
            PGate::new(1, 1),
            PGate::new(3, 1),
        ];
        let s_d4 = optimize_streaming_schedule(4, &f4_4_d4);
        assert_eq!(s_d5.step_depth, 5);
        assert_eq!(s_d4.step_depth, 4);
        let sky = pareto_skyline(vec![s_d5, s_d4]);
        assert_eq!(sky.len(), 1);
        assert_eq!(sky[0].step_depth, 4);
    }

    #[test]
    fn pebble_vm4_4_zero_evictions_and_sorts() {
        let mut nw = vec![
            (0, 1), (2, 3), (0, 2), (1, 3),
            (4, 5), (6, 7), (4, 6), (5, 7),
            (8, 9), (10, 11), (8, 10), (9, 11),
            (12, 13), (14, 15), (12, 14), (13, 15),
        ];
        nw.extend_from_slice(M4_Q2_4_25);
        let plan = schedule_pebble(16, &nw, 13, 200);
        assert_eq!(plan.evictions, 0);
        assert!(plan.peak_live <= 13);
        assert_eq!(plan.gate_order.len(), nw.len());

        // Verify execution on sorted-4-way inputs (4 sorted columns of 4)
        let mut rng = Rng::new(42);
        for _ in 0..64 {
            let mut cols = [[0i32; 4]; 4];
            for col in &mut cols {
                for x in col.iter_mut() {
                    *x = (rng.next() % 1000) as i32 - 500;
                }
                col.sort();
            }
            let mut mem = [0i32; 16];
            for r in 0..4 {
                for c in 0..4 {
                    mem[r * 4 + c] = cols[c][r];
                }
            }
            let mut expected = mem;
            expected.sort();
            exec_pebble_plan(&plan, &mut mem);
            assert_eq!(mem, expected);
        }
    }

    #[test]
    fn pebble_vs16_fits_12_regs_and_sorts() {
        let plan = schedule_pebble(16, SORT_16_60, 12, 200);
        assert!(plan.peak_live <= 12);
        assert!(plan.evictions <= 4);

        let mut rng = Rng::new(99);
        for _ in 0..64 {
            let mut mem = [0i32; 16];
            for x in &mut mem {
                *x = (rng.next() % 1000) as i32 - 500;
            }
            let mut expected = mem;
            expected.sort();
            exec_pebble_plan(&plan, &mut mem);
            assert_eq!(mem, expected);
        }
    }
}
