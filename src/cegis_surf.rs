//! Multi-threaded CEGIS Valid-Manifold Surfer (`N <= 64`, `Mode::Sort`).
//!
//! Eliminates the prefix-materialization RAM ceiling by surfing against a bit-parallel `u64`
//! counterexample cache bootstrapped with CaDiCaL boundary witnesses and dynamically hardened
//! in-flight whenever a candidate triggers exact SAT verification. Every reported Pareto network
//! is 100% CaDiCaL-UNSAT proven across all `2^N` binary inputs.

use crate::network::{
    compute_depth, count_ops_ce, critical_op_indices, flatten_ops, rev_comp_u64, save_json,
    sorted_target_u64, Op, PrefixDepth, CE,
};
use crate::sat::verify_cadical_sort_cex;
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed | 1)
    }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    #[inline(always)]
    fn usize(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }
}

#[inline(always)]
fn apply_prefix_one(prefix: &[CE], mut x: u64) -> u64 {
    for &ce in prefix {
        let a = (x >> ce.i) & 1;
        let b = (x >> ce.j) & 1;
        if a > b {
            x ^= (1u64 << ce.i) | (1u64 << ce.j);
        }
    }
    x
}

#[inline(always)]
fn is_sorted_u64(n: usize, x: u64) -> bool {
    let wt = x.count_ones() as usize;
    x == sorted_target_u64(n, wt)
}

#[inline(always)]
fn eval_full_one(n: usize, nw: &[CE], mut x: u64) -> bool {
    for &ce in nw {
        let a = (x >> ce.i) & 1;
        let b = (x >> ce.j) & 1;
        if a > b {
            x ^= (1u64 << ce.i) | (1u64 << ce.j);
        }
    }
    is_sorted_u64(n, x)
}

#[derive(Clone)]
struct Block64 {
    wires: [u64; 64],
    valid_mask: u64,
    count: usize,
}

impl Block64 {
    fn empty() -> Self {
        Self {
            wires: [0u64; 64],
            valid_mask: 0,
            count: 0,
        }
    }

    #[inline(always)]
    fn push(&mut self, n: usize, pat: u64) -> bool {
        if self.count >= 64 {
            return false;
        }
        let lane = self.count;
        let bit = 1u64 << lane;
        for (w, wire) in self.wires.iter_mut().enumerate().take(n) {
            if ((pat >> w) & 1) != 0 {
                *wire |= bit;
            }
        }
        self.valid_mask |= bit;
        self.count += 1;
        true
    }
}

#[derive(Clone)]
struct CegisOracle64 {
    n: usize,
    blocks: Vec<Block64>,
    seen: HashSet<u64>,
}

impl CegisOracle64 {
    fn new(n: usize, initial: &[u64]) -> Self {
        let mut o = Self {
            n,
            blocks: Vec::new(),
            seen: HashSet::with_capacity(initial.len().max(256) * 2),
        };
        for &p in initial {
            o.insert_pattern(p, false);
        }
        o
    }

    fn insert_pattern(&mut self, pat: u64, promote_front: bool) -> bool {
        if is_sorted_u64(self.n, pat) || !self.seen.insert(pat) {
            return false;
        }
        if self.blocks.is_empty() || self.blocks.last().unwrap().count == 64 {
            self.blocks.push(Block64::empty());
        }
        let last_idx = self.blocks.len() - 1;
        let lane = self.blocks[last_idx].count;
        self.blocks[last_idx].push(self.n, pat);
        if promote_front && last_idx > 0 {
            // Swap the newly inserted pattern into lane 0 of block 0 (evicting lane 63 of block 0)
            // if block 0 is full, so fresh SAT witnesses are ALWAYS checked first!
            if self.blocks[0].count == 64 {
                let (b0, bl) = self.blocks.split_at_mut(last_idx);
                let m0 = 1u64 << 63;
                let ml = 1u64 << lane;
                let shift = 63 - lane;
                for w in 0..self.n {
                    let o0 = b0[0].wires[w];
                    let ol = bl[0].wires[w];
                    b0[0].wires[w] = (o0 & !m0) | ((ol & ml) << shift);
                    bl[0].wires[w] = (ol & !ml) | ((o0 & m0) >> shift);
                }
            } else {
                self.blocks.swap(0, last_idx);
            }
        }
        true
    }

    #[inline(always)]
    fn eval_block(&self, blk: &Block64, ops: &[Op]) -> ([u64; 64], u64) {
        let mut d = blk.wires;
        for &op in ops {
            let (i1, j1) = (op.a.i as usize, op.a.j as usize);
            let (x, y) = (d[i1], d[j1]);
            d[i1] = x & y;
            d[j1] = x | y;
            if op.b != op.a {
                let (i2, j2) = (op.b.i as usize, op.b.j as usize);
                let (x2, y2) = (d[i2], d[j2]);
                d[i2] = x2 & y2;
                d[j2] = x2 | y2;
            }
        }
        let mut bad = 0u64;
        for k in 0..(self.n - 1) {
            bad |= d[k] & !d[k + 1];
        }
        (d, bad & blk.valid_mask)
    }

    #[inline]
    fn bump(&mut self, blk_idx: usize, lane: usize) {
        if blk_idx == 0 {
            if lane > 0 {
                let (m0, m1) = (1u64 << (lane - 1), 1u64 << lane);
                let keep = !(m0 | m1);
                for slot in &mut self.blocks[0].wires[..self.n] {
                    let old = *slot;
                    *slot = (old & keep) | ((old & m1) >> 1) | ((old & m0) << 1);
                }
            }
        } else if blk_idx == 1 && self.blocks[0].count == 64 {
            let (m0, m1, shift) = (1u64 << 63, 1u64 << lane, 63 - lane);
            let (b0, b1) = self.blocks.split_at_mut(1);
            for (s0, s1) in b0[0].wires[..self.n]
                .iter_mut()
                .zip(&mut b1[0].wires[..self.n])
            {
                let (o0, o1) = (*s0, *s1);
                *s0 = (o0 & !m0) | ((o1 & m1) << shift);
                *s1 = (o1 & !m1) | ((o0 & m0) >> shift);
            }
        } else if blk_idx > 1 {
            let dst = blk_idx - blk_idx.div_ceil(4);
            self.blocks.swap(blk_idx, dst);
        }
    }

    #[inline]
    fn is_valid(&mut self, ops: &[Op]) -> bool {
        for bi in 0..self.blocks.len() {
            let (_, bad) = self.eval_block(&self.blocks[bi], ops);
            if bad != 0 {
                self.bump(bi, bad.trailing_zeros() as usize);
                return false;
            }
        }
        true
    }

    fn first_failing_output(&self, ops: &[Op]) -> Option<u64> {
        for blk in &self.blocks {
            let (d, bad) = self.eval_block(blk, ops);
            if bad != 0 {
                let lane = bad.trailing_zeros() as usize;
                let mut pat = 0u64;
                for (k, &dk) in d[..self.n].iter().enumerate() {
                    if ((dk >> lane) & 1) != 0 {
                        pat |= 1u64 << k;
                    }
                }
                return Some(pat);
            }
        }
        None
    }

    fn strip_dead_ops(&mut self, ops: &mut Vec<Op>) {
        let mut idx = ops.len();
        while idx > 0 {
            idx -= 1;
            let saved = ops.remove(idx);
            if !self.is_valid(ops) {
                ops.insert(idx, saved);
            }
        }
    }
}

fn all_ops_64(n: usize, sym: bool) -> Vec<Op> {
    let mut ops = Vec::new();
    let mut seen = [[false; 64]; 64];
    for i in 0..n {
        for j in (i + 1)..n {
            if !sym {
                ops.push(Op::single(i, j));
            } else if !seen[i][j] {
                let op = Op::sym_even(i, j, n);
                seen[op.a.i as usize][op.a.j as usize] = true;
                seen[op.b.i as usize][op.b.j as usize] = true;
                ops.push(op);
            }
        }
    }
    ops
}

#[inline]
fn pick_op(prefix: &[CE], ops: &[Op], depth_bias: bool, crit_pct: usize, rng: &mut Rng) -> usize {
    if depth_bias && rng.usize(100) < crit_pct {
        let crit = critical_op_indices(prefix, ops);
        if !crit.is_empty() {
            return crit[rng.usize(crit.len())];
        }
    }
    rng.usize(ops.len())
}

#[allow(clippy::too_many_arguments)]
fn mutate_sort(
    n: usize,
    sym: bool,
    alphabet: &[Op],
    prefix: &[CE],
    ops: &mut Vec<Op>,
    depth_bias: bool,
    del_pct: usize,
    rng: &mut Rng,
) -> bool {
    let len = ops.len();
    if len == 0 {
        return false;
    }
    let r = rng.usize(100);
    if r < del_pct {
        ops.remove(rng.usize(len));
        true
    } else if r < del_pct + 18 && len >= 2 {
        let (mut a, mut b) = (pick_op(prefix, ops, depth_bias, 65, rng), rng.usize(len));
        if a == b {
            return false;
        }
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if ops[a] == ops[b] {
            return false;
        }
        let (ma, mb) = (ops[a].wire_mask_u64(), ops[b].wire_mask_u64());
        let dep = (ma & mb) != 0 || ((a + 1)..b).any(|k| (ops[k].wire_mask_u64() & (ma | mb)) != 0);
        if !dep {
            return false;
        }
        ops.swap(a, b);
        true
    } else if r < 54 && len >= 2 {
        let a = pick_op(prefix, ops, depth_bias, 70, rng);
        let ma = ops[a].wire_mask_u64();
        for b in (a + 1)..len {
            if (ops[b].wire_mask_u64() & ma) != 0 {
                if ops[a] != ops[b] {
                    ops.swap(a, b);
                    return true;
                }
                return false;
            }
        }
        false
    } else if r < 70 {
        let a = pick_op(prefix, ops, depth_bias, 60, rng);
        let p = ops[a];
        let nw = rng.usize(n);
        let (ni, nj) = if (rng.next() & 1) == 0 {
            (nw, p.a.j as usize)
        } else {
            (p.a.i as usize, nw)
        };
        if ni == nj {
            return false;
        }
        let q = if sym {
            Op::sym_even(ni, nj, n)
        } else {
            Op::single(ni, nj)
        };
        if q == p {
            return false;
        }
        ops[a] = q;
        true
    } else if r < 82 && len >= 2 {
        let (a, b) = (rng.usize(len), rng.usize(len));
        if a == b {
            return false;
        }
        let (i1, j1) = (ops[a].a.i as usize, ops[a].a.j as usize);
        let (i2, j2) = (ops[b].a.i as usize, ops[b].a.j as usize);
        if i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2 {
            return false;
        }
        let (x, y) = if (rng.next() & 1) == 0 {
            (i2, j2)
        } else {
            (j2, i2)
        };
        ops[a] = if sym {
            Op::sym_even(i1, x, n)
        } else {
            Op::single(i1, x)
        };
        ops[b] = if sym {
            Op::sym_even(j1, y, n)
        } else {
            Op::single(j1, y)
        };
        true
    } else if r < 88 && !sym && len >= 4 {
        // SorterHunter-style suffix wire-conjugation: swap wire labels (u, v) in a random suffix
        let pos = rng.usize(len);
        let u = rng.usize(n) as u8;
        let v = rng.usize(n) as u8;
        if u == v {
            return false;
        }
        let mut changed = false;
        for op in &mut ops[pos..] {
            let mut a = op.a.i;
            let mut b = op.a.j;
            let mut touched = false;
            if a == u {
                a = v;
                touched = true;
            } else if a == v {
                a = u;
                touched = true;
            }
            if b == u {
                b = v;
                touched = true;
            } else if b == v {
                b = u;
                touched = true;
            }
            if touched {
                *op = Op::single(a as usize, b as usize);
                changed = true;
            }
        }
        changed
    } else if r < 94 {
        let a = rng.usize(len);
        let q = alphabet[rng.usize(alphabet.len())];
        if q == ops[a] {
            return false;
        }
        ops[a] = q;
        true
    } else if len >= 2 {
        let (a, b) = (pick_op(prefix, ops, depth_bias, 100, rng), rng.usize(len));
        if a == b {
            return false;
        }
        let op = ops.remove(a);
        ops.insert(b, op);
        true
    } else {
        false
    }
}

/// Ruin `k` random ops and greedily patch failing cache vectors (then strip dead ops).
fn ruin_and_repair(
    alphabet: &[Op],
    oracle: &mut CegisOracle64,
    base: &[Op],
    ruin_k: usize,
    max_ops: usize,
    rng: &mut Rng,
) -> Option<Vec<Op>> {
    let mut ops = base.to_vec();
    for _ in 0..ruin_k.min(ops.len()) {
        let idx = rng.usize(ops.len());
        ops.remove(idx);
    }
    let mut added = 0usize;
    let limit = ruin_k + 3;
    while let Some(pat) = oracle.first_failing_output(&ops) {
        if added >= limit || ops.len() >= max_ops {
            return None;
        }
        // Pick an op that actually fixes an inversion in `pat`
        let mut chosen = None;
        for _ in 0..48 {
            let cand = alphabet[rng.usize(alphabet.len())];
            let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
            let b_fix =
                cand.b != cand.a && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
            if a_fix || b_fix {
                chosen = Some(cand);
                break;
            }
        }
        let op = chosen?;
        // Insert near the tail (last 40% of ops) or at the end
        let pos = if ops.len() > 4 && rng.usize(100) < 40 {
            ops.len() - rng.usize((ops.len() / 3).max(2))
        } else {
            ops.len()
        };
        ops.insert(pos, op);
        added += 1;
    }
    oracle.strip_dead_ops(&mut ops);
    if oracle.is_valid(&ops) {
        Some(ops)
    } else {
        None
    }
}

/// Harvest exact boundary witnesses by deleting each tail comparator one at a time in parallel,
/// plus structured inversions and random Hamming-weight samples.
fn bootstrap_witnesses(
    n: usize,
    sym: bool,
    prefix: &[CE],
    seed_ops: &[Op],
    threads: usize,
    base_seed: u64,
) -> (Vec<u64>, Vec<Op>) {
    let t0 = Instant::now();
    let full_seed = flatten_ops(prefix, seed_ops);
    assert_eq!(
        verify_cadical_sort_cex(n, &full_seed, 30_000),
        Some(Ok(())),
        "cegis-surf seed is not a valid Sort({n}) network!"
    );

    let m = seed_ops.len();
    let next_idx = Arc::new(AtomicUsize::new(0));
    let witnesses = Arc::new(Mutex::new(Vec::<u64>::with_capacity(m * 2)));
    let dead_indices = Arc::new(Mutex::new(Vec::<usize>::new()));

    std::thread::scope(|s| {
        for _ in 0..threads.min(m.max(1)) {
            let next_idx = Arc::clone(&next_idx);
            let witnesses = Arc::clone(&witnesses);
            let dead_indices = Arc::clone(&dead_indices);
            s.spawn(move || {
                let mut local_w = Vec::new();
                let mut local_dead = Vec::new();
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= m {
                        break;
                    }
                    let mut dropped = Vec::with_capacity(m - 1);
                    dropped.extend_from_slice(&seed_ops[..idx]);
                    dropped.extend_from_slice(&seed_ops[(idx + 1)..]);
                    let full = flatten_ops(prefix, &dropped);
                    match verify_cadical_sort_cex(n, &full, 1500) {
                        Some(Err(cex_in)) => {
                            let p = apply_prefix_one(prefix, cex_in);
                            if !is_sorted_u64(n, p) {
                                local_w.push(p);
                                if sym {
                                    let rc = rev_comp_u64(n, p);
                                    if !is_sorted_u64(n, rc) {
                                        local_w.push(rc);
                                    }
                                }
                            }
                        }
                        Some(Ok(())) => {
                            local_dead.push(idx);
                        }
                        None => {}
                    }
                }
                witnesses.lock().unwrap().extend(local_w);
                dead_indices.lock().unwrap().extend(local_dead);
            });
        }
    });

    // If any single gate in the seed was dead, greedily prune them sequentially with SAT
    let mut clean_ops = seed_ops.to_vec();
    let mut dead = dead_indices.lock().unwrap().clone();
    dead.sort_unstable();
    dead.reverse();
    for idx in dead {
        let saved = clean_ops.remove(idx);
        let full = flatten_ops(prefix, &clean_ops);
        if verify_cadical_sort_cex(n, &full, 5000) != Some(Ok(())) {
            clean_ops.insert(idx, saved);
        }
    }

    let mut out = Vec::new();
    let mut seen = HashSet::new();

    // 1. Exact SAT boundary witnesses FIRST (hottest adversarial vectors!)
    let sat_w = witnesses.lock().unwrap().clone();
    for &p in &sat_w {
        if !is_sorted_u64(n, p) && seen.insert(p) {
            out.push(p);
        }
    }
    let n_sat_w = out.len();

    // 2. Single-bit flips of boundary witnesses (nearby razor-edge states)
    let mut rng = Rng::new(base_seed ^ 0xCAFE_BABE_1234_5678);
    for &p in &sat_w {
        for _ in 0..4 {
            let bit = rng.usize(n);
            let q = apply_prefix_one(prefix, p ^ (1u64 << bit));
            if !is_sorted_u64(n, q) && seen.insert(q) {
                out.push(q);
            }
        }
    }

    // 3. Random prefix-transformed samples across all Hamming weights 1..n-1
    let target_total = (n_sat_w + 2048).max(2560);
    let mut tries = 0usize;
    while out.len() < target_total && tries < 60_000 {
        tries += 1;
        let wt = 1 + rng.usize(n - 1);
        let mut x = 0u64;
        let mut placed = 0usize;
        while placed < wt {
            let b = rng.usize(n);
            if ((x >> b) & 1) == 0 {
                x |= 1u64 << b;
                placed += 1;
            }
        }
        let q = apply_prefix_one(prefix, x);
        if !is_sorted_u64(n, q) && seen.insert(q) {
            out.push(q);
        }
    }

    println!(
        "cegis-surf bootstrap ({:.2}s): {} exact SAT boundary witnesses + {} neighbors/random = {} cache vectors ({} blocks){}",
        t0.elapsed().as_secs_f64(),
        n_sat_w,
        out.len() - n_sat_w,
        out.len(),
        out.len().div_ceil(64),
        if clean_ops.len() < seed_ops.len() {
            format!(" | pruned {} dead seed ops!", seed_ops.len() - clean_ops.len())
        } else {
            String::new()
        }
    );
    (out, clean_ops)
}

/// Fast exact `(depth, count_in_deepest_layer)` for directed tail-layer peeling in `--depth` mode.
#[inline]
fn depth_and_tail_count(pdepth: &PrefixDepth, ops: &[Op]) -> (usize, usize) {
    let mut w = pdepth.wl;
    let mut max_d = pdepth.base_d;
    let mut tail_cnt = 0usize;
    for &op in ops {
        let (i1, j1) = (op.a.i as usize, op.a.j as usize);
        let d1 = w[i1].max(w[j1]) + 1;
        w[i1] = d1;
        w[j1] = d1;
        if d1 > max_d {
            max_d = d1;
            tail_cnt = 1;
        } else if d1 == max_d {
            tail_cnt += 1;
        }
        if op.b != op.a {
            let (i2, j2) = (op.b.i as usize, op.b.j as usize);
            let d2 = w[i2].max(w[j2]) + 1;
            w[i2] = d2;
            w[j2] = d2;
            if d2 > max_d {
                max_d = d2;
                tail_cnt = 1;
            } else if d2 == max_d {
                tail_cnt += 1;
            }
        }
    }
    (max_d as usize, tail_cnt)
}

pub struct CegisSurfConfig {
    pub n: usize,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub prefix: Vec<CE>,
    pub seed_ops: Vec<Op>,
    pub max_depth: usize,
    pub bridge: usize,
    pub depth_bias: bool,
    pub escape_rate: u64,
    pub out_dir: PathBuf,
    pub tag: String,
    pub base_seed: u64,
}

type ParetoFront = Vec<(usize, usize, Vec<Op>)>;

pub fn run_cegis_surf(cfg: CegisSurfConfig) -> Vec<(usize, usize, Vec<CE>)> {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = Arc::new(all_ops_64(cfg.n, cfg.sym));

    let (init_witnesses, clean_seed_ops) = bootstrap_witnesses(
        cfg.n,
        cfg.sym,
        &cfg.prefix,
        &cfg.seed_ops,
        cfg.threads,
        cfg.base_seed,
    );

    let prefix = Arc::new(cfg.prefix);
    let seed_ops = Arc::new(clean_seed_ops);
    let global_cex = Arc::new(Mutex::new(init_witnesses));
    let pareto_atomic: Arc<Vec<AtomicUsize>> =
        Arc::new((0..64).map(|_| AtomicUsize::new(usize::MAX)).collect());
    let pareto_lock: Arc<Mutex<ParetoFront>> = Arc::new(Mutex::new(Vec::new()));
    let tot_evals = Arc::new(AtomicU64::new(0));
    let tot_accepts = Arc::new(AtomicU64::new(0));
    let tot_sat_calls = Arc::new(AtomicU64::new(0));
    let tot_sat_unsat = Arc::new(AtomicU64::new(0));
    let tot_cex_added = Arc::new(AtomicU64::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs_f64(cfg.seconds);

    // Seed Pareto front with the already-verified seed
    {
        let init_l = count_ops_ce(prefix.len(), &seed_ops);
        let init_d = compute_depth(&flatten_ops(&prefix, &seed_ops));
        let mut g = pareto_lock.lock().unwrap();
        g.push((init_l, init_d, seed_ops.as_ref().clone()));
        for dd in init_d..64 {
            pareto_atomic[dd].fetch_min(init_l, Ordering::Relaxed);
        }
        println!(
            "cegis-surf: Sort N={} sym={} pref={} seed=({},{}) maxD={} bridge=+{} depth_bias={} threads={} time={:.1}s",
            cfg.n,
            cfg.sym,
            prefix.len(),
            init_l,
            init_d,
            cfg.max_depth,
            cfg.bridge,
            cfg.depth_bias,
            cfg.threads,
            cfg.seconds
        );
    }

    let n = cfg.n;
    let sym = cfg.sym;
    let max_depth = cfg.max_depth;
    let bridge = cfg.bridge;
    let depth_bias = cfg.depth_bias;
    let escape_rate = cfg.escape_rate;
    let out_dir = Arc::new(cfg.out_dir);
    let tag = Arc::new(cfg.tag);
    let base_seed = cfg.base_seed;
    let threads = cfg.threads;

    std::thread::scope(|scope| {
        for tid in 0..threads {
            let prefix = Arc::clone(&prefix);
            let alphabet = Arc::clone(&alphabet);
            let seed_ops = Arc::clone(&seed_ops);
            let global_cex = Arc::clone(&global_cex);
            let pareto_atomic = Arc::clone(&pareto_atomic);
            let pareto_lock = Arc::clone(&pareto_lock);
            let tot_evals = Arc::clone(&tot_evals);
            let tot_accepts = Arc::clone(&tot_accepts);
            let tot_sat_calls = Arc::clone(&tot_sat_calls);
            let tot_sat_unsat = Arc::clone(&tot_sat_unsat);
            let tot_cex_added = Arc::clone(&tot_cex_added);
            let stop = Arc::clone(&stop);
            let out_dir = Arc::clone(&out_dir);
            let tag = Arc::clone(&tag);

            scope.spawn(move || {
                let mut rng = Rng::new(
                    base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                );
                let init_vec = global_cex.lock().unwrap().clone();
                let mut seen_global = init_vec.len();
                let mut oracle = CegisOracle64::new(n, &init_vec);

                let mut verified_ops = seed_ops.as_ref().clone();
                let mut cur_ops = verified_ops.clone();
                let mut unverified_steps = 0usize;
                let allow_2mut_pct = match tid % 4 {
                    0 => 45,
                    1 => 30,
                    2 => 15,
                    _ => 5,
                };

                let sync_global = |oracle: &mut CegisOracle64, seen_g: &mut usize| {
                    let g = global_cex.lock().unwrap();
                    if g.len() > *seen_g {
                        for &p in &g[*seen_g..] {
                            oracle.insert_pattern(p, true);
                        }
                        *seen_g = g.len();
                    }
                };

                let push_cex = |oracle: &mut CegisOracle64,
                                seen_g: &mut usize,
                                full_failing: &[CE],
                                cex_in: u64,
                                rng: &mut Rng| {
                    let mut new_pats = Vec::with_capacity(6);
                    let p0 = apply_prefix_one(&prefix, cex_in);
                    new_pats.push(p0);
                    if sym {
                        new_pats.push(rev_comp_u64(n, p0));
                    }
                    // Harvest up to 4 failing 1-bit neighbors of cex_in (huge learning multiplier!)
                    let mut bonus = 0usize;
                    for _ in 0..16 {
                        if bonus >= 4 {
                            break;
                        }
                        let b = rng.usize(n);
                        let nb = cex_in ^ (1u64 << b);
                        if !eval_full_one(n, full_failing, nb) {
                            new_pats.push(apply_prefix_one(&prefix, nb));
                            bonus += 1;
                        }
                    }
                    let mut added = 0u64;
                    let mut g = global_cex.lock().unwrap();
                    if g.len() > *seen_g {
                        for &p in &g[*seen_g..] {
                            oracle.insert_pattern(p, true);
                        }
                    }
                    for pat in new_pats {
                        if oracle.insert_pattern(pat, true) {
                            g.push(pat);
                            added += 1;
                        }
                    }
                    *seen_g = g.len();
                    if added > 0 {
                        tot_cex_added.fetch_add(added, Ordering::Relaxed);
                    }
                };

                let record_verified = |ops: &[Op]| {
                    let full = flatten_ops(&prefix, ops);
                    let l = full.len();
                    let d = compute_depth(&full);
                    if d < 64 && l >= pareto_atomic[d].load(Ordering::Relaxed) {
                        return;
                    }
                    let mut guard = pareto_lock.lock().unwrap();
                    if guard.iter().any(|&(pl, pd, _)| pl <= l && pd <= d) {
                        return;
                    }
                    guard.retain(|&(pl, pd, _)| !(l <= pl && d <= pd));
                    guard.push((l, d, ops.to_vec()));
                    guard.sort_by_key(|&(pl, pd, _)| (pl, pd));
                    for dd in d..64 {
                        pareto_atomic[dd].fetch_min(l, Ordering::Relaxed);
                    }
                    let fname = format!("{}_CEGIS_N{}_L{}_D{}.json", tag, n, l, d);
                    save_json(out_dir.join(&fname), n, &full);
                    let front: Vec<String> = guard
                        .iter()
                        .map(|&(pl, pd, _)| format!("({},{})", pl, pd))
                        .collect();
                    println!(
                        "  [@{:6.2}s T{:02}] NEW VERIFIED PARETO ({:3},{:2}) | front: [{}] -> {}",
                        t0.elapsed().as_secs_f64(),
                        tid,
                        l,
                        d,
                        front.join(" "),
                        fname
                    );
                };

                let mut cand = Vec::with_capacity(cur_ops.len() + 16);
                let (mut local_evals, mut local_accepts, mut local_iters, mut steps_since_esc) =
                    (0u64, 0u64, 0u64, 0u64);
                let mut best_l_seen = count_ops_ce(prefix.len(), &verified_ops);

                while !stop.load(Ordering::Relaxed) {
                    if (local_iters & 1023) == 0 {
                        if Instant::now() >= deadline {
                            break;
                        }
                        if local_evals > 0 {
                            tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                            local_evals = 0;
                        }
                        if local_accepts > 0 {
                            tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
                            local_accepts = 0;
                        }
                        sync_global(&mut oracle, &mut seen_global);
                        if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                            cur_ops = verified_ops.clone();
                            unverified_steps = 0;
                        }
                        if count_ops_ce(prefix.len(), &cur_ops) > best_l_seen + 10
                            && rng.usize(100) < 2
                        {
                            // Gentle rare restart only if way uphill
                            let guard = pareto_lock.lock().unwrap();
                            if !guard.is_empty() {
                                let pick = &guard[rng.usize(guard.len())];
                                verified_ops = pick.2.clone();
                                cur_ops = verified_ops.clone();
                                unverified_steps = 0;
                                best_l_seen = best_l_seen.min(pick.0);
                            }
                        }
                    }
                    local_iters += 1;

                    cand.clear();
                    cand.extend_from_slice(&cur_ops);
                    let cur_l = count_ops_ce(prefix.len(), &cur_ops);
                    let cur_d = if max_depth < 999 {
                        pdepth.ops_depth(&cur_ops)
                    } else {
                        0
                    };
                    let over_d = max_depth < 999 && cur_d > max_depth;
                    let best_at_d = if max_depth < 64 {
                        pareto_atomic[max_depth]
                            .load(Ordering::Relaxed)
                            .min(best_l_seen)
                    } else {
                        best_l_seen
                    };
                    let del_pct = if over_d {
                        4
                    } else if cur_l > best_at_d {
                        38
                    } else {
                        22
                    };
                    let nmut = if rng.usize(100) < allow_2mut_pct {
                        2
                    } else {
                        1
                    };

                    let mut ok_mut = false;
                    for _ in 0..nmut {
                        ok_mut |= mutate_sort(
                            n,
                            sym,
                            &alphabet,
                            &prefix,
                            &mut cand,
                            depth_bias || over_d,
                            del_pct,
                            &mut rng,
                        );
                    }
                    if !ok_mut || cand.is_empty() {
                        continue;
                    }

                    local_evals += 1;
                    steps_since_esc += 1;

                    if oracle.is_valid(&cand) {
                        // Fast-path depth + tail-layer peeling check ONLY AFTER the 20ns cache check passes!
                        let (nd, n_tail) = if depth_bias || max_depth < 999 {
                            depth_and_tail_count(&pdepth, &cand)
                        } else {
                            (pdepth.ops_depth(&cand), 0)
                        };
                        if max_depth < 999 {
                            if nd > max_depth + bridge {
                                continue;
                            }
                            if nd > max_depth && count_ops_ce(prefix.len(), &cand) + 1 < best_at_d {
                                continue;
                            }
                        }
                        // Directed tail-layer peeling whenever depth_bias OR over_d (on +bridge)!
                        if depth_bias || over_d {
                            let (cd_now, c_tail) = depth_and_tail_count(&pdepth, &cur_ops);
                            if nd > cd_now && rng.usize(100) < 92 {
                                continue;
                            }
                            if nd == cd_now && n_tail > c_tail && rng.usize(100) < 85 {
                                continue;
                            }
                        }
                        let nl = count_ops_ce(prefix.len(), &cand);
                        let ver_l = count_ops_ce(prefix.len(), &verified_ops);
                        let ver_d = pdepth.ops_depth(&verified_ops);
                        let pareto_better =
                            nd < 64 && nl < pareto_atomic[nd].load(Ordering::Relaxed);
                        let size_drop = nl < ver_l;
                        let depth_drop = nd < ver_d && nl <= ver_l;
                        let need_sat =
                            pareto_better || size_drop || depth_drop || unverified_steps >= 2500;

                        if need_sat {
                            sync_global(&mut oracle, &mut seen_global);
                            if !oracle.is_valid(&cand) {
                                if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                    cur_ops = verified_ops.clone();
                                    unverified_steps = 0;
                                }
                                continue;
                            }
                            // Fast 128-vector randomized pre-filter before paying for CaDiCaL SAT!
                            let mut fast_cex = None;
                            {
                                let full_chk = flatten_ops(&prefix, &cand);
                                for _ in 0..128 {
                                    let wt = 1 + rng.usize(n - 1);
                                    let mut x = 0u64;
                                    let mut placed = 0usize;
                                    while placed < wt {
                                        let b = rng.usize(n);
                                        if ((x >> b) & 1) == 0 {
                                            x |= 1u64 << b;
                                            placed += 1;
                                        }
                                    }
                                    if !eval_full_one(n, &full_chk, x) {
                                        fast_cex = Some((full_chk, x));
                                        break;
                                    }
                                }
                            }
                            if let Some((full_chk, cex_in)) = fast_cex {
                                push_cex(
                                    &mut oracle,
                                    &mut seen_global,
                                    &full_chk,
                                    cex_in,
                                    &mut rng,
                                );
                                if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                    cur_ops = verified_ops.clone();
                                    unverified_steps = 0;
                                }
                                continue;
                            }

                            let full = flatten_ops(&prefix, &cand);
                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                            match verify_cadical_sort_cex(n, &full, 4000) {
                                Some(Ok(())) => {
                                    tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                    // Try dead-op pruning against cache ONLY when at or below max_depth
                                    // (so we never strip a +1 bridge state below the Bridge-Floor Guard!)
                                    if nd <= max_depth {
                                        let mut pruned = cand.clone();
                                        oracle.strip_dead_ops(&mut pruned);
                                        if pruned.len() < cand.len() {
                                            let pfull = flatten_ops(&prefix, &pruned);
                                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                                            if let Some(Ok(())) =
                                                verify_cadical_sort_cex(n, &pfull, 4000)
                                            {
                                                tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                cand = pruned;
                                            } else if let Some(Err(cex_in)) =
                                                verify_cadical_sort_cex(n, &pfull, 1500)
                                            {
                                                push_cex(
                                                    &mut oracle,
                                                    &mut seen_global,
                                                    &pfull,
                                                    cex_in,
                                                    &mut rng,
                                                );
                                            }
                                        }
                                    }
                                    verified_ops = cand.clone();
                                    cur_ops = verified_ops.clone();
                                    unverified_steps = 0;
                                    local_accepts += 1;
                                    let fl = count_ops_ce(prefix.len(), &verified_ops);
                                    let fd = pdepth.ops_depth(&verified_ops);
                                    if fd <= max_depth && fl < best_l_seen {
                                        best_l_seen = fl;
                                    }
                                    record_verified(&verified_ops);
                                }
                                Some(Err(cex_in)) => {
                                    push_cex(
                                        &mut oracle,
                                        &mut seen_global,
                                        &full,
                                        cex_in,
                                        &mut rng,
                                    );
                                    if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                        cur_ops = verified_ops.clone();
                                        unverified_steps = 0;
                                    }
                                }
                                None => {
                                    // SAT timeout: stay conservative on verified anchor
                                    if unverified_steps > 0 {
                                        cur_ops = verified_ops.clone();
                                        unverified_steps = 0;
                                    }
                                }
                            }
                        } else {
                            cur_ops.clear();
                            cur_ops.extend_from_slice(&cand);
                            unverified_steps += 1;
                            local_accepts += 1;
                        }
                    }

                    // Valid-preserving uphill escape (SorterHunter ForceValidUphillStep on cur_ops!)
                    // Never hard-reset to seed when uphill — just skip adding more gates so gravity
                    // (`del_pct`) pulls the drifted network back down into a brand-new valley!
                    if steps_since_esc >= escape_rate {
                        steps_since_esc = 0;
                        let cur_ce = count_ops_ce(prefix.len(), &cur_ops);
                        let cur_d_now = if max_depth < 999 {
                            pdepth.ops_depth(&cur_ops)
                        } else {
                            0
                        };
                        if cur_ce < best_l_seen + 8
                            && (max_depth >= 999 || cur_d_now < max_depth + bridge)
                        {
                            let roll = rng.usize(100);
                            if roll < 80 && !cur_ops.is_empty() {
                                // Insert a 100%-VALID duplicate right next to an existing op!
                                let pos = rng.usize(cur_ops.len());
                                let dup = cur_ops[pos];
                                cur_ops.insert(pos, dup);
                                if max_depth < 999
                                    && pdepth.ops_depth(&cur_ops) > max_depth + bridge
                                {
                                    cur_ops.remove(pos);
                                }
                            } else if roll < 95 {
                                // Append a random op at the very end (100%-valid on any valid sorter!)
                                let op = alphabet[rng.usize(alphabet.len())];
                                cur_ops.push(op);
                                if max_depth < 999
                                    && pdepth.ops_depth(&cur_ops) > max_depth + bridge
                                {
                                    cur_ops.pop();
                                }
                            } else {
                                // Multi-gate ruin-and-repair jump from verified anchor
                                let rk = 2 + rng.usize(3);
                                let cap = verified_ops.len() + 2;
                                if let Some(rep) = ruin_and_repair(
                                    &alphabet,
                                    &mut oracle,
                                    &verified_ops,
                                    rk,
                                    cap,
                                    &mut rng,
                                ) {
                                    let rd = pdepth.ops_depth(&rep);
                                    if max_depth >= 999 || rd <= max_depth + bridge {
                                        let full = flatten_ops(&prefix, &rep);
                                        tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                                        match verify_cadical_sort_cex(n, &full, 3000) {
                                            Some(Ok(())) => {
                                                tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                verified_ops = rep;
                                                cur_ops = verified_ops.clone();
                                                unverified_steps = 0;
                                                record_verified(&verified_ops);
                                            }
                                            Some(Err(cex_in)) => {
                                                push_cex(
                                                    &mut oracle,
                                                    &mut seen_global,
                                                    &full,
                                                    cex_in,
                                                    &mut rng,
                                                );
                                            }
                                            None => {}
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
            });
        }
    });

    let el = t0.elapsed().as_secs_f64();
    let ev = tot_evals.load(Ordering::Relaxed);
    let ac = tot_accepts.load(Ordering::Relaxed);
    let sc = tot_sat_calls.load(Ordering::Relaxed);
    let su = tot_sat_unsat.load(Ordering::Relaxed);
    let ca = tot_cex_added.load(Ordering::Relaxed);
    let final_cache = global_cex.lock().unwrap().len();
    let guard = pareto_lock.lock().unwrap();
    let front_str: Vec<String> = guard
        .iter()
        .map(|&(l, d, _)| format!("({},{})", l, d))
        .collect();
    println!(
        "=== CEGIS-SURF DONE ({:.2}s): {:.2}M evals ({:.2}M/s, {} accepts) | SAT={} ({} UNSAT, +{} cex, cache={}) | Pareto: [{}] ===",
        el,
        ev as f64 / 1e6,
        ev as f64 / el / 1e6,
        ac,
        sc,
        su,
        ca,
        final_cache,
        front_str.join(" ")
    );
    guard
        .iter()
        .map(|&(l, d, ref ops)| (l, d, flatten_ops(&prefix, ops)))
        .collect()
}
