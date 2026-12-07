//! Multi-threaded CEGIS Valid-Manifold Surfer (`N <= 64`, `Mode::Sort`).
//!
//! Eliminates the prefix-materialization RAM ceiling by surfing against a bit-parallel `u64`
//! counterexample cache bootstrapped with CaDiCaL boundary witnesses and dynamically hardened
//! in-flight whenever a candidate triggers exact SAT verification. Every reported Pareto network
//! is 100% CaDiCaL-UNSAT proven across all `2^N` binary inputs.

use crate::network::{
    compute_depth, count_ops_ce, critical_op_indices_into, flatten_ops, rev_comp_u64, save_json,
    sorted_target_u64, Op, PrefixDepth, CE,
};
use crate::sat::verify_cadical_sort_cex;
use crate::verify::surf64::{apply_ops_256, apply_ops_256_pair, check_bad_256, Vec256};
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
    /// Lemire multiply-high range reduction (single MULQ, zero DIVQ).
    #[inline(always)]
    fn usize(&mut self, bound: usize) -> usize {
        ((self.next() as u128 * bound as u128) >> 64) as usize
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

const CKPT_STRIDE: usize = 8;

#[derive(Clone)]
struct Block256 {
    wires: [Vec256; 64],
    valid_mask: Vec256,
    count: usize,
}

impl Block256 {
    fn empty() -> Self {
        Self {
            wires: [Vec256::zero(); 64],
            valid_mask: Vec256::zero(),
            count: 0,
        }
    }

    #[inline(always)]
    fn push(&mut self, pat: u64) -> bool {
        if self.count >= 256 {
            return false;
        }
        let lane = self.count;
        let word = lane >> 6;
        let bit = 1u64 << (lane & 63);
        let mut m = pat;
        while m != 0 {
            self.wires[m.trailing_zeros() as usize].0[word] |= bit;
            m &= m - 1;
        }
        self.valid_mask.set_lane(lane);
        self.count += 1;
        true
    }
}

#[derive(Clone)]
struct CegisOracle256 {
    n: usize,
    sym: bool,
    blocks: Vec<Block256>,
    seen: HashSet<u64>,
    evict_lane: usize,
    b0_ckpts: Vec<Vec256>,
    b0_ckpt_ops: usize,
    d0: [Vec256; 64],
    d1: [Vec256; 64],
}

impl CegisOracle256 {
    fn new(n: usize, sym: bool, initial: &[u64]) -> Self {
        let mut o = Self {
            n,
            sym,
            blocks: Vec::new(),
            seen: HashSet::with_capacity(initial.len().max(256) * 2),
            evict_lane: 0,
            b0_ckpts: Vec::new(),
            b0_ckpt_ops: 0,
            d0: [Vec256::zero(); 64],
            d1: [Vec256::zero(); 64],
        };
        for &p in initial {
            o.insert_pattern(p, false);
        }
        o
    }

    #[inline(always)]
    fn invalidate_b0_ckpts(&mut self) {
        self.b0_ckpt_ops = 0;
    }

    #[inline]
    fn sync_b0_checkpoints(&mut self, ops: &[Op], from_op: usize) {
        if self.blocks.is_empty() {
            self.b0_ckpt_ops = 0;
            return;
        }
        let n = self.n;
        let num_ckpts = (ops.len() / CKPT_STRIDE) + 1;
        let start_c = if self.b0_ckpt_ops == 0 {
            0
        } else {
            (from_op / CKPT_STRIDE).min(self.b0_ckpt_ops / CKPT_STRIDE)
        };
        self.b0_ckpts.resize(num_ckpts * n, Vec256::zero());
        if start_c == 0 {
            self.d0[..n].copy_from_slice(&self.blocks[0].wires[..n]);
            self.b0_ckpts[..n].copy_from_slice(&self.d0[..n]);
        } else {
            let off = start_c * n;
            self.d0[..n].copy_from_slice(&self.b0_ckpts[off..(off + n)]);
        }
        for c in start_c..(num_ckpts - 1) {
            let beg = c * CKPT_STRIDE;
            apply_ops_256(&mut self.d0, &ops[beg..(beg + CKPT_STRIDE)], self.sym);
            let off = (c + 1) * n;
            self.b0_ckpts[off..(off + n)].copy_from_slice(&self.d0[..n]);
        }
        self.b0_ckpt_ops = ops.len().max(1);
    }

    fn insert_pattern(&mut self, pat: u64, promote_front: bool) -> bool {
        if is_sorted_u64(self.n, pat) || !self.seen.insert(pat) {
            return false;
        }
        if self.blocks.is_empty() || self.blocks.last().unwrap().count == 256 {
            self.blocks.push(Block256::empty());
        }
        let last_idx = self.blocks.len() - 1;
        let lane = self.blocks[last_idx].count;
        self.blocks[last_idx].push(pat);
        if last_idx == 0 {
            self.invalidate_b0_ckpts();
        } else if promote_front {
            if self.blocks[0].count == 256 {
                let ev = self.evict_lane;
                self.evict_lane = (ev + 1) & 255;
                let (ew, eb) = (ev >> 6, ev & 63);
                let (lw, lb) = (lane >> 6, lane & 63);
                let (b0, bl) = self.blocks.split_at_mut(last_idx);
                for w in 0..self.n {
                    let v0 = (b0[0].wires[w].0[ew] >> eb) & 1;
                    let vl = (bl[0].wires[w].0[lw] >> lb) & 1;
                    if v0 != vl {
                        b0[0].wires[w].0[ew] ^= 1u64 << eb;
                        bl[0].wires[w].0[lw] ^= 1u64 << lb;
                    }
                }
            } else {
                self.blocks.swap(0, last_idx);
            }
            self.invalidate_b0_ckpts();
        }
        true
    }

    #[inline(always)]
    fn eval_b0_from_ckpt(&mut self, ops: &[Op], first_mut: usize) -> Vec256 {
        let n = self.n;
        let start_op = if self.b0_ckpt_ops > 0 {
            let max_c = (self.b0_ckpts.len() / n).saturating_sub(1);
            let c = (first_mut / CKPT_STRIDE).min(max_c);
            let off = c * n;
            self.d0[..n].copy_from_slice(&self.b0_ckpts[off..(off + n)]);
            c * CKPT_STRIDE
        } else {
            self.d0[..n].copy_from_slice(&self.blocks[0].wires[..n]);
            0
        };
        apply_ops_256(&mut self.d0, &ops[start_op..], self.sym);
        check_bad_256(&self.d0, n, 0, 0, self.blocks[0].valid_mask)
    }

    #[inline]
    fn bump(&mut self, blk_idx: usize, lane: usize) {
        if blk_idx == 0 {
            return;
        }
        if blk_idx == 1 && self.blocks[0].count == 256 {
            let ev = self.evict_lane;
            self.evict_lane = (ev + 1) & 255;
            let (ew, eb) = (ev >> 6, ev & 63);
            let (lw, lb) = (lane >> 6, lane & 63);
            let (b0, b1) = self.blocks.split_at_mut(1);
            for (s0, s1) in b0[0].wires[..self.n]
                .iter_mut()
                .zip(&mut b1[0].wires[..self.n])
            {
                let v0 = (s0.0[ew] >> eb) & 1;
                let v1 = (s1.0[lw] >> lb) & 1;
                if v0 != v1 {
                    s0.0[ew] ^= 1u64 << eb;
                    s1.0[lw] ^= 1u64 << lb;
                }
            }
            self.invalidate_b0_ckpts();
        } else if blk_idx > 1 {
            let dst = blk_idx - blk_idx.div_ceil(4);
            self.blocks.swap(blk_idx, dst);
            if dst == 0 {
                self.invalidate_b0_ckpts();
            }
        }
    }

    #[inline]
    fn is_valid(&mut self, ops: &[Op]) -> bool {
        self.is_valid_from(ops, 0)
    }

    #[inline]
    fn is_valid_from(&mut self, ops: &[Op], first_mut: usize) -> bool {
        let nb = self.blocks.len();
        if nb == 0 {
            return true;
        }
        let bad0 = self.eval_b0_from_ckpt(ops, first_mut);
        if !bad0.is_zero() {
            return false;
        }
        let n = self.n;
        let sym = self.sym;
        let mut bi = 1usize;
        while bi + 1 < nb {
            self.d0[..n].copy_from_slice(&self.blocks[bi].wires[..n]);
            self.d1[..n].copy_from_slice(&self.blocks[bi + 1].wires[..n]);
            apply_ops_256_pair(&mut self.d0, &mut self.d1, ops, sym);
            let bad_a = check_bad_256(&self.d0, n, 0, 0, self.blocks[bi].valid_mask);
            if let Some(lane) = bad_a.first_set_lane() {
                self.bump(bi, lane);
                return false;
            }
            let bad_b = check_bad_256(&self.d1, n, 0, 0, self.blocks[bi + 1].valid_mask);
            if let Some(lane) = bad_b.first_set_lane() {
                self.bump(bi + 1, lane);
                return false;
            }
            bi += 2;
        }
        if bi < nb {
            self.d0[..n].copy_from_slice(&self.blocks[bi].wires[..n]);
            apply_ops_256(&mut self.d0, ops, sym);
            let bad = check_bad_256(&self.d0, n, 0, 0, self.blocks[bi].valid_mask);
            if let Some(lane) = bad.first_set_lane() {
                self.bump(bi, lane);
                return false;
            }
        }
        true
    }

    fn first_failing_output(&self, ops: &[Op]) -> Option<u64> {
        let mut d = [Vec256::zero(); 64];
        for blk in &self.blocks {
            d[..self.n].copy_from_slice(&blk.wires[..self.n]);
            apply_ops_256(&mut d, ops, self.sym);
            let bad = check_bad_256(&d, self.n, 0, 0, blk.valid_mask);
            if let Some(lane) = bad.first_set_lane() {
                let mut pat = 0u64;
                for (k, dk) in d[..self.n].iter().enumerate() {
                    if dk.get_lane(lane) != 0 {
                        pat |= 1u64 << k;
                    }
                }
                return Some(pat);
            }
        }
        None
    }

    fn strip_dead_ops(&mut self, ops: &mut Vec<Op>) {
        self.sync_b0_checkpoints(ops, 0);
        let mut idx = ops.len();
        while idx > 0 {
            idx -= 1;
            let saved = ops.remove(idx);
            if !self.is_valid_from(ops, idx) {
                ops.insert(idx, saved);
            }
        }
        self.sync_b0_checkpoints(ops, 0);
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

struct MutScratch {
    op_ly: Vec<u8>,
    crit: Vec<usize>,
}

#[inline]
fn pick_op(
    prefix_wl: &[u8; 64],
    ops: &[Op],
    depth_bias: bool,
    crit_pct: usize,
    rng: &mut Rng,
    scratch: &mut MutScratch,
) -> usize {
    if depth_bias && rng.usize(100) < crit_pct {
        critical_op_indices_into(prefix_wl, ops, &mut scratch.op_ly, &mut scratch.crit);
        if !scratch.crit.is_empty() {
            return scratch.crit[rng.usize(scratch.crit.len())];
        }
    }
    rng.usize(ops.len())
}

#[allow(clippy::too_many_arguments)]
fn mutate_sort(
    n: usize,
    sym: bool,
    alphabet: &[Op],
    prefix_wl: &[u8; 64],
    ops: &mut Vec<Op>,
    depth_bias: bool,
    del_pct: usize,
    rng: &mut Rng,
    scratch: &mut MutScratch,
) -> Option<usize> {
    let len = ops.len();
    if len == 0 {
        return None;
    }
    let r = rng.usize(100);
    if r < del_pct {
        let a = rng.usize(len);
        ops.remove(a);
        Some(a)
    } else if r < del_pct + 18 && len >= 2 {
        let (mut a, mut b) = (
            pick_op(prefix_wl, ops, depth_bias, 65, rng, scratch),
            rng.usize(len),
        );
        if a == b {
            return None;
        }
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if ops[a] == ops[b] {
            return None;
        }
        let (ma, mb) = (ops[a].wire_mask_u64(), ops[b].wire_mask_u64());
        let dep = (ma & mb) != 0 || ((a + 1)..b).any(|k| (ops[k].wire_mask_u64() & (ma | mb)) != 0);
        if !dep {
            return None;
        }
        ops.swap(a, b);
        Some(a)
    } else if r < 54 && len >= 2 {
        let a = pick_op(prefix_wl, ops, depth_bias, 70, rng, scratch);
        let ma = ops[a].wire_mask_u64();
        for b in (a + 1)..len {
            if (ops[b].wire_mask_u64() & ma) != 0 {
                if ops[a] != ops[b] {
                    ops.swap(a, b);
                    return Some(a);
                }
                return None;
            }
        }
        None
    } else if r < 70 {
        let a = pick_op(prefix_wl, ops, depth_bias, 60, rng, scratch);
        let p = ops[a];
        let nw = rng.usize(n);
        let (ni, nj) = if (rng.next() & 1) == 0 {
            (nw, p.a.j as usize)
        } else {
            (p.a.i as usize, nw)
        };
        if ni == nj {
            return None;
        }
        let q = if sym {
            Op::sym_even(ni, nj, n)
        } else {
            Op::single(ni, nj)
        };
        if q == p {
            return None;
        }
        ops[a] = q;
        Some(a)
    } else if r < 82 && len >= 2 {
        let (a, b) = (rng.usize(len), rng.usize(len));
        if a == b {
            return None;
        }
        let (i1, j1) = (ops[a].a.i as usize, ops[a].a.j as usize);
        let (i2, j2) = (ops[b].a.i as usize, ops[b].a.j as usize);
        if i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2 {
            return None;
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
        Some(a.min(b))
    } else if r < 88 && !sym && len >= 4 {
        // SorterHunter-style suffix wire-conjugation: swap wire labels (u, v) in a random suffix
        let pos = rng.usize(len);
        let u = rng.usize(n) as u8;
        let v = rng.usize(n) as u8;
        if u == v {
            return None;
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
        changed.then_some(pos)
    } else if r < 94 {
        let a = rng.usize(len);
        let q = alphabet[rng.usize(alphabet.len())];
        if q == ops[a] {
            return None;
        }
        ops[a] = q;
        Some(a)
    } else if len >= 2 {
        let (a, b) = (
            pick_op(prefix_wl, ops, depth_bias, 100, rng, scratch),
            rng.usize(len),
        );
        if a == b {
            return None;
        }
        let op = ops.remove(a);
        ops.insert(b, op);
        Some(a.min(b))
    } else {
        None
    }
}

/// Ruin `k` random ops and greedily patch failing cache vectors (then strip dead ops).
fn ruin_and_repair(
    alphabet: &[Op],
    oracle: &mut CegisOracle256,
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
                let mut oracle = CegisOracle256::new(n, sym, &init_vec);

                let mut verified_ops = seed_ops.as_ref().clone();
                let mut cur_ops = verified_ops.clone();
                oracle.sync_b0_checkpoints(&cur_ops, 0);
                let mut unverified_steps = 0usize;
                let allow_2mut_pct = match tid % 4 {
                    0 => 45,
                    1 => 30,
                    2 => 15,
                    _ => 5,
                };

                let sync_global = |oracle: &mut CegisOracle256, seen_g: &mut usize| {
                    let g = global_cex.lock().unwrap();
                    if g.len() > *seen_g {
                        for &p in &g[*seen_g..] {
                            oracle.insert_pattern(p, true);
                        }
                        *seen_g = g.len();
                    }
                };

                let push_cex = |oracle: &mut CegisOracle256,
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
                let mut scratch = MutScratch {
                    op_ly: Vec::with_capacity(cur_ops.len() + 16),
                    crit: Vec::with_capacity(cur_ops.len() + 16),
                };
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
                            oracle.sync_b0_checkpoints(&cur_ops, 0);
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
                                oracle.sync_b0_checkpoints(&cur_ops, 0);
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

                    let mut first_mut = usize::MAX;
                    for _ in 0..nmut {
                        if let Some(mpos) = mutate_sort(
                            n,
                            sym,
                            &alphabet,
                            &pdepth.wl,
                            &mut cand,
                            depth_bias || over_d,
                            del_pct,
                            &mut rng,
                            &mut scratch,
                        ) {
                            first_mut = first_mut.min(mpos);
                        }
                    }
                    if first_mut == usize::MAX || cand.is_empty() {
                        continue;
                    }

                    local_evals += 1;
                    steps_since_esc += 1;

                    if oracle.is_valid_from(&cand, first_mut) {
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
                                            match verify_cadical_sort_cex(n, &pfull, 4000) {
                                                Some(Ok(())) => {
                                                    tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                    cand = pruned;
                                                }
                                                Some(Err(cex_in)) => {
                                                    push_cex(
                                                        &mut oracle,
                                                        &mut seen_global,
                                                        &pfull,
                                                        cex_in,
                                                        &mut rng,
                                                    );
                                                }
                                                None => {}
                                            }
                                        }
                                    }
                                    verified_ops = cand.clone();
                                    cur_ops = verified_ops.clone();
                                    oracle.sync_b0_checkpoints(&cur_ops, 0);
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
                                    oracle.sync_b0_checkpoints(&cur_ops, 0);
                                }
                                None => {
                                    // SAT timeout: stay conservative on verified anchor
                                    if unverified_steps > 0 {
                                        cur_ops = verified_ops.clone();
                                        unverified_steps = 0;
                                        oracle.sync_b0_checkpoints(&cur_ops, 0);
                                    }
                                }
                            }
                        } else {
                            cur_ops.clear();
                            cur_ops.extend_from_slice(&cand);
                            oracle.sync_b0_checkpoints(&cur_ops, first_mut);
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
                                } else {
                                    oracle.sync_b0_checkpoints(&cur_ops, pos);
                                }
                            } else if roll < 95 {
                                // Append a random op at the very end (100%-valid on any valid sorter!)
                                let op = alphabet[rng.usize(alphabet.len())];
                                let pos = cur_ops.len();
                                cur_ops.push(op);
                                if max_depth < 999
                                    && pdepth.ops_depth(&cur_ops) > max_depth + bridge
                                {
                                    cur_ops.pop();
                                } else {
                                    oracle.sync_b0_checkpoints(&cur_ops, pos);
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
                                oracle.sync_b0_checkpoints(&cur_ops, 0);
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
