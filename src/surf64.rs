//! `u64` Valid-Manifold Surfing Engine (`N <= 64`, Sort & Median):
//! Strictly stays on the `F = 0` valid network manifold (`L <-> L+k`), combining:
//! - Two-tier dynamic killer witness front (64-vector L1-hot ladder + bulk promotion)
//! - Valid-manifold mutations + 2-op neutral bridges + critical-path Depth-Snap
//! - Drain-to-Best delete pressure + `+1` Depth Bridge with Bridge-Floor Guard
//! - Automatic exact dead-gate stripping + shared multi-thread Pareto pool.

use crate::network::{
    count_ops_ce, critical_op_indices, flatten_ops, save_json, Mode, Op, PrefixDepth, Rng, CE,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Clone)]
struct Block64 {
    wires: [u64; 64],
    valid_mask: u64,
    kind: u8, // 0 = Sort, 1 = Med lo, 2 = Med hi
}

/// Adaptive two-tier exact validity oracle for `N <= 64`.
/// Block 0 holds the 64 hottest failing vectors (promoted via ladder tournament)
/// so invalid mutations abort quickly without scanning bulk blocks.
#[derive(Clone)]
pub struct ValidOracle64 {
    n: usize,
    param: usize, // k for TopK(k), t for Trimmed(t)
    blocks: Vec<Block64>,
}

impl ValidOracle64 {
    pub fn new(n: usize, mode: Mode, s1: &[u64], s2: &[u64], seed: u64) -> Self {
        let mut rng = Rng(seed ^ 0x2545f4914f6cdd1d);
        let (k0, k1, param) = match mode {
            Mode::Sort => (0u8, 0u8, 0usize),
            Mode::Median => (1u8, 2u8, 0usize),
            Mode::TopK(k) => (3u8, 3u8, k),
            Mode::Trimmed(t) => (3u8, 4u8, t),
        };
        let mut blocks = Vec::new();
        let mut pack = |src: &[u64], kind: u8| {
            let mut v = src.to_vec();
            for i in (1..v.len()).rev() {
                let j = rng.usize(i + 1);
                v.swap(i, j);
            }
            for ch in v.chunks(64) {
                let mut wires = [0u64; 64];
                for (lane, &x) in ch.iter().enumerate() {
                    let bit = 1u64 << lane;
                    let mut m = x;
                    while m != 0 {
                        wires[m.trailing_zeros() as usize] |= bit;
                        m &= m - 1;
                    }
                }
                let valid_mask = if ch.len() == 64 {
                    !0u64
                } else {
                    (1u64 << ch.len()) - 1
                };
                blocks.push(Block64 {
                    wires,
                    valid_mask,
                    kind,
                });
            }
        };
        pack(s1, k0);
        if !s2.is_empty() {
            pack(s2, k1);
        }
        Self { n, param, blocks }
    }

    #[inline(always)]
    fn eval_block_state(&self, blk: &Block64, ops: &[Op]) -> ([u64; 64], u64) {
        let mut d = blk.wires;
        let n = self.n;
        let param = self.param;
        unsafe {
            for &op in ops {
                let (ai, aj) = (op.a.i as usize, op.a.j as usize);
                let (a, b) = (*d.get_unchecked(ai), *d.get_unchecked(aj));
                *d.get_unchecked_mut(ai) = a & b;
                *d.get_unchecked_mut(aj) = a | b;
                if op.a != op.b {
                    let (bi, bj) = (op.b.i as usize, op.b.j as usize);
                    let (c, e) = (*d.get_unchecked(bi), *d.get_unchecked(bj));
                    *d.get_unchecked_mut(bi) = c & e;
                    *d.get_unchecked_mut(bj) = c | e;
                }
            }
            let bad = match blk.kind {
                0 => {
                    let mut acc = 0u64;
                    for k in 0..(n - 1) {
                        acc |= *d.get_unchecked(k) & !*d.get_unchecked(k + 1);
                    }
                    acc
                }
                1 => {
                    let m = n >> 1;
                    if (n & 1) == 1 {
                        *d.get_unchecked(m)
                    } else {
                        *d.get_unchecked(m - 1) | *d.get_unchecked(m)
                    }
                }
                2 => {
                    let m = n >> 1;
                    if (n & 1) == 1 {
                        !*d.get_unchecked(m)
                    } else {
                        !(*d.get_unchecked(m - 1) & *d.get_unchecked(m))
                    }
                }
                3 => {
                    // TopK(param) / Trimmed top-param: every wire in (n - param)..n must be 1
                    let mut acc = 0u64;
                    for w in (n - param)..n {
                        acc |= !*d.get_unchecked(w);
                    }
                    acc
                }
                _ => {
                    // Trimmed bottom-param: every wire in 0..param must be 0
                    let mut acc = 0u64;
                    for w in 0..param {
                        acc |= *d.get_unchecked(w);
                    }
                    acc
                }
            };
            (d, bad & blk.valid_mask)
        }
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
        } else if blk_idx == 1
            && self.blocks[1].kind == self.blocks[0].kind
            && self.blocks[0].valid_mask == !0u64
        {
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
    pub fn is_valid(&mut self, ops: &[Op]) -> bool {
        for bi in 0..self.blocks.len() {
            let (_, bad) = self.eval_block_state(&self.blocks[bi], ops);
            if bad != 0 {
                self.bump(bi, bad.trailing_zeros() as usize);
                return false;
            }
        }
        true
    }

    fn first_failing_output(&self, ops: &[Op]) -> Option<u64> {
        for blk in &self.blocks {
            let (d, bad) = self.eval_block_state(blk, ops);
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

    pub fn strip_dead_ops(&mut self, ops: &mut Vec<Op>) {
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

fn build_valid_init_ops(
    n: usize,
    oracle: &ValidOracle64,
    alphabet: &[Op],
    rng: &mut Rng,
) -> Vec<Op> {
    let mut ops = Vec::new();
    while let Some(pat) = oracle.first_failing_output(&ops) {
        let mut chosen = alphabet[rng.usize(alphabet.len())];
        for _ in 0..64 {
            let cand = alphabet[rng.usize(alphabet.len())];
            let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
            let b_fix =
                cand.a != cand.b && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
            if a_fix || b_fix {
                chosen = cand;
                break;
            }
        }
        ops.push(chosen);
        if ops.len() > n * n {
            break;
        }
    }
    let mut o2 = oracle.clone();
    o2.strip_dead_ops(&mut ops);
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

struct MutCtx<'a> {
    n: usize,
    sym: bool,
    alphabet: &'a [Op],
    prefix: &'a [CE],
}

fn mutate_valid(
    ctx: &MutCtx<'_>,
    ops: &mut Vec<Op>,
    depth_bias: bool,
    force_delete_pct: usize,
    rng: &mut Rng,
) -> bool {
    let (n, sym, alphabet, prefix) = (ctx.n, ctx.sym, ctx.alphabet, ctx.prefix);
    let len = ops.len();
    if len == 0 {
        return false;
    }

    let r = rng.usize(100);
    if r < force_delete_pct {
        ops.remove(rng.usize(len));
        true
    } else if r < force_delete_pct + 18 && len >= 2 {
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
    } else if r < 56 && len >= 2 {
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
    } else if r < 72 {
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
    } else if r < 85 && len >= 2 {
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
    } else if r < 95 {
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

pub struct Surf64Config {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub prefix: Vec<CE>,
    pub states_primary: Vec<u64>,
    pub states_secondary: Vec<u64>,
    pub seed_ops: Vec<Vec<Op>>,
    pub max_depth: usize,
    pub depth_bias: bool,
    pub escape_rate: u64,
    pub out_dir: PathBuf,
    pub tag: String,
    pub base_seed: u64,
}

type ParetoFront = Vec<(usize, usize, Vec<Op>)>;

/// Run multi-threaded `u64` Valid-Manifold Surfing (strictly `F = 0`, `N <= 64`).
pub fn run_surf64(cfg: Surf64Config) -> Vec<(usize, usize, Vec<CE>)> {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = Arc::new(all_ops_64(cfg.n, cfg.sym));
    let prefix = Arc::new(cfg.prefix);
    let s1 = Arc::new(cfg.states_primary);
    let s2 = Arc::new(cfg.states_secondary);
    let seeds = Arc::new(cfg.seed_ops);

    let pareto_atomic: Arc<Vec<AtomicUsize>> =
        Arc::new((0..64).map(|_| AtomicUsize::new(usize::MAX)).collect());
    let pareto_lock: Arc<Mutex<ParetoFront>> = Arc::new(Mutex::new(Vec::new()));
    let tot_evals = Arc::new(AtomicU64::new(0));
    let tot_accepts = Arc::new(AtomicU64::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let t0 = Instant::now();

    println!(
        "surf64: {:?} N={} sym={} |O|={}+{} pref={} maxD={} threads={} time={:.1}s",
        cfg.mode,
        cfg.n,
        cfg.sym,
        s1.len(),
        s2.len(),
        prefix.len(),
        cfg.max_depth,
        cfg.threads,
        cfg.seconds
    );

    let mut handles = Vec::with_capacity(cfg.threads);
    for tid in 0..cfg.threads {
        let (alphabet, prefix, s1, s2, seeds) = (
            Arc::clone(&alphabet),
            Arc::clone(&prefix),
            Arc::clone(&s1),
            Arc::clone(&s2),
            Arc::clone(&seeds),
        );
        let (pareto_atomic, pareto_lock, tot_evals, tot_accepts, stop) = (
            Arc::clone(&pareto_atomic),
            Arc::clone(&pareto_lock),
            Arc::clone(&tot_evals),
            Arc::clone(&tot_accepts),
            Arc::clone(&stop),
        );
        let (n, mode, sym, max_depth, depth_bias, out_dir, tag, base_seed) = (
            cfg.n,
            cfg.mode,
            cfg.sym,
            cfg.max_depth,
            cfg.depth_bias,
            cfg.out_dir.clone(),
            cfg.tag.clone(),
            cfg.base_seed,
        );
        let escape_rate =
            (cfg.escape_rate.max(64) * [1, 2, 4, 8, 1, 3, 6, 12][tid % 8] / 2).max(64);
        let allow_2mut_pct = [15, 25, 35, 20, 10, 30, 40, 25][tid % 8];
        let deadline = t0 + Duration::from_secs_f64(cfg.seconds);

        handles.push(thread::spawn(move || {
            let mut rng =
                Rng(base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
            let mut oracle = ValidOracle64::new(n, mode, &s1, &s2, rng.next());

            let mut cur_ops = if !seeds.is_empty() {
                let mut v = seeds[tid % seeds.len()].clone();
                if oracle.is_valid(&v) {
                    oracle.strip_dead_ops(&mut v);
                    v
                } else {
                    build_valid_init_ops(n, &oracle, &alphabet, &mut rng)
                }
            } else {
                build_valid_init_ops(n, &oracle, &alphabet, &mut rng)
            };

            let record_pareto = |ops: &[Op]| {
                let (l, d) = (count_ops_ce(prefix.len(), ops), pdepth.ops_depth(ops));
                if d >= 64 || (0..=d).any(|dd| pareto_atomic[dd].load(Ordering::Relaxed) <= l) {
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
                let fname = format!("{}_SURF_N{}_L{}_D{}.json", tag, n, l, d);
                save_json(out_dir.join(&fname), n, &flatten_ops(&prefix, ops));
                let front: Vec<String> = guard
                    .iter()
                    .map(|&(pl, pd, _)| format!("({},{})", pl, pd))
                    .collect();
                println!(
                    "  [@{:6.2}s T{:02}] NEW PARETO ({:3},{:2}) | front: [{}] -> {}",
                    t0.elapsed().as_secs_f64(),
                    tid,
                    l,
                    d,
                    front.join(" "),
                    fname
                );
            };

            if oracle.is_valid(&cur_ops) {
                record_pareto(&cur_ops);
            }

            let mut cand = Vec::with_capacity(cur_ops.len() + 16);
            let (mut local_evals, mut local_iters, mut local_accepts, mut steps_since_esc) =
                (0u64, 0u64, 0u64, 0u64);
            let mut best_l_seen = count_ops_ce(prefix.len(), &cur_ops);

            while !stop.load(Ordering::Relaxed) {
                if (local_iters & 4095) == 0 {
                    if Instant::now() >= deadline {
                        break;
                    }
                    if local_evals > 0 {
                        tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                        local_evals = 0;
                    }
                    tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
                    local_accepts = 0;
                    if count_ops_ce(prefix.len(), &cur_ops) > best_l_seen + 6 && rng.usize(100) < 25
                    {
                        let guard = pareto_lock.lock().unwrap();
                        if !guard.is_empty() {
                            let pick = &guard[rng.usize(guard.len())];
                            cur_ops = pick.2.clone();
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
                    2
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

                let mctx = MutCtx {
                    n,
                    sym,
                    alphabet: &alphabet,
                    prefix: &prefix,
                };
                let mut ok_mut = false;
                for _ in 0..nmut {
                    ok_mut |=
                        mutate_valid(&mctx, &mut cand, depth_bias || over_d, del_pct, &mut rng);
                }
                if !ok_mut || cand.is_empty() {
                    continue;
                }

                // +1 depth bridge with Bridge-Floor Guard at (best_at_d - 1)
                if max_depth < 999 {
                    let cd = pdepth.ops_depth(&cand);
                    if cd > max_depth + 1 {
                        continue;
                    }
                    if cd > max_depth && count_ops_ce(prefix.len(), &cand) + 1 < best_at_d {
                        continue;
                    }
                }

                local_evals += 1;
                steps_since_esc += 1;

                if oracle.is_valid(&cand) {
                    local_accepts += 1;
                    let (nl, ol) = (
                        count_ops_ce(prefix.len(), &cand),
                        count_ops_ce(prefix.len(), &cur_ops),
                    );
                    cur_ops.clear();
                    cur_ops.extend_from_slice(&cand);
                    let cur_d_after = if max_depth < 999 {
                        pdepth.ops_depth(&cur_ops)
                    } else {
                        0
                    };
                    if (nl < ol || (local_accepts & 127) == 0) && cur_d_after <= max_depth {
                        oracle.strip_dead_ops(&mut cur_ops);
                    }
                    let final_l = count_ops_ce(prefix.len(), &cur_ops);
                    let final_d = if max_depth < 999 {
                        pdepth.ops_depth(&cur_ops)
                    } else {
                        0
                    };
                    if final_d <= max_depth && final_l < best_l_seen {
                        best_l_seen = final_l;
                    }
                    record_pareto(&cur_ops);
                }

                if steps_since_esc >= escape_rate {
                    steps_since_esc = 0;
                    if !cur_ops.is_empty() {
                        if count_ops_ce(prefix.len(), &cur_ops) <= best_l_seen + 2 {
                            let crit = critical_op_indices(&prefix, &cur_ops);
                            let mut pos = rng.usize(cur_ops.len());
                            for _ in 0..8 {
                                let p = rng.usize(cur_ops.len());
                                if !crit.contains(&p) {
                                    pos = p;
                                    break;
                                }
                            }
                            let dup = cur_ops[pos];
                            if max_depth >= 999 || {
                                let mut tmp = cur_ops.clone();
                                tmp.insert(pos, dup);
                                pdepth.ops_depth(&tmp) <= max_depth + 1
                            } {
                                cur_ops.insert(pos, dup);
                            }
                        } else if rng.usize(100) < 35 {
                            let guard = pareto_lock.lock().unwrap();
                            if !guard.is_empty() {
                                cur_ops = guard[rng.usize(guard.len())].2.clone();
                            }
                        }
                    }
                }
            }
            tot_evals.fetch_add(local_evals & 4095, Ordering::Relaxed);
            tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
        }));
    }

    for h in handles {
        h.join().unwrap();
    }
    let dt = t0.elapsed().as_secs_f64().max(1e-6);
    let (ev, ac) = (
        tot_evals.load(Ordering::Relaxed),
        tot_accepts.load(Ordering::Relaxed),
    );
    let guard = pareto_lock.lock().unwrap();
    let front: Vec<String> = guard
        .iter()
        .map(|&(l, d, _)| format!("({},{})", l, d))
        .collect();
    println!(
        "=== SURF64 DONE ({:.2}s): {:.2}M evals ({:.2}M/s, {} valid accepts) | Pareto: [{}] ===",
        dt,
        ev as f64 / 1e6,
        ev as f64 / dt / 1e6,
        ac,
        front.join(" ")
    );
    guard
        .iter()
        .map(|(l, d, ops)| (*l, *d, flatten_ops(&prefix, ops)))
        .collect()
}
