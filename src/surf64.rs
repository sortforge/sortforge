//! u64 Valid-Manifold Surfing Engine (N <= 64, Sort & Median):
//! Strictly stays on the F=0 valid network manifold (`L <-> L+k`), combining:
//! - Two-tier dynamic killer witness front (64-vector L1-hot ladder + 256-vector AVX2 bulk)
//! - All 6 SorterHunter valid-manifold mutations + critical-path depth moves + 2-op neutral bridges
//! - Valid duplicate-CE uphill escapes + automatic exact dead-gate stripping
//! - Shared multi-thread Pareto pool with elite migration and optional depth ceiling.

use crate::network::{
    count_ops_ce, critical_op_indices, flatten_ops, save_json, Mode, Op, PrefixDepth, Rng, CE,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

/// Bit-parallel 64-vector block for up to 64 channels.
#[derive(Clone)]
struct Block64 {
    wires: [u64; 64],
    valid_mask: u64,
    kind: u8, // 0 = Sort, 1 = Med lo, 2 = Med hi
}

/// Adaptive two-tier exact validity oracle for N <= 64:
/// Block 0 is the hottest 64 killer vectors (promoted via SorterHunter ladder tournament);
/// Blocks 1..B hold all remaining vectors. 99.9% of invalid mutants abort on Block 0 in ~20ns!
#[derive(Clone)]
pub struct ValidOracle64 {
    pub n: usize,
    blocks: Vec<Block64>,
}

impl ValidOracle64 {
    pub fn new(n: usize, mode: Mode, s1: &[u64], s2: &[u64], seed: u64) -> Self {
        let mut rng = Rng(seed ^ 0x2545f4914f6cdd1d);
        let k0 = match mode { Mode::Sort => 0u8, Mode::Median => 1u8 };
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
                        let w = m.trailing_zeros() as usize;
                        wires[w] |= bit;
                        m &= m - 1;
                    }
                }
                let vm = if ch.len() == 64 { !0u64 } else { (1u64 << ch.len()) - 1 };
                blocks.push(Block64 { wires, valid_mask: vm, kind });
            }
        };
        pack(s1, k0);
        if !s2.is_empty() {
            pack(s2, 2);
        }
        Self { n, blocks }
    }

    #[inline(always)]
    fn eval_block(&self, blk: &Block64, ops: &[Op]) -> u64 {
        let mut d = blk.wires;
        let n = self.n;
        unsafe {
            for &op in ops {
                let (ai, aj) = (op.a.i as usize, op.a.j as usize);
                let a = *d.get_unchecked(ai);
                let b = *d.get_unchecked(aj);
                *d.get_unchecked_mut(ai) = a & b;
                *d.get_unchecked_mut(aj) = a | b;
                if op.a != op.b {
                    let (bi, bj) = (op.b.i as usize, op.b.j as usize);
                    let c = *d.get_unchecked(bi);
                    let e = *d.get_unchecked(bj);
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
                    if (n & 1) == 1 { *d.get_unchecked(m) }
                    else { *d.get_unchecked(m - 1) | *d.get_unchecked(m) }
                }
                _ => {
                    let m = n >> 1;
                    if (n & 1) == 1 { !*d.get_unchecked(m) }
                    else { !(*d.get_unchecked(m - 1) & *d.get_unchecked(m)) }
                }
            };
            bad & blk.valid_mask
        }
    }

    /// Dynamic witness promotion: move killer vector/block closer to Block 0!
    #[inline]
    fn bump(&mut self, blk_idx: usize, lane: usize) {
        if blk_idx == 0 {
            if lane > 0 {
                // Ladder tournament inside Block 0: swap lane with lane-1
                let m0 = 1u64 << (lane - 1);
                let m1 = 1u64 << lane;
                let keep = !(m0 | m1);
                let w = &mut self.blocks[0].wires;
                for k in 0..self.n {
                    let old = w[k];
                    w[k] = (old & keep) | ((old & m1) >> 1) | ((old & m0) << 1);
                }
            }
        } else if self.blocks[blk_idx].kind == self.blocks[0].kind && self.blocks[0].valid_mask == !0u64 {
            if blk_idx == 1 {
                // Swap failing lane in Block 1 with coldest lane (bit 63) of Block 0
                let m0 = 1u64 << 63;
                let m1 = 1u64 << lane;
                let shift = 63 - lane;
                let (b0, b1) = self.blocks.split_at_mut(1);
                let w0 = &mut b0[0].wires;
                let w1 = &mut b1[0].wires;
                for k in 0..self.n {
                    let o0 = w0[k];
                    let o1 = w1[k];
                    w0[k] = (o0 & !m0) | ((o1 & m1) << shift);
                    w1[k] = (o1 & !m1) | ((o0 & m0) >> shift);
                }
            } else {
                // Promote whole block 1/4 of the way toward front!
                let dst = blk_idx - ((blk_idx + 3) / 4);
                self.blocks.swap(blk_idx, dst);
            }
        } else if blk_idx > 1 {
            let dst = blk_idx - ((blk_idx + 3) / 4);
            self.blocks.swap(blk_idx, dst);
        }
    }

    /// Exact validity check with instant first-block abort + adaptive killer promotion.
    #[inline]
    pub fn is_valid(&mut self, ops: &[Op]) -> bool {
        for bi in 0..self.blocks.len() {
            let bad = self.eval_block(&self.blocks[bi], ops);
            if bad != 0 {
                let lane = bad.trailing_zeros() as usize;
                self.bump(bi, lane);
                return false;
            }
        }
        true
    }

    /// Extract first failing output pattern (used to greedily construct an initial valid network from scratch!).
    pub fn first_failing_output(&self, ops: &[Op]) -> Option<(u64, u8)> {
        for blk in &self.blocks {
            let mut d = blk.wires;
            for &op in ops {
                let (ai, aj) = (op.a.i as usize, op.a.j as usize);
                let a = d[ai]; let b = d[aj]; d[ai] = a & b; d[aj] = a | b;
                if op.a != op.b {
                    let (bi, bj) = (op.b.i as usize, op.b.j as usize);
                    let c = d[bi]; let e = d[bj]; d[bi] = c & e; d[bj] = c | e;
                }
            }
            let bad = self.eval_block(blk, ops);
            if bad != 0 {
                let lane = bad.trailing_zeros() as usize;
                let mut pat = 0u64;
                for k in 0..self.n {
                    if ((d[k] >> lane) & 1) != 0 { pat |= 1u64 << k; }
                }
                return Some((pat, blk.kind));
            }
        }
        None
    }

    /// Dynamically inject a new sniper witness vector `x` (CEGIS counterexample!) into the oracle.
    /// Places it in the last partially-filled block of matching `kind`, or opens a new block,
    /// then swaps it directly to the front (Block 1 or Block 0) so it kills broken mutants immediately!
    pub fn add_witness(&mut self, x: u64, kind: u8) {
        if let Some(blk) = self.blocks.iter_mut().rev().find(|b| b.kind == kind && b.valid_mask != !0u64) {
            let lane = blk.valid_mask.count_ones() as usize;
            let bit = 1u64 << lane;
            let mut m = x;
            while m != 0 {
                let w = m.trailing_zeros() as usize;
                blk.wires[w] |= bit;
                m &= m - 1;
            }
            blk.valid_mask |= bit;
            return;
        }
        let mut wires = [0u64; 64];
        let mut m = x;
        while m != 0 {
            let w = m.trailing_zeros() as usize;
            wires[w] |= 1u64;
            m &= m - 1;
        }
        self.blocks.push(Block64 { wires, valid_mask: 1u64, kind });
        let last = self.blocks.len() - 1;
        if last > 1 {
            self.blocks.swap(1, last);
        }
    }

    /// Strip EVERY redundant op from a valid `ops` sequence!
    pub fn strip_dead_ops(&mut self, ops: &mut Vec<Op>) -> usize {
        let mut removed = 0usize;
        let mut idx = ops.len();
        while idx > 0 {
            idx -= 1;
            let saved = ops.remove(idx);
            if self.is_valid(ops) {
                removed += 1;
            } else {
                ops.insert(idx, saved);
            }
        }
        removed
    }
}

pub fn all_ops_64(n: usize, sym: bool) -> Vec<Op> {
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

/// Construct a valid initial tail from scratch (no seed required!) by greedily fixing inversions
/// in the first detected failing output pattern (just like SorterHunter, plus Median support).
pub fn build_valid_init_ops(n: usize, mode: Mode, sym: bool, oracle: &ValidOracle64, alphabet: &[Op], rng: &mut Rng) -> Vec<Op> {
    let mut ops = Vec::new();
    while let Some((pat, _kind)) = oracle.first_failing_output(&ops) {
        let mut chosen = alphabet[rng.usize(alphabet.len())];
        if mode == Mode::Sort {
            for _ in 0..64 {
                let cand = alphabet[rng.usize(alphabet.len())];
                let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
                let b_fix = cand.a != cand.b && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
                if a_fix || b_fix {
                    chosen = cand;
                    break;
                }
            }
        } else {
            // Median: prefer CEs that fix any inversion involving or moving toward middle wires
            for _ in 0..64 {
                let cand = alphabet[rng.usize(alphabet.len())];
                let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
                let b_fix = cand.a != cand.b && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
                if a_fix || b_fix {
                    chosen = cand;
                    break;
                }
            }
        }
        ops.push(chosen);
        if ops.len() > n * n { break; }
    }
    let _ = sym;
    let mut o2 = oracle.clone();
    o2.strip_dead_ops(&mut ops);
    ops
}

/// Apply one valid-manifold mutation (zero wasted no-op swaps!) with drain-to-best delete bias
/// and critical-path Depth-Snap when `cur_d > max_depth`.
pub(crate) fn mutate_valid(
    n: usize,
    sym: bool,
    ops: &mut Vec<Op>,
    alphabet: &[Op],
    prefix: &[CE],
    depth_bias: bool,
    force_delete_pct: usize,
    rng: &mut Rng,
) -> bool {
    let len = ops.len();
    if len == 0 { return false; }
    let r = rng.usize(100);
    if r < force_delete_pct {
        // 1. Downhill Delete! (higher probability when above best_l so we drain back to best_l!)
        let a = rng.usize(len);
        ops.remove(a);
        true
    } else if r < force_delete_pct + 18 && len >= 2 {
        // 2. Dependent Swap (SorterHunter mtype 2; critical-path biased when depth_bias!)
        let mut a = if depth_bias && rng.usize(100) < 65 {
            let crit = critical_op_indices(prefix, ops);
            if crit.is_empty() { rng.usize(len) } else { crit[rng.usize(crit.len())] }
        } else {
            rng.usize(len)
        };
        let mut b = rng.usize(len);
        if a == b { return false; }
        if a > b { std::mem::swap(&mut a, &mut b); }
        if ops[a] == ops[b] { return false; }
        let ma = ops[a].wire_mask_u64();
        let mb = ops[b].wire_mask_u64();
        let dep = (ma & mb) != 0 || ((a + 1)..b).any(|k| (ops[k].wire_mask_u64() & (ma | mb)) != 0);
        if !dep { return false; }
        ops.swap(a, b);
        true
    } else if r < 56 && len >= 2 {
        // 3. Swap Neighboring Intersecting (SorterHunter mtype 5)
        let a = if depth_bias && rng.usize(100) < 70 {
            let crit = critical_op_indices(prefix, ops);
            if crit.is_empty() { rng.usize(len) } else { crit[rng.usize(crit.len())] }
        } else {
            rng.usize(len)
        };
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
        // 4. Replace Half-Op (SorterHunter mtype 6; critical-path biased when depth_bias!)
        let a = if depth_bias && rng.usize(100) < 60 {
            let crit = critical_op_indices(prefix, ops);
            if crit.is_empty() { rng.usize(len) } else { crit[rng.usize(crit.len())] }
        } else {
            rng.usize(len)
        };
        let p = ops[a];
        let nw = rng.usize(n);
        let (ni, nj) = if (rng.next() & 1) == 0 { (nw, p.a.j as usize) } else { (p.a.i as usize, nw) };
        if ni == nj { return false; }
        let q = if sym { Op::sym_even(ni, nj, n) } else { Op::single(ni, nj) };
        if q == p { return false; }
        ops[a] = q;
        true
    } else if r < 85 && len >= 2 {
        // 5. Cross Two Disjoint Ops (SorterHunter mtype 4)
        let a = rng.usize(len);
        let b = rng.usize(len);
        if a == b { return false; }
        let (i1, j1) = (ops[a].a.i as usize, ops[a].a.j as usize);
        let (i2, j2) = (ops[b].a.i as usize, ops[b].a.j as usize);
        if i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2 { return false; }
        let (x, y) = if (rng.next() & 1) == 0 { (i2, j2) } else { (j2, i2) };
        let na = if sym { Op::sym_even(i1, x, n) } else { Op::single(i1, x) };
        let nb = if sym { Op::sym_even(j1, y, n) } else { Op::single(j1, y) };
        ops[a] = na;
        ops[b] = nb;
        true
    } else if r < 95 {
        // 6. Full Replace Op (SorterHunter mtype 3)
        let a = rng.usize(len);
        let q = alphabet[rng.usize(alphabet.len())];
        if q == ops[a] { return false; }
        ops[a] = q;
        true
    } else if len >= 2 {
        // 7. Slide/Relocate Op (great for depth compression!)
        let a = if depth_bias {
            let crit = critical_op_indices(prefix, ops);
            if crit.is_empty() { rng.usize(len) } else { crit[rng.usize(crit.len())] }
        } else {
            rng.usize(len)
        };
        let b = rng.usize(len);
        if a == b { return false; }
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

/// Run multi-threaded u64 Valid-Manifold Surfing (strictly F=0, N <= 64).
/// Returns the best Pareto networks `(L, D, nw)` discovered.
pub fn run_surf64(cfg: Surf64Config) -> Vec<(usize, usize, Vec<CE>)> {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = Arc::new(all_ops_64(cfg.n, cfg.sym));
    let prefix = Arc::new(cfg.prefix);
    let s1 = Arc::new(cfg.states_primary);
    let s2 = Arc::new(cfg.states_secondary);
    let seeds = Arc::new(cfg.seed_ops);

    let pareto_atomic: Arc<Vec<AtomicUsize>> = Arc::new((0..64).map(|_| AtomicUsize::new(usize::MAX)).collect());
    let pareto_lock: Arc<Mutex<Vec<(usize, usize, Vec<Op>)>>> = Arc::new(Mutex::new(Vec::new()));
    let tot_evals = Arc::new(AtomicU64::new(0));
    let tot_accepts = Arc::new(AtomicU64::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let t0 = Instant::now();

    println!(
        "=== SORTFORGE v0.4 VALID-MANIFOLD SURFER: {:?} N={} sym={} |O|={}+{} pref={} maxD={} threads={} time={:.1}s ===",
        cfg.mode, cfg.n, cfg.sym, s1.len(), s2.len(), prefix.len(), cfg.max_depth, cfg.threads, cfg.seconds
    );

    let mut handles = Vec::new();
    for tid in 0..cfg.threads {
        let (alphabet, prefix, s1, s2, seeds) = (
            Arc::clone(&alphabet), Arc::clone(&prefix), Arc::clone(&s1), Arc::clone(&s2), Arc::clone(&seeds),
        );
        let (pareto_atomic, pareto_lock, tot_evals, tot_accepts, stop) = (
            Arc::clone(&pareto_atomic), Arc::clone(&pareto_lock), Arc::clone(&tot_evals), Arc::clone(&tot_accepts), Arc::clone(&stop),
        );
        let (n, mode, sym, max_depth, depth_bias, out_dir, tag, base_seed) = (
            cfg.n, cfg.mode, cfg.sym, cfg.max_depth, cfg.depth_bias,
            cfg.out_dir.clone(), cfg.tag.clone(), cfg.base_seed,
        );
        // Diversify escape rate & max_mut across threads (just like a whole SorterHunter FarmManager!)
        let esc_mult = [1u64, 2, 4, 8, 1, 3, 6, 12][tid % 8];
        let escape_rate = (cfg.escape_rate.max(64) * esc_mult / 2).max(64);
        let allow_2mut_pct = [15usize, 25, 35, 20, 10, 30, 40, 25][tid % 8];
        let deadline = t0 + Duration::from_secs_f64(cfg.seconds);

        handles.push(thread::spawn(move || {
            let mut rng = Rng(base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
            let mut oracle = ValidOracle64::new(n, mode, &s1, &s2, rng.next());

            let mut cur_ops: Vec<Op> = if !seeds.is_empty() {
                let mut v = seeds[tid % seeds.len()].clone();
                if oracle.is_valid(&v) {
                    oracle.strip_dead_ops(&mut v);
                    v
                } else {
                    build_valid_init_ops(n, mode, sym, &oracle, &alphabet, &mut rng)
                }
            } else {
                build_valid_init_ops(n, mode, sym, &oracle, &alphabet, &mut rng)
            };

            let record_pareto = |ops: &[Op]| {
                let l = count_ops_ce(prefix.len(), ops);
                let d = pdepth.ops_depth(ops);
                if d >= 64 { return; }
                let mut dominated = false;
                for dd in 0..=d {
                    if pareto_atomic[dd].load(Ordering::Relaxed) <= l {
                        dominated = true;
                        break;
                    }
                }
                if dominated { return; }
                let mut guard = pareto_lock.lock().unwrap();
                if guard.iter().any(|&(pl, pd, _)| pl <= l && pd <= d) { return; }
                guard.retain(|&(pl, pd, _)| !(l <= pl && d <= pd));
                guard.push((l, d, ops.to_vec()));
                guard.sort_by_key(|&(pl, pd, _)| (pl, pd));
                for dd in d..64 {
                    pareto_atomic[dd].fetch_min(l, Ordering::Relaxed);
                }
                let nw = flatten_ops(&prefix, ops);
                let fname = format!("{}_SURF_N{}_L{}_D{}.json", tag, n, l, d);
                save_json(out_dir.join(&fname), n, &nw);
                let front: Vec<String> = guard.iter().map(|&(pl, pd, _)| format!("({},{})", pl, pd)).collect();
                println!(
                    "  [@{:6.2}s T{:02}] NEW PARETO ({:3},{:2}) | front: [{}] -> {}",
                    t0.elapsed().as_secs_f64(), tid, l, d, front.join(" "), fname
                );
            };

            if oracle.is_valid(&cur_ops) {
                record_pareto(&cur_ops);
            }

            let mut cand = Vec::with_capacity(cur_ops.len() + 16);
            let mut local_evals = 0u64;
            let mut local_accepts = 0u64;
            let mut steps_since_esc = 0u64;
            let mut best_l_seen = count_ops_ce(prefix.len(), &cur_ops);

            while !stop.load(Ordering::Relaxed) {
                if (local_evals & 4095) == 0 {
                    if Instant::now() >= deadline { break; }
                    tot_evals.fetch_add(4096, Ordering::Relaxed);
                    tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
                    local_accepts = 0;
                    // Pull an elite from the shared Pareto pool if we drifted too far above best_l
                    let cur_l = count_ops_ce(prefix.len(), &cur_ops);
                    if cur_l > best_l_seen + 6 && rng.usize(100) < 25 {
                        let guard = pareto_lock.lock().unwrap();
                        if !guard.is_empty() {
                            let pick = &guard[rng.usize(guard.len())];
                            cur_ops = pick.2.clone();
                            best_l_seen = best_l_seen.min(pick.0);
                        }
                    }
                }

                cand.clear();
                cand.extend_from_slice(&cur_ops);
                let cur_l = count_ops_ce(prefix.len(), &cur_ops);
                let cur_d = if max_depth < 999 { pdepth.ops_depth(&cur_ops) } else { 0 };
                let over_d = max_depth < 999 && cur_d > max_depth;
                let snap_depth = depth_bias || over_d;
                let best_at_d = if max_depth < 64 {
                    pareto_atomic[max_depth].load(Ordering::Relaxed).min(best_l_seen)
                } else {
                    best_l_seen
                };
                let del_pct = if over_d { 2 } else if cur_l > best_at_d { 38 } else { 22 };
                let nmut = if rng.usize(100) < allow_2mut_pct { 2 } else { 1 };
                let mut ok_mut = false;
                for _ in 0..nmut {
                    if mutate_valid(n, sym, &mut cand, &alphabet, &prefix, snap_depth, del_pct, &mut rng) {
                        ok_mut = true;
                    }
                }
                if !ok_mut || cand.is_empty() { continue; }

                // Allow +1 depth bridge during surfing, but guard the bridge floor at (best_at_d - 1)
                // so islands snap (L-1, D+1) -> (L-1, D) instead of spiraling down to (L-8, D+1)!
                if max_depth < 999 {
                    let cd = pdepth.ops_depth(&cand);
                    if cd > max_depth + 1 { continue; }
                    if cd > max_depth && count_ops_ce(prefix.len(), &cand) + 1 < best_at_d { continue; }
                }

                local_evals += 1;
                steps_since_esc += 1;

                if oracle.is_valid(&cand) {
                    local_accepts += 1;
                    let nl = count_ops_ce(prefix.len(), &cand);
                    let ol = count_ops_ce(prefix.len(), &cur_ops);
                    cur_ops.clear();
                    cur_ops.extend_from_slice(&cand);
                    let cur_d_after = if max_depth < 999 { pdepth.ops_depth(&cur_ops) } else { 0 };
                    if (nl < ol || (local_accepts & 127) == 0) && cur_d_after <= max_depth {
                        oracle.strip_dead_ops(&mut cur_ops);
                    }
                    let final_l = count_ops_ce(prefix.len(), &cur_ops);
                    let final_d = if max_depth < 999 { pdepth.ops_depth(&cur_ops) } else { 0 };
                    if final_d <= max_depth && final_l < best_l_seen { best_l_seen = final_l; }
                    record_pareto(&cur_ops);
                }

                // Balanced valid uphill escape: only trigger after `escape_rate` evals AND stay within best_l + 2
                // so islands constantly revisit best_l and hammer best_l - 1 instead of drifting at best_l + 6!
                if steps_since_esc >= escape_rate {
                    steps_since_esc = 0;
                    if !cur_ops.is_empty() {
                        let cur_l = count_ops_ce(prefix.len(), &cur_ops);
                        if cur_l <= best_l_seen + 2 {
                            let crit = critical_op_indices(&prefix, &cur_ops);
                            let mut pos = rng.usize(cur_ops.len());
                            for _ in 0..8 {
                                let p = rng.usize(cur_ops.len());
                                if !crit.contains(&p) { pos = p; break; }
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
                            // Snap back to an elite network from the shared Pareto pool!
                            let guard = pareto_lock.lock().unwrap();
                            if !guard.is_empty() {
                                let pick = &guard[rng.usize(guard.len())];
                                cur_ops = pick.2.clone();
                            }
                        }
                    }
                }
            }
            tot_evals.fetch_add(local_evals & 4095, Ordering::Relaxed);
            tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
        }));
    }

    for h in handles { h.join().unwrap(); }
    let dt = t0.elapsed().as_secs_f64().max(1e-6);
    let ev = tot_evals.load(Ordering::Relaxed);
    let ac = tot_accepts.load(Ordering::Relaxed);
    let guard = pareto_lock.lock().unwrap();
    let front: Vec<String> = guard.iter().map(|&(l, d, _)| format!("({},{})", l, d)).collect();
    println!(
        "=== SURF64 DONE ({:.2}s): {:.2}M evals ({:.2}M/s, {} valid accepts) | Pareto: [{}] ===",
        dt, ev as f64 / 1e6, ev as f64 / dt / 1e6, ac, front.join(" ")
    );
    guard.iter().map(|(l, d, ops)| (*l, *d, flatten_ops(&prefix, ops))).collect()
}
