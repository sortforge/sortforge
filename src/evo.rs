//! Multi-island monomorphized search engines:
//!   1. Lock-free Pareto Hunter (`run_hunt`) with Nash Ruin-and-Recreate basin jumping.
//!   2. Hybrid Repair-SA + Guided Local Search (GLS) + Inline CaDiCaL Endgame SAT Sniper (`run_repair_sa`).

use crate::avx2_eval::{simd, AvxCore};
use crate::network::{
    count_ops_ce, critical_op_indices, flatten_ops, save_json, verify_independent, Mode, Op,
    PrefixDepth, Rng, CE,
};
use crate::prefix::{all_ops, nash_greedy_complete, FastU32Set};
use crate::sat_sniper::{compute_active_tail_wires, snipe_window, window_wire_neighborhood};
use std::collections::{BTreeMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

#[derive(Clone)]
pub struct HuntConfig {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub prefix: Vec<CE>,
    pub states_primary: Vec<u32>,
    pub states_secondary: Vec<u32>,
    pub seed_ops: Vec<Vec<Op>>,
    pub out_dir: PathBuf,
    pub tag: String,
    pub base_seed: u64,
    pub target_depth_weight: bool,
}

#[derive(Clone)]
pub struct ParetoEntry {
    pub l: usize,
    pub d: usize,
    pub ops: Vec<Op>,
}

pub struct SharedArchive {
    pub pareto: BTreeMap<usize, ParetoEntry>,
    pub best_l: usize,
    pub best_d: usize,
}

impl SharedArchive {
    pub fn new() -> Self {
        Self { pareto: BTreeMap::new(), best_l: usize::MAX, best_d: usize::MAX }
    }

    pub fn try_insert(&mut self, l: usize, d: usize, ops: Vec<Op>) -> bool {
        if self.pareto.iter().any(|(&el, e)| el <= l && e.d <= d) {
            return false;
        }
        self.pareto.retain(|&el, e| !(el >= l && e.d >= d));
        self.best_l = self.best_l.min(l);
        self.best_d = self.best_d.min(d);
        self.pareto.insert(l, ParetoEntry { l, d, ops });
        true
    }

    pub fn summary(&self) -> String {
        let pts: Vec<String> = self.pareto.values().map(|e| format!("({},{})", e.l, e.d)).collect();
        format!("[{}]", pts.join(", "))
    }
}

/// Lock-free atomic Pareto shadow (min D for every L < 512) — zero Mutex traffic on neutral moves.
struct LockFreePareto([AtomicUsize; 512]);

impl LockFreePareto {
    fn new() -> Self { Self(std::array::from_fn(|_| AtomicUsize::new(usize::MAX))) }

    #[inline(always)]
    fn might_improve(&self, l: usize, d: usize) -> bool {
        l < 512 && d < self.0[l].load(Ordering::Relaxed)
    }

    fn publish(&self, l: usize, d: usize) {
        for slot in &self.0[l..512] {
            let mut cur = slot.load(Ordering::Relaxed);
            while d < cur {
                match slot.compare_exchange_weak(cur, d, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => break,
                    Err(v) => cur = v,
                }
            }
        }
    }
}

fn strip_redundant<const W: usize>(eval: &AvxCore<W>, ops: &mut Vec<Op>) {
    let mut changed = true;
    while changed {
        changed = false;
        let mut k = ops.len();
        while k > 0 {
            k -= 1;
            let saved = ops.remove(k);
            if eval.is_valid_full(ops) { changed = true; } else { ops.insert(k, saved); }
        }
    }
}

#[inline(always)]
fn first_diff(a: &[Op], b: &[Op]) -> usize {
    let lim = a.len().min(b.len());
    for i in 0..lim {
        if a[i].to_u32() != b[i].to_u32() { return i; }
    }
    lim
}

#[inline]
fn hash_ops(ops: &[Op]) -> u64 {
    ops.iter().fold(0xcbf29ce484222325u64, |h, &op| (h ^ op.to_u32() as u64).wrapping_mul(0x100000001b3))
}

fn apply_ops_states(states: &[u32], ops: &[Op]) -> Vec<u32> {
    let mut fset = FastU32Set::new(states.len() + 64);
    states.iter().filter_map(|&x| {
        let y = ops.iter().fold(x, |v, &op| op.apply_u32(v));
        fset.insert(y).then_some(y)
    }).collect()
}

fn shuffle_u32(v: &mut [u32], rng: &mut Rng) {
    for i in (1..v.len()).rev() { v.swap(i, rng.usize(i + 1)); }
}

pub fn run_hunt(cfg: HuntConfig) -> SharedArchive {
    if cfg.n <= 16 { run_hunt_w::<16>(cfg) }
    else if cfg.n <= 24 { run_hunt_w::<24>(cfg) }
    else { run_hunt_w::<32>(cfg) }
}

fn run_hunt_w<const W: usize>(cfg: HuntConfig) -> SharedArchive {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let archive = Arc::new(Mutex::new(SharedArchive::new()));
    let lf_pareto = Arc::new(LockFreePareto::new());
    let (total_evals, total_accepts) = (Arc::new(AtomicU64::new(0)), Arc::new(AtomicU64::new(0)));
    let catalog = Arc::new(all_ops(cfg.n, cfg.sym));
    let pref_depth = PrefixDepth::from_prefix(&cfg.prefix);
    let start_time = Instant::now();

    println!(
        "=== SORTFORGE {} HUNT: mode={:?} N={} sym={} prefix={} |O1|={} |O2|={} threads={} time={:.1}s ===",
        simd::BACKEND_NAME, cfg.mode, cfg.n, cfg.sym, cfg.prefix.len(),
        cfg.states_primary.len(), cfg.states_secondary.len(), cfg.threads, cfg.seconds
    );

    let handles: Vec<_> = (0..cfg.threads).map(|tid| {
        let (cfg, archive, lf_pareto, total_evals, total_accepts, catalog) = (
            cfg.clone(), Arc::clone(&archive), Arc::clone(&lf_pareto),
            Arc::clone(&total_evals), Arc::clone(&total_accepts), Arc::clone(&catalog),
        );
        thread::spawn(move || {
            let mut rng = Rng(cfg.base_seed ^ ((tid as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
            let (mut p1, mut p2) = (cfg.states_primary.clone(), cfg.states_secondary.clone());
            shuffle_u32(&mut p1, &mut rng);
            shuffle_u32(&mut p2, &mut rng);

            let mut eval = AvxCore::<W>::new(cfg.n, cfg.mode, &p1, &p2);
            let alphas = [0.0, -0.5, 0.25, -0.25, 0.5, -1.0, 1.0, 0.0];
            let mut cur: Vec<Op> = if !cfg.seed_ops.is_empty() {
                cfg.seed_ops[tid % cfg.seed_ops.len()].clone()
            } else {
                nash_greedy_complete(cfg.n, cfg.mode, cfg.sym, &p1, &p2, alphas[tid % alphas.len()], rng.next())
            };
            while !eval.is_valid_full(&cur) && cur.len() < cfg.n * cfg.n * 2 {
                cur.push(catalog[rng.usize(catalog.len())]);
            }
            strip_redundant(&eval, &mut cur);
            eval.sync_incumbent(&cur, 0);

            let pref_len = cfg.prefix.len();
            let (mut cur_l, mut cur_d) = (count_ops_ce(pref_len, &cur), pref_depth.ops_depth(&cur));
            let mut best_local_l = cur_l;

            {
                let nw = flatten_ops(&cfg.prefix, &cur);
                let mut arch = archive.lock().unwrap();
                if arch.try_insert(cur_l, cur_d, cur.clone()) {
                    lf_pareto.publish(cur_l, cur_d);
                    save_json(cfg.out_dir.join(format!("{}_N{}_L{}_D{}.json", cfg.tag, cfg.n, cur_l, cur_d)), cfg.n, &nw);
                    println!("  [T{} @{:5.1}s INIT] L={} D={} | Pareto: {}", tid, start_time.elapsed().as_secs_f64(), cur_l, cur_d, arch.summary());
                }
            }

            let escape_rate = [250, 500, 900, 400, 1500, 350, 700, 1200][tid % 8];
            let max_slack = [4, 4, 2, 4, 2, 6, 4, 2][tid % 8];
            let depth_bias = cfg.target_depth_weight || (tid % 4 == 3);

            let (mut cand, mut local_evals, mut local_accepts, mut stale) = (Vec::with_capacity(cur.len() + 16), 0u64, 0u64, 0u64);
            let (mut crit_cache, mut crit_valid) = (Vec::<usize>::new(), false);

            loop {
                if (local_evals & 65535) == 0 {
                    if start_time.elapsed().as_secs_f64() >= cfg.seconds { break; }
                    if stale > 2_500_000 {
                        stale = 0;
                        let elite = {
                            let arch = archive.lock().unwrap();
                            let vals: Vec<&ParetoEntry> = arch.pareto.values().collect();
                            (!vals.is_empty()).then(|| vals[rng.usize(vals.len())].ops.clone())
                        };
                        if let Some(el_ops) = elite {
                            if (rng.next() & 1) == 0 && el_ops.len() >= 12 && p1.len() <= 20_000 {
                                let cut = (el_ops.len() * (45 + rng.usize(35))) / 100;
                                let s1_mid = apply_ops_states(&p1, &el_ops[..cut]);
                                let s2_mid = if p2.is_empty() { Vec::new() } else { apply_ops_states(&p2, &el_ops[..cut]) };
                                let mut rebuilt = el_ops[..cut].to_vec();
                                rebuilt.extend(nash_greedy_complete(cfg.n, cfg.mode, cfg.sym, &s1_mid, &s2_mid, alphas[rng.usize(alphas.len())], rng.next()));
                                if eval.is_valid_full(&rebuilt) {
                                    strip_redundant(&eval, &mut rebuilt);
                                    cur = rebuilt;
                                } else {
                                    cur = el_ops;
                                }
                            } else {
                                cur = el_ops;
                            }
                            cur_l = count_ops_ce(pref_len, &cur);
                            cur_d = pref_depth.ops_depth(&cur);
                            best_local_l = best_local_l.min(cur_l);
                            eval.sync_incumbent(&cur, 0);
                            crit_valid = false;
                        }
                    }
                }

                local_evals += 1;
                stale += 1;
                cand.clear();
                cand.extend_from_slice(&cur);

                if rng.usize(escape_rate) == 0 && cur_l <= best_local_l + max_slack {
                    let pos = rng.usize(cand.len() + 1);
                    let op = if pos < cand.len() && (rng.next() & 1) == 0 { cand[pos] } else { catalog[rng.usize(catalog.len())] };
                    cand.insert(pos, op);
                    if unsafe { eval.is_valid(&cand, pos, &cur) } {
                        std::mem::swap(&mut cur, &mut cand);
                        cur_l = count_ops_ce(pref_len, &cur);
                        eval.sync_incumbent(&cur, pos);
                        crit_valid = false;
                        local_accepts += 1;
                    }
                    continue;
                }

                let mr = rng.usize(100);
                let nmut = if mr < 64 { 1 } else if mr < 94 { 2 } else { 3 };
                for _ in 0..nmut {
                    let n_ops = cand.len();
                    if n_ops == 0 { break; }
                    let pick_crit = |rng: &mut Rng| -> usize {
                        if depth_bias && crit_valid && !crit_cache.is_empty() && (rng.next() & 1) == 0 {
                            crit_cache[rng.usize(crit_cache.len())].min(n_ops - 1)
                        } else {
                            rng.usize(n_ops)
                        }
                    };
                    let r = rng.usize(100);
                    if r < 16 && n_ops > 4 {
                        cand.remove(pick_crit(&mut rng));
                    } else if r < 34 {
                        let a = rng.usize(n_ops);
                        let b = (a as isize + rng.usize(13) as isize - 6).clamp(0, n_ops as isize - 1) as usize;
                        if a != b { cand.swap(a, b); }
                    } else if r < 48 {
                        let (a, b) = (rng.usize(n_ops), rng.usize(n_ops));
                        if a != b { cand.swap(a, b); }
                    } else if r < 66 {
                        let a = rng.usize(n_ops);
                        let (i, j, nw) = (cand[a].a.i as usize, cand[a].a.j as usize, rng.usize(cfg.n));
                        let (ni, nj) = if (rng.next() & 1) == 0 { (nw, j) } else { (i, nw) };
                        if ni != nj { cand[a] = if cfg.sym { Op::sym_even(ni, nj, cfg.n) } else { Op::single(ni, nj) }; }
                    } else if r < 80 {
                        let (a, b) = (rng.usize(n_ops), rng.usize(n_ops));
                        if a != b {
                            let (i1, j1, i2, j2) = (cand[a].a.i as usize, cand[a].a.j as usize, cand[b].a.i as usize, cand[b].a.j as usize);
                            if i1 != j2 && i2 != j1 {
                                cand[a] = if cfg.sym { Op::sym_even(i1, j2, cfg.n) } else { Op::single(i1, j2) };
                                cand[b] = if cfg.sym { Op::sym_even(i2, j1, cfg.n) } else { Op::single(i2, j1) };
                            }
                        }
                    } else if r < 90 {
                        let (a, b) = (pick_crit(&mut rng), rng.usize(n_ops));
                        if a != b { let op = cand.remove(a); cand.insert(b, op); }
                    } else if r < 96 && cfg.sym {
                        let a = rng.usize(n_ops);
                        cand[a] = if cand[a].nce() == 2 {
                            let w = rng.usize(cfg.n / 2);
                            Op::single(w, cfg.n - 1 - w)
                        } else {
                            catalog[rng.usize(catalog.len())]
                        };
                    } else {
                        let a = rng.usize(n_ops);
                        cand[a] = catalog[rng.usize(catalog.len())];
                    }
                }

                let new_l = count_ops_ce(pref_len, &cand);
                if new_l > best_local_l + max_slack || (new_l > cur_l && rng.usize(64) != 0) { continue; }
                let dirty = first_diff(&cur, &cand);
                if dirty == cur.len() && cand.len() == cur.len() { continue; }

                if unsafe { eval.is_valid(&cand, dirty, &cur) } {
                    let new_d = if depth_bias || new_l <= best_local_l + 2 { pref_depth.ops_depth(&cand) } else { cur_d };
                    if depth_bias && new_l == cur_l && new_d > cur_d && rng.usize(16) != 0 { continue; }
                    std::mem::swap(&mut cur, &mut cand);
                    cur_l = new_l; cur_d = new_d; local_accepts += 1;

                    if cur_l < best_local_l {
                        strip_redundant(&eval, &mut cur);
                        cur_l = count_ops_ce(pref_len, &cur);
                        cur_d = pref_depth.ops_depth(&cur);
                        best_local_l = cur_l; stale = 0;
                        eval.sync_incumbent(&cur, 0);
                    } else {
                        eval.sync_incumbent(&cur, dirty);
                    }
                    if depth_bias {
                        crit_cache = critical_op_indices(&cfg.prefix, &cur);
                        crit_valid = true;
                    }
                    if lf_pareto.might_improve(cur_l, cur_d) {
                        let mut clean = cur.clone();
                        strip_redundant(&eval, &mut clean);
                        let (cl, cd) = (count_ops_ce(pref_len, &clean), pref_depth.ops_depth(&clean));
                        if lf_pareto.might_improve(cl, cd) {
                            let nw = flatten_ops(&cfg.prefix, &clean);
                            let ver = match verify_independent(cfg.n, cfg.mode, &nw) {
                                Ok(true) => "EXACT_PASS",
                                Ok(false) => { eprintln!("CRITICAL BUG: invalid network accepted!"); std::process::exit(1); }
                                Err(_) => "PREFIX_EXACT(run SAT)",
                            };
                            let mut arch = archive.lock().unwrap();
                            if arch.try_insert(cl, cd, clean.clone()) {
                                lf_pareto.publish(cl, cd);
                                save_json(cfg.out_dir.join(format!("{}_N{}_L{}_D{}.json", cfg.tag, cfg.n, cl, cd)), cfg.n, &nw);
                                println!("  *** [T{} @{:5.1}s] NEW PARETO ({}, {}) [{}] | Front: {} ***",
                                    tid, start_time.elapsed().as_secs_f64(), cl, cd, ver, arch.summary());
                                if cl < cur_l {
                                    cur = clean; cur_l = cl; cur_d = cd; best_local_l = best_local_l.min(cl);
                                    eval.sync_incumbent(&cur, 0);
                                }
                            }
                        }
                    }
                }
            }
            total_evals.fetch_add(local_evals, Ordering::Relaxed);
            total_accepts.fetch_add(local_accepts, Ordering::Relaxed);
        })
    }).collect();
    for h in handles { h.join().unwrap(); }

    let (dt, ev, ac) = (start_time.elapsed().as_secs_f64(), total_evals.load(Ordering::Relaxed), total_accepts.load(Ordering::Relaxed));
    let arch = archive.lock().unwrap();
    println!(
        "=== DONE ({:.2}s): {:.2}M evals ({:.2}M evals/s across {} cores, {:.2}M accepts) | Final Pareto: {} ===",
        dt, ev as f64 / 1e6, ev as f64 / dt / 1e6, cfg.threads, ac as f64 / 1e6, arch.summary()
    );
    SharedArchive { pareto: arch.pareto.clone(), best_l: arch.best_l, best_d: arch.best_d }
}

pub fn run_repair_sa(cfg: HuntConfig, target_l: usize, max_depth: usize, snipe_thresh: u32, snipe_ms: u64) -> bool {
    if cfg.n <= 16 { run_repair_w::<16>(cfg, target_l, max_depth, snipe_thresh, snipe_ms) }
    else if cfg.n <= 24 { run_repair_w::<24>(cfg, target_l, max_depth, snipe_thresh, snipe_ms) }
    else { run_repair_w::<32>(cfg, target_l, max_depth, snipe_thresh, snipe_ms) }
}

fn run_repair_w<const W: usize>(
    cfg: HuntConfig, target_l: usize, max_depth: usize, snipe_thresh: u32, snipe_ms: u64,
) -> bool {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let catalog = Arc::new(all_ops(cfg.n, cfg.sym));
    let found = Arc::new(AtomicBool::new(false));
    let global_min_fail = Arc::new(AtomicU32::new(u32::MAX));
    let (total_evals, total_snipes, total_gls) = (Arc::new(AtomicU64::new(0)), Arc::new(AtomicU64::new(0)), Arc::new(AtomicU64::new(0)));
    let sniped_hashes = Arc::new(Mutex::new(HashSet::<u64>::new()));
    let pref_depth = PrefixDepth::from_prefix(&cfg.prefix);
    let start_time = Instant::now();

    println!(
        "=== SORTFORGE {} REPAIR-SA+GLS+SAT: mode={:?} N={} TARGET_L={} MAX_D={} sym={} prefix={} |O1|={} |O2|={} snipe<=F{} ({}ms) threads={} time={:.1}s ===",
        simd::BACKEND_NAME, cfg.mode, cfg.n, target_l, max_depth, cfg.sym, cfg.prefix.len(),
        cfg.states_primary.len(), cfg.states_secondary.len(), snipe_thresh, snipe_ms, cfg.threads, cfg.seconds
    );

    let handles: Vec<_> = (0..cfg.threads).map(|tid| {
        let (cfg, catalog, found, global_min_fail, total_evals, total_snipes, total_gls, sniped_hashes) = (
            cfg.clone(), Arc::clone(&catalog), Arc::clone(&found), Arc::clone(&global_min_fail),
            Arc::clone(&total_evals), Arc::clone(&total_snipes), Arc::clone(&total_gls), Arc::clone(&sniped_hashes),
        );
        thread::spawn(move || {
            let mut rng = Rng(cfg.base_seed ^ ((tid as u64 + 7).wrapping_mul(0xbf58476d1ce4e5b9)));
            let (mut p1, mut p2) = (cfg.states_primary.clone(), cfg.states_secondary.clone());
            shuffle_u32(&mut p1, &mut rng);
            shuffle_u32(&mut p2, &mut rng);
            let mut eval = AvxCore::<W>::new(cfg.n, cfg.mode, &p1, &p2);
            let pref_len = cfg.prefix.len();
            let base_seed: Vec<Op> = if !cfg.seed_ops.is_empty() {
                cfg.seed_ops[tid % cfg.seed_ops.len()].clone()
            } else {
                nash_greedy_complete(cfg.n, cfg.mode, cfg.sym, &p1, &p2, 0.0, rng.next())
            };

            let depth_pen = |ops: &[Op]| -> u64 {
                if max_depth < 999 {
                    let cd = pref_depth.ops_depth(ops);
                    if cd > max_depth { ((cd - max_depth) as u64) * 400 } else { 0 }
                } else { 0 }
            };

            let make_start = |eval: &mut AvxCore<W>, rng: &mut Rng| -> (Vec<Op>, u32, u64, u32) {
                eval.reset_gls();
                let mut cur = base_seed.clone();
                if eval.is_valid_full(&cur) {
                    for _ in 0..80 {
                        if cur.len() < 4 { break; }
                        let (a, b) = (rng.usize(cur.len()), rng.usize(cur.len()));
                        if a != b {
                            cur.swap(a, b);
                            if !eval.is_valid_full(&cur) { cur.swap(a, b); }
                        }
                    }
                }
                while count_ops_ce(pref_len, &cur) > target_l {
                    let drop = count_ops_ce(pref_len, &cur) - target_l;
                    let mut cands = Vec::new();
                    for k in 0..cur.len() {
                        if cur[k].nce() <= drop {
                            let mut tmp = cur.clone();
                            tmp.remove(k);
                            cands.push((eval.soft_error(&tmp, 2000).1, tmp));
                        } else if cfg.sym && drop == 1 && cur[k].nce() == 2 {
                            for w in 0..(cfg.n / 2) {
                                let mut tmp = cur.clone();
                                tmp[k] = Op::single(w, cfg.n - 1 - w);
                                cands.push((eval.soft_error(&tmp, 2000).1, tmp));
                            }
                        }
                    }
                    if cands.is_empty() {
                        let k = rng.usize(cur.len());
                        cur.remove(k);
                        if count_ops_ce(pref_len, &cur) < target_l {
                            let w = rng.usize(cfg.n / 2);
                            cur.push(Op::single(w, cfg.n - 1 - w));
                        }
                    } else {
                        cands.sort_by_key(|c| c.0);
                        cur = cands[rng.usize(cands.len().min(6))].1.clone();
                    }
                }
                eval.sync_repair(&cur, 0);
                let (f, e_raw, wm) = unsafe { eval.soft_error_from(&cur, 0, u64::MAX, u32::MAX) };
                (cur.clone(), f, e_raw + depth_pen(&cur), wm)
            };

            let (mut cur, mut cur_fail, mut cur_e, mut cur_wm) = make_start(&mut eval, &mut rng);
            let mut best_fail = cur_fail;
            if cur_fail < global_min_fail.fetch_min(cur_fail, Ordering::Relaxed) {
                println!("  [T{} @{:5.1}s INIT] L={} D={} fails={} energy={}",
                    tid, start_time.elapsed().as_secs_f64(), count_ops_ce(pref_len, &cur), pref_depth.ops_depth(&cur), cur_fail, cur_e);
            }

            let lahc_len = [50, 150, 400, 1000, 2500, 600, 200, 1500][tid % 8];
            let mut lahc = vec![cur_e; lahc_len];
            let mut lahc_idx = 0usize;
            let base_temp = [120.0, 250.0, 450.0, 80.0, 600.0, 180.0, 350.0, 50.0][tid % 8];

            let (mut cand, mut local_evals, mut stale, mut gls_stale, mut since_snipe) =
                (Vec::with_capacity(cur.len() + 4), 0u64, 0u64, 0u64, 50_000u64);

            while !found.load(Ordering::Relaxed) {
                if (local_evals & 4095) == 0 {
                    if start_time.elapsed().as_secs_f64() >= cfg.seconds { break; }
                    if gls_stale >= 8_000 && cur_fail > 0 && cur_fail <= 32 {
                        gls_stale = 0;
                        let (nf, ne_raw, nwm) = eval.gls_bump(&cur, 35);
                        cur_fail = nf; cur_e = ne_raw + depth_pen(&cur); cur_wm = nwm;
                        for v in &mut lahc { if *v < cur_e { *v = cur_e; } }
                        total_gls.fetch_add(1, Ordering::Relaxed);
                    }
                    if stale > 250_000 {
                        stale = 0; gls_stale = 0;
                        let (nc, nf, ne, nwm) = make_start(&mut eval, &mut rng);
                        cur = nc; cur_fail = nf; cur_e = ne; cur_wm = nwm;
                        lahc.fill(cur_e);
                        best_fail = best_fail.min(cur_fail);
                    }
                }
                local_evals += 1; stale += 1; gls_stale += 1; since_snipe += 1;
                cand.clear();
                cand.extend_from_slice(&cur);
                if cand.len() < 2 { break; }

                let pick_op = |cand: &[Op], wm: u32, rng: &mut Rng| -> usize {
                    if wm != 0 && rng.usize(100) < 55 {
                        for _ in 0..4 {
                            let idx = rng.usize(cand.len());
                            if (cand[idx].wire_mask() & wm) != 0 { return idx; }
                        }
                    }
                    rng.usize(cand.len())
                };

                let nmut = if rng.usize(100) < 75 { 1 } else { 2 };
                for _ in 0..nmut {
                    let n_ops = cand.len();
                    if n_ops < 2 { break; }
                    let r = rng.usize(100);
                    if r < 25 {
                        let a = pick_op(&cand, cur_wm, &mut rng);
                        let b = (a as isize + rng.usize(13) as isize - 6).clamp(0, n_ops as isize - 1) as usize;
                        if a != b { cand.swap(a, b); }
                    } else if r < 40 {
                        let (a, b) = (pick_op(&cand, cur_wm, &mut rng), rng.usize(n_ops));
                        if a != b { cand.swap(a, b); }
                    } else if r < 68 {
                        let a = pick_op(&cand, cur_wm, &mut rng);
                        let old_nce = cand[a].nce();
                        if old_nce == 1 && cfg.sym {
                            let w = rng.usize(cfg.n / 2);
                            cand[a] = Op::single(w, cfg.n - 1 - w);
                        } else {
                            let (i, j, nw) = (cand[a].a.i as usize, cand[a].a.j as usize, rng.usize(cfg.n));
                            let (ni, nj) = if (rng.next() & 1) == 0 { (nw, j) } else { (i, nw) };
                            if ni != nj {
                                let op = if cfg.sym { Op::sym_even(ni, nj, cfg.n) } else { Op::single(ni, nj) };
                                if op.nce() == old_nce { cand[a] = op; }
                            }
                        }
                    } else if r < 82 {
                        let (a, b) = (pick_op(&cand, cur_wm, &mut rng), rng.usize(n_ops));
                        if a != b && (!cfg.sym || (cand[a].nce() == 2 && cand[b].nce() == 2)) {
                            let (i1, j1, i2, j2) = (cand[a].a.i as usize, cand[a].a.j as usize, cand[b].a.i as usize, cand[b].a.j as usize);
                            if i1 != j2 && i2 != j1 {
                                let na = if cfg.sym { Op::sym_even(i1, j2, cfg.n) } else { Op::single(i1, j2) };
                                let nb = if cfg.sym { Op::sym_even(i2, j1, cfg.n) } else { Op::single(i2, j1) };
                                if !cfg.sym || (na.nce() == 2 && nb.nce() == 2) { cand[a] = na; cand[b] = nb; }
                            }
                        }
                    } else if r < 94 {
                        let (a, b) = (pick_op(&cand, cur_wm, &mut rng), rng.usize(n_ops));
                        if a != b { let op = cand.remove(a); cand.insert(b, op); }
                    } else if cfg.sym {
                        if (rng.next() & 1) == 0 {
                            let a = rng.usize(n_ops);
                            if cand[a].nce() == 2 {
                                let (w1, w2) = (rng.usize(cfg.n / 2), rng.usize(cfg.n / 2));
                                cand[a] = Op::single(w1, cfg.n - 1 - w1);
                                let p2 = rng.usize(cand.len() + 1);
                                cand.insert(p2, Op::single(w2, cfg.n - 1 - w2));
                            }
                        } else {
                            // Zero-allocation stack scan for 1-CE singles!
                            let (mut sbuf, mut ns) = ([0usize; 256], 0usize);
                            for (k, &op) in cand.iter().enumerate() {
                                if op.nce() == 1 && ns < 256 { sbuf[ns] = k; ns += 1; }
                            }
                            if ns >= 2 {
                                let (i1, i2) = (sbuf[rng.usize(ns)], sbuf[rng.usize(ns)]);
                                if i1 != i2 {
                                    let (lo, hi) = if i1 < i2 { (i1, i2) } else { (i2, i1) };
                                    cand.remove(hi);
                                    let op = catalog[rng.usize(catalog.len())];
                                    if op.nce() == 2 { cand[lo] = op; } else { cand.insert(hi, Op::single(0, cfg.n - 1)); }
                                }
                            }
                        }
                    }
                }

                let dirty = first_diff(&cur, &cand);
                if dirty == cur.len() && cand.len() == cur.len() { continue; }
                let d_pen = depth_pen(&cand);
                let lahc_bound = lahc[lahc_idx].max(cur_e);
                let max_e = lahc_bound.saturating_add((base_temp * 4.0) as u64);
                let max_f = cur_fail.max(best_fail).saturating_add(6);
                let (nf, ne_raw, nwm) = unsafe { eval.soft_error_from(&cand, dirty, max_e, max_f) };
                let ne = ne_raw + d_pen;

                if nf == 0 && d_pen == 0 {
                    let nw = flatten_ops(&cfg.prefix, &cand);
                    let cd = pref_depth.ops_depth(&cand);
                    let ver = match verify_independent(cfg.n, cfg.mode, &nw) {
                        Ok(true) => "EXACT_PASS",
                        Ok(false) => { eprintln!("BUG: soft_error==0 failed verify!"); continue; }
                        Err(_) => "PREFIX_EXACT(run SAT)",
                    };
                    let fname = format!("{}_WORLD_RECORD_N{}_L{}_D{}.json", cfg.tag, cfg.n, nw.len(), cd);
                    save_json(cfg.out_dir.join(&fname), cfg.n, &nw);
                    println!("  ****** [T{} @{:5.1}s] REPAIR-SA+GLS SOLVED ({}, {}) [{}] -> {} ******",
                        tid, start_time.elapsed().as_secs_f64(), nw.len(), cd, ver, fname);
                    found.store(true, Ordering::Relaxed);
                    break;
                }

                let accept = ne <= cur_e || ne <= lahc[lahc_idx]
                    || rng.f64() < (-((ne - cur_e) as f64) / base_temp).exp();
                if accept {
                    std::mem::swap(&mut cur, &mut cand);
                    cur_fail = nf; cur_e = ne; cur_wm = nwm;
                    eval.sync_repair(&cur, dirty);
                    if cur_fail < best_fail {
                        best_fail = cur_fail; stale = 0; gls_stale = 0;
                        if cur_fail < global_min_fail.fetch_min(cur_fail, Ordering::Relaxed) {
                            let cd = pref_depth.ops_depth(&cur);
                            println!("  [T{} @{:5.1}s] NEW MIN FAILS at L={} D={}: fails={} (gls_e={})",
                                tid, start_time.elapsed().as_secs_f64(), target_l, cd, cur_fail, cur_e);
                            if cur_fail <= 4 && d_pen == 0 {
                                let nw = flatten_ops(&cfg.prefix, &cur);
                                save_json(cfg.out_dir.join(format!("{}_NEAR_N{}_L{}_D{}_F{}.json", cfg.tag, cfg.n, nw.len(), cd, cur_fail)), cfg.n, &nw);
                            }
                        }
                    }

                    // Inline CaDiCaL Endgame Sniper when within `snipe_thresh` failing witnesses
                    if snipe_thresh > 0 && cur_fail > 0 && cur_fail <= snipe_thresh && d_pen == 0
                        && since_snipe >= 30_000 && start_time.elapsed().as_secs_f64() < cfg.seconds
                    {
                        let fresh = {
                            let mut set = sniped_hashes.lock().unwrap();
                            set.len() < 4096 && set.insert(hash_ops(&cur))
                        };
                        if fresh {
                            since_snipe = 0;
                            total_snipes.fetch_add(1, Ordering::Relaxed);
                            let wits = eval.extract_failing_states(&cur, 16);
                            let (m, wlen) = (cur.len(), 5usize.min(cur.len()));
                            let ws = m - wlen;
                            let old_ce = count_ops_ce(0, &cur[ws..m]);
                            let (act, _) = compute_active_tail_wires(cfg.n, cfg.mode, &p1, &cur[..ws]);
                            let wm = if cfg.mode == Mode::Sort && act != 0 {
                                let mut mm = act;
                                if cfg.sym { for w in 0..cfg.n { if ((act >> w) & 1) != 0 { mm |= 1u32 << (cfg.n - 1 - w); } } }
                                mm
                            } else {
                                window_wire_neighborhood(cfg.n, cfg.sym, &cur, ws, m, cur_wm, 1)
                            };
                            let sres = snipe_window(cfg.n, cfg.sym, &eval, &cur, ws, m, wlen, old_ce, wm, &wits, snipe_ms, Some(Arc::clone(&found)));
                            if sres.solved && pref_depth.ops_depth(&sres.new_ops) <= max_depth {
                                let nw = flatten_ops(&cfg.prefix, &sres.new_ops);
                                let cd = pref_depth.ops_depth(&sres.new_ops);
                                if matches!(verify_independent(cfg.n, cfg.mode, &nw), Ok(false)) { eprintln!("BUG: inline sniper failed verify!"); continue; }
                                let fname = format!("{}_WORLD_RECORD_SNIPED_N{}_L{}_D{}.json", cfg.tag, cfg.n, nw.len(), cd);
                                save_json(cfg.out_dir.join(&fname), cfg.n, &nw);
                                println!("  ****** [T{} @{:5.1}s] INLINE CADICAL SNIPER CRACKED ({}, {}) from F{} in {}ms -> {} ******",
                                    tid, start_time.elapsed().as_secs_f64(), nw.len(), cd, cur_fail, sres.elapsed_ms, fname);
                                found.store(true, Ordering::Relaxed);
                                break;
                            }
                        }
                    }
                }
                if cur_e < lahc[lahc_idx] { lahc[lahc_idx] = cur_e; }
                lahc_idx = (lahc_idx + 1) % lahc_len;
            }
            total_evals.fetch_add(local_evals, Ordering::Relaxed);
        })
    }).collect();
    for h in handles { h.join().unwrap(); }

    let (dt, ev) = (start_time.elapsed().as_secs_f64(), total_evals.load(Ordering::Relaxed));
    let (sn, gb, mf, ok) = (
        total_snipes.load(Ordering::Relaxed), total_gls.load(Ordering::Relaxed),
        global_min_fail.load(Ordering::Relaxed), found.load(Ordering::Relaxed),
    );
    println!(
        "=== HYBRID DONE ({:.2}s): {:.2}M soft-evals ({:.2}M/s) | GLS_bumps={} | SAT_snipes={} | min_fails={} | SOLVED={} ===",
        dt, ev as f64 / 1e6, ev as f64 / dt / 1e6, gb, sn, mf, ok
    );
    ok
}
