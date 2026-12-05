//! Zero-Prefix Full-Network CEGIS-SURF64 (`N <= 64`, Sort & Median):
//! Shatters SorterHunter's ClusterGroup wall on N=49..64 AND escapes frozen prefixes on N=28..64!
//!
//! 1. Phase 0 (Gate-Ablation Sniper Mining): ablates every mutable gate `g` in parallel with
//!    in-process CaDiCaL. Any UNSAT ablation is an instant free `-1 CE` WR; every SAT ablation
//!    yields an exact sniper witness `x_g` protecting gate `g`.
//! 2. Phase 1 (Zero-Drift Certified-Anchor Surfing): multi-thread `surf64` across ALL layers
//!    against the live L1-hot sniper witness bank `W`. Every candidate improvement OR every
//!    `cert_interval` accepted moves is checked by in-process CaDiCaL:
//!    - UNSAT -> certified valid across all 2^N inputs! Advances anchor, cross-pollinates pool,
//!               and immediately saves proven WRs.
//!    - SAT(cex) -> broadcasts `cex` (+ mirror + failing 1-bit neighbors) to ALL threads in
//!                  microseconds and snaps back to the certified anchor (zero invalid drift!).

use crate::network::{
    compute_depth, count_ops_ce, flatten_ops, save_json, split_layers, Mode, Op, PrefixDepth, Rng,
    CE,
};
use crate::prefix_beam::rev_comp_u64;
use crate::surf64::{all_ops_64, mutate_valid, ValidOracle64};
use crate::xpollinate::verify_cadical_cex;
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::Instant;

#[inline(always)]
fn eval_ces_u64(mut x: u64, nw: &[CE]) -> u64 {
    for &ce in nw {
        x = ce.apply_u64(x);
    }
    x
}

#[inline(always)]
fn is_failing_input(n: usize, mode: Mode, nw: &[CE], x: u64) -> bool {
    let y = eval_ces_u64(x, nw);
    match mode {
        Mode::Sort => {
            for k in 0..(n - 1) {
                if ((y >> k) & 1) == 1 && ((y >> (k + 1)) & 1) == 0 {
                    return true;
                }
            }
            false
        }
        Mode::Median => {
            let wt = x.count_ones() as usize;
            let m = n / 2;
            if n % 2 == 1 {
                if wt == m { ((y >> m) & 1) != 0 }
                else if wt == m + 1 { ((y >> m) & 1) == 0 }
                else { false }
            } else {
                let b0 = (y >> (m - 1)) & 1;
                let b1 = (y >> m) & 1;
                if wt == m - 1 { (b0 | b1) != 0 }
                else if wt == m + 1 { (b0 & b1) == 0 }
                else { false }
            }
        }
    }
}

#[inline(always)]
fn witness_kind(n: usize, mode: Mode, x: u64) -> Option<u8> {
    match mode {
        Mode::Sort => Some(0),
        Mode::Median => {
            let wt = x.count_ones() as usize;
            let m = n / 2;
            let (w_lo, w_hi) = if n % 2 == 1 { (m, m + 1) } else { (m - 1, m + 1) };
            if wt == w_lo { Some(1) } else if wt == w_hi { Some(2) } else { None }
        }
    }
}

pub struct CegisSurfConfig {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub seed_nw: Vec<CE>,
    pub pin_layers: usize,
    pub max_depth: usize,
    pub escape_rate: u64,
    pub cert_interval: usize,
    pub out_dir: PathBuf,
    pub export_bin: Option<PathBuf>,
    pub tag: String,
    pub base_seed: u64,
}

struct SharedState {
    best_l: usize,
    best_d: usize,
    pareto: Vec<(usize, usize, Vec<CE>)>,
    certified_pool: Vec<Vec<Op>>,
    pool_hashes: HashSet<u64>,
}

fn ops_hash(ops: &[Op]) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for &op in ops {
        let v = ((op.a.i as u64) << 24)
            | ((op.a.j as u64) << 16)
            | ((op.b.i as u64) << 8)
            | (op.b.j as u64);
        h ^= v;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn nw_to_ops(n: usize, sym: bool, tail: &[CE]) -> Vec<Op> {
    if !sym {
        return tail.iter().map(|&c| Op::single(c.i as usize, c.j as usize)).collect();
    }
    let mut ops = Vec::new();
    let mut i = 0;
    while i < tail.len() {
        let op = Op::sym_even(tail[i].i as usize, tail[i].j as usize, n);
        if op.a != op.b && i + 1 < tail.len() && tail[i + 1] == op.b {
            i += 2;
        } else {
            i += 1;
        }
        ops.push(op);
    }
    ops
}

fn export_gpu_bin(
    path: &PathBuf,
    n: usize,
    mode: Mode,
    sym: bool,
    prefix: &[CE],
    seed_ops: &[Op],
    witnesses: &[(u64, u8)],
) {
    let s1: Vec<u64> = witnesses.iter().filter(|&&(_, k)| k <= 1).map(|&(x, _)| x).collect();
    let s2: Vec<u64> = witnesses.iter().filter(|&&(_, k)| k == 2).map(|&(x, _)| x).collect();
    let mut buf: Vec<u8> = Vec::with_capacity(32 + 4 * (prefix.len() + seed_ops.len()) + 8 * (s1.len() + s2.len()));
    let push_u32 = |b: &mut Vec<u8>, v: u32| b.extend_from_slice(&v.to_le_bytes());
    push_u32(&mut buf, 0x53464732);
    push_u32(&mut buf, n as u32);
    push_u32(&mut buf, if mode == Mode::Sort { 0 } else { 1 });
    push_u32(&mut buf, if sym { 1 } else { 0 });
    push_u32(&mut buf, prefix.len() as u32);
    push_u32(&mut buf, seed_ops.len() as u32);
    push_u32(&mut buf, s1.len() as u32);
    push_u32(&mut buf, s2.len() as u32);
    for &ce in prefix { push_u32(&mut buf, (ce.i as u32) | ((ce.j as u32) << 8)); }
    for &op in seed_ops { push_u32(&mut buf, op.to_u32()); }
    for &x in &s1 { buf.extend_from_slice(&x.to_le_bytes()); }
    for &x in &s2 { buf.extend_from_slice(&x.to_le_bytes()); }
    if std::fs::write(path, &buf).is_ok() {
        println!(
            "  [CEGIS] Exported GPU witness bank {} (|W1|={} |W2|={} pref={} tail={})",
            path.display(), s1.len(), s2.len(), prefix.len(), seed_ops.len()
        );
    }
}

pub fn run_cegis_surf(cfg: CegisSurfConfig) -> Vec<(usize, usize, Vec<CE>)> {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let t0 = Instant::now();
    let n = cfg.n;
    let mode = cfg.mode;
    let sym = cfg.sym;

    let layers = split_layers(&cfg.seed_nw);
    let pin_k = cfg.pin_layers.min(layers.len().saturating_sub(2));
    let mut seed_nw: Vec<CE> = Vec::with_capacity(cfg.seed_nw.len());
    let mut prefix: Vec<CE> = Vec::new();
    for (li, ly) in layers.iter().enumerate() {
        for &c in ly {
            seed_nw.push(c);
            if li < pin_k { prefix.push(c); }
        }
    }
    let plen = prefix.len();
    let orig_l = seed_nw.len();
    let orig_d = compute_depth(&seed_nw);
    let max_d = if cfg.max_depth == 0 { orig_d } else { cfg.max_depth };

    println!(
        "=== SORTFORGE v0.6 CEGIS-SURF64: {:?} N={} ({},{}) pin={}L ({} CEs) maxD={} threads={} time={:.1}s ===",
        mode, n, orig_l, orig_d, pin_k, plen, max_d, cfg.threads, cfg.seconds
    );

    // Phase 0: Parallel Gate-Ablation Sniper Witness Mining
    let t_mine = Instant::now();
    let mut witnesses: Vec<(u64, u8)> = Vec::new();
    let mut wset: HashSet<(u64, u8)> = HashSet::new();
    let push_w = |raw_x: u64, witnesses: &mut Vec<(u64, u8)>, wset: &mut HashSet<(u64, u8)>| {
        if let Some(k) = witness_kind(n, mode, raw_x) {
            let y = eval_ces_u64(raw_x, &prefix);
            if wset.insert((y, k)) { witnesses.push((y, k)); }
            if mode == Mode::Sort {
                let rc = rev_comp_u64(n, raw_x);
                let yrc = eval_ces_u64(rc, &prefix);
                if wset.insert((yrc, 0)) { witnesses.push((yrc, 0)); }
            }
        }
    };

    // Strip any immediately redundant gate & mine 1-gate ablation witnesses in parallel!
    let mut cur_seed = seed_nw.clone();
    loop {
        let m_len = cur_seed.len();
        let next_idx = Arc::new(AtomicUsize::new(plen));
        let seed_arc = Arc::new(cur_seed.clone());
        let mined: Arc<Mutex<(Vec<u64>, Option<usize>)>> = Arc::new(Mutex::new((Vec::new(), None)));
        let mut hs = Vec::new();
        for _ in 0..cfg.threads.max(1) {
            let ni = Arc::clone(&next_idx);
            let sa = Arc::clone(&seed_arc);
            let mn = Arc::clone(&mined);
            hs.push(thread::spawn(move || {
                let mut local = Vec::new();
                loop {
                    let g = ni.fetch_add(1, Ordering::Relaxed);
                    if g >= m_len { break; }
                    let mut ablated = Vec::with_capacity(m_len - 1);
                    ablated.extend_from_slice(&sa[..g]);
                    ablated.extend_from_slice(&sa[g + 1..]);
                    match verify_cadical_cex(n, mode, &ablated, 4_000) {
                        Some(Ok(())) => {
                            let mut lk = mn.lock().unwrap();
                            if lk.1.is_none() { lk.1 = Some(g); }
                            break;
                        }
                        Some(Err(cex)) => local.push(cex),
                        None => {}
                    }
                }
                mn.lock().unwrap().0.extend(local);
            }));
        }
        for h in hs { let _ = h.join(); }
        let (cexs, free_g) = {
            let mut lk = mined.lock().unwrap();
            (std::mem::take(&mut lk.0), lk.1)
        };
        for cex in cexs {
            push_w(cex, &mut witnesses, &mut wset);
        }
        if let Some(g) = free_g {
            cur_seed.remove(g);
            let nl = cur_seed.len();
            let nd = compute_depth(&cur_seed);
            let outp = cfg.out_dir.join(format!("{}_CEGIS_N{}_L{}_D{}.json", cfg.tag, n, nl, nd));
            let _ = save_json(&outp, n, &cur_seed);
            println!(
                "  [!!! FREE ABLATION WR !!!] Dropped redundant gate #{}: ({},{}) -> ({},{}) saved {}",
                g, orig_l, orig_d, nl, nd, outp.display()
            );
            continue;
        }
        break;
    }

    // Add structured hard vectors (ZERO ClusterGroup needed!):
    // - All weight-2 & weight-(N-2) vectors (catch short & long range swaps)
    // - Contiguous 2-run / 3-run inversion patterns 0^a 1^b 0^c 1^d (classic sorting killer inputs!)
    // - Random balanced-weight vectors
    let mut rng0 = Rng(cfg.base_seed ^ 0xa0761d6478bd642f);
    if mode == Mode::Sort {
        // 1. All weight-2 vectors (up to 2048) & their mirror-complements (weight N-2)
        for a in 0..n {
            for b in (a + 1)..n {
                let x = (1u64 << a) | (1u64 << b);
                push_w(x, &mut witnesses, &mut wset);
                if witnesses.len() >= 3000 { break; }
            }
            if witnesses.len() >= 3000 { break; }
        }
        // 2. Random contiguous 0^a 1^b 0^c 1^d patterns (hardest unsorted bitonic/threshold inputs!)
        for _ in 0..1500 {
            let mut cuts = [rng0.usize(n + 1), rng0.usize(n + 1), rng0.usize(n + 1)];
            cuts.sort_unstable();
            let mut x = 0u64;
            for bit in cuts[0]..cuts[1] { x |= 1u64 << bit; }
            for bit in cuts[2]..n { x |= 1u64 << bit; }
            push_w(x, &mut witnesses, &mut wset);
        }
        // 3. Random full-width vectors across weights 3..N-3
        for _ in 0..1000 {
            let mask = if n == 64 { !0u64 } else { (1u64 << n) - 1 };
            push_w(rng0.next() & mask, &mut witnesses, &mut wset);
        }
    }
    let init_w_count = witnesses.len();
    println!(
        "  [CEGIS Phase 0] Mined {} sniper witnesses in {:.2}s (seed now ({},{}))",
        init_w_count,
        t_mine.elapsed().as_secs_f64(),
        cur_seed.len(),
        compute_depth(&cur_seed)
    );

    let seed_ops = nw_to_ops(n, sym, &cur_seed[plen..]);
    if let Some(ref binp) = cfg.export_bin {
        export_gpu_bin(binp, n, mode, sym, &prefix, &seed_ops, &witnesses);
    }

    let pdepth = PrefixDepth::from_prefix(&prefix);
    let alphabet = Arc::new(all_ops_64(n, sym));
    let prefix_arc = Arc::new(prefix.clone());
    let witness_bank = Arc::new(RwLock::new((witnesses, wset)));

    let init_l = cur_seed.len();
    let init_d = compute_depth(&cur_seed);
    let mut init_hashes = HashSet::new();
    init_hashes.insert(ops_hash(&seed_ops));
    let shared = Arc::new(Mutex::new(SharedState {
        best_l: init_l,
        best_d: init_d,
        pareto: vec![(init_l, init_d, cur_seed.clone())],
        certified_pool: vec![seed_ops.clone()],
        pool_hashes: init_hashes,
    }));

    let tot_evals = Arc::new(AtomicU64::new(0));
    let tot_sat_calls = Arc::new(AtomicU64::new(0));
    let tot_unsat_certs = Arc::new(AtomicU64::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let best_l_atomic = Arc::new(AtomicUsize::new(init_l));
    let best_d_atomic = Arc::new(AtomicUsize::new(init_d));

    let mut handles = Vec::new();
    for tid in 0..cfg.threads.max(1) {
        let alphabet = Arc::clone(&alphabet);
        let prefix_arc = Arc::clone(&prefix_arc);
        let witness_bank = Arc::clone(&witness_bank);
        let shared = Arc::clone(&shared);
        let tot_evals = Arc::clone(&tot_evals);
        let tot_sat_calls = Arc::clone(&tot_sat_calls);
        let tot_unsat_certs = Arc::clone(&tot_unsat_certs);
        let stop = Arc::clone(&stop);
        let best_l_atomic = Arc::clone(&best_l_atomic);
        let best_d_atomic = Arc::clone(&best_d_atomic);
        let pdepth_c = pdepth.clone();
        let out_dir = cfg.out_dir.clone();
        let tag = cfg.tag.clone();
        let seed_ops_c = seed_ops.clone();
        let cert_interval = cfg.cert_interval.max(10);
        let escape_rate = cfg.escape_rate.max(200);
        let t_seed = cfg.base_seed
            .wrapping_add((tid as u64).wrapping_mul(0x9e3779b97f4a7c15))
            ^ rng0.next();

        handles.push(thread::spawn(move || {
            let mut rng = Rng(t_seed);
            let (init_s1, init_s2, mut synced_len) = {
                let wb = witness_bank.read().unwrap();
                let s1: Vec<u64> = wb.0.iter().filter(|&&(_, k)| k <= 1).map(|&(x, _)| x).collect();
                let s2: Vec<u64> = wb.0.iter().filter(|&&(_, k)| k == 2).map(|&(x, _)| x).collect();
                (s1, s2, wb.0.len())
            };
            let mut oracle = ValidOracle64::new(n, mode, &init_s1, &init_s2, t_seed);
            let mut certified_anchor = seed_ops_c.clone();
            let mut anchor_l = count_ops_ce(prefix_arc.len(), &certified_anchor);
            let mut cur = seed_ops_c;
            let mut cur_l = count_ops_ce(prefix_arc.len(), &cur);
            let mut cur_d = pdepth_c.ops_depth(&cur);
            let mut moves_since_cert = 0usize;
            let mut local_evals = 0u64;
            let mut since_escape = 0u64;
            let mut step = 0u64;

            while !stop.load(Ordering::Relaxed) {
                step += 1;
                if (step & 2047) == 0 {
                    tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                    local_evals = 0;
                    if t0.elapsed().as_secs_f64() >= cfg.seconds {
                        stop.store(true, Ordering::Relaxed);
                        break;
                    }
                    // Sync any new CEGIS counterexamples discovered by peer threads!
                    let cur_w_len = witness_bank.read().unwrap().0.len();
                    if cur_w_len > synced_len {
                        let wb = witness_bank.read().unwrap();
                        for &(w, k) in &wb.0[synced_len..] {
                            oracle.add_witness(w, k);
                        }
                        synced_len = wb.0.len();
                        if !oracle.is_valid(&cur) {
                            cur = certified_anchor.clone();
                            cur_l = count_ops_ce(prefix_arc.len(), &cur);
                            cur_d = pdepth_c.ops_depth(&cur);
                            moves_since_cert = 0;
                        }
                    }
                }

                let gl_best_l = best_l_atomic.load(Ordering::Relaxed);
                let gl_best_d = best_d_atomic.load(Ordering::Relaxed);

                // Uphill duplicate-CE escape capped at gl_best_l + 2
                since_escape += 1;
                if since_escape >= escape_rate && !cur.is_empty() {
                    since_escape = 0;
                    if cur_l < gl_best_l + 2 {
                        let pos = rng.usize(cur.len());
                        let dup = cur[pos];
                        let mut cand = cur.clone();
                        cand.insert(pos, dup);
                        let nd = pdepth_c.ops_depth(&cand);
                        if nd <= max_d + 1 {
                            cur = cand;
                            cur_l = count_ops_ce(prefix_arc.len(), &cur);
                            cur_d = nd;
                        }
                    } else {
                        // Snap back to a certified valid anchor!
                        let lk = shared.lock().unwrap();
                        if !lk.certified_pool.is_empty() {
                            certified_anchor = lk.certified_pool[rng.usize(lk.certified_pool.len())].clone();
                        }
                        drop(lk);
                        cur = certified_anchor.clone();
                        cur_l = count_ops_ce(prefix_arc.len(), &cur);
                        cur_d = pdepth_c.ops_depth(&cur);
                        moves_since_cert = 0;
                    }
                }

                let mut cand = cur.clone();
                let depth_bias = cur_d > max_d;
                let force_del = if cur_d > max_d { 5 } else if cur_l > gl_best_l { 38 } else { 18 };
                if !mutate_valid(n, sym, &mut cand, &alphabet, &prefix_arc, depth_bias, force_del, &mut rng) {
                    continue;
                }
                let nl = count_ops_ce(prefix_arc.len(), &cand);
                if nl > gl_best_l + 2 { continue; }
                let nd = pdepth_c.ops_depth(&cand);
                if nd > max_d + 1 { continue; }
                if cur_d > max_d && nd > cur_d { continue; }

                local_evals += 1;
                if !oracle.is_valid(&cand) {
                    continue;
                }

                // Passed all current sniper witnesses!
                cur = cand;
                cur_l = nl;
                cur_d = nd;
                moves_since_cert += 1;

                let is_wr_cand = (cur_l < gl_best_l && cur_d <= max_d)
                    || (cur_l <= gl_best_l && cur_d < gl_best_d);
                let is_bridge_cand = cur_l < gl_best_l && cur_l < anchor_l && cur_d == max_d + 1;
                let do_periodic = cur_l <= gl_best_l && cur_d <= max_d + 1 && moves_since_cert >= cert_interval;

                if is_wr_cand || is_bridge_cand || do_periodic {
                    // Strip any dead gates on local oracle first if WR candidate
                    if is_wr_cand || is_bridge_cand {
                        oracle.strip_dead_ops(&mut cur);
                        cur_l = count_ops_ce(prefix_arc.len(), &cur);
                        cur_d = pdepth_c.ops_depth(&cur);
                    }
                    let full_nw = flatten_ops(&prefix_arc, &cur);
                    tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                    match verify_cadical_cex(n, mode, &full_nw, 12_000) {
                        Some(Ok(())) => {
                            // 100% MATHEMATICALLY PROVEN VALID ACROSS ALL 2^N INPUTS!
                            tot_unsat_certs.fetch_add(1, Ordering::Relaxed);
                            certified_anchor = cur.clone();
                            anchor_l = cur_l;
                            moves_since_cert = 0;
                            let h = ops_hash(&cur);
                            let mut lk = shared.lock().unwrap();
                            if lk.pool_hashes.insert(h) {
                                if lk.certified_pool.len() >= 48 {
                                    let evict = rng.usize(lk.certified_pool.len());
                                    lk.certified_pool[evict] = cur.clone();
                                } else {
                                    lk.certified_pool.push(cur.clone());
                                }
                            }
                            let dominated = lk.pareto.iter().any(|&(pl, pd, _)| pl <= cur_l && pd <= cur_d);
                            if !dominated && cur_d <= max_d {
                                lk.pareto.retain(|&(pl, pd, _)| !(cur_l <= pl && cur_d <= pd));
                                lk.pareto.push((cur_l, cur_d, full_nw.clone()));
                                lk.pareto.sort_by_key(|&(pl, pd, _)| (pl, pd));
                                if cur_l < lk.best_l && cur_d <= max_d {
                                    lk.best_l = cur_l;
                                    best_l_atomic.store(cur_l, Ordering::Relaxed);
                                }
                                if cur_d < lk.best_d && cur_l <= lk.best_l {
                                    lk.best_d = cur_d;
                                    best_d_atomic.store(cur_d, Ordering::Relaxed);
                                }
                                let outp = out_dir.join(format!("{}_CEGIS_N{}_L{}_D{}.json", tag, n, cur_l, cur_d));
                                let _ = save_json(&outp, n, &full_nw);
                                let fstr: Vec<String> = lk.pareto.iter().map(|&(l, d, _)| format!("({},{})", l, d)).collect();
                                println!(
                                    "  [@{:6.2}s T{:02}] [!!! CEGIS PROVEN UNSAT WR !!!] ({},{}) |W|={} | front: [{}] -> {}",
                                    t0.elapsed().as_secs_f64(), tid, cur_l, cur_d, synced_len, fstr.join(" "), outp.display()
                                );
                            } else if is_bridge_cand {
                                println!(
                                    "  [@{:6.2}s T{:02}] [CEGIS UNSAT +1D BRIDGE] ({},{}) certified! Snapping depth...",
                                    t0.elapsed().as_secs_f64(), tid, cur_l, cur_d
                                );
                            }
                        }
                        Some(Err(cex)) => {
                            // Broadcast exact counterexample + mirror + up to 3 failing 1-bit neighbors!
                            let mut to_add: Vec<(u64, u8)> = Vec::with_capacity(8);
                            if let Some(k) = witness_kind(n, mode, cex) {
                                to_add.push((eval_ces_u64(cex, &prefix_arc), k));
                            }
                            if mode == Mode::Sort {
                                let rc = rev_comp_u64(n, cex);
                                to_add.push((eval_ces_u64(rc, &prefix_arc), 0));
                                let mut bonus = 0usize;
                                let start_b = rng.usize(n);
                                for off in 0..n {
                                    let b = (start_b + off) % n;
                                    let nb = cex ^ (1u64 << b);
                                    if is_failing_input(n, mode, &full_nw, nb) {
                                        to_add.push((eval_ces_u64(nb, &prefix_arc), 0));
                                        bonus += 1;
                                        if bonus >= 3 { break; }
                                    }
                                }
                            }
                            {
                                let mut wb = witness_bank.write().unwrap();
                                for item in to_add {
                                    if wb.1.insert(item) {
                                        wb.0.push(item);
                                    }
                                }
                                for &(w, k) in &wb.0[synced_len..] {
                                    oracle.add_witness(w, k);
                                }
                                synced_len = wb.0.len();
                            }
                            // Zero-drift snapback to certified valid anchor (25% cross-pollinate from pool)
                            if rng.usize(4) == 0 {
                                let lk = shared.lock().unwrap();
                                if !lk.certified_pool.is_empty() {
                                    certified_anchor = lk.certified_pool[rng.usize(lk.certified_pool.len())].clone();
                                    anchor_l = count_ops_ce(prefix_arc.len(), &certified_anchor);
                                }
                            }
                            cur = certified_anchor.clone();
                            cur_l = count_ops_ce(prefix_arc.len(), &cur);
                            cur_d = pdepth_c.ops_depth(&cur);
                            moves_since_cert = 0;
                        }
                        None => {
                            // Timeout on verify: snap back safely
                            cur = certified_anchor.clone();
                            cur_l = count_ops_ce(prefix_arc.len(), &cur);
                            cur_d = pdepth_c.ops_depth(&cur);
                            moves_since_cert = 0;
                        }
                    }
                }
            }
            tot_evals.fetch_add(local_evals, Ordering::Relaxed);
        }));
    }

    for h in handles { let _ = h.join(); }
    let elapsed = t0.elapsed().as_secs_f64();
    let evals = tot_evals.load(Ordering::Relaxed);
    let sat_calls = tot_sat_calls.load(Ordering::Relaxed);
    let certs = tot_unsat_certs.load(Ordering::Relaxed);
    let final_w = witness_bank.read().unwrap().0.len();
    let lk = shared.lock().unwrap();
    let fstr: Vec<String> = lk.pareto.iter().map(|&(l, d, _)| format!("({},{})", l, d)).collect();
    println!(
        "=== CEGIS-SURF64 DONE ({:.2}s): {:.2}M evals ({:.2}M/s) | SAT={} UNSAT_certs={} |W|={} -> {} | pool={} | Pareto: [{}] ===",
        elapsed,
        evals as f64 / 1e6,
        evals as f64 / 1e6 / elapsed.max(1e-6),
        sat_calls,
        certs,
        init_w_count,
        final_w,
        lk.certified_pool.len(),
        fstr.join(" ")
    );
    lk.pareto.clone()
}
