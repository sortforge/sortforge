//! Exact prefix state compression (direct 2^N, Johnson-slice Median, component-factorized
//! N<=32), Nash Double-Log constructive builder, and N=32 Layer-5 involution explorer.

use crate::network::{gen_weight_slice, run_u64_batch, sorted_target, Mode, Op, Rng, CE};
use std::collections::{BTreeMap, HashSet};

#[derive(Clone)]
pub struct FastU32Set {
    mask: usize,
    keys: Vec<u32>,
    epochs: Vec<u16>,
    cur_epoch: u16,
}

impl FastU32Set {
    pub fn new(min_cap: usize) -> Self {
        let mut cap = 1024usize;
        while cap < min_cap.saturating_mul(3) { cap <<= 1; }
        Self { mask: cap - 1, keys: vec![0; cap], epochs: vec![0; cap], cur_epoch: 1 }
    }

    #[inline(always)]
    pub fn reset(&mut self) {
        self.cur_epoch = self.cur_epoch.wrapping_add(1);
        if self.cur_epoch == 0 {
            self.epochs.fill(0);
            self.cur_epoch = 1;
        }
    }

    #[inline(always)]
    pub fn insert(&mut self, x: u32) -> bool {
        let mut h = (x.wrapping_mul(2654435761u32) as usize >> 15) & self.mask;
        let ep = self.cur_epoch;
        unsafe {
            while *self.epochs.get_unchecked(h) == ep {
                if *self.keys.get_unchecked(h) == x { return false; }
                h = (h + 1) & self.mask;
            }
            *self.epochs.get_unchecked_mut(h) = ep;
            *self.keys.get_unchecked_mut(h) = x;
        }
        true
    }

    #[inline(always)]
    pub fn contains(&self, x: u32) -> bool {
        let mut h = (x.wrapping_mul(2654435761u32) as usize >> 15) & self.mask;
        let ep = self.cur_epoch;
        unsafe {
            while *self.epochs.get_unchecked(h) == ep {
                if *self.keys.get_unchecked(h) == x { return true; }
                h = (h + 1) & self.mask;
            }
        }
        false
    }
}

#[inline(always)]
fn apply_prefix_u32(mut x: u32, pref: &[CE]) -> u32 {
    for &ce in pref { x = ce.apply_u32(x); }
    x
}

fn unpack_batch_dedup(n: usize, w: &[u64; 32], count: usize, fset: &mut FastU32Set, out: &mut Vec<u32>) {
    for k in 0..count {
        let mut y = 0u32;
        for b in 0..n {
            y |= (((w[b] >> k) & 1) as u32) << b;
        }
        if fset.insert(y) { out.push(y); }
    }
}

pub fn compute_prefix_states(n: usize, mode: Mode, sym: bool, prefix: &[CE]) -> (Vec<u32>, Vec<u32>) {
    match mode {
        Mode::Sort => {
            let states = if n <= 22 {
                let mut seen = vec![0u8; 1usize << n];
                let mut out = Vec::new();
                let mut batch = [0u32; 64];
                for base in (0..(1u32 << n)).step_by(64) {
                    for k in 0..64 { batch[k] = base + k as u32; }
                    let w = run_u64_batch(n, &batch, prefix);
                    for k in 0..64 {
                        let mut y = 0u32;
                        for b in 0..n { y |= (((w[b] >> k) & 1) as u32) << b; }
                        if seen[y as usize] == 0 {
                            seen[y as usize] = 1;
                            out.push(y);
                        }
                    }
                }
                out
            } else {
                compute_factorized_prefix_sort(n, prefix)
            };

            let mut fset = FastU32Set::new(states.len() + 64);
            for &x in &states { fset.insert(x); }
            let rev_comp = |x: u32| -> u32 {
                let mut y = 0u32;
                for b in 0..n {
                    if ((x >> b) & 1) == 0 { y |= 1u32 << (n - 1 - b); }
                }
                y
            };
            let is_sym = sym && (n % 2 == 0) && states.iter().all(|&x| fset.contains(rev_comp(x)));
            let filtered = states
                .into_iter()
                .filter(|&x| {
                    let wt = x.count_ones() as usize;
                    wt > 0 && wt < n && x != sorted_target(n, wt) && !(is_sym && wt > n / 2)
                })
                .collect();
            (filtered, Vec::new())
        }
        Mode::Median => {
            let m = n / 2;
            let (w_lo, w_hi, need_hi) = if n % 2 == 1 { (m, m + 1, true) } else { (m - 1, m + 1, !sym) };
            let compress = |wt: usize| -> Vec<u32> {
                if n > 20 {
                    if let Some(fac) = compute_factorized_prefix_weight(n, prefix, wt) {
                        return fac;
                    }
                }
                let raw = gen_weight_slice(n, wt);
                let mut fset = FastU32Set::new(raw.len() / 2 + 256);
                let mut out = Vec::new();
                for ch in raw.chunks(64) {
                    let w = run_u64_batch(n, ch, prefix);
                    unpack_batch_dedup(n, &w, ch.len(), &mut fset, &mut out);
                }
                out
            };
            (compress(w_lo), if need_hi { compress(w_hi) } else { Vec::new() })
        }
    }
}

pub fn compute_factorized_prefix_sort(n: usize, prefix: &[CE]) -> Vec<u32> {
    fn find(par: &mut [usize], mut x: usize) -> usize {
        while par[x] != x { par[x] = par[par[x]]; x = par[x]; }
        x
    }
    let mut best_k = 0usize;
    let mut best_comps: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();
    for k in 1..=prefix.len() {
        let mut par: Vec<usize> = (0..n).collect();
        for &ce in &prefix[..k] {
            let (a, b) = (find(&mut par, ce.i as usize), find(&mut par, ce.j as usize));
            if a != b { par[a] = b; }
        }
        let mut map = BTreeMap::<usize, Vec<usize>>::new();
        for i in 0..n { map.entry(find(&mut par, i)).or_default().push(i); }
        if map.values().map(|v| v.len()).max().unwrap_or(0) <= 18 {
            best_k = k;
            best_comps = map.into_values().collect();
        } else {
            break;
        }
    }

    let mut comps: Vec<(Vec<usize>, Vec<u32>)> = best_comps
        .into_iter()
        .map(|wires| {
            let mut idx_map = [255usize; 32];
            for (li, &w) in wires.iter().enumerate() { idx_map[w] = li; }
            let sub: Vec<CE> = prefix[..best_k]
                .iter()
                .filter(|ce| idx_map[ce.i as usize] != 255)
                .map(|ce| CE::new(idx_map[ce.i as usize], idx_map[ce.j as usize]))
                .collect();
            let mut seen = vec![0u8; 1usize << wires.len()];
            let mut lifted = Vec::new();
            for x in 0..(1u32 << wires.len()) {
                let y = apply_prefix_u32(x, &sub);
                if seen[y as usize] == 0 {
                    seen[y as usize] = 1;
                    let mut mask = 0u32;
                    for (li, &w) in wires.iter().enumerate() {
                        if ((y >> li) & 1) != 0 { mask |= 1u32 << w; }
                    }
                    lifted.push(mask);
                }
            }
            (wires, lifted)
        })
        .collect();

    let mut rem: Vec<CE> = prefix[best_k..].to_vec();
    while comps.len() > 1 {
        let chosen = rem
            .first()
            .and_then(|ce| {
                let c0 = comps.iter().position(|(ws, _)| ws.contains(&(ce.i as usize)))?;
                let c1 = comps.iter().position(|(ws, _)| ws.contains(&(ce.j as usize)))?;
                (c0 != c1).then(|| if c0 < c1 { (c0, c1) } else { (c1, c0) })
            })
            .unwrap_or((0, 1));

        let (ws1, s1) = comps.remove(chosen.1);
        let (mut ws0, s0) = comps.remove(chosen.0);
        ws0.extend(ws1);
        let mut in_w = [false; 32];
        for &w in &ws0 { in_w[w] = true; }
        let (mut now, mut kept, mut blocked) = (Vec::new(), Vec::new(), [false; 32]);
        for ce in rem {
            let (u, v) = (ce.i as usize, ce.j as usize);
            if in_w[u] && in_w[v] && !blocked[u] && !blocked[v] {
                now.push(ce);
            } else {
                if in_w[u] || in_w[v] { blocked[u] = true; blocked[v] = true; }
                kept.push(ce);
            }
        }
        rem = kept;
        let mut fset = FastU32Set::new(s0.len() * s1.len() / 2 + 1024);
        let mut merged = Vec::new();
        for &a in &s0 {
            for &b in &s1 {
                let y = apply_prefix_u32(a | b, &now);
                if fset.insert(y) { merged.push(y); }
            }
        }
        comps.push((ws0, merged));
    }

    let mut cur = comps.pop().unwrap().1;
    if !rem.is_empty() {
        let mut fset = FastU32Set::new(cur.len() + 1024);
        cur.retain_mut(|x| { *x = apply_prefix_u32(*x, &rem); fset.insert(*x) });
    }
    cur
}

/// Exact component-factorized Johnson weight-slice compressor for Median networks (N <= 32).
/// Buckets each component's surviving states by popcount and prunes unreachable weights on merge.
pub fn compute_factorized_prefix_weight(n: usize, prefix: &[CE], target_wt: usize) -> Option<Vec<u32>> {
    fn find(par: &mut [usize], mut x: usize) -> usize {
        while par[x] != x { par[x] = par[par[x]]; x = par[x]; }
        x
    }
    let mut best_k = 0usize;
    let mut best_comps: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();
    for k in 1..=prefix.len() {
        let mut par: Vec<usize> = (0..n).collect();
        for &ce in &prefix[..k] {
            let (a, b) = (find(&mut par, ce.i as usize), find(&mut par, ce.j as usize));
            if a != b { par[a] = b; }
        }
        let mut map = BTreeMap::<usize, Vec<usize>>::new();
        for i in 0..n { map.entry(find(&mut par, i)).or_default().push(i); }
        if map.values().map(|v| v.len()).max().unwrap_or(0) <= 18 {
            best_k = k;
            best_comps = map.into_values().collect();
        } else {
            break;
        }
    }
    if best_k == 0 { return None; }

    let mut comps: Vec<(Vec<usize>, Vec<Vec<u32>>)> = best_comps
        .into_iter()
        .map(|wires| {
            let cw = wires.len();
            let mut idx_map = [255usize; 32];
            for (li, &w) in wires.iter().enumerate() { idx_map[w] = li; }
            let sub: Vec<CE> = prefix[..best_k]
                .iter()
                .filter(|ce| idx_map[ce.i as usize] != 255)
                .map(|ce| CE::new(idx_map[ce.i as usize], idx_map[ce.j as usize]))
                .collect();
            let mut seen = vec![0u8; 1usize << cw];
            let mut by_wt = vec![Vec::new(); cw + 1];
            let max_w = target_wt.min(cw);
            let min_w = target_wt.saturating_sub(n - cw);
            for x in 0..(1u32 << cw) {
                let wt = x.count_ones() as usize;
                if wt < min_w || wt > max_w { continue; }
                let y = apply_prefix_u32(x, &sub);
                if seen[y as usize] == 0 {
                    seen[y as usize] = 1;
                    let mut mask = 0u32;
                    for (li, &w) in wires.iter().enumerate() {
                        if ((y >> li) & 1) != 0 { mask |= 1u32 << w; }
                    }
                    by_wt[wt].push(mask);
                }
            }
            (wires, by_wt)
        })
        .collect();

    let mut rem: Vec<CE> = prefix[best_k..].to_vec();
    while comps.len() > 1 {
        let chosen = rem
            .first()
            .and_then(|ce| {
                let c0 = comps.iter().position(|(ws, _)| ws.contains(&(ce.i as usize)))?;
                let c1 = comps.iter().position(|(ws, _)| ws.contains(&(ce.j as usize)))?;
                (c0 != c1).then(|| if c0 < c1 { (c0, c1) } else { (c1, c0) })
            })
            .unwrap_or((0, 1));

        let (ws1, b1) = comps.remove(chosen.1);
        let (mut ws0, b0) = comps.remove(chosen.0);
        ws0.extend(ws1);
        let new_cw = ws0.len();
        let rem_wires = n - new_cw;
        let min_w = target_wt.saturating_sub(rem_wires);
        let max_w = target_wt.min(new_cw);

        let mut in_w = [false; 32];
        for &w in &ws0 { in_w[w] = true; }
        let (mut now, mut kept, mut blocked) = (Vec::new(), Vec::new(), [false; 32]);
        for ce in rem {
            let (u, v) = (ce.i as usize, ce.j as usize);
            if in_w[u] && in_w[v] && !blocked[u] && !blocked[v] {
                now.push(ce);
            } else {
                if in_w[u] || in_w[v] { blocked[u] = true; blocked[v] = true; }
                kept.push(ce);
            }
        }
        rem = kept;

        let mut merged = vec![Vec::new(); new_cw + 1];
        for w in min_w..=max_w {
            let mut est = 0usize;
            for w0 in 0..b0.len() {
                if w >= w0 && w - w0 < b1.len() { est += b0[w0].len() * b1[w - w0].len(); }
            }
            if est == 0 { continue; }
            if est > 50_000_000 { return None; }
            let mut fset = FastU32Set::new(est + 1024);
            let dst = &mut merged[w];
            for w0 in 0..b0.len() {
                if w < w0 || w - w0 >= b1.len() { continue; }
                let (s0, s1) = (&b0[w0], &b1[w - w0]);
                for &a in s0 {
                    for &b in s1 {
                        let y = apply_prefix_u32(a | b, &now);
                        if fset.insert(y) { dst.push(y); }
                    }
                }
            }
        }
        comps.push((ws0, merged));
    }

    let mut cur = comps.pop()?.1.swap_remove(target_wt);
    if !rem.is_empty() {
        let mut fset = FastU32Set::new(cur.len() + 1024);
        cur.retain_mut(|x| { *x = apply_prefix_u32(*x, &rem); fset.insert(*x) });
    }
    Some(cur)
}

pub fn all_ops(n: usize, sym: bool) -> Vec<Op> {
    let mut ops = Vec::new();
    let mut seen = [[false; 32]; 32];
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

/// Nash Double-Log / Alpha-Fairness constructive generator for initial networks (Sort & Median).
pub fn nash_greedy_complete(
    n: usize,
    mode: Mode,
    sym: bool,
    init1: &[u32],
    init2: &[u32],
    alpha: f64,
    seed: u64,
) -> Vec<Op> {
    let ops = all_ops(n, sym);
    let mut rng = Rng(seed);
    let (mut cur1, mut cur2) = (init1.to_vec(), init2.to_vec());
    let mut fset = FastU32Set::new(cur1.len().max(cur2.len()) + 1024);
    let mut out = Vec::new();
    let mid = n / 2;

    let med_bad1 = |y: u32| -> bool {
        if n % 2 == 1 { ((y >> mid) & 1) != 0 } else { (((y >> (mid - 1)) | (y >> mid)) & 1) != 0 }
    };
    let med_bad2 = |y: u32| -> bool {
        if n % 2 == 1 { ((y >> mid) & 1) == 0 } else { (((y >> (mid - 1)) & (y >> mid)) & 1) == 0 }
    };
    let is_done = |c1: &[u32], c2: &[u32]| match mode {
        Mode::Sort => c1.iter().all(|&x| x == sorted_target(n, x.count_ones() as usize)),
        Mode::Median => c1.iter().all(|&x| !med_bad1(x)) && c2.iter().all(|&x| !med_bad2(x)),
    };

    while !is_done(&cur1, &cur2) && out.len() < n * n {
        let mut cur_w = [0usize; 36];
        for &x in &cur1 { cur_w[x.count_ones() as usize] += 1; }
        let (mut best_score, mut best_cands) = (f64::INFINITY, Vec::new());

        for (oi, &op) in ops.iter().enumerate() {
            fset.reset();
            let (mut changed, mut new_w, mut n1, mut bm1) = (false, [0usize; 36], 0usize, 0usize);
            for &x in &cur1 {
                let y = op.apply_u32(x);
                changed |= y != x;
                if fset.insert(y) {
                    n1 += 1;
                    if mode == Mode::Sort { new_w[y.count_ones() as usize] += 1; }
                    else if med_bad1(y) { bm1 += 1; }
                }
            }
            let (mut n2, mut bm2) = (0usize, 0usize);
            if !cur2.is_empty() {
                fset.reset();
                for &x in &cur2 {
                    let y = op.apply_u32(x);
                    changed |= y != x;
                    if fset.insert(y) {
                        n2 += 1;
                        if med_bad2(y) { bm2 += 1; }
                    }
                }
            }
            if !changed { continue; }

            let score = match mode {
                Mode::Sort => {
                    let mut s = 0.0f64;
                    for w in 1..n {
                        if cur_w[w] > 1 {
                            let (lc, ln) = (((cur_w[w] + 1) as f64).ln(), ((new_w[w] + 1) as f64).ln());
                            s += (ln - lc) / lc.powf(1.0 - alpha);
                        }
                    }
                    s / (op.nce() as f64)
                }
                Mode::Median => {
                    let p = ((n1 + 1) as f64).ln() + ((n2 + 1) as f64).ln()
                        + 0.35 * (((bm1 + 1) as f64).ln() + ((bm2 + 1) as f64).ln());
                    (p - (((cur1.len() + 1) as f64).ln() + ((cur2.len() + 1) as f64).ln())) / (op.nce() as f64)
                }
            };
            if score < best_score - 1e-11 {
                best_score = score;
                best_cands.clear();
                best_cands.push(oi);
            } else if (score - best_score).abs() <= 1e-11 {
                best_cands.push(oi);
            }
        }
        if best_cands.is_empty() { break; }
        let chosen = ops[best_cands[rng.usize(best_cands.len())]];
        out.push(chosen);
        fset.reset();
        cur1.retain_mut(|x| { *x = chosen.apply_u32(*x); fset.insert(*x) });
        if !cur2.is_empty() {
            fset.reset();
            cur2.retain_mut(|x| { *x = chosen.apply_u32(*x); fset.insert(*x) });
        }
    }
    out
}

/// Explore antipodal-symmetric Q_4 x Q_4 + Layer-5 involution prefixes on N=32.
pub fn hunt_n32_prefixes(trials: usize, seed: u64) -> Vec<(usize, Vec<CE>, Vec<u32>)> {
    let half_a: [usize; 16] = std::array::from_fn(|k| 2 * k);
    let mut q4 = Vec::with_capacity(32);
    for stride in [1usize, 2, 4, 8] {
        for base in (0..16).step_by(stride * 2) {
            for off in 0..stride { q4.push((base + off, base + off + stride)); }
        }
    }
    let mut pref64 = Vec::with_capacity(64);
    for &(u, v) in &q4 {
        let (a1, a2) = (half_a[u], half_a[v]);
        pref64.push(CE::new(a1, a2));
        pref64.push(CE::new(31 - a2, 31 - a1));
    }
    let q4_ce: Vec<CE> = q4.iter().map(|&(u, v)| CE::new(u, v)).collect();
    let (mut states_a, mut seen16) = (Vec::new(), vec![0u8; 65536]);
    for x in 0..65536u32 {
        let y = apply_prefix_u32(x, &q4_ce);
        if seen16[y as usize] == 0 {
            seen16[y as usize] = 1;
            let mut m = 0u32;
            for k in 0..16 { if ((y >> k) & 1) != 0 { m |= 1u32 << half_a[k]; } }
            states_a.push(m);
        }
    }
    let states_b: Vec<u32> = states_a
        .iter()
        .map(|&x| {
            let mut y = 0u32;
            for &w in &half_a { if ((x >> w) & 1) == 0 { y |= 1u32 << (31 - w); } }
            y
        })
        .collect();
    let mut prod = Vec::with_capacity(states_a.len() * states_b.len());
    for &a in &states_a {
        for &b in &states_b { prod.push(a | b); }
    }

    let mut rng = Rng(seed);
    let mut fset = FastU32Set::new(prod.len());
    let (mut results, mut seen_sz) = (Vec::<(usize, Vec<CE>, Vec<u32>)>::new(), HashSet::new());

    for t in 0..trials {
        let mut pi = [0usize; 16];
        if t == 0 {
            for u in 0..16 { pi[u] = 15 - u; }
        } else {
            let mut free: [usize; 16] = std::array::from_fn(|i| i);
            for i in (1..16).rev() { free.swap(i, rng.usize(i + 1)); }
            let mut idx = 0;
            while idx < 16 {
                if idx + 1 < 16 && rng.usize(100) < 75 {
                    let (u, v) = (free[idx], free[idx + 1]);
                    pi[u] = v; pi[v] = u; idx += 2;
                } else {
                    pi[free[idx]] = free[idx]; idx += 1;
                }
            }
        }
        let l5: Vec<CE> = (0..16).map(|u| CE::new(2 * u, 31 - 2 * pi[u])).collect();
        fset.reset();
        let out: Vec<u32> = prod.iter().filter_map(|&x| {
            let y = apply_prefix_u32(x, &l5);
            fset.insert(y).then_some(y)
        }).collect();
        let sz = out.len();
        if (results.len() < 8 || sz < results.last().unwrap().0) && seen_sz.insert(sz) {
            let mut full80 = pref64.clone();
            full80.extend(l5);
            results.push((sz, full80, out));
            results.sort_by_key(|r| r.0);
            results.truncate(8);
        }
    }
    results
}
