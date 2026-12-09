//! Hardware-Exact CPU Crossbar & Branchless Half-CE Synthesizer (`crossbar-forge`).
//!
//! Formally synthesizes and exhaustively verifies (`2^N` SWAR or exact CaDiCaL Tseitin UNSAT)
//! comparator networks across four real CPU hardware architectures:
//!
//! 1. **AVX-512 Masked `1x16` & `vpermt2d` `2x16=32` Crossbar**:
//!    Zero-blend single-register `vpshufd` + `vshufi32x4` / `vpermd` networks using merge-masked
//!    `vpminsd{k}` / `vpmaxsd{k}`, plus dual-register `vpermt2d` 32->16 universal crossbar
//!    networks with free vertical `vpminsd`/`vpmaxsd` rounds.
//! 2. **ARM64 NEON Exact Register Bus (`2x4=8` & `4x4=16`)**:
//!    Models ONLY genuine AArch64 NEON 4x32-bit permute instructions (`vrev64`, `vext #1/#2/#3`,
//!    `vtrn1/2`, `vzip1/2`, `vuzp1/2`, `vtrn1/2_64`) with zero `vbsl` blends and exact UNSAT
//!    lower bounds on permute instruction count.
//! 3. **Zero-Blend Cayley & Sorted-Invariant Streaming Top-N (`AVX2` / `AVX-512`)**:
//!    Synthesizes streaming absorption kernels (`Sorted(L) + Unsorted(L) -> Top-K / SortedTop-K`)
//!    and constructs the 7-shuffle, 1-cross-128b, zero-blend `4x8 -> Top-8` Cayley filter.
//! 4. **AlphaDev-Plus Scalar Branchless Half-CE (`2F + H`) & Monotone `min`/`max` DAG**:
//!    Directly minimizes exact `2F + H` scalar `min`/`max` (`cmov`) instruction count with
//!    backwards dead-wire Half-CE pruning and exact UNSAT lower bounds.

pub use super::common::{SatOutcome, SelectionTask as CrossbarTask};
use super::common::{
    cegis_loop, low_mask_u64, scan_exhaustive_64, verify_ces_tseitin_outcome, VerifyOutcome,
};
use crate::json::write_file_creating_parents;
use crate::network::Rng;
use crate::sat::{FLit, Sat};
use std::path::Path;
use std::time::{Duration, Instant};

/// Non-identity 4-lane involutions representable by a single 1-cycle `vpshufd` instruction.
pub const VPSHUFD_INVS: [[usize; 4]; 9] = [
    [1, 0, 2, 3],
    [2, 1, 0, 3],
    [3, 1, 2, 0],
    [0, 2, 1, 3],
    [0, 3, 2, 1],
    [0, 1, 3, 2],
    [1, 0, 3, 2],
    [2, 3, 0, 1],
    [3, 2, 1, 0],
];

/// Output wire liveness bitmap for any `CrossbarTask` (shared across AVX-512 & Half-CE analysis).
fn task_live_outputs(n: usize, task: CrossbarTask) -> Vec<bool> {
    let mut live = vec![false; n];
    match task {
        CrossbarTask::Sort | CrossbarTask::Trimmed(_) => live.fill(true),
        CrossbarTask::TopK(k) | CrossbarTask::SortedTopK(k) => live[..k.min(n)].fill(true),
        CrossbarTask::Median => {
            let m = n / 2;
            live[m] = true;
            if n % 2 == 0 {
                live[m - 1] = true;
            }
        }
    }
    live
}

/// Fast 64-way SWAR exhaustive verifier (`N <= 16`) with non-panicking Tseitin fallback (`N > 16`).
fn find_counterexamples_outcome(
    n: usize,
    task: CrossbarTask,
    ces: &[(usize, usize)],
    sorted_prefix: usize,
    max_found: usize,
    timeout_ms: u64,
) -> Result<Vec<u64>, ()> {
    task.validate(n);
    assert!(sorted_prefix <= n, "sorted_prefix {sorted_prefix} exceeds N={n}");

    if sorted_prefix > 0 && n - sorted_prefix <= 16 {
        let eval_one = |x: u64| -> u64 {
            let mut y = x;
            for &(lo, hi) in ces {
                if ((y >> lo) & 1) > ((y >> hi) & 1) {
                    y ^= (1u64 << lo) | (1u64 << hi);
                }
            }
            y
        };
        let rem = n - sorted_prefix;
        let total_rem = 1u64 << rem;
        let mut bad = Vec::new();
        for z0 in 0..=sorted_prefix {
            let o0 = sorted_prefix - z0;
            let pref = if o0 == 0 { 0u64 } else { low_mask_u64(o0) << z0 };
            for r in 0..total_rem {
                let hi_part = if sorted_prefix < 64 { r << sorted_prefix } else { 0 };
                let x = pref | hi_part;
                if !task.check_output(n, x, eval_one(x)) {
                    bad.push(x);
                    if bad.len() >= max_found {
                        return Ok(bad);
                    }
                }
            }
        }
        return Ok(bad);
    }

    if sorted_prefix == 0 && n <= 16 {
        return Ok(scan_exhaustive_64(
            n,
            max_found,
            |inp, out| {
                out[..n].copy_from_slice(&inp[..n]);
                for &(lo, hiw) in ces {
                    let (a, b) = (out[lo], out[hiw]);
                    out[lo] = a & b;
                    out[hiw] = a | b;
                }
            },
            |inp, out| task.check_bad_64(n, inp, out),
        ));
    }

    match verify_ces_tseitin_outcome(n, task, ces, sorted_prefix, timeout_ms.clamp(1, 60_000)) {
        VerifyOutcome::Valid => Ok(Vec::new()),
        VerifyOutcome::Cex(x) => Ok(vec![x]),
        VerifyOutcome::Timeout => Err(()),
    }
}

// ============================================================================
// TRACK 1: AVX-512 Masked `1x16` Crossbar Synthesizer
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Avx512MaskLayer {
    pub kind: &'static str,
    pub perm: Vec<usize>,
    pub k_min: u16,
    pub k_max: u16,
    pub ces: Vec<(usize, usize)>,
}

/// Classifies a 16-lane CE layer (`vpshufd`, `vshufi32x4`, or `vpermd`) and computes exact
/// backwards-live AVX-512 merge masks `k_min` and `k_max` (0 blends!).
pub fn analyze_avx512_1x16_layers(
    task: CrossbarTask,
    layers: &[Vec<(usize, usize)>],
) -> Vec<Avx512MaskLayer> {
    const N: usize = 16;
    let d = layers.len();
    let mut live = task_live_outputs(N, task);

    let mut k_mins = vec![0u16; d];
    let mut k_maxs = vec![0u16; d];
    for l in (0..d).rev() {
        let (mut mlo, mut mhi) = (0u16, 0u16);
        for &(lo, hi) in &layers[l] {
            if live[lo] {
                mlo |= 1u16 << lo;
            }
            if live[hi] {
                mhi |= 1u16 << hi;
            }
        }
        k_mins[l] = mlo;
        k_maxs[l] = mhi;
        for &(lo, hi) in &layers[l] {
            if live[lo] || live[hi] {
                live[lo] = true;
                live[hi] = true;
            }
        }
    }

    let mut out = Vec::with_capacity(d);
    for (l, ly) in layers.iter().enumerate() {
        let matched = VPSHUFD_INVS
            .iter()
            .find(|inv| ly.iter().all(|&(a, b)| a / 4 == b / 4 && inv[a % 4] == b % 4));
        if let Some(inv) = matched {
            let perm: Vec<usize> = (0..N).map(|i| (i / 4) * 4 + inv[i % 4]).collect();
            out.push(Avx512MaskLayer {
                kind: "vpshufd",
                perm,
                k_min: k_mins[l],
                k_max: k_maxs[l],
                ces: ly.clone(),
            });
        } else {
            let mut perm: Vec<usize> = (0..N).collect();
            for &(a, b) in ly {
                perm[a] = b;
                perm[b] = a;
            }
            let is_block = (0..4).all(|blk| {
                let dst = perm[blk * 4] / 4;
                (0..4).all(|o| perm[blk * 4 + o] == dst * 4 + o)
            });
            out.push(Avx512MaskLayer {
                kind: if is_block { "vshufi32x4" } else { "vpermd" },
                perm,
                k_min: k_mins[l],
                k_max: k_maxs[l],
                ces: ly.clone(),
            });
        }
    }
    out
}

pub struct Avx512OneRegConfig {
    pub task: CrossbarTask,
    pub depth: usize,
    pub max_cross: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Synthesizes or proves UNSAT a 16-lane AVX-512 single-register masked network.
pub fn run_avx512_1reg(cfg: &Avx512OneRegConfig) -> SatOutcome<Vec<Avx512MaskLayer>> {
    const N: usize = 16;
    cfg.task.validate(N);
    let d = cfg.depth;
    let deadline = Instant::now() + Duration::from_secs(cfg.timeout_sec);
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut g = vec![vec![vec![0i32; N]; N]; d];
    let mut idle = vec![vec![0i32; N]; d];
    let mut is_cross = vec![0i32; d];

    for l in 0..d {
        is_cross[l] = sat.new_var();
        let intra_sel: Vec<i32> = (0..VPSHUFD_INVS.len()).map(|_| sat.new_var()).collect();
        let mut modes = vec![is_cross[l]];
        modes.extend_from_slice(&intra_sel);
        sat.encode_exactly_one(&modes);

        for (i, row) in g[l].iter_mut().enumerate() {
            for (j, slot) in row.iter_mut().enumerate() {
                if i != j {
                    *slot = sat.new_var();
                }
            }
        }
        for w in 0..N {
            idle[l][w] = sat.new_var();
            let mut inc = vec![idle[l][w]];
            for o in 0..N {
                if o != w {
                    inc.push(g[l][w][o]);
                    inc.push(g[l][o][w]);
                }
            }
            sat.encode_exactly_one(&inc);
        }
        // Compact intra/cross gating: 1 clause per directed gate (240 clauses/layer vs 2,016!)
        for i in 0..N {
            for (j, &g_ij) in g[l][i].iter().enumerate().take(N) {
                if i == j {
                    continue;
                }
                let mut cl = vec![-g_ij, is_cross[l]];
                if i / 4 == j / 4 {
                    for (ki, inv) in VPSHUFD_INVS.iter().enumerate() {
                        if inv[i % 4] == j % 4 {
                            cl.push(intra_sel[ki]);
                        }
                    }
                }
                sat.add_clause(&cl);
            }
        }
    }
    sat.encode_at_most_k(&is_cross, cfg.max_cross);

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..N)
            .map(|w| if ((x >> w) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..N).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..N {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for o in 0..N {
                    if o != w {
                        sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                        sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                    }
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(N, sat, x, &cur);
    };

    let mut seeds = vec![
        0x000Fu64, 0x00F0, 0x0F00, 0xF000, 0x00FF, 0xFF00, 0x0F0F, 0xF0F0, 0x0001, 0x0010, 0x0100,
        0x1000, 0xFFFE, 0xFFEF, 0xFEFF, 0xEFFF,
    ];
    let mut rng = Rng::new(0x1234_5678_9abc_def0);
    for _ in 0..36 {
        let x = rng.next() & 0xFFFF;
        if x != 0 && x != 0xFFFF {
            seeds.push(x);
        }
    }
    seeds.sort_unstable();
    seeds.dedup();
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    match cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            let mut layers = Vec::with_capacity(d);
            let mut flat = Vec::new();
            for layer_g in g.iter().take(d) {
                let mut ly = Vec::new();
                for (i, row) in layer_g.iter().enumerate() {
                    for (j, &gv) in row.iter().enumerate() {
                        if i != j && sat.val_true(gv) {
                            ly.push((i, j));
                            flat.push((i, j));
                        }
                    }
                }
                layers.push(ly);
            }
            (layers, flat)
        },
        |(_, flat)| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            find_counterexamples_outcome(N, cfg.task, flat, 0, 16, rem_ms)
        },
        add_example,
    ) {
        SatOutcome::Sat((layers, _)) => {
            let analyzed = analyze_avx512_1x16_layers(cfg.task, &layers);
            if let Some(ref p) = cfg.out_path {
                save_avx512_1x16_json(Path::new(p), cfg.task, &analyzed);
            }
            SatOutcome::Sat(analyzed)
        }
        SatOutcome::Unsat => SatOutcome::Unsat,
        SatOutcome::Timeout => SatOutcome::Timeout,
    }
}

fn save_avx512_1x16_json(path: &Path, task: CrossbarTask, layers: &[Avx512MaskLayer]) {
    let n_cross = layers.iter().filter(|l| l.kind != "vpshufd").count();
    let half_layers = layers.iter().filter(|l| l.k_min == 0 || l.k_max == 0).count();
    let total_ces: usize = layers.iter().map(|l| l.ces.len()).sum();
    let mut s = format!(
        "{{\n  \"model\": \"avx512-1reg-masked\",\n  \"isa\": \"AVX-512\",\n  \"lanes\": 16,\n  \"n\": 16,\n  \"task\": \"{}\",\n  \"depth\": {},\n  \"cross_128b\": {n_cross},\n  \"intra_vpshufd\": {},\n  \"blends\": 0,\n  \"masked_half_layers\": {half_layers},\n  \"ces\": {total_ces},\n  \"verified\": \"exhaustive_2_16\",\n  \"layers\": [\n",
        task.label(),
        layers.len(),
        layers.len() - n_cross
    );
    for (li, ly) in layers.iter().enumerate() {
        let pairs: Vec<String> = ly.ces.iter().map(|&(a, b)| format!("[{a},{b}]")).collect();
        let comma = if li + 1 < layers.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"layer\": {li}, \"kind\": \"{}\", \"perm\": {:?}, \"k_min\": \"0x{:x}\", \"k_max\": \"0x{:x}\", \"ces\": [{}]}}{comma}\n",
            ly.kind, ly.perm, ly.k_min, ly.k_max, pairs.join(",")
        ));
    }
    s.push_str("  ]\n}\n");
    write_file_creating_parents(path, &s).expect("failed to write avx512-1reg JSON");
}

// ============================================================================
// TRACK 2: ARM64 NEON Exact Register-Bus Synthesizer (`NEON_2x4`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NeonOp8 {
    pub name: &'static str,
    pub cost: usize,
    pub perm: [usize; 8],
}

pub const NEON_OPS_8: [NeonOp8; 16] = [
    NeonOp8 { name: "id", cost: 0, perm: [0, 1, 2, 3, 4, 5, 6, 7] },
    NeonOp8 { name: "r1_rev64", cost: 1, perm: [0, 1, 2, 3, 5, 4, 7, 6] },
    NeonOp8 { name: "r1_ext1", cost: 1, perm: [0, 1, 2, 3, 5, 6, 7, 4] },
    NeonOp8 { name: "r1_ext2", cost: 1, perm: [0, 1, 2, 3, 6, 7, 4, 5] },
    NeonOp8 { name: "r1_ext3", cost: 1, perm: [0, 1, 2, 3, 7, 4, 5, 6] },
    NeonOp8 { name: "r0_rev64", cost: 1, perm: [1, 0, 3, 2, 4, 5, 6, 7] },
    NeonOp8 { name: "r0_ext1", cost: 1, perm: [1, 2, 3, 0, 4, 5, 6, 7] },
    NeonOp8 { name: "r0_ext2", cost: 1, perm: [2, 3, 0, 1, 4, 5, 6, 7] },
    NeonOp8 { name: "r0_ext3", cost: 1, perm: [3, 0, 1, 2, 4, 5, 6, 7] },
    NeonOp8 { name: "trn32", cost: 2, perm: [0, 4, 2, 6, 1, 5, 3, 7] },
    NeonOp8 { name: "zip32", cost: 2, perm: [0, 4, 1, 5, 2, 6, 3, 7] },
    NeonOp8 { name: "uzp32", cost: 2, perm: [0, 2, 4, 6, 1, 3, 5, 7] },
    NeonOp8 { name: "trn64", cost: 2, perm: [0, 1, 4, 5, 2, 3, 6, 7] },
    NeonOp8 { name: "ext1", cost: 2, perm: [1, 2, 3, 4, 5, 6, 7, 0] },
    NeonOp8 { name: "ext2", cost: 2, perm: [2, 3, 4, 5, 6, 7, 0, 1] },
    NeonOp8 { name: "ext3", cost: 2, perm: [3, 4, 5, 6, 7, 0, 1, 2] },
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Neon2x4Step {
    pub op_idx: usize,
    pub minmax: bool,
}

pub struct Neon2x4Config {
    pub task: CrossbarTask,
    pub steps: usize,
    pub max_perms: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Exhaustively verifies a zero-blend `NEON_2x4` schedule across all `2^8 = 256` inputs (SWAR!).
pub fn verify_neon_2x4_exhaustive(task: CrossbarTask, plan: &[Neon2x4Step]) -> Vec<u64> {
    scan_exhaustive_64(
        8,
        16,
        |inp, out| {
            out[..8].copy_from_slice(&inp[..8]);
            let mut p = [0u64; 8];
            for st in plan {
                let perm = &NEON_OPS_8[st.op_idx].perm;
                for i in 0..8 {
                    p[i] = out[perm[i]];
                }
                if st.minmax {
                    for i in 0..4 {
                        let (a, b) = (p[i], p[i + 4]);
                        out[i] = a & b;
                        out[i + 4] = a | b;
                    }
                } else {
                    out[..8].copy_from_slice(&p);
                }
            }
        },
        |inp, out| task.check_bad_64(8, inp, out),
    )
}

/// Synthesizes or proves UNSAT a zero-blend `NEON_2x4` register-bus network.
pub fn run_neon_2x4(cfg: &Neon2x4Config) -> SatOutcome<Vec<Neon2x4Step>> {
    const N: usize = 8;
    const M: usize = NEON_OPS_8.len();
    cfg.task.validate(N);
    if cfg.steps == 0 {
        return if verify_neon_2x4_exhaustive(cfg.task, &[]).is_empty() {
            SatOutcome::Sat(Vec::new())
        } else {
            SatOutcome::Unsat
        };
    }

    let deadline = Instant::now() + Duration::from_secs(cfg.timeout_sec);
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut sel = vec![vec![0i32; M]; cfg.steps];
    let mut cmp = vec![0i32; cfg.steps];
    let mut cost_bits = Vec::with_capacity(cfg.steps * 2);

    for t in 0..cfg.steps {
        for slot in &mut sel[t] {
            *slot = sat.new_var();
        }
        sat.encode_exactly_one(&sel[t]);
        cmp[t] = sat.new_var();

        let (c1, c2) = (sat.new_var(), sat.new_var());
        for (m, op) in NEON_OPS_8.iter().enumerate() {
            match op.cost {
                0 => {
                    sat.add_clause(&[-sel[t][m], -c1]);
                    sat.add_clause(&[-sel[t][m], -c2]);
                }
                1 => {
                    sat.add_clause(&[-sel[t][m], c1]);
                    sat.add_clause(&[-sel[t][m], -c2]);
                }
                _ => {
                    sat.add_clause(&[-sel[t][m], c1]);
                    sat.add_clause(&[-sel[t][m], c2]);
                }
            }
        }
        cost_bits.push(c1);
        cost_bits.push(c2);
        sat.add_clause(&[-sel[t][0], cmp[t]]);
    }
    sat.add_clause(&[sel[0][0]]);
    sat.add_clause(&[cmp[0]]);
    sat.encode_at_most_k(&cost_bits, cfg.max_perms);

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..N)
            .map(|i| if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for t in 0..cfg.steps {
            let p: Vec<FLit> = if t == 0 {
                cur.clone()
            } else {
                let pv: Vec<FLit> = (0..N).map(|_| FLit::Lit(sat.new_var())).collect();
                for (m, op) in NEON_OPS_8.iter().enumerate() {
                    let sv = FLit::Lit(sel[t][m]);
                    for i in 0..N {
                        sat.encode_imp_eq(sv, pv[i], cur[op.perm[i]]);
                    }
                }
                pv
            };
            let mut nxt = vec![FLit::False; N];
            if t == 0 {
                for i in 0..4 {
                    nxt[i] = sat.mk_and(p[i], p[i + 4]);
                    nxt[i + 4] = sat.mk_or(p[i], p[i + 4]);
                }
            } else {
                let cv = FLit::Lit(cmp[t]);
                for i in 0..4 {
                    let (a, b) = (p[i], p[i + 4]);
                    if a == b {
                        nxt[i] = a;
                        nxt[i + 4] = b;
                    } else {
                        let (n0, n1) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
                        sat.encode_imp_and(cv, n0, a, b);
                        sat.encode_imp_or(cv, n1, a, b);
                        sat.encode_imp_eq(cv.neg(), n0, a);
                        sat.encode_imp_eq(cv.neg(), n1, b);
                        nxt[i] = n0;
                        nxt[i + 4] = n1;
                    }
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(N, sat, x, &cur);
    };

    const SEEDS: [u64; 24] = [
        0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x0F, 0xF0, 0x33, 0xCC, 0x55, 0xAA, 0x3C,
        0xC3, 0x07, 0xE0, 0x1C, 0x70, 0xFE, 0xEF, 0xBF, 0x7F,
    ];
    for &x in &SEEDS {
        add_example(&mut sat, x);
    }

    let out = cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            (0..cfg.steps)
                .map(|t| Neon2x4Step {
                    op_idx: (0..M).find(|&m| sat.val_true(sel[t][m])).unwrap_or(0),
                    minmax: sat.val_true(cmp[t]),
                })
                .collect::<Vec<_>>()
        },
        |plan| Ok(verify_neon_2x4_exhaustive(cfg.task, plan)),
        add_example,
    );
    if let SatOutcome::Sat(ref plan) = out {
        if let Some(ref p) = cfg.out_path {
            save_neon_2x4_json(Path::new(p), cfg.task, plan);
        }
    }
    out
}

fn save_neon_2x4_json(path: &Path, task: CrossbarTask, plan: &[Neon2x4Step]) {
    let tot_p: usize = plan.iter().map(|s| NEON_OPS_8[s.op_idx].cost).sum();
    let tot_cmp = plan.iter().filter(|s| s.minmax).count();
    let mut s = format!(
        "{{\n  \"model\": \"neon-2x4-bus\",\n  \"isa\": \"ARM64_NEON\",\n  \"lanes\": 4,\n  \"regs\": 2,\n  \"n\": 8,\n  \"task\": \"{}\",\n  \"steps_count\": {},\n  \"neon_perm_insns\": {tot_p},\n  \"minmax_rounds\": {tot_cmp},\n  \"blends\": 0,\n  \"total_vector_insns\": {},\n  \"verified\": \"exhaustive_2_8\",\n  \"steps\": [\n",
        task.label(),
        plan.len(),
        tot_p + 2 * tot_cmp
    );
    for (t, st) in plan.iter().enumerate() {
        let op = &NEON_OPS_8[st.op_idx];
        let comma = if t + 1 < plan.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"step\": {t}, \"op\": \"{}\", \"perm_insns\": {}, \"minmax\": {}, \"perm\": {:?}}}{comma}\n",
            op.name, op.cost, st.minmax, op.perm
        ));
    }
    s.push_str("  ]\n}\n");
    write_file_creating_parents(path, &s).expect("failed to write neon-2x4 JSON");
}

// ============================================================================
// TRACK 3: Zero-Blend Cayley & Sorted-Invariant Streaming Top-N Engine
// ============================================================================

/// Constructs the exact 32-wire CE representation of the **Zero-Blend `4x8 -> Top-8` AVX2
/// Cayley Register-Batched Filter** (ONLY 7 shuffles = 6 `vpshufd` + 1 `vperm2i128`, 0 blends!).
pub fn build_zero_blend_cayley_4x8_topk8_ces() -> Vec<(usize, usize)> {
    const CE4: [(usize, usize); 5] = [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)];
    const ROT1_INTRA: [usize; 8] = [1, 2, 3, 0, 5, 6, 7, 4];
    const SWAP128: [usize; 8] = [4, 5, 6, 7, 0, 1, 2, 3];

    let mut ces = Vec::with_capacity(240);
    let mut w: [usize; 32] = std::array::from_fn(|i| i);

    for &(a, b) in &CE4 {
        for i in 0..8 {
            ces.push((w[a * 8 + i], w[b * 8 + i]));
        }
    }
    for t in 1..8 {
        let p = if t == 4 { &SWAP128 } else { &ROT1_INTRA };
        let nw: [usize; 8] = std::array::from_fn(|i| w[p[i]]);
        w[..8].copy_from_slice(&nw);
        for r in 1..=3 {
            for i in 0..8 {
                ces.push((w[i], w[r * 8 + i]));
            }
        }
    }
    ces
}

/// Constructs the exact AVX2 streaming `Sorted(8) + Unsorted(8) -> Top-8` (6 shfl, 1 cross)
/// and `Sorted(8) + Unsorted(8) -> SortedTop-8` (9 shfl, 2 cross) networks.
pub fn build_stream_avx2_sorted8_plus_8(sorted_output: bool) -> Vec<(usize, usize)> {
    let mut ces = vec![
        (10, 8), (11, 9), (14, 12), (15, 13),
        (9, 8), (11, 10), (13, 12), (15, 14),
        (10, 9), (14, 13),
        (15, 8), (14, 9), (13, 10), (12, 11),
        (10, 8), (11, 9), (14, 12), (15, 13),
        (9, 8), (11, 10), (13, 12), (15, 14),
        (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15),
    ];
    if sorted_output {
        ces.extend_from_slice(&[
            (0, 4), (1, 5), (2, 6), (3, 7),
            (0, 2), (1, 3), (4, 6), (5, 7),
            (0, 1), (2, 3), (4, 5), (6, 7),
        ]);
    }
    ces
}

// ============================================================================
// TRACK 4: AlphaDev-Plus Scalar Branchless Half-CE (`2F + H`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HalfCeMode {
    Dead,
    MinOnly,
    MaxOnly,
    Full,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HalfCeAnalysis {
    pub full_ces: usize,
    pub half_ces: usize,
    pub ops_2f_h: usize,
    pub depth: usize,
    pub modes: Vec<HalfCeMode>,
}

/// Exact backwards dead-wire Half-CE liveness analysis computing `2F + H` scalar `min`/`max` ops.
pub fn analyze_half_ce(n: usize, task: CrossbarTask, ces: &[(usize, usize)]) -> HalfCeAnalysis {
    let mut live = task_live_outputs(n, task);
    let mut modes = vec![HalfCeMode::Dead; ces.len()];
    let (mut full_ces, mut half_ces) = (0usize, 0usize);
    for k in (0..ces.len()).rev() {
        let (a, b) = ces[k];
        let (la, lb) = (live[a], live[b]);
        modes[k] = match (la, lb) {
            (true, true) => {
                full_ces += 1;
                HalfCeMode::Full
            }
            (true, false) => {
                half_ces += 1;
                HalfCeMode::MinOnly
            }
            (false, true) => {
                half_ces += 1;
                HalfCeMode::MaxOnly
            }
            (false, false) => HalfCeMode::Dead,
        };
        if la || lb {
            live[a] = true;
            live[b] = true;
        }
    }

    let mut wd = vec![0usize; n];
    let mut depth = 0usize;
    for (k, &(a, b)) in ces.iter().enumerate() {
        if modes[k] == HalfCeMode::Dead {
            continue;
        }
        let d = wd[a].max(wd[b]) + 1;
        if matches!(modes[k], HalfCeMode::Full | HalfCeMode::MinOnly) {
            wd[a] = d;
        }
        if matches!(modes[k], HalfCeMode::Full | HalfCeMode::MaxOnly) {
            wd[b] = d;
        }
        depth = depth.max(d);
    }

    HalfCeAnalysis {
        full_ces,
        half_ces,
        ops_2f_h: 2 * full_ces + half_ces,
        depth,
        modes,
    }
}

pub struct HalfCeConfig {
    pub n: usize,
    pub task: CrossbarTask,
    pub depth: usize,
    pub max_ops: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Synthesizes or proves UNSAT a layered comparator network with exact `2F + H <= max_ops`.
pub fn run_half_ce_layered(
    cfg: &HalfCeConfig,
) -> SatOutcome<(Vec<(usize, usize)>, HalfCeAnalysis)> {
    let (n, d) = (cfg.n, cfg.depth);
    cfg.task.validate(n);
    let deadline = Instant::now() + Duration::from_secs(cfg.timeout_sec);
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut g = vec![vec![vec![0i32; n]; n]; d];
    let mut idle = vec![vec![0i32; n]; d];
    let mut live = vec![vec![0i32; n]; d + 1];
    let mut op_bits = Vec::with_capacity(d * n);

    for row in &mut live {
        for slot in row.iter_mut() {
            *slot = sat.new_var();
        }
    }
    let out_live = task_live_outputs(n, cfg.task);
    for (w, &lv) in live[d].iter().enumerate() {
        sat.add_clause(&[if out_live[w] { lv } else { -lv }]);
    }

    for l in 0..d {
        for (a, row) in g[l].iter_mut().enumerate().take(n) {
            for slot in row.iter_mut().take(n).skip(a + 1) {
                *slot = sat.new_var();
            }
        }
        for w in 0..n {
            idle[l][w] = sat.new_var();
            let mut inc = vec![idle[l][w]];
            for &gv in g[l][w].iter().take(n).skip(w + 1) {
                inc.push(gv);
            }
            for row in g[l].iter().take(w) {
                inc.push(row[w]);
            }
            sat.encode_exactly_one(&inc);

            let used = sat.new_var();
            sat.add_clause(&[-used, -idle[l][w]]);
            sat.add_clause(&[-used, live[l + 1][w]]);
            sat.add_clause(&[used, idle[l][w], -live[l + 1][w]]);
            op_bits.push(used);

            sat.encode_imp_eq(FLit::Lit(idle[l][w]), FLit::Lit(live[l][w]), FLit::Lit(live[l + 1][w]));
        }
        for a in 0..n {
            for b in (a + 1)..n {
                let gv = g[l][a][b];
                sat.add_clause(&[-gv, -live[l + 1][a], live[l][a]]);
                sat.add_clause(&[-gv, -live[l + 1][b], live[l][a]]);
                sat.add_clause(&[-gv, -live[l][a], live[l + 1][a], live[l + 1][b]]);
                sat.add_clause(&[-gv, -live[l + 1][a], live[l][b]]);
                sat.add_clause(&[-gv, -live[l + 1][b], live[l][b]]);
                sat.add_clause(&[-gv, -live[l][b], live[l + 1][a], live[l + 1][b]]);
            }
        }
    }
    sat.encode_at_most_k(&op_bits, cfg.max_ops);

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| if ((x >> w) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..n {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for o in (w + 1)..n {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                }
                for o in 0..w {
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[o], cur[w]);
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(n, sat, x, &cur);
    };

    let mask = low_mask_u64(n);
    let mut seeds = Vec::new();
    if n <= 6 {
        seeds.extend(1..mask);
    } else {
        let mut rng = Rng::new(0x1357_9bdf_2468_ace0);
        for _ in 0..48 {
            let x = rng.next() & mask;
            if x != 0 && x != mask {
                seeds.push(x);
            }
        }
        for i in 0..n {
            seeds.push(1u64 << i);
            seeds.push(mask ^ (1u64 << i));
        }
        seeds.sort_unstable();
        seeds.dedup();
    }
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    match cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            let mut ces = Vec::new();
            for layer_g in g.iter().take(d) {
                for (a, row) in layer_g.iter().enumerate().take(n) {
                    for (b, &gv) in row.iter().enumerate().take(n).skip(a + 1) {
                        if sat.val_true(gv) {
                            ces.push((a, b));
                        }
                    }
                }
            }
            ces
        },
        |ces| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            find_counterexamples_outcome(n, cfg.task, ces, 0, 16, rem_ms)
        },
        add_example,
    ) {
        SatOutcome::Sat(ces) => {
            let st0 = analyze_half_ce(n, cfg.task, &ces);
            let clean: Vec<(usize, usize)> = ces
                .into_iter()
                .zip(st0.modes)
                .filter_map(|(ce, m)| (m != HalfCeMode::Dead).then_some(ce))
                .collect();
            let st = analyze_half_ce(n, cfg.task, &clean);
            if let Some(ref p) = cfg.out_path {
                save_half_ce_json(Path::new(p), n, cfg.task, &clean, &st);
            }
            SatOutcome::Sat((clean, st))
        }
        SatOutcome::Unsat => SatOutcome::Unsat,
        SatOutcome::Timeout => SatOutcome::Timeout,
    }
}

fn save_half_ce_json(
    path: &Path,
    n: usize,
    task: CrossbarTask,
    ces: &[(usize, usize)],
    st: &HalfCeAnalysis,
) {
    let mut s = format!(
        "{{\n  \"model\": \"scalar-halfce\",\n  \"n\": {n},\n  \"task\": \"{}\",\n  \"ces\": {},\n  \"depth\": {},\n  \"full_ces\": {},\n  \"half_ces\": {},\n  \"minmax_ops_2f_h\": {},\n  \"verified\": \"exhaustive_2_{n}\",\n  \"ops\": [\n",
        task.label(),
        ces.len(),
        st.depth,
        st.full_ces,
        st.half_ces,
        st.ops_2f_h
    );
    for (k, &(i, j)) in ces.iter().enumerate() {
        let mstr = match st.modes[k] {
            HalfCeMode::Full => "full",
            HalfCeMode::MinOnly => "min_only",
            HalfCeMode::MaxOnly => "max_only",
            HalfCeMode::Dead => "dead",
        };
        let comma = if k + 1 < ces.len() { "," } else { "" };
        s.push_str(&format!("    {{\"i\": {i}, \"j\": {j}, \"mode\": \"{mstr}\"}}{comma}\n"));
    }
    s.push_str("  ]\n}\n");
    write_file_creating_parents(path, &s).expect("failed to write scalar-halfce JSON");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[inline]
    fn apply_neon_col_sort4_64(w: &mut [u64]) {
        const CE4: [(usize, usize); 5] = [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)];
        for col in 0..4 {
            for &(a, b) in &CE4 {
                let (wa, wb) = (a * 4 + col, b * 4 + col);
                let (va, vb) = (w[wa], w[wb]);
                w[wa] = va & vb;
                w[wb] = va | vb;
            }
        }
    }

    fn verify_neon_4x4_exhaustive(task: CrossbarTask, perms: &[([usize; 16], bool)]) -> Vec<u64> {
        scan_exhaustive_64(
            16,
            16,
            |inp, out| {
                out[..16].copy_from_slice(&inp[..16]);
                apply_neon_col_sort4_64(&mut out[..16]);
                let mut p = [0u64; 16];
                for &(perm, do_cmp) in perms {
                    for i in 0..16 {
                        p[i] = out[perm[i]];
                    }
                    out[..16].copy_from_slice(&p);
                    if do_cmp {
                        apply_neon_col_sort4_64(&mut out[..16]);
                    }
                }
            },
            |inp, out| task.check_bad_64(16, inp, out),
        )
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct MonotoneGate {
        a: usize,
        b: usize,
        is_max: bool,
    }

    fn run_monotone_median_dag(
        n: usize,
        num_gates: usize,
        timeout_sec: u64,
    ) -> SatOutcome<Vec<MonotoneGate>> {
        assert!(n % 2 == 1, "monotone median DAG requires odd N");
        let m = n / 2;
        let t0 = Instant::now();
        let mut sat = Sat::new(timeout_sec * 1000);

        let mut is_max = Vec::with_capacity(num_gates);
        let mut inp1 = Vec::with_capacity(num_gates);
        let mut inp2 = Vec::with_capacity(num_gates);
        for g in 0..num_gates {
            let width = n + g;
            is_max.push(sat.new_var());
            let v1: Vec<i32> = (0..width).map(|_| sat.new_var()).collect();
            let v2: Vec<i32> = (0..width).map(|_| sat.new_var()).collect();
            sat.encode_exactly_one(&v1);
            sat.encode_exactly_one(&v2);
            for (u, &v1u) in v1.iter().enumerate().take(width) {
                for &v2v in v2.iter().take(u + 1) {
                    sat.add_clause(&[-v1u, -v2v]);
                }
            }
            inp1.push(v1);
            inp2.push(v2);
        }

        let total = 1u64 << n;
        for x in 0..total {
            let pc = x.count_ones() as usize;
            if pc != m && pc != m + 1 {
                continue;
            }
            let mut val: Vec<FLit> = (0..n)
                .map(|i| if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False })
                .collect();
            for g in 0..num_gates {
                let width = n + g;
                let (a, b) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
                for u in 0..width {
                    sat.encode_imp_eq(FLit::Lit(inp1[g][u]), a, val[u]);
                    sat.encode_imp_eq(FLit::Lit(inp2[g][u]), b, val[u]);
                }
                let out = FLit::Lit(sat.new_var());
                let mx = FLit::Lit(is_max[g]);
                sat.encode_imp_or(mx, out, a, b);
                sat.encode_imp_and(mx.neg(), out, a, b);
                val.push(out);
            }
            let target = *val.last().unwrap();
            sat.add_fclause(&[if pc > m { target } else { target.neg() }]);
        }

        let elapsed = t0.elapsed().as_millis() as u64;
        sat.set_timeout_ms((timeout_sec * 1000).saturating_sub(elapsed).max(10));
        match sat.solve() {
            20 => return SatOutcome::Unsat,
            10 => {}
            _ => return SatOutcome::Timeout,
        }

        let mut gates = Vec::with_capacity(num_gates);
        for g in 0..num_gates {
            let width = n + g;
            let a = (0..width).find(|&u| sat.val_true(inp1[g][u])).unwrap();
            let b = (0..width).find(|&v| sat.val_true(inp2[g][v])).unwrap();
            gates.push(MonotoneGate {
                a,
                b,
                is_max: sat.val_true(is_max[g]),
            });
        }

        for x in 0..total {
            let mut bits = x;
            for (g, gate) in gates.iter().enumerate() {
                let (va, vb) = ((bits >> gate.a) & 1, (bits >> gate.b) & 1);
                let o = if gate.is_max { va | vb } else { va & vb };
                bits |= o << (n + g);
            }
            let out = ((bits >> (n + num_gates - 1)) & 1) != 0;
            assert_eq!(out, (x.count_ones() as usize) > m);
        }
        SatOutcome::Sat(gates)
    }

    #[test]
    fn test_neon_2x4_topk4_exact_optimal() {
        let unsat = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(4),
            steps: 4,
            max_perms: 2,
            timeout_sec: 10,
            out_path: None,
        });
        assert!(unsat.is_unsat(), "NEON_2x4 TopK4 with <=2 perms must be UNSAT");

        let plan = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(4),
            steps: 4,
            max_perms: 3,
            timeout_sec: 10,
            out_path: None,
        })
        .into_option()
        .expect("NEON_2x4 TopK4 with 3 perms must be SAT");
        assert!(verify_neon_2x4_exhaustive(CrossbarTask::TopK(4), &plan).is_empty());
        let perms: usize = plan.iter().map(|s| NEON_OPS_8[s.op_idx].cost).sum();
        assert_eq!(perms, 3);
    }

    #[test]
    fn test_neon_2x4_topk2_sat_verified() {
        let plan = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(2),
            steps: 5,
            max_perms: 4,
            timeout_sec: 10,
            out_path: None,
        })
        .into_option()
        .expect("NEON_2x4 TopK2 with 4 perms must be SAT");
        assert!(verify_neon_2x4_exhaustive(CrossbarTask::TopK(2), &plan).is_empty());
    }

    #[test]
    fn test_neon_4x4_topk4_and_topk8_verified() {
        let r0_rev64 = [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        let r0_ext2 = [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        let topk4 = [(r0_rev64, true), (r0_ext2, true), (r0_rev64, true)];
        assert!(verify_neon_4x4_exhaustive(CrossbarTask::TopK(4), &topk4).is_empty());

        let r1_ext3 = [0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15];
        let r2_ext1 = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8, 12, 13, 14, 15];
        let r2_ext2 = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15];
        let r1_ext1 = [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11, 12, 13, 14, 15];
        let topk8 = [(r1_ext3, true), (r2_ext1, true), (r2_ext2, true), (r1_ext1, true)];
        assert!(verify_neon_4x4_exhaustive(CrossbarTask::TopK(8), &topk8).is_empty());
    }

    #[test]
    fn test_avx512_1x16_topk4_masked_half_ce() {
        let layers = vec![
            vec![(0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11), (12, 14), (13, 15)],
            vec![(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15)],
            vec![(1, 2), (5, 6), (9, 10), (13, 14)],
            vec![(0, 7), (1, 6), (2, 5), (3, 4), (8, 15), (9, 14), (10, 13), (11, 12)],
            vec![(0, 2), (1, 3), (8, 10), (9, 11)],
            vec![(0, 1), (2, 3), (8, 9), (10, 11)],
            vec![(0, 11), (1, 10), (2, 9), (3, 8)],
        ];
        let flat: Vec<(usize, usize)> = layers.iter().flatten().copied().collect();
        assert!(find_counterexamples_outcome(16, CrossbarTask::TopK(4), &flat, 0, 1, 60_000).unwrap().is_empty());
        assert_eq!(verify_ces_tseitin_outcome(16, CrossbarTask::TopK(4), &flat, 0, 60_000), VerifyOutcome::Valid);

        let analyzed = analyze_avx512_1x16_layers(CrossbarTask::TopK(4), &layers);
        let cross = analyzed.iter().filter(|l| l.kind != "vpshufd").count();
        assert_eq!(cross, 2);
        assert_eq!(analyzed[6].k_min, 0x000F);
        assert_eq!(analyzed[6].k_max, 0x0000);
    }

    #[test]
    fn test_zero_blend_cayley_4x8_topk8_2_32_unsat() {
        let ces = build_zero_blend_cayley_4x8_topk8_ces();
        assert_eq!(
            verify_ces_tseitin_outcome(32, CrossbarTask::TopK(8), &ces, 0, 60_000),
            VerifyOutcome::Valid,
            "Zero-Blend 4x8->Top8 Cayley filter must be 2^32 UNSAT valid"
        );
    }

    #[test]
    fn test_stream_avx2_sorted8_plus_8_verified() {
        let top8 = build_stream_avx2_sorted8_plus_8(false);
        assert!(find_counterexamples_outcome(16, CrossbarTask::TopK(8), &top8, 8, 1, 60_000).unwrap().is_empty());
        assert_eq!(verify_ces_tseitin_outcome(16, CrossbarTask::TopK(8), &top8, 8, 60_000), VerifyOutcome::Valid);

        let stop8 = build_stream_avx2_sorted8_plus_8(true);
        assert!(find_counterexamples_outcome(16, CrossbarTask::SortedTopK(8), &stop8, 8, 1, 60_000).unwrap().is_empty());
        assert_eq!(verify_ces_tseitin_outcome(16, CrossbarTask::SortedTopK(8), &stop8, 8, 60_000), VerifyOutcome::Valid);
    }

    #[test]
    fn test_half_ce_median_and_selectk_exact_bounds() {
        let (ces5, st5) = run_half_ce_layered(&HalfCeConfig {
            n: 5,
            task: CrossbarTask::Median,
            depth: 5,
            max_ops: 10,
            timeout_sec: 10,
            out_path: None,
        })
        .into_option()
        .expect("Median(5) at 2F+H=10 must be SAT");
        assert_eq!(st5.ops_2f_h, 10);
        assert!(find_counterexamples_outcome(5, CrossbarTask::Median, &ces5, 0, 1, 60_000).unwrap().is_empty());

        assert!(run_half_ce_layered(&HalfCeConfig {
            n: 4,
            task: CrossbarTask::TopK(2),
            depth: 2,
            max_ops: 5,
            timeout_sec: 10,
            out_path: None,
        })
        .is_unsat());
        let (ces4, st4) = run_half_ce_layered(&HalfCeConfig {
            n: 4,
            task: CrossbarTask::TopK(2),
            depth: 2,
            max_ops: 6,
            timeout_sec: 10,
            out_path: None,
        })
        .into_option()
        .expect("Top2(4) at 2F+H=6 must be SAT");
        assert_eq!(st4.ops_2f_h, 6);
        assert!(find_counterexamples_outcome(4, CrossbarTask::TopK(2), &ces4, 0, 1, 60_000).unwrap().is_empty());

        assert!(run_monotone_median_dag(3, 3, 5).is_unsat());
        let gates = run_monotone_median_dag(3, 4, 5)
            .into_option()
            .expect("Median(3) monotone DAG G=4 must be SAT");
        assert_eq!(gates.len(), 4);
    }
}
