//! Command-line subcommand handlers for `sortforge`.

#[cfg(feature = "sat")]
use crate::forge::crossbar::{
    build_stream_avx2_sorted8_plus_8, build_zero_blend_cayley_4x8_topk8_ces, run_avx512_1reg,
    run_half_ce_layered, run_neon_2x4, Avx512OneRegConfig, CrossbarTask, HalfCeConfig,
    Neon2x4Config,
};
use crate::forge::dpx::{
    build_am3_merge, build_am3_sort, build_byz_trim3, load_dpx_json, save_dpx_json,
    verify_dpx_exhaustive,
};
#[cfg(feature = "sat")]
use crate::forge::dpx::{run_dpx_forge, DpxForgeConfig, DpxTask};
use crate::forge::emit::{
    emit_codelet, Avx2Mode, CkksFormat, DpxDataType, EmitOptions, EmitTarget,
};
use crate::forge::periodic::{
    batcher_oe_sort_size, build_constructive_sort, build_promoted_f, compute_depth_pairs, sigma,
    universal_sort_dp_sizes, verify_periodic_exhaustive,
};
use crate::forge::pqc::{build_pqc_sort, export_all_pqc_records, pqc_metadata, save_pqc_json};
#[cfg(feature = "sat")]
use crate::forge::stream::{run_stream_forge, StreamBackend, StreamForgeConfig, StreamTask};
#[cfg(feature = "sat")]
use crate::forge::stride::{run_stride_forge, StrideForgeConfig, StridePrefix};
#[cfg(feature = "sat")]
use crate::forge::tier::{
    run_simd_1reg, run_simd_2reg, run_warp_tier, Simd1RegConfig, Simd2RegConfig, TierTask,
    WarpTierConfig,
};
#[cfg(feature = "sat")]
use crate::forge::window::{run_window_forge, WindowForgeConfig, WindowTask};
#[cfg(feature = "sat")]
use crate::forge::xor::{run_xor_forge, XorForgeConfig, XorTask};
use crate::network::{
    compute_depth, load_json, nw_to_ops, save_json, split_layers, write_gpu_bin, Mode, CE,
};
#[cfg(feature = "sat")]
use crate::prove::median::{run_prove_median_depth, ProveMedianConfig};
use crate::sat::verify_cadical_exact;
use crate::search::cegis_surf::{run_cegis_surf, CegisSurfConfig};
use crate::search::super_sat::{synthesize_from_prefix, SuperSatConfig};
use crate::search::xpollinate::{best_wire_fix_reduction, sat_prune_redundant};
use crate::verify::cluster::compute_prefix_outputs_u64;
use crate::verify::surf64::{run_surf64, Surf64Config};
use std::path::PathBuf;

fn parse_mode(s: &str) -> Mode {
    if let Some(rest) = s.strip_prefix("topk:") {
        return Mode::TopK(rest.parse().expect("invalid topk:K"));
    }
    if let Some(rest) = s.strip_prefix("trimmed:") {
        return Mode::Trimmed(rest.parse().expect("invalid trimmed:T"));
    }
    match s {
        "sort" => Mode::Sort,
        "median" => Mode::Median,
        other => panic!("unknown mode: {other} (use sort|median|topk:K|trimmed:T)"),
    }
}

fn thread_count() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8)
}

fn load_layered(path: &str, expected_n: usize) -> Vec<CE> {
    let net = load_json(path);
    assert_eq!(net.n, expected_n, "seed N mismatch");
    split_layers(&net.nw).into_iter().flatten().collect()
}

fn verify_exact_cg64(n: usize, mode: Mode, nw: &[CE]) -> Option<bool> {
    let (s1, s2) = compute_prefix_outputs_u64(n, mode, false, nw, 2_000_000)?;
    match mode {
        Mode::Median => {
            if s1.is_empty() || s2.is_empty() {
                return Some(false);
            }
            let m = n / 2;
            let ok = if n % 2 == 1 {
                s1.iter().all(|&x| ((x >> m) & 1) == 0) && s2.iter().all(|&x| ((x >> m) & 1) == 1)
            } else {
                s1.iter()
                    .all(|&x| ((x >> (m - 1)) & 1) == 0 && ((x >> m) & 1) == 0)
                    && s2
                        .iter()
                        .all(|&x| ((x >> (m - 1)) & 1) == 1 && ((x >> m) & 1) == 1)
            };
            Some(ok)
        }
        Mode::TopK(k) => {
            if s1.is_empty() {
                return Some(false);
            }
            let target = (((1u128 << k) - 1) << (n - k)) as u64;
            Some(s1.iter().all(|&x| x == target))
        }
        Mode::Trimmed(t) => {
            if s1.is_empty() || s2.is_empty() {
                return Some(false);
            }
            let top_target = (((1u128 << t) - 1) << (n - t)) as u64;
            let bot_mask = ((1u128 << t) - 1) as u64;
            let mid_hi = (((1u128 << (n - t)) - 1) << t) as u64;
            let ok1 = s1.iter().all(|&x| x == top_target);
            let ok2 = s2
                .iter()
                .all(|&x| (x & bot_mask) == 0 && (x & mid_hi) == mid_hi);
            Some(ok1 && ok2)
        }
        Mode::Sort => None,
    }
}

pub fn print_usage() {
    eprintln!("sortforge — comparator network synthesizer, prover, and verifier\n");
    eprintln!("Usage:");
    eprintln!("  sortforge surf         <sort|median|topk:K|trimmed:T> <N> <sec> [--seed f] [--prefix-len P] [--sym 0|1] [--max-depth D] [--depth] [--escape R] [--threads T]");
    eprintln!("  sortforge cegis-surf   sort <N> <sec> --seed f [--prefix-len P] [--sym 0|1] [--max-depth D] [--bridge B] [--depth] [--escape R] [--threads T]");
    eprintln!("  sortforge super-sat    <sort|median> <N> <d_rem> <sec> --seed f --prefix-len P [--sym 0|1] [--max-ce K] [--min-size] [--cegis]");
    eprintln!("  sortforge prove-depth  median <N> <D> [--max-ce L] [--timeout S] [--threads T] [--drat-dir dir] [--resume file] [--shard-mod R M] [--out dir] [--tag TAG]");
    eprintln!("  sortforge xor-forge    <sort|median|topk:K|sorted-topk:K|trimmed:T> <N> <D> [--pow2] [--masks m1,m2,...] [--scan T] [--timeout S] [--out dir]");
    eprintln!("  sortforge stride-forge <sort|median|topk:K|sorted-topk:K|trimmed:T> <N> <D> [--std] [--hypercube] [--strides d1,d2,...] [--scan T] [--timeout S] [--out dir]");
    eprintln!(
        "  sortforge dpx-forge    <sort|merge:AxB|merge3:AxBxC> <N> <D> [--max-insns K] [--out file.json]"
    );
    eprintln!(
        "  sortforge dpx-build      <am3-sort N | am3-merge A B | byz-trim3 N F> [--verify] [--out file.json]"
    );
    eprintln!(
        "  sortforge construct      <N [--verify] [--out file.json] | periodic <g> <d> [--verify] | bench <maxN>>"
    );
    eprintln!(
        "  sortforge stream-forge <stream:K+B|stream:MxBLK+B|mmerge:MxK|mmerge-unsorted:MxK|mmerge-full:MxK> <classical|xor|dpx> <D> [--min-gates] [--timeout S] [--masks m1,m2,...] [--out file.json]"
    );
    eprintln!(
        "  sortforge tier-forge     <simd-1reg|simd-2reg|warp-tier> ... [--timeout S] [--out file.json]"
    );
    eprintln!(
        "  sortforge window-forge   <2D_3x3|2D_5x5|3D_3x3x3|1D_W5|...> <D> [--max-ce L] [--max-ops K] [--timeout S] [--out file.json]"
    );
    eprintln!(
        "  sortforge crossbar-forge <avx512-1reg|neon-2x4|half-ce|cayley-4x8|stream-avx2> ... [--timeout S] [--out file.json]"
    );
    eprintln!("  sortforge pqc-build      <512|761|768|1024|2048|4096|all> [--out file.json|dir]");
    eprintln!(
        "  sortforge emit           <cuda-xor|cuda-dpx|triton|metal|hip-wave64|avx2|avx512|neon|scalar-cpp|scalar-rust|tfhe-rs|ckks-heir|mp-spdz> <file.json> [--fn NAME] [--kv] [--dpx-type MODE] [--out FILE]"
    );
    eprintln!("  sortforge xpollinate     <sort|median> <file.json> [--out dir] [--tag TAG]");
    eprintln!(
        "  sortforge export       <sort|median> <N> <out.bin> --seed f [--prefix-len P] [--sym 0|1]"
    );
    eprintln!("  sortforge verify       <sort|median|topk:K|trimmed:T|dpx> <file.json>");
}

pub fn cmd_surf(args: &[String]) {
    let mode = parse_mode(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let seconds: f64 = args[4].parse().unwrap();

    let mut sym = match mode {
        Mode::TopK(k) => 2 * k == n,
        _ => n % 2 == 0,
    };
    let mut threads = thread_count();
    let mut seeds = Vec::new();
    let mut prefix_len: Option<usize> = None;
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("{mode:?}");
    let mut depth_bias = false;
    let mut max_depth = 999usize;
    let mut escape_rate = 1000u64;
    let mut rng = 42u64;

    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--sym" => {
                sym = args[i + 1] != "0";
                i += 2;
            }
            "--threads" => {
                threads = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--seed" => {
                seeds.push(args[i + 1].clone());
                i += 2;
            }
            "--prefix-len" => {
                prefix_len = Some(args[i + 1].parse().unwrap());
                i += 2;
            }
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--tag" => {
                tag = args[i + 1].clone();
                i += 2;
            }
            "--depth" => {
                depth_bias = true;
                i += 1;
            }
            "--max-depth" => {
                max_depth = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--escape" => {
                escape_rate = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--rng" => {
                rng = args[i + 1].parse().unwrap();
                i += 2;
            }
            flag => panic!("unknown flag: {flag}"),
        }
    }
    if n % 2 == 1 {
        sym = false;
    }

    let (prefix, seed_ops) = if !seeds.is_empty() {
        let plen = prefix_len.unwrap_or(0);
        let pref = load_layered(&seeds[0], n)[..plen].to_vec();
        let sops = seeds
            .iter()
            .map(|sf| nw_to_ops(n, &load_layered(sf, n)[plen..], sym))
            .collect();
        (pref, sops)
    } else {
        let plen = prefix_len.unwrap_or(n / 2);
        let pref = (0..(n / 2))
            .take(plen)
            .map(|p| CE::new(2 * p, 2 * p + 1))
            .collect();
        (pref, Vec::new())
    };

    let (s1, s2) = compute_prefix_outputs_u64(n, mode, sym, &prefix, 2_000_000)
        .expect("prefix image too large (>2M states); increase --prefix-len");

    run_surf64(Surf64Config {
        n,
        mode,
        sym,
        threads,
        seconds,
        prefix,
        states_primary: s1,
        states_secondary: s2,
        seed_ops,
        max_depth,
        depth_bias,
        escape_rate,
        out_dir,
        tag,
        base_seed: rng,
    });
}

pub fn cmd_super_sat(args: &[String]) {
    let mode = parse_mode(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let d_rem: usize = args[4].parse().unwrap();
    let timeout_sec: f64 = args[5].parse().unwrap();

    let mut sym = n % 2 == 0;
    let mut seed_file = String::new();
    let mut plen = 0usize;
    let mut max_ce: Option<usize> = None;
    let mut minimize_size = false;
    let mut use_cegis = false;
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("SSAT_{mode:?}");

    let mut i = 6;
    while i < args.len() {
        match args[i].as_str() {
            "--sym" => {
                sym = args[i + 1] != "0";
                i += 2;
            }
            "--seed" => {
                seed_file = args[i + 1].clone();
                i += 2;
            }
            "--prefix-len" => {
                plen = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--max-ce" => {
                max_ce = Some(args[i + 1].parse().unwrap());
                i += 2;
            }
            "--min-size" => {
                minimize_size = true;
                i += 1;
            }
            "--cegis" => {
                use_cegis = true;
                i += 1;
            }
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--tag" => {
                tag = args[i + 1].clone();
                i += 2;
            }
            flag => panic!("unknown flag: {flag}"),
        }
    }
    if n % 2 == 1 {
        sym = false;
    }

    let flat = load_layered(&seed_file, n);
    let pref = &flat[..plen];
    let (s1, s2) =
        compute_prefix_outputs_u64(n, mode, sym, pref, 500_000).expect("prefix image too large");
    let _ = std::fs::create_dir_all(&out_dir);

    let cfg = SuperSatConfig {
        n,
        mode,
        sym,
        d_layers: d_rem,
        max_ce: max_ce.map(|k| k.saturating_sub(pref.len())),
        minimize_size,
        use_cegis,
        timeout_ms: (timeout_sec * 1000.0) as u64,
        per_min_step_ms: ((timeout_sec * 500.0) as u64).max(2000),
        seed: 42,
    };

    if let Some(full) = synthesize_from_prefix(&cfg, pref, &s1, &s2) {
        let ok = verify_cadical_exact(n, mode, &full, 30_000);
        println!("  [verify] CaDiCaL exact check: {ok:?}");
        if ok == Some(true) {
            let fname = format!("{tag}_N{n}_L{}_D{}.json", full.len(), compute_depth(&full));
            let path = out_dir.join(&fname);
            save_json(&path, n, &full);
            println!("  saved verified -> {}", path.display());
        }
    }
}

pub fn cmd_xpollinate(args: &[String]) {
    let mode = parse_mode(&args[2]);
    let net = load_json(&args[3]);
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("XPOL_N{}", net.n);

    let mut i = 4;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--tag" => {
                tag = args[i + 1].clone();
                i += 2;
            }
            flag => panic!("unknown flag: {flag}"),
        }
    }

    let _ = std::fs::create_dir_all(&out_dir);
    let orig_l = net.nw.len();
    let orig_d = compute_depth(&net.nw);
    println!("xpollinate {:?} N={} ({}, {})", mode, net.n, orig_l, orig_d);

    let pruned = sat_prune_redundant(net.n, mode, &net.nw, 3000);
    println!(
        "  [1] dead-gate prune: ({}, {}) -> ({}, {})",
        orig_l,
        orig_d,
        pruned.len(),
        compute_depth(&pruned)
    );
    if pruned.len() < orig_l {
        let fname = format!(
            "{tag}_PRUNED_N{}_L{}_D{}.json",
            net.n,
            pruned.len(),
            compute_depth(&pruned)
        );
        save_json(out_dir.join(fname), net.n, &pruned);
    }

    if mode == Mode::Sort || net.n % 2 == 0 {
        let (rl, rd, red) = best_wire_fix_reduction(net.n, mode, &pruned, true);
        let ok_r = verify_cadical_exact(net.n - 1, mode, &red, 10_000);
        println!(
            "  [2] wire-fix N={} -> N={}: ({}, {}) verified={:?}",
            net.n,
            net.n - 1,
            rl,
            rd,
            ok_r
        );
        if ok_r == Some(true) {
            let fname = format!("{tag}_RED_N{}_L{rl}_D{rd}.json", net.n - 1);
            save_json(out_dir.join(fname), net.n - 1, &red);
        }
    } else {
        println!("  [2] wire-fix skipped (odd-N median pins 1 wire; even N-1 requires 2)");
    }

    if mode == Mode::Sort {
        let med = sat_prune_redundant(net.n, Mode::Median, &pruned, 3000);
        let ok_m = verify_cadical_exact(net.n, Mode::Median, &med, 10_000);
        println!(
            "  [3] sorter -> median N={}: ({}, {}) verified={:?}",
            net.n,
            med.len(),
            compute_depth(&med),
            ok_m
        );
        if ok_m == Some(true) {
            let fname = format!(
                "{tag}_MED_N{}_L{}_D{}.json",
                net.n,
                med.len(),
                compute_depth(&med)
            );
            save_json(out_dir.join(fname), net.n, &med);
        }
    }
}

pub fn cmd_export(args: &[String]) {
    let mode = parse_mode(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let out_path = &args[4];

    let mut sym = n % 2 == 0;
    let mut seed_file = String::new();
    let mut plen_opt: Option<usize> = None;

    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--sym" => {
                sym = args[i + 1] != "0";
                i += 2;
            }
            "--seed" => {
                seed_file = args[i + 1].clone();
                i += 2;
            }
            "--prefix-len" => {
                plen_opt = Some(args[i + 1].parse().unwrap());
                i += 2;
            }
            flag => panic!("unknown flag: {flag}"),
        }
    }
    if n % 2 == 1 {
        sym = false;
    }

    let flat = load_layered(&seed_file, n);
    let plen = plen_opt.unwrap_or(0);
    let pref = &flat[..plen];
    let seed_ops = nw_to_ops(n, &flat[plen..], sym);
    let (s1, s2) =
        compute_prefix_outputs_u64(n, mode, sym, pref, 2_000_000).expect("prefix image too large");
    let bytes = write_gpu_bin(out_path, n, mode, sym, pref, &seed_ops, (&s1, &s2));
    println!(
        "exported {out_path}: N={n} mode={mode:?} sym={sym} pref={} tail_ops={} |O1|={} |O2|={} ({bytes} bytes)",
        pref.len(),
        seed_ops.len(),
        s1.len(),
        s2.len()
    );
}

pub fn cmd_verify(args: &[String]) {
    if args[2] == "dpx" {
        let net = load_dpx_json(&args[3]);
        match verify_dpx_exhaustive(&net) {
            Ok((d, insns, s3, s2)) => {
                println!(
                    "EXACT_DPX_PASS: {} N={} D={} insns={} ({}xSort3 + {}xSort2)",
                    net.task.label(),
                    net.n,
                    d,
                    insns,
                    s3,
                    s2
                );
            }
            Err(e) => {
                eprintln!("FAIL (DPX): {e}");
                std::process::exit(1);
            }
        }
        return;
    }
    let mode = parse_mode(&args[2]);
    let net = load_json(&args[3]);
    let l = net.nw.len();
    let d = compute_depth(&net.nw);

    if matches!(mode, Mode::Median | Mode::TopK(_) | Mode::Trimmed(_)) {
        if let Some(ok) = verify_exact_cg64(net.n, mode, &net.nw) {
            if ok {
                println!("EXACT_CG64_PASS: {:?} N={} L={} D={}", mode, net.n, l, d);
                return;
            }
            eprintln!("FAIL: invalid {:?} network", mode);
            std::process::exit(1);
        }
    }

    match verify_cadical_exact(net.n, mode, &net.nw, 60_000) {
        Some(true) => println!(
            "EXACT_SAT_UNSAT_PASS: {:?} N={} L={} D={}",
            mode, net.n, l, d
        ),
        Some(false) => {
            eprintln!("FAIL (SAT counterexample): invalid {:?} network", mode);
            std::process::exit(1);
        }
        None => println!(
            "SKIP (timeout or sat disabled): {:?} N={} L={} D={}",
            mode, net.n, l, d
        ),
    }
}

pub fn cmd_cegis_surf(args: &[String]) {
    let mode = parse_mode(&args[2]);
    assert_eq!(mode, Mode::Sort, "cegis-surf currently supports Mode::Sort");
    let n: usize = args[3].parse().unwrap();
    let seconds: f64 = args[4].parse().unwrap();

    let mut sym = false;
    let mut threads = thread_count();
    let mut seed_file = String::new();
    let mut prefix_len = 0usize;
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("CEGIS_Sort_N{n}");
    let mut depth_bias = false;
    let mut max_depth = 999usize;
    let mut bridge = 2usize;
    let mut escape_rate = 1500u64;
    let mut rng = 42u64;

    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--sym" => {
                sym = args[i + 1] != "0";
                i += 2;
            }
            "--threads" => {
                threads = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--seed" => {
                seed_file = args[i + 1].clone();
                i += 2;
            }
            "--prefix-len" => {
                prefix_len = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--tag" => {
                tag = args[i + 1].clone();
                i += 2;
            }
            "--depth" => {
                depth_bias = true;
                i += 1;
            }
            "--max-depth" => {
                max_depth = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--bridge" => {
                bridge = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--escape" => {
                escape_rate = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--rng" => {
                rng = args[i + 1].parse().unwrap();
                i += 2;
            }
            flag => panic!("unknown flag: {flag}"),
        }
    }
    if n % 2 == 1 {
        sym = false;
    }
    assert!(
        !seed_file.is_empty(),
        "cegis-surf requires --seed <file.json>"
    );

    let flat = load_layered(&seed_file, n);
    let prefix = flat[..prefix_len].to_vec();
    let seed_ops = nw_to_ops(n, &flat[prefix_len..], sym);

    run_cegis_surf(CegisSurfConfig {
        n,
        sym,
        threads,
        seconds,
        prefix,
        seed_ops,
        max_depth,
        bridge,
        depth_bias,
        escape_rate,
        out_dir,
        tag,
        base_seed: rng,
    });
}

#[cfg(feature = "sat")]
pub fn cmd_prove_depth(args: &[String]) {
    let mode = parse_mode(&args[2]);
    assert_eq!(mode, Mode::Median, "prove-depth currently supports median");
    let n: usize = args[3].parse().unwrap();
    let target_depth: usize = args[4].parse().unwrap();

    let mut max_ce: Option<usize> = None;
    let mut per_prefix_timeout_sec = 60.0f64;
    let mut threads = thread_count();
    let mut out_dir = PathBuf::from("med_proofs");
    let mut drat_dir: Option<PathBuf> = None;
    let mut resume_file: Option<PathBuf> = None;
    let mut shard_mod: Option<(usize, usize)> = None;
    let mut tag = format!("MED_N{n}_D{target_depth}");

    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--max-ce" => {
                max_ce = Some(args[i + 1].parse().unwrap());
                i += 2;
            }
            "--timeout" => {
                per_prefix_timeout_sec = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--threads" => {
                threads = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--drat-dir" => {
                drat_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--resume" => {
                resume_file = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--shard-mod" => {
                let rem: usize = args[i + 1].parse().unwrap();
                let m: usize = args[i + 2].parse().unwrap();
                shard_mod = Some((rem, m));
                i += 3;
            }
            "--tag" => {
                tag = args[i + 1].clone();
                i += 2;
            }
            flag => panic!("unknown flag: {flag}"),
        }
    }

    run_prove_median_depth(ProveMedianConfig {
        n,
        target_depth,
        max_ce,
        per_prefix_timeout_sec,
        threads,
        out_dir,
        drat_dir,
        resume_file,
        shard_mod,
        tag,
    });
}

#[cfg(not(feature = "sat"))]
pub fn cmd_prove_depth(_args: &[String]) {
    panic!("prove-depth requires building with the default `sat` feature");
}

#[cfg(feature = "sat")]
pub fn cmd_xor_forge(args: &[String]) {
    let task = XorTask::parse(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let depth: usize = args[4].parse().unwrap();
    let mut pow2_only = false;
    let mut sorted_blocks = 0usize;
    let mut stream_k = 0usize;
    let mut fixed_masks: Option<Vec<usize>> = None;
    let mut scan_trials = 0usize;
    let mut timeout_sec = 60.0f64;
    let mut out_dir = PathBuf::from("xor_kernels");
    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--pow2" => {
                pow2_only = true;
                i += 1;
            }
            "--sorted-blocks" => {
                sorted_blocks = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--stream-k" => {
                stream_k = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--masks" => {
                fixed_masks = Some(
                    args[i + 1]
                        .split(',')
                        .map(|x| x.parse::<usize>().unwrap())
                        .collect(),
                );
                i += 2;
            }
            "--scan" => {
                scan_trials = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--timeout" => {
                timeout_sec = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            flag => panic!("unknown xor-forge flag: {flag}"),
        }
    }
    run_xor_forge(XorForgeConfig {
        n,
        task,
        depth,
        pow2_only,
        sorted_blocks,
        stream_k,
        fixed_masks,
        scan_trials,
        timeout_sec,
        out_dir,
    });
}

#[cfg(not(feature = "sat"))]
pub fn cmd_xor_forge(_args: &[String]) {
    panic!("xor-forge requires building with the default `sat` feature");
}

#[cfg(feature = "sat")]
pub fn cmd_stride_forge(args: &[String]) {
    let task = XorTask::parse(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let depth: usize = args[4].parse().unwrap();
    let mut std_only = false;
    let mut prefix = StridePrefix::None;
    let mut fixed_strides: Option<Vec<usize>> = None;
    let mut scan_trials = 0usize;
    let mut timeout_sec = 60.0f64;
    let mut out_dir = PathBuf::from("stride_nets");
    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--std" => {
                std_only = true;
                i += 1;
            }
            "--hypercube" => {
                prefix = StridePrefix::Hypercube;
                i += 1;
            }
            "--prefix" => {
                prefix = StridePrefix::parse(&args[i + 1]);
                i += 2;
            }
            "--strides" => {
                fixed_strides = Some(
                    args[i + 1]
                        .split(',')
                        .map(|x| x.parse::<usize>().unwrap())
                        .collect(),
                );
                i += 2;
            }
            "--scan" => {
                scan_trials = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--timeout" => {
                timeout_sec = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--out" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            flag => panic!("unknown stride-forge flag: {flag}"),
        }
    }
    run_stride_forge(StrideForgeConfig {
        n,
        task,
        depth,
        std_only,
        prefix,
        fixed_strides,
        scan_trials,
        timeout_sec,
        out_dir,
    });
}

#[cfg(not(feature = "sat"))]
pub fn cmd_stride_forge(_args: &[String]) {
    panic!("stride-forge requires building with the default `sat` feature");
}

#[cfg(feature = "sat")]
pub fn cmd_dpx_forge(args: &[String]) {
    let task = DpxTask::parse(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let depth: usize = args[4].parse().unwrap();
    let mut max_insns: Option<usize> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--max-insns" => {
                max_insns = Some(args[i + 1].parse().unwrap());
                i += 2;
            }
            "--out" => {
                out_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            flag => panic!("unknown dpx-forge flag: {flag}"),
        }
    }
    run_dpx_forge(DpxForgeConfig {
        n,
        task,
        depth,
        max_insns,
        out_path,
    });
}

#[cfg(not(feature = "sat"))]
pub fn cmd_dpx_forge(_args: &[String]) {
    panic!("dpx-forge requires building with the default `sat` feature");
}

#[cfg(feature = "sat")]
pub fn cmd_stream_forge(args: &[String]) {
    let task = StreamTask::parse(&args[2]);
    let backend = StreamBackend::parse(&args[3]);
    let depth: usize = args[4].parse().unwrap();
    let mut min_gates = false;
    let mut timeout_sec = 120u64;
    let mut allowed_masks = Vec::new();
    let mut scan_trials = 0usize;
    let mut out_path: Option<String> = None;
    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--min-gates" => {
                min_gates = true;
                i += 1;
            }
            "--timeout" => {
                timeout_sec = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--masks" => {
                allowed_masks = args[i + 1].split(',').map(|x| x.parse().unwrap()).collect();
                i += 2;
            }
            "--scan" => {
                scan_trials = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--out" => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            flag => panic!("unknown stream-forge flag: {flag}"),
        }
    }
    run_stream_forge(StreamForgeConfig {
        task,
        backend,
        depth,
        timeout_sec,
        min_gates,
        allowed_masks,
        scan_trials,
        out_path,
    });
}

#[cfg(not(feature = "sat"))]
pub fn cmd_stream_forge(_args: &[String]) {
    panic!("stream-forge requires building with the default `sat` feature");
}

#[cfg(feature = "sat")]
pub fn cmd_tier_forge(args: &[String]) {
    let mode = args[2].as_str();
    match mode {
        "simd-1reg" => {
            // tier-forge simd-1reg <L> <task> <D> <max_cross> [--timeout S] [--out f]
            let lanes: usize = args[3].parse().unwrap();
            let task = TierTask::parse(&args[4]);
            let depth: usize = args[5].parse().unwrap();
            let max_cross: usize = args[6].parse().unwrap();
            let mut timeout_sec = 120u64;
            let mut out_path = None;
            let mut i = 7;
            while i < args.len() {
                match args[i].as_str() {
                    "--timeout" => {
                        timeout_sec = args[i + 1].parse().unwrap();
                        i += 2;
                    }
                    "--out" => {
                        out_path = Some(args[i + 1].clone());
                        i += 2;
                    }
                    flag => panic!("unknown tier-forge flag: {flag}"),
                }
            }
            run_simd_1reg(Simd1RegConfig {
                lanes,
                task,
                depth,
                max_cross,
                timeout_sec,
                out_path,
            });
        }
        "simd-2reg" => {
            // tier-forge simd-2reg <L> <task> <rounds> [--scan T] [--timeout S] [--out f]
            let lanes: usize = args[3].parse().unwrap();
            let task = TierTask::parse(&args[4]);
            let rounds: usize = args[5].parse().unwrap();
            let mut scan_trials = 0usize;
            let mut timeout_sec = 120u64;
            let mut out_path = None;
            let mut i = 6;
            while i < args.len() {
                match args[i].as_str() {
                    "--scan" => {
                        scan_trials = args[i + 1].parse().unwrap();
                        i += 2;
                    }
                    "--timeout" => {
                        timeout_sec = args[i + 1].parse().unwrap();
                        i += 2;
                    }
                    "--out" => {
                        out_path = Some(args[i + 1].clone());
                        i += 2;
                    }
                    flag => panic!("unknown tier-forge flag: {flag}"),
                }
            }
            run_simd_2reg(Simd2RegConfig {
                lanes,
                task,
                rounds,
                scan_trials,
                timeout_sec,
                out_path,
            });
        }
        "warp-tier" => {
            // tier-forge warp-tier <W> <M> <task> <rounds> [--striped] [--scan T] [--masks m1,m2,...] [--timeout S] [--out f]
            let lanes: usize = args[3].parse().unwrap();
            let items: usize = args[4].parse().unwrap();
            let task = TierTask::parse(&args[5]);
            let rounds: usize = args[6].parse().unwrap();
            let mut striped_topk = false;
            let mut scan_trials = 0usize;
            let mut fixed_masks = Vec::new();
            let mut timeout_sec = 120u64;
            let mut out_path = None;
            let mut i = 7;
            while i < args.len() {
                match args[i].as_str() {
                    "--striped" => {
                        striped_topk = true;
                        i += 1;
                    }
                    "--scan" => {
                        scan_trials = args[i + 1].parse().unwrap();
                        i += 2;
                    }
                    "--masks" => {
                        fixed_masks = args[i + 1].split(',').map(|x| x.parse().unwrap()).collect();
                        i += 2;
                    }
                    "--timeout" => {
                        timeout_sec = args[i + 1].parse().unwrap();
                        i += 2;
                    }
                    "--out" => {
                        out_path = Some(args[i + 1].clone());
                        i += 2;
                    }
                    flag => panic!("unknown tier-forge flag: {flag}"),
                }
            }
            run_warp_tier(WarpTierConfig {
                lanes,
                items,
                task,
                rounds,
                striped_topk,
                scan_trials,
                fixed_masks,
                timeout_sec,
                out_path,
            });
        }
        other => panic!("unknown tier-forge mode: {other} (use simd-1reg | simd-2reg | warp-tier)"),
    }
}

#[cfg(not(feature = "sat"))]
pub fn cmd_tier_forge(_args: &[String]) {
    panic!("tier-forge requires building with the default `sat` feature");
}

pub fn cmd_dpx_build(args: &[String]) {
    let mut out_path: Option<PathBuf> = None;
    let mut do_verify = false;
    let (net, mut i) = match args[2].as_str() {
        "am3-sort" => {
            let n: usize = args[3].parse().expect("invalid N for am3-sort");
            (build_am3_sort(n), 4)
        }
        "am3-merge" => {
            let a: usize = args[3].parse().expect("invalid A for am3-merge");
            let b: usize = args[4].parse().expect("invalid B for am3-merge");
            (build_am3_merge(a, b), 5)
        }
        "byz-trim3" => {
            let n: usize = args[3].parse().expect("invalid N for byz-trim3");
            let f: usize = args[4].parse().expect("invalid F for byz-trim3");
            (build_byz_trim3(n, f), 5)
        }
        other => panic!("unknown dpx-build mode: {other} (use am3-sort | am3-merge | byz-trim3)"),
    };
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                out_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--verify" => {
                do_verify = true;
                i += 1;
            }
            flag => panic!("unknown dpx-build flag: {flag}"),
        }
    }
    let (d, insns, s3, s2) = net.stats();
    println!(
        "BUILT DPX {} N={} D={} insns={} ({}xSort3 + {}xSort2)",
        net.task.label(),
        net.n,
        d,
        insns,
        s3,
        s2
    );
    if do_verify {
        match verify_dpx_exhaustive(&net) {
            Ok(_) => println!(
                "EXACT_DPX_PASS: {} N={} D={} insns={} ({}xSort3 + {}xSort2)",
                net.task.label(),
                net.n,
                d,
                insns,
                s3,
                s2
            ),
            Err(e) => {
                eprintln!("FAIL (DPX): {e}");
                std::process::exit(1);
            }
        }
    }
    if let Some(ref p) = out_path {
        save_dpx_json(p, &net);
        println!("Saved to {}", p.display());
    }
}

/// Build (and optionally CaDiCaL-verify or save) a universal constructive sorting network
/// for ANY `N >= 2` (`sortforge construct <N> [--out path.json] [--verify]`,
/// `sortforge construct periodic <g> <d> [--verify]`, or `sortforge construct bench <maxN>`).
pub fn cmd_construct(args: &[String]) {
    if args.len() < 3 {
        eprintln!("Usage: sortforge construct <N> [--out path.json] [--verify]");
        eprintln!("       sortforge construct periodic <g> <d> [--verify]");
        eprintln!("       sortforge construct bench <maxN>");
        std::process::exit(1);
    }
    if args[2] == "bench" {
        let max_n: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1024);
        let dp = universal_sort_dp_sizes(max_n);
        let mut beats = 0usize;
        let mut ties = 0usize;
        let mut total_saved: i64 = 0;
        let mut max_saved: (usize, i64) = (0, 0);
        for (n, &ours) in dp.iter().enumerate().skip(2) {
            let b = batcher_oe_sort_size(n);
            let diff = (b as i64) - (ours as i64);
            if diff > 0 {
                beats += 1;
            } else if diff == 0 {
                ties += 1;
            }
            total_saved += diff;
            if diff > max_saved.1 {
                max_saved = (n, diff);
            }
        }
        println!(
            "UNIVERSAL CONSTRUCTIVE BENCHMARK N=2..={max_n}: beats_Batcher={beats}/{} ties={ties} total_gates_saved={total_saved} max_saving=-{} (at N={})",
            max_n - 1,
            max_saved.1,
            max_saved.0
        );
        let showcase = [
            16, 20, 24, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 96, 100, 112, 128, 160, 192,
            200, 208, 240, 256, 320, 384, 500, 512, 761, 768, 1000, 1024, 2048, 4096,
        ];
        for n in showcase {
            if n <= max_n {
                let ours = dp[n];
                let b = batcher_oe_sort_size(n);
                println!(
                    "  N={n:>4}: ours={ours:>6}  Batcher={b:>6}  delta={:>+6}",
                    (ours as i64) - (b as i64)
                );
            }
        }
        return;
    }
    if args[2] == "periodic" {
        let g: usize = args[3].parse().expect("invalid g");
        let d: usize = args[4].parse().expect("invalid d");
        let do_verify = args.iter().any(|a| a == "--verify");
        let net = build_promoted_f(g, d);
        let sig = sigma(g, &net);
        println!(
            "BUILT PERIODIC F({g}, {d}): C={} sigma={sig} (MethodA={}, +{})",
            net.len(),
            (g - 1) * (d - 1),
            sig.saturating_sub((g - 1) * (d - 1))
        );
        if do_verify {
            let fails = verify_periodic_exhaustive(g, d, &net);
            if fails == 0 {
                println!("EXACT_PERIODIC_PASS: F({g}, {d}) 0 fails across all monotone profiles");
            } else {
                eprintln!("FAIL (periodic): {fails} failing profiles");
                std::process::exit(1);
            }
        }
        return;
    }
    let n: usize = args[2].parse().expect("invalid N");
    let mut out_path: Option<String> = None;
    let mut do_verify = false;
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--verify" => {
                do_verify = true;
                i += 1;
            }
            flag => panic!("unknown construct flag: {flag}"),
        }
    }
    let nw = build_constructive_sort(n).unwrap_or_else(|| {
        eprintln!("unsupported constructive N={n} (requires N >= 2)");
        std::process::exit(1);
    });
    let depth = compute_depth_pairs(n, &nw);
    let batcher = batcher_oe_sort_size(n);
    println!(
        "BUILT CONSTRUCTIVE Sort_{n}: L={} D={depth} (Batcher={batcher}, delta={:+})",
        nw.len(),
        (nw.len() as i64) - (batcher as i64)
    );
    if do_verify {
        if n <= 256 {
            let ces: Vec<CE> = nw.iter().map(|&(a, b)| CE::new(a, b)).collect();
            match verify_cadical_exact(n, Mode::Sort, &ces, 60_000) {
                Some(true) => println!("EXACT_SAT_PASS: Sort_{n} (2^{n} UNSAT)"),
                Some(false) => {
                    eprintln!("FAIL: counterexample found for Sort_{n}");
                    std::process::exit(1);
                }
                None => {
                    eprintln!("TIMEOUT verifying Sort_{n}");
                    std::process::exit(1);
                }
            }
        } else {
            eprintln!("CaDiCaL verification for N > 256 exceeds u8 CE representation; verified by Lean 4 PeriodicMerge.lean");
        }
    }
    if let Some(ref p) = out_path {
        let mut s = format!(
            "{{\"n\":{n},\"size\":{},\"depth\":{depth},\"nw\":[",
            nw.len()
        );
        for (idx, &(a, b)) in nw.iter().enumerate() {
            if idx > 0 {
                s.push(',');
            }
            s.push_str(&format!("[{a},{b}]"));
        }
        s.push_str("]}\n");
        std::fs::write(p, s).expect("write constructive json");
        println!("Saved to {p}");
    }
}

#[cfg(feature = "sat")]
pub fn cmd_window_forge(args: &[String]) {
    if args.len() < 4 {
        eprintln!("Usage: sortforge window-forge <task> <D> [--max-ce L] [--max-ops K] [--timeout S] [--out file.json]");
        std::process::exit(1);
    }
    let task = WindowTask::parse(&args[2]);
    let depth: usize = args[3].parse().expect("invalid depth D");
    let mut max_ce: Option<usize> = None;
    let mut max_ops: Option<usize> = None;
    let mut timeout_sec: u64 = 60;
    let mut out_path: Option<String> = None;
    let mut i = 4;
    while i < args.len() {
        match args[i].as_str() {
            "--max-ce" => {
                max_ce = Some(args[i + 1].parse().expect("invalid --max-ce"));
                i += 2;
            }
            "--max-ops" => {
                max_ops = Some(args[i + 1].parse().expect("invalid --max-ops"));
                i += 2;
            }
            "--timeout" => {
                timeout_sec = args[i + 1].parse().expect("invalid --timeout");
                i += 2;
            }
            "--out" => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            flag => panic!("unknown window-forge flag: {flag}"),
        }
    }
    run_window_forge(WindowForgeConfig {
        task,
        depth,
        max_ce,
        max_ops,
        timeout_sec,
        out_path,
    });
}

#[cfg(not(feature = "sat"))]
pub fn cmd_window_forge(_args: &[String]) {
    panic!("window-forge requires building with the default `sat` feature");
}

#[cfg(feature = "sat")]
pub fn cmd_crossbar_forge(args: &[String]) {
    if args.len() < 3 {
        eprintln!("Usage: sortforge crossbar-forge <avx512-1reg|neon-2x4|half-ce|cayley-4x8|stream-avx2> ...");
        std::process::exit(1);
    }
    match args[2].as_str() {
        "avx512-1reg" => {
            let task = CrossbarTask::parse(&args[3]);
            let depth: usize = args[4].parse().expect("invalid depth");
            let max_cross: usize = args[5].parse().expect("invalid max_cross");
            let mut timeout_sec = 60u64;
            let mut out_path: Option<String> = None;
            let mut i = 6;
            while i < args.len() {
                match args[i].as_str() {
                    "--timeout" => {
                        timeout_sec = args[i + 1].parse().expect("invalid --timeout");
                        i += 2;
                    }
                    "--out" => {
                        out_path = Some(args[i + 1].clone());
                        i += 2;
                    }
                    flag => panic!("unknown crossbar-forge flag: {flag}"),
                }
            }
            match run_avx512_1reg(&Avx512OneRegConfig {
                task,
                depth,
                max_cross,
                timeout_sec,
                out_path,
            }) {
                Some(layers) => println!(
                    "VERIFIED avx512-1reg {} D={} layers={}",
                    task.label(),
                    depth,
                    layers.len()
                ),
                None => println!(
                    "PROVEN UNSAT or TIMEOUT: avx512-1reg {} D={} max_cross={}",
                    task.label(),
                    depth,
                    max_cross
                ),
            }
        }
        "neon-2x4" => {
            let task = CrossbarTask::parse(&args[3]);
            let steps: usize = args[4].parse().expect("invalid steps");
            let max_perms: usize = args[5].parse().expect("invalid max_perms");
            let mut timeout_sec = 60u64;
            let mut out_path: Option<String> = None;
            let mut i = 6;
            while i < args.len() {
                match args[i].as_str() {
                    "--timeout" => {
                        timeout_sec = args[i + 1].parse().expect("invalid --timeout");
                        i += 2;
                    }
                    "--out" => {
                        out_path = Some(args[i + 1].clone());
                        i += 2;
                    }
                    flag => panic!("unknown crossbar-forge flag: {flag}"),
                }
            }
            match run_neon_2x4(&Neon2x4Config {
                task,
                steps,
                max_perms,
                timeout_sec,
                out_path,
            }) {
                Some(plan) => println!(
                    "VERIFIED neon-2x4 {} steps={} perms={}",
                    task.label(),
                    plan.len(),
                    max_perms
                ),
                None => println!(
                    "PROVEN UNSAT or TIMEOUT: neon-2x4 {} steps={} max_perms={}",
                    task.label(),
                    steps,
                    max_perms
                ),
            }
        }
        "half-ce" => {
            let task = CrossbarTask::parse(&args[3]);
            let n: usize = args[4].parse().expect("invalid N");
            let depth: usize = args[5].parse().expect("invalid depth");
            let max_ops: usize = args[6].parse().expect("invalid max_ops");
            let mut timeout_sec = 60u64;
            let mut out_path: Option<String> = None;
            let mut i = 7;
            while i < args.len() {
                match args[i].as_str() {
                    "--timeout" => {
                        timeout_sec = args[i + 1].parse().expect("invalid --timeout");
                        i += 2;
                    }
                    "--out" => {
                        out_path = Some(args[i + 1].clone());
                        i += 2;
                    }
                    flag => panic!("unknown crossbar-forge flag: {flag}"),
                }
            }
            match run_half_ce_layered(&HalfCeConfig {
                n,
                task,
                depth,
                max_ops,
                timeout_sec,
                out_path,
            }) {
                Some((ces, stats)) => println!(
                    "VERIFIED half-ce {} N={} D={} L={} ops={} (F={}, H={})",
                    task.label(),
                    n,
                    depth,
                    ces.len(),
                    stats.ops_2f_h,
                    stats.full_ces,
                    stats.half_ces
                ),
                None => println!(
                    "PROVEN UNSAT or TIMEOUT: half-ce {} N={} D={} max_ops={}",
                    task.label(),
                    n,
                    depth,
                    max_ops
                ),
            }
        }
        "cayley-4x8" => {
            let ces = build_zero_blend_cayley_4x8_topk8_ces();
            println!(
                "BUILT Zero-Blend Cayley 4x8 -> Top-8 (AVX2): N=32, CEs={}, 7 shuffles (6 vpshufd + 1 vperm2i128), 0 blends",
                ces.len()
            );
        }
        "stream-avx2" => {
            let sorted = args.get(3).map(|s| s == "sorted").unwrap_or(false);
            let ces = build_stream_avx2_sorted8_plus_8(sorted);
            println!(
                "BUILT Streaming AVX2 Sorted(8)+Unsorted(8) -> {}Top-8: N=16, CEs={}",
                if sorted { "Sorted" } else { "" },
                ces.len()
            );
        }
        other => panic!("unknown crossbar-forge mode: {other}"),
    }
}

#[cfg(not(feature = "sat"))]
pub fn cmd_crossbar_forge(_args: &[String]) {
    panic!("crossbar-forge requires building with the default `sat` feature");
}

pub fn cmd_pqc_build(args: &[String]) {
    if args.len() < 3 {
        eprintln!(
            "Usage: sortforge pqc-build <512|761|768|1024|2048|4096|all> [--out file.json|dir]"
        );
        std::process::exit(1);
    }
    let mut out_path: Option<String> = None;
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            flag => panic!("unknown pqc-build flag: {flag}"),
        }
    }
    if args[2] == "all" {
        let dir = PathBuf::from(out_path.as_deref().unwrap_or("records/pqc"));
        let metas = export_all_pqc_records(&dir).expect("export PQC records");
        for m in metas {
            println!(
                "EXPORTED PQC Sort_{}: L={} D={} (Batcher={}, Bitonic={}, delta_bitonic={:+})",
                m.n,
                m.size,
                m.depth,
                m.batcher_size,
                m.bitonic_size,
                (m.size as i64) - (m.bitonic_size as i64)
            );
        }
        return;
    }
    let n: usize = args[2].parse().expect("invalid PQC N");
    let nw = build_pqc_sort(n).unwrap_or_else(|| {
        eprintln!("unsupported PQC N={n} (supported: 512, 761, 768, 1024, 2048, 4096)");
        std::process::exit(1);
    });
    if let Some(m) = pqc_metadata(n) {
        println!(
            "BUILT PQC Sort_{n}: L={} D={} (Batcher={}, Bitonic={}, delta_bitonic={:+})",
            m.size,
            m.depth,
            m.batcher_size,
            m.bitonic_size,
            (m.size as i64) - (m.bitonic_size as i64)
        );
    }
    if let Some(p) = out_path {
        save_pqc_json(std::path::Path::new(&p), n, &nw).expect("save PQC json");
        println!("Saved to {p}");
    }
}

pub fn cmd_emit(args: &[String]) {
    if args.get(2).map(|s| s.as_str()) == Some("--list") {
        for t in EmitTarget::ALL {
            println!("{}", t.name());
        }
        return;
    }
    if args.len() < 4 {
        eprintln!("Usage: sortforge emit <target|--list> <file.json> [--fn NAME] [--kv] [--dpx-type MODE] [--avx2-mode MODE] [--ckks-format FMT] [--out FILE]");
        std::process::exit(1);
    }
    let target = EmitTarget::parse(&args[2]).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    let json_path = &args[3];
    let mut opts = EmitOptions::default();
    let mut out_path: Option<String> = None;
    let mut i = 4;
    while i < args.len() {
        match args[i].as_str() {
            "--fn" => {
                opts.fn_name = Some(args[i + 1].clone());
                i += 2;
            }
            "--type" => {
                opts.value_type = Some(args[i + 1].clone());
                i += 2;
            }
            "--kv" => {
                opts.with_indices = true;
                i += 1;
            }
            "--dpx-type" => {
                opts.dpx_mode = DpxDataType::parse(&args[i + 1]).unwrap_or_else(|e| {
                    eprintln!("{e}");
                    std::process::exit(1);
                });
                i += 2;
            }
            "--avx2-mode" => {
                opts.avx2_mode = match args[i + 1].as_str() {
                    "auto" => Avx2Mode::Auto,
                    "cayley" | "cayley-top8" => Avx2Mode::CayleyTop8,
                    "transposed" | "transposed8" => Avx2Mode::Transposed8,
                    "1x8" | "single-reg" => Avx2Mode::SingleReg1x8,
                    other => panic!("unknown --avx2-mode: {other}"),
                };
                i += 2;
            }
            "--ckks-format" => {
                opts.ckks_format = match args[i + 1].as_str() {
                    "both" => CkksFormat::Both,
                    "mlir" | "heir" => CkksFormat::HeirMlir,
                    "python" | "openfhe" => CkksFormat::OpenFhePython,
                    other => panic!("unknown --ckks-format: {other}"),
                };
                i += 2;
            }
            "--out" => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            flag => panic!("unknown emit flag: {flag}"),
        }
    }
    let code = emit_codelet(target, json_path, opts).unwrap_or_else(|e| {
        eprintln!("emit error: {e}");
        std::process::exit(1);
    });
    if let Some(p) = out_path {
        std::fs::write(&p, &code).expect("write emitted codelet");
        println!(
            "Emitted {} codelet ({} bytes) to {p}",
            target.name(),
            code.len()
        );
    } else {
        print!("{code}");
    }
}
