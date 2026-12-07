//! Hardware-aware forge, constructive builder, and codelet emission subcommands.

use super::ArgCursor;
#[cfg(feature = "sat")]
use crate::forge::crossbar::{
    build_stream_avx2_sorted8_plus_8, build_zero_blend_cayley_4x8_topk8_ces, run_avx512_1reg,
    run_half_ce_layered, run_neon_2x4, Avx512OneRegConfig, CrossbarTask, HalfCeConfig,
    Neon2x4Config,
};
use crate::forge::dpx::{
    build_am3_merge, build_am3_sort, build_byz_trim3, save_dpx_json, verify_dpx_exhaustive,
};
#[cfg(feature = "sat")]
use crate::forge::dpx::{run_dpx_forge, DpxForgeConfig, DpxTask};
use crate::forge::emit::{
    emit_codelet, Avx2Mode, CkksFormat, DpxDataType, EmitOptions, EmitTarget,
};
use crate::forge::periodic::{
    batcher_oe_sort_depth, batcher_oe_sort_size, batcher_oe_sort_sizes, build_promoted_f,
    build_universal_sort_mode, compute_depth_pairs, sigma, universal_sort_dp_sizes,
    universal_sort_pareto_frontier, universal_sort_pareto_frontier_with_sizes,
    verify_periodic_exhaustive, ConstructMode,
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
use crate::network::{Mode, CE};
use crate::sat::verify_cadical_exact;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[cfg(feature = "sat")]
fn parse_timeout_and_out(
    cur: &mut ArgCursor<'_>,
    default_timeout: u64,
    cmd_name: &str,
) -> (u64, Option<String>) {
    let mut timeout_sec = default_timeout;
    let mut out_path = None;
    while let Some(flag) = cur.next_flag() {
        match flag {
            "--timeout" => timeout_sec = cur.next_parse_expect("invalid --timeout"),
            "--out" => out_path = Some(cur.next_string()),
            _ => panic!("unknown {cmd_name} flag: {flag}"),
        }
    }
    (timeout_sec, out_path)
}

#[cfg(feature = "sat")]
pub fn cmd_xor_forge(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let task = XorTask::parse(cur.next_str());
    let n: usize = cur.next_parse();
    let depth: usize = cur.next_parse();
    let mut pow2_only = false;
    let mut sorted_blocks = 0usize;
    let mut stream_k = 0usize;
    let mut fixed_masks: Option<Vec<usize>> = None;
    let mut scan_trials = 0usize;
    let mut timeout_sec = 60.0f64;
    let mut out_dir = PathBuf::from("xor_kernels");

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--pow2" => pow2_only = true,
            "--sorted-blocks" => sorted_blocks = cur.next_parse(),
            "--stream-k" => stream_k = cur.next_parse(),
            "--masks" => fixed_masks = Some(cur.next_csv_usize()),
            "--scan" => scan_trials = cur.next_parse(),
            "--timeout" => timeout_sec = cur.next_parse(),
            "--out" => out_dir = cur.next_path(),
            _ => panic!("unknown xor-forge flag: {flag}"),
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
    let mut cur = ArgCursor::new(args, 2);
    let task = XorTask::parse(cur.next_str());
    let n: usize = cur.next_parse();
    let depth: usize = cur.next_parse();
    let mut std_only = false;
    let mut prefix = StridePrefix::None;
    let mut fixed_strides: Option<Vec<usize>> = None;
    let mut scan_trials = 0usize;
    let mut timeout_sec = 60.0f64;
    let mut out_dir = PathBuf::from("stride_nets");

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--std" => std_only = true,
            "--hypercube" => prefix = StridePrefix::Hypercube,
            "--prefix" => prefix = StridePrefix::parse(cur.next_str()),
            "--strides" => fixed_strides = Some(cur.next_csv_usize()),
            "--scan" => scan_trials = cur.next_parse(),
            "--timeout" => timeout_sec = cur.next_parse(),
            "--out" => out_dir = cur.next_path(),
            _ => panic!("unknown stride-forge flag: {flag}"),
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
    let mut cur = ArgCursor::new(args, 2);
    let task = DpxTask::parse(cur.next_str());
    let n: usize = cur.next_parse();
    let depth: usize = cur.next_parse();
    let mut max_insns: Option<usize> = None;
    let mut out_path: Option<PathBuf> = None;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--max-insns" => max_insns = Some(cur.next_parse()),
            "--out" => out_path = Some(cur.next_path()),
            _ => panic!("unknown dpx-forge flag: {flag}"),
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

pub fn cmd_dpx_build(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let net = match cur.next_str() {
        "am3-sort" => build_am3_sort(cur.next_parse_expect("invalid N for am3-sort")),
        "am3-merge" => {
            let a = cur.next_parse_expect("invalid A for am3-merge");
            let b = cur.next_parse_expect("invalid B for am3-merge");
            build_am3_merge(a, b)
        }
        "byz-trim3" => {
            let n = cur.next_parse_expect("invalid N for byz-trim3");
            let f = cur.next_parse_expect("invalid F for byz-trim3");
            build_byz_trim3(n, f)
        }
        other => panic!("unknown dpx-build mode: {other} (use am3-sort | am3-merge | byz-trim3)"),
    };

    let mut out_path: Option<PathBuf> = None;
    let mut do_verify = false;
    while let Some(flag) = cur.next_flag() {
        match flag {
            "--out" => out_path = Some(cur.next_path()),
            "--verify" => do_verify = true,
            _ => panic!("unknown dpx-build flag: {flag}"),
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
/// for ANY `N >= 2` (`sortforge construct <N> [--min-size | --min-depth | --pareto] [--out path.json] [--verify]`,
/// `sortforge construct periodic <g> <d> [--verify]`, or `sortforge construct bench <maxN>`).
pub fn cmd_construct(args: &[String]) {
    if args.len() < 3 {
        eprintln!("Usage: sortforge construct <N> [--min-size | --min-depth | --pareto] [--out path.json] [--verify]");
        eprintln!("       sortforge construct periodic <g> <d> [--verify]");
        eprintln!("       sortforge construct bench <maxN>");
        std::process::exit(1);
    }
    if args[2] == "bench" {
        let max_n: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1024);
        let dp = universal_sort_dp_sizes(max_n);
        let pareto = universal_sort_pareto_frontier_with_sizes(max_n, &dp);
        let batcher_all = batcher_oe_sort_sizes(max_n);
        let mut beats = 0usize;
        let mut ties = 0usize;
        let mut total_saved: i64 = 0;
        let mut total_ours: i64 = 0;
        let mut total_batcher: i64 = 0;
        let mut max_saved: (usize, i64) = (0, 0);
        for (n, &ours) in dp.iter().enumerate().skip(2) {
            let b = batcher_all[n];
            let diff = (b as i64) - (ours as i64);
            if diff > 0 {
                beats += 1;
            } else if diff == 0 {
                ties += 1;
            }
            total_saved += diff;
            total_ours += ours as i64;
            total_batcher += b as i64;
            if diff > max_saved.1 {
                max_saved = (n, diff);
            }
        }
        println!(
            "UNIVERSAL CONSTRUCTIVE BENCHMARK N=2..={max_n}: beats_Batcher={beats}/{} ties={ties} total_gates_saved={total_saved} (sum_ours={total_ours}, sum_Batcher={total_batcher}) max_saving=-{} (at N={})",
            max_n - 1,
            max_saved.1,
            max_saved.0
        );
        let showcase = [
            16, 20, 24, 32, 36, 40, 44, 48, 52, 56, 60, 61, 64, 72, 80, 96, 100, 112, 128, 160,
            192, 200, 208, 240, 256, 320, 384, 500, 512, 761, 768, 1000, 1024, 1536, 2048, 3072,
            4096,
        ];
        for n in showcase {
            if n <= max_n {
                let ours = dp[n];
                let b = batcher_oe_sort_size(n);
                let bd = batcher_oe_sort_depth(n);
                let min_d = pareto[n].last().map_or(bd, |p| p.depth);
                let min_d_sz = pareto[n].last().map_or(ours, |p| p.size);
                println!(
                    "  N={n:>4}: ours={ours:>6}  Batcher={b:>6}  delta={:>+6} | minD={min_d:>2} (L={min_d_sz:>6}, BatcherD={bd:>2}, dD={:>+3})",
                    (ours as i64) - (b as i64),
                    (min_d as i64) - (bd as i64)
                );
            }
        }
        return;
    }
    if args[2] == "periodic" {
        let mut cur = ArgCursor::new(args, 3);
        let g: usize = cur.next_parse_expect("invalid g");
        let d: usize = cur.next_parse_expect("invalid d");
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

    let mut cur = ArgCursor::new(args, 2);
    let n: usize = cur.next_parse_expect("invalid N");
    let mut out_path: Option<String> = None;
    let mut do_verify = false;
    let mut mode = ConstructMode::MinSize;
    let mut show_pareto = false;
    while let Some(flag) = cur.next_flag() {
        match flag {
            "--out" => out_path = Some(cur.next_string()),
            "--verify" => do_verify = true,
            "--min-size" => mode = ConstructMode::MinSize,
            "--min-depth" => mode = ConstructMode::MinDepth,
            "--pareto" => show_pareto = true,
            _ => panic!("unknown construct flag: {flag}"),
        }
    }
    if n < 2 {
        eprintln!("unsupported constructive N={n} (requires N >= 2)");
        std::process::exit(1);
    }
    if show_pareto {
        let front = universal_sort_pareto_frontier(n);
        let b = batcher_oe_sort_size(n);
        let bd = batcher_oe_sort_depth(n);
        println!("PARETO FRONTIER Sort_{n} (Batcher L={b}, D={bd}):");
        for p in &front[n] {
            println!(
                "  L={:>6} (delta={:>+6})  D={:>2} (dD={:>+3})",
                p.size,
                (p.size as i64) - (b as i64),
                p.depth,
                (p.depth as i64) - (bd as i64)
            );
        }
        return;
    }
    let nw = build_universal_sort_mode(n, mode);
    let depth = compute_depth_pairs(n, &nw);
    let batcher = batcher_oe_sort_size(n);
    let batcher_d = batcher_oe_sort_depth(n);
    let mode_tag = match mode {
        ConstructMode::MinSize => "min-size",
        ConstructMode::MinDepth => "min-depth",
    };
    println!(
        "BUILT CONSTRUCTIVE Sort_{n} [{mode_tag}]: L={} D={depth} (Batcher L={batcher} D={batcher_d}, dL={:+}, dD={:+})",
        nw.len(),
        (nw.len() as i64) - (batcher as i64),
        (depth as i64) - (batcher_d as i64)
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
            let _ = write!(s, "[{a},{b}]");
        }
        s.push_str("]}\n");
        std::fs::write(p, s).expect("write constructive json");
        println!("Saved to {p}");
    }
}

#[cfg(feature = "sat")]
pub fn cmd_stream_forge(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let task = StreamTask::parse(cur.next_str());
    let backend = StreamBackend::parse(cur.next_str());
    let depth: usize = cur.next_parse();
    let mut min_gates = false;
    let mut timeout_sec = 120u64;
    let mut allowed_masks = Vec::new();
    let mut scan_trials = 0usize;
    let mut out_path: Option<String> = None;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--min-gates" => min_gates = true,
            "--timeout" => timeout_sec = cur.next_parse(),
            "--masks" => allowed_masks = cur.next_csv_usize(),
            "--scan" => scan_trials = cur.next_parse(),
            "--out" => out_path = Some(cur.next_string()),
            _ => panic!("unknown stream-forge flag: {flag}"),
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
    let mut cur = ArgCursor::new(args, 2);
    match cur.next_str() {
        "simd-1reg" => {
            // tier-forge simd-1reg <L> <task> <D> <max_cross> [--timeout S] [--out f]
            let lanes: usize = cur.next_parse();
            let task = TierTask::parse(cur.next_str());
            let depth: usize = cur.next_parse();
            let max_cross: usize = cur.next_parse();
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 120, "tier-forge");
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
            let lanes: usize = cur.next_parse();
            let task = TierTask::parse(cur.next_str());
            let rounds: usize = cur.next_parse();
            let mut scan_trials = 0usize;
            let mut timeout_sec = 120u64;
            let mut out_path = None;
            while let Some(flag) = cur.next_flag() {
                match flag {
                    "--scan" => scan_trials = cur.next_parse(),
                    "--timeout" => timeout_sec = cur.next_parse(),
                    "--out" => out_path = Some(cur.next_string()),
                    _ => panic!("unknown tier-forge flag: {flag}"),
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
            let lanes: usize = cur.next_parse();
            let items: usize = cur.next_parse();
            let task = TierTask::parse(cur.next_str());
            let rounds: usize = cur.next_parse();
            let mut striped_topk = false;
            let mut scan_trials = 0usize;
            let mut fixed_masks = Vec::new();
            let mut timeout_sec = 120u64;
            let mut out_path = None;
            while let Some(flag) = cur.next_flag() {
                match flag {
                    "--striped" => striped_topk = true,
                    "--scan" => scan_trials = cur.next_parse(),
                    "--masks" => fixed_masks = cur.next_csv_usize(),
                    "--timeout" => timeout_sec = cur.next_parse(),
                    "--out" => out_path = Some(cur.next_string()),
                    _ => panic!("unknown tier-forge flag: {flag}"),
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

#[cfg(feature = "sat")]
pub fn cmd_window_forge(args: &[String]) {
    if args.len() < 4 {
        eprintln!("Usage: sortforge window-forge <task> <D> [--max-ce L] [--max-ops K] [--timeout S] [--out file.json]");
        std::process::exit(1);
    }
    let mut cur = ArgCursor::new(args, 2);
    let task = WindowTask::parse(cur.next_str());
    let depth: usize = cur.next_parse_expect("invalid depth D");
    let mut max_ce: Option<usize> = None;
    let mut max_ops: Option<usize> = None;
    let mut timeout_sec: u64 = 60;
    let mut out_path: Option<String> = None;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--max-ce" => max_ce = Some(cur.next_parse_expect("invalid --max-ce")),
            "--max-ops" => max_ops = Some(cur.next_parse_expect("invalid --max-ops")),
            "--timeout" => timeout_sec = cur.next_parse_expect("invalid --timeout"),
            "--out" => out_path = Some(cur.next_string()),
            _ => panic!("unknown window-forge flag: {flag}"),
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
    let mut cur = ArgCursor::new(args, 2);
    match cur.next_str() {
        "avx512-1reg" => {
            let task = CrossbarTask::parse(cur.next_str());
            let depth: usize = cur.next_parse_expect("invalid depth");
            let max_cross: usize = cur.next_parse_expect("invalid max_cross");
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 60, "crossbar-forge");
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
            let task = CrossbarTask::parse(cur.next_str());
            let steps: usize = cur.next_parse_expect("invalid steps");
            let max_perms: usize = cur.next_parse_expect("invalid max_perms");
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 60, "crossbar-forge");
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
            let task = CrossbarTask::parse(cur.next_str());
            let n: usize = cur.next_parse_expect("invalid N");
            let depth: usize = cur.next_parse_expect("invalid depth");
            let max_ops: usize = cur.next_parse_expect("invalid max_ops");
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 60, "crossbar-forge");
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
            let sorted = cur.next_flag() == Some("sorted");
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
    let mut cur = ArgCursor::new(args, 2);
    let target = cur.next_str();
    let mut out_path: Option<String> = None;
    while let Some(flag) = cur.next_flag() {
        match flag {
            "--out" => out_path = Some(cur.next_string()),
            _ => panic!("unknown pqc-build flag: {flag}"),
        }
    }
    if target == "all" {
        let dir = PathBuf::from(out_path.as_deref().unwrap_or("experimental/records/pqc"));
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
    let n: usize = target.parse().expect("invalid PQC N");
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
        save_pqc_json(Path::new(&p), n, &nw).expect("save PQC json");
        println!("Saved to {p}");
    }
}

pub fn cmd_emit(args: &[String]) {
    if args.get(2).is_some_and(|s| s == "--list") {
        for t in EmitTarget::ALL {
            println!("{}", t.name());
        }
        return;
    }
    if args.len() < 4 {
        eprintln!("Usage: sortforge emit <target|--list> <file.json> [--fn NAME] [--kv] [--dpx-type MODE] [--avx2-mode MODE] [--ckks-format FMT] [--out FILE]");
        std::process::exit(1);
    }
    let mut cur = ArgCursor::new(args, 2);
    let target = EmitTarget::parse(cur.next_str()).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    let json_path = cur.next_str();
    let mut opts = EmitOptions::default();
    let mut out_path: Option<String> = None;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--fn" => opts.fn_name = Some(cur.next_string()),
            "--type" => opts.value_type = Some(cur.next_string()),
            "--kv" => opts.with_indices = true,
            "--dpx-type" => {
                opts.dpx_mode = DpxDataType::parse(cur.next_str()).unwrap_or_else(|e| {
                    eprintln!("{e}");
                    std::process::exit(1);
                });
            }
            "--avx2-mode" => {
                opts.avx2_mode = match cur.next_str() {
                    "auto" => Avx2Mode::Auto,
                    "cayley" | "cayley-top8" => Avx2Mode::CayleyTop8,
                    "transposed" | "transposed8" => Avx2Mode::Transposed8,
                    "1x8" | "single-reg" => Avx2Mode::SingleReg1x8,
                    other => panic!("unknown --avx2-mode: {other}"),
                };
            }
            "--ckks-format" => {
                opts.ckks_format = match cur.next_str() {
                    "both" => CkksFormat::Both,
                    "mlir" | "heir" => CkksFormat::HeirMlir,
                    "python" | "openfhe" => CkksFormat::OpenFhePython,
                    other => panic!("unknown --ckks-format: {other}"),
                };
            }
            "--out" => out_path = Some(cur.next_string()),
            _ => panic!("unknown emit flag: {flag}"),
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
