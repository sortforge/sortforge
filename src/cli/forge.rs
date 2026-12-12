//! Hardware-aware forge, constructive builder, and codelet emission subcommands.

use super::ArgCursor;
#[cfg(feature = "sat")]
use crate::forge::common::SatOutcome;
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
#[cfg(feature = "sat")]
use crate::forge::periodic::{M4_Q2_4_25, SORT_16_60};
#[cfg(feature = "sat")]
use crate::forge::periodic_synth::{
    optimize_streaming_schedule, pareto_skyline, schedule_pebble, synthesize_periodic_sa,
    synthesize_periodic_sat, PebbleOp, PeriodicSaConfig, PeriodicSatConfig, SwarProfiles,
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
use crate::json::write_file_creating_parents;
use crate::network::{Mode, CE};
use crate::sat::verify_cadical_exact;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn require_args(args: &[String], min_len: usize, usage: &str) {
    if args.len() < min_len {
        eprintln!("Usage: {usage}");
        std::process::exit(1);
    }
}

macro_rules! sat_cmd {
    ($fn_name:ident, $cmd_label:literal, $args:ident, $body:block) => {
        #[cfg(feature = "sat")]
        pub fn $fn_name($args: &[String]) $body

        #[cfg(not(feature = "sat"))]
        pub fn $fn_name(_args: &[String]) {
            eprintln!("{} requires building with the default `sat` feature", $cmd_label);
            std::process::exit(1);
        }
    };
}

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

sat_cmd!(cmd_xor_forge, "xor-forge", args, {
    require_args(
        args,
        5,
        "sortforge xor-forge <task> <N> <D> [--pow2] [--sorted-blocks B] [--stream-k K] [--masks m1,m2,...] [--scan T] [--timeout S] [--out dir]",
    );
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
});

sat_cmd!(cmd_stride_forge, "stride-forge", args, {
    require_args(
        args,
        5,
        "sortforge stride-forge <task> <N> <D> [--std] [--hypercube] [--prefix P] [--strides d1,d2,...] [--scan T] [--timeout S] [--out dir]",
    );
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
});

sat_cmd!(cmd_dpx_forge, "dpx-forge", args, {
    require_args(
        args,
        5,
        "sortforge dpx-forge <sort|merge:AxB|merge3:AxBxC> <N> <D> [--max-insns K] [--out file.json]",
    );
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
});

pub fn cmd_dpx_build(args: &[String]) {
    require_args(
        args,
        4,
        "sortforge dpx-build <am3-sort N | am3-merge A B | byz-trim3 N F> [--verify] [--out file.json]",
    );
    let mut cur = ArgCursor::new(args, 2);
    let net = match cur.next_str() {
        "am3-sort" => build_am3_sort(cur.next_parse_expect("invalid N for am3-sort")),
        "am3-merge" => {
            require_args(args, 5, "sortforge dpx-build am3-merge <A> <B> [--verify] [--out file.json]");
            let a = cur.next_parse_expect("invalid A for am3-merge");
            let b = cur.next_parse_expect("invalid B for am3-merge");
            build_am3_merge(a, b)
        }
        "byz-trim3" => {
            require_args(args, 5, "sortforge dpx-build byz-trim3 <N> <F> [--verify] [--out file.json]");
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
        "BUILT DPX {} N={} D={d} insns={insns} ({s3}xSort3 + {s2}xSort2)",
        net.task.label(),
        net.n
    );
    if do_verify {
        match verify_dpx_exhaustive(&net) {
            Ok(_) => println!(
                "EXACT_DPX_PASS: {} N={} D={d} insns={insns} ({s3}xSort3 + {s2}xSort2)",
                net.task.label(),
                net.n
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

/// Build (and optionally CaDiCaL-verify or save) a universal constructive sorting network.
pub fn cmd_construct(args: &[String]) {
    require_args(
        args,
        3,
        "sortforge construct <N [--min-size|--min-depth|--pareto] [--out file.json] [--verify] | periodic <g> <d> [--verify] | bench <maxN>>",
    );
    if args[2] == "bench" {
        let max_n: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1024);
        if max_n < 2 {
            eprintln!("construct bench requires maxN >= 2, got {max_n}");
            std::process::exit(1);
        }
        let dp = universal_sort_dp_sizes(max_n);
        let pareto = universal_sort_pareto_frontier_with_sizes(max_n, &dp);
        let batcher_all = batcher_oe_sort_sizes(max_n);
        let (mut beats, mut ties) = (0usize, 0usize);
        let (mut total_saved, mut total_ours, mut total_batcher) = (0i64, 0i64, 0i64);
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
        require_args(args, 5, "sortforge construct periodic <g> <d> [--verify]");
        let mut cur = ArgCursor::new(args, 3);
        let g: usize = cur.next_parse_expect("invalid g");
        let d: usize = cur.next_parse_expect("invalid d");
        if g < 1 || d < 1 {
            eprintln!("construct periodic requires g >= 1 and d >= 1, got g={g}, d={d}");
            std::process::exit(1);
        }
        let do_verify = args.iter().any(|a| a == "--verify");
        let net = build_promoted_f(g, d);
        let sig = sigma(g, &net);
        let method_a = (g - 1) * (d - 1);
        println!(
            "BUILT PERIODIC F({g}, {d}): C={} sigma={sig} (MethodA={method_a}, +{})",
            net.len(),
            sig.saturating_sub(method_a)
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
        let mut s = format!("{{\"n\":{n},\"size\":{},\"depth\":{depth},\"nw\":[", nw.len());
        for (idx, &(a, b)) in nw.iter().enumerate() {
            if idx > 0 {
                s.push(',');
            }
            let _ = write!(s, "[{a},{b}]");
        }
        s.push_str("]}\n");
        write_file_creating_parents(Path::new(p), &s).expect("write constructive json");
        println!("Saved to {p}");
    }
}

sat_cmd!(cmd_stream_forge, "stream-forge", args, {
    require_args(
        args,
        5,
        "sortforge stream-forge <task> <classical|xor|dpx> <D> [--min-gates] [--timeout S] [--masks m1,m2,...] [--scan T] [--out file.json]",
    );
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
});

sat_cmd!(cmd_tier_forge, "tier-forge", args, {
    require_args(
        args,
        3,
        "sortforge tier-forge <simd-1reg|simd-2reg|warp-tier> ... [--timeout S] [--out file.json]",
    );
    let mut cur = ArgCursor::new(args, 2);
    match cur.next_str() {
        "simd-1reg" => {
            require_args(
                args,
                7,
                "sortforge tier-forge simd-1reg <L> <task> <D> <max_cross> [--timeout S] [--out f]",
            );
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
            require_args(
                args,
                6,
                "sortforge tier-forge simd-2reg <L> <task> <rounds> [--scan T] [--timeout S] [--out f]",
            );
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
            require_args(
                args,
                7,
                "sortforge tier-forge warp-tier <W> <M> <task> <rounds> [--striped] [--scan T] [--masks m1,m2,...] [--timeout S] [--out f]",
            );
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
});

sat_cmd!(cmd_window_forge, "window-forge", args, {
    require_args(
        args,
        4,
        "sortforge window-forge <task> <D> [--max-ce L] [--max-ops K] [--timeout S] [--out file.json]",
    );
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
});

#[cfg(feature = "sat")]
fn report_crossbar_outcome<T>(
    outcome: SatOutcome<T>,
    desc: &str,
    on_sat: impl FnOnce(T) -> String,
) {
    match outcome {
        SatOutcome::Sat(v) => println!("VERIFIED {}", on_sat(v)),
        SatOutcome::Unsat => println!("PROVEN UNSAT: {desc}"),
        SatOutcome::Timeout => {
            eprintln!("TIMEOUT: {desc}");
            std::process::exit(2);
        }
    }
}

sat_cmd!(cmd_crossbar_forge, "crossbar-forge", args, {
    require_args(
        args,
        3,
        "sortforge crossbar-forge <avx512-1reg|neon-2x4|half-ce|cayley-4x8|stream-avx2> ...",
    );
    let mut cur = ArgCursor::new(args, 2);
    match cur.next_str() {
        "avx512-1reg" => {
            require_args(
                args,
                6,
                "sortforge crossbar-forge avx512-1reg <task> <D> <max_cross> [--timeout S] [--out f]",
            );
            let task = CrossbarTask::parse(cur.next_str());
            let depth: usize = cur.next_parse_expect("invalid depth");
            let max_cross: usize = cur.next_parse_expect("invalid max_cross");
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 60, "crossbar-forge");
            let desc = format!("avx512-1reg {} D={depth} max_cross={max_cross}", task.label());
            let out = run_avx512_1reg(&Avx512OneRegConfig {
                task,
                depth,
                max_cross,
                timeout_sec,
                out_path,
            });
            report_crossbar_outcome(out, &desc, |layers| {
                format!("avx512-1reg {} D={depth} layers={}", task.label(), layers.len())
            });
        }
        "neon-2x4" => {
            require_args(
                args,
                6,
                "sortforge crossbar-forge neon-2x4 <task> <steps> <max_perms> [--timeout S] [--out f]",
            );
            let task = CrossbarTask::parse(cur.next_str());
            let steps: usize = cur.next_parse_expect("invalid steps");
            let max_perms: usize = cur.next_parse_expect("invalid max_perms");
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 60, "crossbar-forge");
            let desc = format!("neon-2x4 {} steps={steps} max_perms={max_perms}", task.label());
            let out = run_neon_2x4(&Neon2x4Config {
                task,
                steps,
                max_perms,
                timeout_sec,
                out_path,
            });
            report_crossbar_outcome(out, &desc, |plan| {
                format!("neon-2x4 {} steps={} perms={max_perms}", task.label(), plan.len())
            });
        }
        "half-ce" => {
            require_args(
                args,
                7,
                "sortforge crossbar-forge half-ce <task> <N> <D> <max_ops> [--timeout S] [--out f]",
            );
            let task = CrossbarTask::parse(cur.next_str());
            let n: usize = cur.next_parse_expect("invalid N");
            let depth: usize = cur.next_parse_expect("invalid depth");
            let max_ops: usize = cur.next_parse_expect("invalid max_ops");
            let (timeout_sec, out_path) = parse_timeout_and_out(&mut cur, 60, "crossbar-forge");
            let desc = format!("half-ce {} N={n} D={depth} max_ops={max_ops}", task.label());
            let out = run_half_ce_layered(&HalfCeConfig {
                n,
                task,
                depth,
                max_ops,
                timeout_sec,
                out_path,
            });
            report_crossbar_outcome(out, &desc, |(ces, stats)| {
                format!(
                    "half-ce {} N={n} D={depth} L={} ops={} (F={}, H={})",
                    task.label(),
                    ces.len(),
                    stats.ops_2f_h,
                    stats.full_ces,
                    stats.half_ces
                )
            });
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
});

sat_cmd!(cmd_periodic_forge, "periodic-forge", args, {
    const USAGE: &str = "Usage: sortforge periodic-forge <analyze g d | sat g d D [--max-gates C] [--max-delta M] [--max-sols K] [--timeout S] | sa g d [--max-delta M] [--target-live R] [--timeout S] [--seed S] | pebble <vm4_4|vs16> <regs> [--trials T]>";
    if args.len() >= 3 && matches!(args[2].as_str(), "-h" | "--help" | "help") {
        println!("{USAGE}");
        return;
    }
    require_args(args, 3, USAGE);
    let mut cur = ArgCursor::new(args, 2);
    match cur.next_str() {
        "analyze" => {
            require_args(args, 5, "Usage: sortforge periodic-forge analyze <g> <d>");
            let g: usize = cur.next_parse();
            let d: usize = cur.next_parse();
            let net = build_promoted_f(g, d);
            let swar = SwarProfiles::build(g, d);
            let fails = swar.count_fails(&net);
            let sched = optimize_streaming_schedule(g, &net);
            println!("F({g},{d}) [fails={fails}/{}]: {sched}", swar.total);
        }
        "sat" => {
            require_args(
                args,
                6,
                "Usage: sortforge periodic-forge sat <g> <d> <D> [--max-gates C] [--max-delta M] [--max-sols K] [--timeout S]",
            );
            let g: usize = cur.next_parse();
            let d: usize = cur.next_parse();
            let depth: usize = cur.next_parse();
            let mut max_gates: Option<usize> = None;
            let mut max_delta: usize = d;
            let mut max_solutions: usize = 32;
            let mut timeout_sec: u64 = 60;
            while let Some(flag) = cur.next_flag() {
                match flag {
                    "--max-gates" => max_gates = Some(cur.next_parse()),
                    "--max-delta" => max_delta = cur.next_parse(),
                    "--max-sols" => max_solutions = cur.next_parse(),
                    "--timeout" => timeout_sec = cur.next_parse(),
                    _ => {
                        eprintln!("error: unknown periodic-forge sat flag: {flag}\n{USAGE}");
                        std::process::exit(2);
                    }
                }
            }
            let sols = synthesize_periodic_sat(&PeriodicSatConfig {
                g,
                d,
                depth,
                max_gates,
                max_delta,
                max_solutions,
                timeout_sec,
            });
            let skyline = pareto_skyline(sols);
            println!("PARETO SKYLINE F({g}, {d}) D<={depth} ({} points):", skyline.len());
            for (i, s) in skyline.iter().enumerate() {
                println!("  #{i}: {s}");
            }
        }
        "sa" => {
            require_args(
                args,
                5,
                "Usage: sortforge periodic-forge sa <g> <d> [--max-delta M] [--target-live R] [--timeout S] [--seed S]",
            );
            let g: usize = cur.next_parse();
            let d: usize = cur.next_parse();
            let mut max_delta: usize = d.saturating_sub(1).max(1);
            let mut target_peak: usize = 28;
            let mut timeout_sec: u64 = 30;
            let mut seed: u64 = 0x1234_5678_9abc_def0;
            while let Some(flag) = cur.next_flag() {
                match flag {
                    "--max-delta" => max_delta = cur.next_parse(),
                    "--target-live" => target_peak = cur.next_parse(),
                    "--timeout" => timeout_sec = cur.next_parse(),
                    "--seed" => seed = cur.next_parse(),
                    _ => {
                        eprintln!("error: unknown periodic-forge sa flag: {flag}\n{USAGE}");
                        std::process::exit(2);
                    }
                }
            }
            let base = build_promoted_f(g, d);
            let base_s = optimize_streaming_schedule(g, &base);
            println!("BASE F({g},{d}): {base_s}");
            let cfg = PeriodicSaConfig {
                g,
                d,
                max_delta,
                target_peak,
                timeout_sec,
                seed,
            };
            if let Some(s) = synthesize_periodic_sa(&cfg, &base) {
                println!("BEST SA F({g},{d}): {s}");
            } else {
                println!("NO VALID SA SOLUTION FOUND for F({g},{d}) max_delta={max_delta}");
            }
        }
        "pebble" => {
            require_args(
                args,
                5,
                "Usage: sortforge periodic-forge pebble <vm4_4|vs16> <regs> [--trials T]",
            );
            let kind = cur.next_str();
            let regs: usize = cur.next_parse();
            let mut trials: usize = 2000;
            while let Some(flag) = cur.next_flag() {
                match flag {
                    "--trials" => trials = cur.next_parse(),
                    _ => {
                        eprintln!("error: unknown periodic-forge pebble flag: {flag}\n{USAGE}");
                        std::process::exit(2);
                    }
                }
            }
            let nw: Vec<(usize, usize)> = match kind {
                "vm4_4" => {
                    let mut v = vec![
                        (0, 1), (2, 3), (0, 2), (1, 3),
                        (4, 5), (6, 7), (4, 6), (5, 7),
                        (8, 9), (10, 11), (8, 10), (9, 11),
                        (12, 13), (14, 15), (12, 14), (13, 15),
                    ];
                    v.extend_from_slice(M4_Q2_4_25);
                    v
                }
                "vs16" => SORT_16_60.to_vec(),
                other => {
                    eprintln!("error: unknown pebble kernel: {other} (use vm4_4 | vs16)");
                    std::process::exit(2);
                }
            };
            let plan = schedule_pebble(16, &nw, regs, trials);
            println!("PEBBLE {kind}: {plan}");
            for op in &plan.ops {
                match *op {
                    PebbleOp::Load { reg, wire } => println!("  LOAD  r{reg} <- w{wire}"),
                    PebbleOp::Store { reg, wire } => println!("  STORE w{wire} <- r{reg}"),
                    PebbleOp::MinMax { ra, rb, wa, wb } => {
                        println!("  MM    r{ra}, r{rb}  /* ({wa},{wb}) */")
                    }
                }
            }
        }
        other => {
            eprintln!("error: unknown periodic-forge mode: {other}\n{USAGE}");
            std::process::exit(2);
        }
    }
});

pub fn cmd_pqc_build(args: &[String]) {
    require_args(
        args,
        3,
        "sortforge pqc-build <512|761|768|1024|2048|4096|all> [--out file.json|dir]",
    );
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
    require_args(
        args,
        4,
        "sortforge emit <target|--list> <file.json> [--fn NAME] [--kv] [--dpx-type MODE] [--avx2-mode MODE] [--ckks-format FMT] [--out FILE]",
    );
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
        write_file_creating_parents(Path::new(&p), &code).expect("write emitted codelet");
        println!(
            "Emitted {} codelet ({} bytes) to {p}",
            target.name(),
            code.len()
        );
    } else {
        print!("{code}");
    }
}
