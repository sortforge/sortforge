mod avx2_eval;
mod evo;
mod network;
mod prefix;
mod sat_sniper;

use evo::{run_hunt, run_repair_sa, HuntConfig};
use network::{compute_depth, load_json, nw_to_ops, verify_independent, Mode, CE};
use prefix::{compute_prefix_states, hunt_n32_prefixes};
use sat_sniper::run_snipe_sweep;
use std::env;
use std::path::PathBuf;

struct Cli {
    mode: Mode,
    n: usize,
    seconds: f64,
    sym: bool,
    threads: usize,
    seeds: Vec<String>,
    prefix_len: Option<usize>,
    out_dir: PathBuf,
    tag: String,
    depth_bias: bool,
    rng: u64,
    target_l: Option<usize>,
    max_depth: usize,
    snipe_fails: u32,
    snipe_ms: u64,
}

fn parse_cli(args: &[String]) -> Cli {
    let mode = match args[2].as_str() {
        "sort" => Mode::Sort,
        "median" => Mode::Median,
        other => panic!("unknown mode: {other}"),
    };
    let n: usize = args[3].parse().unwrap();
    let mut cli = Cli {
        mode,
        n,
        seconds: args[4].parse().unwrap(),
        sym: n % 2 == 0,
        threads: thread_count(),
        seeds: Vec::new(),
        prefix_len: None,
        out_dir: PathBuf::from("forge_records"),
        tag: format!("{mode:?}"),
        depth_bias: false,
        rng: 42,
        target_l: None,
        max_depth: 999,
        snipe_fails: 4,
        snipe_ms: 300,
    };
    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--sym" => { cli.sym = args[i + 1] != "0"; i += 2; }
            "--threads" => { cli.threads = args[i + 1].parse().unwrap(); i += 2; }
            "--seed" => { cli.seeds.push(args[i + 1].clone()); i += 2; }
            "--prefix-len" => { cli.prefix_len = Some(args[i + 1].parse().unwrap()); i += 2; }
            "--out" => { cli.out_dir = PathBuf::from(&args[i + 1]); i += 2; }
            "--tag" => { cli.tag = args[i + 1].clone(); i += 2; }
            "--depth" => { cli.depth_bias = true; i += 1; }
            "--rng" => { cli.rng = args[i + 1].parse().unwrap(); i += 2; }
            "--target-l" => { cli.target_l = Some(args[i + 1].parse().unwrap()); i += 2; }
            "--max-depth" => { cli.max_depth = args[i + 1].parse().unwrap(); i += 2; }
            "--snipe-fails" => { cli.snipe_fails = args[i + 1].parse().unwrap(); i += 2; }
            "--snipe-ms" => { cli.snipe_ms = args[i + 1].parse().unwrap(); i += 2; }
            other => panic!("unknown flag: {other}"),
        }
    }
    if cli.n % 2 == 1 { cli.sym = false; }
    cli
}

fn thread_count() -> usize {
    std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8)
}

fn build_cfg(c: &Cli) -> HuntConfig {
    let (prefix, seed_ops) = if !c.seeds.is_empty() {
        let first = load_json(&c.seeds[0]);
        assert_eq!(first.n, c.n, "seed N mismatch");
        let plen = c.prefix_len.unwrap_or(0);
        let pref = first.nw[..plen].to_vec();
        let sops = c.seeds.iter().map(|sf| {
            let net = load_json(sf);
            assert_eq!(net.n, c.n);
            nw_to_ops(c.n, &net.nw[plen..], c.sym)
        }).collect();
        (pref, sops)
    } else {
        let plen = c.prefix_len.unwrap_or(c.n / 2);
        let pref: Vec<CE> = (0..(c.n / 2)).take(plen).map(|p| CE::new(2 * p, 2 * p + 1)).collect();
        (pref, Vec::new())
    };
    let (states_primary, states_secondary) = compute_prefix_states(c.n, c.mode, c.sym, &prefix);
    HuntConfig {
        n: c.n, mode: c.mode, sym: c.sym, threads: c.threads, seconds: c.seconds,
        prefix, states_primary, states_secondary, seed_ops,
        out_dir: c.out_dir.clone(), tag: c.tag.clone(),
        base_seed: c.rng, target_depth_weight: c.depth_bias,
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("sortforge — AVX2 + GLS + CaDiCaL SAT sorting & median network synthesizer\n");
        eprintln!("Usage:");
        eprintln!("  sortforge hunt   <sort|median> <N> <seconds> [options]");
        eprintln!("  sortforge repair <sort|median> <N> <seconds> --target-l <L> --seed <file.json> [options]");
        eprintln!("  sortforge snipe  <sort|median> <N> <per_job_sec> --seed <file.json> [--depth] [--target-l <L>]");
        eprintln!("  sortforge verify <sort|median> <file.json>");
        eprintln!("  sortforge export-states <sort|median> <N> <out.bin> --seed <file.json> [--prefix-len P] [--sym 0|1]");
        eprintln!("  sortforge n32-prefixes <trials> [hunt_seconds]");
        return;
    }

    match args[1].as_str() {
        "hunt" => { run_hunt(build_cfg(&parse_cli(&args))); }
        "repair" => {
            let c = parse_cli(&args);
            let tgt = c.target_l.expect("--target-l required for repair");
            run_repair_sa(build_cfg(&c), tgt, c.max_depth, c.snipe_fails, c.snipe_ms);
        }
        "snipe" => {
            let c = parse_cli(&args);
            assert!(!c.seeds.is_empty(), "--seed required for snipe");
            let cfg = build_cfg(&c);
            run_snipe_sweep(
                cfg.n, cfg.mode, cfg.sym, &cfg.prefix, &cfg.seed_ops[0],
                &cfg.states_primary, &cfg.states_secondary,
                cfg.threads, (c.seconds * 1000.0).max(50.0) as u64,
                cfg.out_dir, cfg.tag, c.depth_bias, c.target_l,
            );
        }
        "verify" => {
            let mode = match args[2].as_str() { "sort" => Mode::Sort, "median" => Mode::Median, o => panic!("unknown mode: {o}") };
            let net = load_json(&args[3]);
            match verify_independent(net.n, mode, &net.nw) {
                Ok(true) => println!("EXACT_PASS: {:?} N={} L={} D={}", mode, net.n, net.nw.len(), compute_depth(&net.nw)),
                Ok(false) => { eprintln!("FAIL: invalid {:?} network!", mode); std::process::exit(1); }
                Err(msg) => println!("SKIP ({msg}): {:?} N={} L={} D={}", mode, net.n, net.nw.len(), compute_depth(&net.nw)),
            }
        }
        "export-states" => {
            // Usage: sortforge export-states <sort|median> <N> <out.bin> --seed <file.json> [--prefix-len P] [--sym 0|1]
            let mode = match args[2].as_str() { "sort" => Mode::Sort, "median" => Mode::Median, o => panic!("unknown mode: {o}") };
            let n: usize = args[3].parse().unwrap();
            let out_path = &args[4];
            let mut sym = n % 2 == 0;
            let mut seed_file = String::new();
            let mut plen_opt: Option<usize> = None;
            let mut i = 5;
            while i < args.len() {
                match args[i].as_str() {
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--seed" => { seed_file = args[i + 1].clone(); i += 2; }
                    "--prefix-len" => { plen_opt = Some(args[i + 1].parse().unwrap()); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let net = load_json(&seed_file);
            assert_eq!(net.n, n);
            let plen = plen_opt.unwrap_or(0);
            let pref = &net.nw[..plen];
            let seed_ops = nw_to_ops(n, &net.nw[plen..], sym);
            let (s1, s2) = compute_prefix_states(n, mode, sym, pref);
            // Binary layout (little-endian u32):
            // [magic=0x53464731, n, mode(0=sort,1=med), sym(0/1), pref_len, seed_ops_len, s1_len, s2_len]
            // followed by pref CEs (u32 packed i|(j<<8)), seed_ops (Op::to_u32), s1 (u32), s2 (u32)
            let mut buf: Vec<u8> = Vec::with_capacity(32 + 4 * (pref.len() + seed_ops.len() + s1.len() + s2.len()));
            let push_u32 = |b: &mut Vec<u8>, v: u32| b.extend_from_slice(&v.to_le_bytes());
            push_u32(&mut buf, 0x53464731);
            push_u32(&mut buf, n as u32);
            push_u32(&mut buf, if mode == Mode::Sort { 0 } else { 1 });
            push_u32(&mut buf, if sym { 1 } else { 0 });
            push_u32(&mut buf, pref.len() as u32);
            push_u32(&mut buf, seed_ops.len() as u32);
            push_u32(&mut buf, s1.len() as u32);
            push_u32(&mut buf, s2.len() as u32);
            for &ce in pref { push_u32(&mut buf, (ce.i as u32) | ((ce.j as u32) << 8)); }
            for &op in &seed_ops { push_u32(&mut buf, op.to_u32()); }
            for &x in &s1 { push_u32(&mut buf, x); }
            for &x in &s2 { push_u32(&mut buf, x); }
            std::fs::write(out_path, &buf).expect("failed to write state bin");
            println!("Exported {}: N={} mode={:?} sym={} pref={} tail_ops={} |O1|={} |O2|={} ({} bytes)",
                out_path, n, mode, sym, pref.len(), seed_ops.len(), s1.len(), s2.len(), buf.len());
        }
        "n32-prefixes" => {
            let trials: usize = args[2].parse().unwrap();
            let hunt_sec: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.0);
            let top = hunt_n32_prefixes(trials, 20261205);
            for (rank, (sz, pref80, _)) in top.iter().enumerate() {
                println!("  Rank #{}: |O_80| = {} | L5={:?}", rank + 1, sz, &pref80[64..70]);
            }
            if hunt_sec > 0.0 {
                let (sz, pref80, raw) = top[0].clone();
                let filtered: Vec<u32> = raw.into_iter().filter(|&x| {
                    let wt = x.count_ones() as usize;
                    wt > 0 && wt <= 16 && x != network::sorted_target(32, wt)
                }).collect();
                run_hunt(HuntConfig {
                    n: 32, mode: Mode::Sort, sym: true, threads: thread_count(), seconds: hunt_sec,
                    prefix: pref80, states_primary: filtered, states_secondary: Vec::new(),
                    seed_ops: Vec::new(), out_dir: PathBuf::from("forge_records"),
                    tag: format!("N32_Q5_{sz}"), base_seed: 99991, target_depth_weight: false,
                });
            }
        }
        other => panic!("unknown subcommand: {other}"),
    }
}
