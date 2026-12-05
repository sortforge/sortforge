mod cegis_surf;
mod network;
mod prefix_beam;
mod super_sat;
mod surf64;
mod xpollinate;

use cegis_surf::{run_cegis_surf, CegisSurfConfig};
use network::{compute_depth, load_json, nw_to_ops, save_json, split_layers, verify_independent, Mode, CE};
use prefix_beam::{
    compute_prefix_outputs_u64, extend_prefix_beam, stack_symmetric_prefixes, van_voorhis_16_layer5,
};
use super_sat::{run_ruin_sat, run_slab_lns, synthesize_from_prefix, SuperSatConfig};
use surf64::{run_surf64, Surf64Config};
use xpollinate::{best_wire_fix_reduction, sat_prune_redundant, verify_cadical_exact};
use std::env;
use std::path::PathBuf;

fn parse_mode(s: &str) -> Mode {
    match s {
        "sort" => Mode::Sort,
        "median" => Mode::Median,
        other => panic!("unknown mode: {other}"),
    }
}

fn thread_count() -> usize {
    std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("sortforge v0.6 — CEGIS-SURF64 + Partial-Cone Ruin-SAT + Subsumption Beam + Wang/Codish Super-SAT (N <= 64)\n");
        eprintln!("Usage:");
        eprintln!("  sortforge surf       <sort|median> <N> <sec> [--seed f] [--prefix-len P] [--sym 0|1] [--max-depth D] [--depth] [--escape R] [--threads T]");
        eprintln!("  sortforge cegis-surf <sort|median> <N> <sec> --seed f [--pin-layers K] [--sym 0|1] [--max-depth D] [--escape R] [--cert-every C] [--export-bin f] [--threads T]");
        eprintln!("  sortforge super-sat  <sort|median> <N> <d_rem> <sec> --seed f --prefix-len P [--sym 0|1] [--max-ce K] [--min-size] [--cegis]");
        eprintln!("  sortforge ruin-sat   <sort|median> <N> <win_layers> <rounds> <per_round_sec> --seed f [--sym 0|1] [--out dir] [--tag TAG]");
        eprintln!("  sortforge lns        <sort|median> <N> <slab_layers> <per_slab_sec> --seed f [--sym 0|1] [--depth]");
        eprintln!("  sortforge beam       <N> <add_layers> <beam_w> [--mode sort|median] [--seed f --prefix-len P | --stack16-12 | --stack16-14] [--sat-rem d_rem sec] [--min-size]");
        eprintln!("  sortforge xpollinate <sort|median> <file.json> [--out dir] [--tag TAG]");
        eprintln!("  sortforge export     <sort|median> <N> <out.bin> --seed f [--prefix-len P] [--sym 0|1]");
        eprintln!("  sortforge verify     <sort|median> <file.json>");
        return;
    }

    match args[1].as_str() {
        "surf" => {
            let mode = parse_mode(&args[2]);
            let n: usize = args[3].parse().unwrap();
            let seconds: f64 = args[4].parse().unwrap();
            let mut sym = n % 2 == 0;
            let mut threads = thread_count();
            let mut seeds: Vec<String> = Vec::new();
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
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--threads" => { threads = args[i + 1].parse().unwrap(); i += 2; }
                    "--seed" => { seeds.push(args[i + 1].clone()); i += 2; }
                    "--prefix-len" => { prefix_len = Some(args[i + 1].parse().unwrap()); i += 2; }
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    "--depth" => { depth_bias = true; i += 1; }
                    "--max-depth" => { max_depth = args[i + 1].parse().unwrap(); i += 2; }
                    "--escape" => { escape_rate = args[i + 1].parse().unwrap(); i += 2; }
                    "--rng" => { rng = args[i + 1].parse().unwrap(); i += 2; }
                    other => panic!("unknown flag: {other}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let (prefix, seed_ops) = if !seeds.is_empty() {
                let first = load_json(&seeds[0]);
                assert_eq!(first.n, n, "seed N mismatch");
                let flat: Vec<CE> = split_layers(&first.nw).into_iter().flatten().collect();
                let plen = prefix_len.unwrap_or(0);
                let pref = flat[..plen].to_vec();
                let sops = seeds.iter().map(|sf| {
                    let net = load_json(sf);
                    let f2: Vec<CE> = split_layers(&net.nw).into_iter().flatten().collect();
                    nw_to_ops(n, &f2[plen..], sym)
                }).collect();
                (pref, sops)
            } else {
                let plen = prefix_len.unwrap_or(n / 2);
                let pref: Vec<CE> = (0..(n / 2)).take(plen).map(|p| CE::new(2 * p, 2 * p + 1)).collect();
                (pref, Vec::new())
            };
            let (s1, s2) = compute_prefix_outputs_u64(n, mode, sym, &prefix, 2_000_000)
                .expect("prefix image too large (>2M states); increase --prefix-len");
            run_surf64(Surf64Config {
                n, mode, sym, threads, seconds, prefix, states_primary: s1, states_secondary: s2,
                seed_ops, max_depth, depth_bias, escape_rate, out_dir, tag, base_seed: rng,
            });
        }
        "cegis-surf" => {
            let mode = parse_mode(&args[2]);
            let n: usize = args[3].parse().unwrap();
            let seconds: f64 = args[4].parse().unwrap();
            let mut sym = false;
            let mut threads = thread_count();
            let mut seed_file = String::new();
            let mut pin_layers = 0usize;
            let mut max_depth = 0usize;
            let mut escape_rate = 3000u64;
            let mut cert_interval = 40usize;
            let mut out_dir = PathBuf::from("forge_records");
            let mut export_bin: Option<PathBuf> = None;
            let mut tag = format!("CEGIS_{mode:?}");
            let mut rng = 42u64;
            let mut i = 5;
            while i < args.len() {
                match args[i].as_str() {
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--threads" => { threads = args[i + 1].parse().unwrap(); i += 2; }
                    "--seed" => { seed_file = args[i + 1].clone(); i += 2; }
                    "--pin-layers" => { pin_layers = args[i + 1].parse().unwrap(); i += 2; }
                    "--max-depth" => { max_depth = args[i + 1].parse().unwrap(); i += 2; }
                    "--escape" => { escape_rate = args[i + 1].parse().unwrap(); i += 2; }
                    "--cert-every" => { cert_interval = args[i + 1].parse().unwrap(); i += 2; }
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--export-bin" => { export_bin = Some(PathBuf::from(&args[i + 1])); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    "--rng" => { rng = args[i + 1].parse().unwrap(); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let net = load_json(&seed_file);
            assert_eq!(net.n, n, "seed N mismatch");
            run_cegis_surf(CegisSurfConfig {
                n, mode, sym, threads, seconds, seed_nw: net.nw, pin_layers, max_depth,
                escape_rate, cert_interval, out_dir, export_bin, tag, base_seed: rng,
            });
        }
        "ruin-sat" => {
            let mode = parse_mode(&args[2]);
            let n: usize = args[3].parse().unwrap();
            let win_layers: usize = args[4].parse().unwrap();
            let rounds: usize = args[5].parse().unwrap();
            let per_round_sec: f64 = args[6].parse().unwrap();
            let mut sym = false;
            let mut seed_file = String::new();
            let mut out_dir = PathBuf::from("forge_records");
            let mut tag = format!("RUIN_{mode:?}");
            let mut rng = 42u64;
            let mut i = 7;
            while i < args.len() {
                match args[i].as_str() {
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--seed" => { seed_file = args[i + 1].clone(); i += 2; }
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    "--rng" => { rng = args[i + 1].parse().unwrap(); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let net = load_json(&seed_file);
            assert_eq!(net.n, n);
            let res = run_ruin_sat(
                n, mode, sym, &net.nw, win_layers, rounds,
                (per_round_sec * 1000.0) as u64, out_dir, tag, rng,
                |pref| compute_prefix_outputs_u64(n, mode, sym, pref, 200_000).unwrap_or_default(),
            );
            if let Some(best) = res {
                let ok = verify_cadical_exact(n, mode, &best, 30_000);
                println!("  [RUIN-SAT FINAL VERIFY] L={} D={} exact={:?}", best.len(), compute_depth(&best), ok);
            }
        }
        "super-sat" => {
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
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--seed" => { seed_file = args[i + 1].clone(); i += 2; }
                    "--prefix-len" => { plen = args[i + 1].parse().unwrap(); i += 2; }
                    "--max-ce" => { max_ce = Some(args[i + 1].parse().unwrap()); i += 2; }
                    "--min-size" => { minimize_size = true; i += 1; }
                    "--cegis" => { use_cegis = true; i += 1; }
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let net = load_json(&seed_file);
            assert_eq!(net.n, n);
            let flat: Vec<CE> = split_layers(&net.nw).into_iter().flatten().collect();
            let pref = &flat[..plen];
            let (s1, s2) = compute_prefix_outputs_u64(n, mode, sym, pref, 500_000)
                .expect("prefix image too large");
            let _ = std::fs::create_dir_all(&out_dir);
            let cfg = SuperSatConfig {
                n, mode, sym, d_layers: d_rem,
                max_ce: max_ce.map(|k| k.saturating_sub(pref.len())),
                minimize_size, use_last2_lemmas: true, use_cegis,
                timeout_ms: (timeout_sec * 1000.0) as u64,
                per_min_step_ms: ((timeout_sec * 500.0) as u64).max(2000),
                seed: 42,
            };
            if let Some(full) = synthesize_from_prefix(&cfg, pref, &s1, &s2, None) {
                let ok = verify_cadical_exact(n, mode, &full, 30_000);
                println!("  [VERIFY] CaDiCaL exact check: {:?}", ok);
                if ok == Some(true) {
                    let fname = format!("{}_N{}_L{}_D{}.json", tag, n, full.len(), compute_depth(&full));
                    save_json(out_dir.join(&fname), n, &full);
                    println!("  SAVED VERIFIED -> {}", out_dir.join(&fname).display());
                }
            }
        }
        "lns" => {
            let mode = parse_mode(&args[2]);
            let n: usize = args[3].parse().unwrap();
            let slab_layers: usize = args[4].parse().unwrap();
            let per_slab_sec: f64 = args[5].parse().unwrap();
            let mut sym = n % 2 == 0;
            let mut seed_file = String::new();
            let mut reduce_depth = false;
            let mut out_dir = PathBuf::from("forge_records");
            let mut tag = format!("LNS_{mode:?}");
            let mut i = 6;
            while i < args.len() {
                match args[i].as_str() {
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--seed" => { seed_file = args[i + 1].clone(); i += 2; }
                    "--depth" => { reduce_depth = true; i += 1; }
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let net = load_json(&seed_file);
            assert_eq!(net.n, n);
            let res = run_slab_lns(
                n, mode, sym, &net.nw, slab_layers, reduce_depth,
                (per_slab_sec * 1000.0) as u64, out_dir, tag,
                |pref| compute_prefix_outputs_u64(n, mode, sym, pref, 100_000).unwrap_or_default(),
            );
            if let Some(best) = res {
                let ok = verify_cadical_exact(n, mode, &best, 30_000);
                println!("  [LNS FINAL VERIFY] L={} D={} exact={:?}", best.len(), compute_depth(&best), ok);
            }
        }
        "beam" => {
            let n: usize = args[2].parse().unwrap();
            let add_layers: usize = args[3].parse().unwrap();
            let beam_w: usize = args[4].parse().unwrap();
            let mut mode = Mode::Sort;
            let mut sym = n % 2 == 0;
            let mut seed_file: Option<String> = None;
            let mut plen = 0usize;
            let mut stack_mode: Option<(usize, usize)> = None;
            let mut sat_rem: Option<(usize, f64)> = None;
            let mut min_size = false;
            let mut out_dir = PathBuf::from("forge_records");
            let mut tag = format!("BEAM_N{n}");
            let mut i = 5;
            while i < args.len() {
                match args[i].as_str() {
                    "--mode" => { mode = parse_mode(&args[i + 1]); i += 2; }
                    "--sym" => { sym = args[i + 1] != "0"; i += 2; }
                    "--seed" => { seed_file = Some(args[i + 1].clone()); i += 2; }
                    "--prefix-len" => { plen = args[i + 1].parse().unwrap(); i += 2; }
                    "--stack16-12" => { stack_mode = Some((16, 12)); i += 1; }
                    "--stack16-14" => { stack_mode = Some((16, 14)); i += 1; }
                    "--sat-rem" => { sat_rem = Some((args[i + 1].parse().unwrap(), args[i + 2].parse().unwrap())); i += 3; }
                    "--min-size" => { min_size = true; i += 1; }
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            if n % 2 == 1 { sym = false; }
            let init = if let Some((n_out, n_in)) = stack_mode {
                assert_eq!(n_out + n_in, n);
                let p16 = van_voorhis_16_layer5();
                let inner_beam = extend_prefix_beam(n_in, Mode::Sort, vec![vec![]], 5, 32, true, 777);
                inner_beam.into_iter().take(8).map(|c| stack_symmetric_prefixes(n_out, &p16, n_in, &c.ces)).collect()
            } else if let Some(sf) = seed_file {
                let net = load_json(&sf);
                let flat: Vec<CE> = split_layers(&net.nw).into_iter().flatten().collect();
                vec![flat[..plen].to_vec()]
            } else {
                vec![vec![]]
            };
            let top = extend_prefix_beam(n, mode, init, add_layers, beam_w, sym, 42);
            let _ = std::fs::create_dir_all(&out_dir);
            for (idx, cand) in top.iter().take(24).enumerate() {
                let pfile = out_dir.join(format!("{}_PREF_{:02}_N{}_L{}_D{}_O{}.json",
                    tag, idx, n, cand.ces.len(), compute_depth(&cand.ces), cand.outputs.len()));
                save_json(pfile, n, &cand.ces);
            }
            if let Some((d_rem, sat_sec)) = sat_rem {
                for (idx, cand) in top.iter().take(8).enumerate() {
                    println!("--- Beam #{} (pref_L={}, pref_D={}, |O|={}) -> Super-SAT d_rem={} ---",
                        idx, cand.ces.len(), compute_depth(&cand.ces), cand.outputs.len(), d_rem);
                    let (s1, s2) = compute_prefix_outputs_u64(n, mode, sym, &cand.ces, 500_000).unwrap();
                    let cfg = SuperSatConfig {
                        n, mode, sym, d_layers: d_rem, max_ce: None,
                        minimize_size: min_size, use_last2_lemmas: true, use_cegis: s1.len() > 600,
                        timeout_ms: (sat_sec * 1000.0) as u64,
                        per_min_step_ms: ((sat_sec * 500.0) as u64).max(2000),
                        seed: 100 + idx as u64,
                    };
                    if let Some(full) = synthesize_from_prefix(&cfg, &cand.ces, &s1, &s2, None) {
                        let ok = verify_cadical_exact(n, mode, &full, 30_000);
                        println!("  [VERIFY] CaDiCaL exact: {:?}", ok);
                        if ok == Some(true) {
                            let fname = format!("{}_B{}_N{}_L{}_D{}.json", tag, idx, n, full.len(), compute_depth(&full));
                            save_json(out_dir.join(&fname), n, &full);
                        }
                    }
                }
            }
        }
        "xpollinate" => {
            let mode = parse_mode(&args[2]);
            let net = load_json(&args[3]);
            let mut out_dir = PathBuf::from("forge_records");
            let mut tag = format!("XPOL_N{}", net.n);
            let mut i = 4;
            while i < args.len() {
                match args[i].as_str() {
                    "--out" => { out_dir = PathBuf::from(&args[i + 1]); i += 2; }
                    "--tag" => { tag = args[i + 1].clone(); i += 2; }
                    o => panic!("unknown flag: {o}"),
                }
            }
            let _ = std::fs::create_dir_all(&out_dir);
            let orig_l = net.nw.len();
            let orig_d = compute_depth(&net.nw);
            println!("=== XPOLLINATE {:?} N={} ({}, {}) ===", mode, net.n, orig_l, orig_d);
            let pruned = sat_prune_redundant(net.n, mode, &net.nw, 3000);
            println!("  [1] Dead-gate prune: ({}, {}) -> ({}, {})", orig_l, orig_d, pruned.len(), compute_depth(&pruned));
            if pruned.len() < orig_l {
                save_json(out_dir.join(format!("{}_PRUNED_N{}_L{}_D{}.json", tag, net.n, pruned.len(), compute_depth(&pruned))), net.n, &pruned);
            }
            let (rl, rd, red) = best_wire_fix_reduction(net.n, mode, &pruned, true);
            let ok_r = verify_cadical_exact(net.n - 1, mode, &red, 10_000);
            println!("  [2] Wire-fix N={} -> N={}: ({}, {}) verified={:?}", net.n, net.n - 1, rl, rd, ok_r);
            if ok_r == Some(true) {
                save_json(out_dir.join(format!("{}_RED_N{}_L{}_D{}.json", tag, net.n - 1, rl, rd)), net.n - 1, &red);
            }
            if mode == Mode::Sort {
                let med = sat_prune_redundant(net.n, Mode::Median, &pruned, 3000);
                let ok_m = verify_cadical_exact(net.n, Mode::Median, &med, 10_000);
                println!("  [3] Sorter -> Median cone+prune N={}: ({}, {}) verified={:?}", net.n, med.len(), compute_depth(&med), ok_m);
                if ok_m == Some(true) {
                    save_json(out_dir.join(format!("{}_MED_N{}_L{}_D{}.json", tag, net.n, med.len(), compute_depth(&med))), net.n, &med);
                }
            }
        }
        "export" => {
            let mode = parse_mode(&args[2]);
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
            let flat: Vec<CE> = split_layers(&net.nw).into_iter().flatten().collect();
            let plen = plen_opt.unwrap_or(0);
            let pref = &flat[..plen];
            let seed_ops = nw_to_ops(n, &flat[plen..], sym);
            let (s1, s2) = compute_prefix_outputs_u64(n, mode, sym, pref, 2_000_000)
                .expect("prefix image too large");
            let mut buf: Vec<u8> = Vec::with_capacity(32 + 4 * (pref.len() + seed_ops.len()) + 8 * (s1.len() + s2.len()));
            let push_u32 = |b: &mut Vec<u8>, v: u32| b.extend_from_slice(&v.to_le_bytes());
            push_u32(&mut buf, 0x53464732);
            push_u32(&mut buf, n as u32);
            push_u32(&mut buf, if mode == Mode::Sort { 0 } else { 1 });
            push_u32(&mut buf, if sym { 1 } else { 0 });
            push_u32(&mut buf, pref.len() as u32);
            push_u32(&mut buf, seed_ops.len() as u32);
            push_u32(&mut buf, s1.len() as u32);
            push_u32(&mut buf, s2.len() as u32);
            for &ce in pref { push_u32(&mut buf, (ce.i as u32) | ((ce.j as u32) << 8)); }
            for &op in &seed_ops { push_u32(&mut buf, op.to_u32()); }
            for &x in &s1 { buf.extend_from_slice(&x.to_le_bytes()); }
            for &x in &s2 { buf.extend_from_slice(&x.to_le_bytes()); }
            std::fs::write(out_path, &buf).expect("failed to write state64 bin");
            println!("Exported {}: N={} mode={:?} sym={} pref={} tail_ops={} |O1|={} |O2|={} ({} bytes)",
                out_path, n, mode, sym, pref.len(), seed_ops.len(), s1.len(), s2.len(), buf.len());
        }
        "verify" => {
            let mode = parse_mode(&args[2]);
            let net = load_json(&args[3]);
            if net.n <= 24 {
                match verify_independent(net.n, mode, &net.nw) {
                    Ok(true) => { println!("EXACT_PASS: {:?} N={} L={} D={}", mode, net.n, net.nw.len(), compute_depth(&net.nw)); return; }
                    Ok(false) => { eprintln!("FAIL: invalid {:?} network!", mode); std::process::exit(1); }
                    Err(_) => {}
                }
            }
            match verify_cadical_exact(net.n, mode, &net.nw, 60_000) {
                Some(true) => println!("EXACT_SAT_UNSAT_PASS: {:?} N={} L={} D={}", mode, net.n, net.nw.len(), compute_depth(&net.nw)),
                Some(false) => { eprintln!("FAIL (SAT counterexample): invalid {:?} network!", mode); std::process::exit(1); }
                None => println!("SKIP (timeout or sat disabled): {:?} N={} L={} D={}", mode, net.n, net.nw.len(), compute_depth(&net.nw)),
            }
        }
        other => panic!("unknown subcommand: {other}"),
    }
}
