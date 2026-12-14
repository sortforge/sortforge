//! Search, SAT synthesis, proving, cross-pollination, export, and verification subcommands.

use super::{load_layered, parse_mode, thread_count, ArgCursor};
use crate::forge::dpx::{load_dpx_json, verify_dpx_exhaustive};
use crate::network::{
    compute_depth, eval_ces_u64, load_json, nw_to_ops, rev_comp_u64, save_json, sorted_target_u64,
    write_gpu_bin, Mode, CE,
};
#[cfg(feature = "sat")]
use crate::prove::median::{run_prove_median_depth, ProveMedianConfig};
use crate::sat::verify_cadical_exact;
use crate::search::cegis_surf::{run_cegis_surf, CegisSurfConfig};
use crate::search::super_sat::{synthesize_from_prefix, SuperSatConfig};
use crate::search::xpollinate::{best_wire_fix_reduction, sat_prune_redundant};
use crate::verify::cluster::{compute_prefix_outputs_u64, verify_selection_cg64};
use crate::verify::surf64::{run_surf64, Surf64Config};
use std::path::PathBuf;

fn load_states_file(path: &str) -> Vec<u64> {
    let txt = std::fs::read_to_string(path).expect("read states-file");
    txt.lines()
        .filter_map(|line| {
            let t = line.trim();
            if t.is_empty() || t.starts_with('#') {
                return None;
            }
            Some(
                if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                    u64::from_str_radix(h, 16).expect("valid hex u64")
                } else {
                    t.parse::<u64>().expect("valid dec u64")
                },
            )
        })
        .collect()
}

pub fn cmd_surf(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let mode = parse_mode(cur.next_str());
    let n: usize = cur.next_parse();
    let seconds: f64 = cur.next_parse();

    let mut sym = match mode {
        Mode::TopK(k) => 2 * k == n,
        _ => n.is_multiple_of(2),
    };
    let mut threads = thread_count();
    let mut seeds = Vec::new();
    let mut states_file = String::new();
    let mut prefix_len: Option<usize> = None;
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("{mode:?}");
    let mut depth_bias = false;
    let mut max_depth = 999usize;
    let mut escape_rate = 1000u64;
    let mut rng = 42u64;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--sym" => sym = cur.next_bool_flag(),
            "--threads" => threads = cur.next_parse(),
            "--seed" => seeds.push(cur.next_string()),
            "--states-file" => states_file = cur.next_string(),
            "--prefix-len" => prefix_len = Some(cur.next_parse()),
            "--out" => out_dir = cur.next_path(),
            "--tag" => tag = cur.next_string(),
            "--depth" => depth_bias = true,
            "--max-depth" => max_depth = cur.next_parse(),
            "--escape" => escape_rate = cur.next_parse(),
            "--rng" => rng = cur.next_parse(),
            _ => panic!("unknown flag: {flag}"),
        }
    }
    if !n.is_multiple_of(2) {
        sym = false;
    }

    let (prefix, seed_ops) = if !seeds.is_empty() {
        let plen = prefix_len.unwrap_or(0);
        let first = load_layered(&seeds[0], n);
        assert!(
            plen <= first.len(),
            "--prefix-len {plen} exceeds seed length {}",
            first.len()
        );
        let pref = first[..plen].to_vec();
        let sops = seeds
            .iter()
            .map(|sf| {
                let flat = load_layered(sf, n);
                assert!(
                    plen <= flat.len(),
                    "--prefix-len {plen} exceeds seed `{sf}` length {}",
                    flat.len()
                );
                nw_to_ops(n, &flat[plen..], sym)
            })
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

    let (s1, s2) = if !states_file.is_empty() {
        let mut st: Vec<u64> = load_states_file(&states_file)
            .into_iter()
            .filter(|&val| val != sorted_target_u64(n, val.count_ones() as usize))
            .map(|val| if sym { val.min(rev_comp_u64(n, val)) } else { val })
            .collect();
        st.sort_unstable();
        st.dedup();
        (st, Vec::new())
    } else {
        compute_prefix_outputs_u64(n, mode, sym, &prefix, 2_000_000)
            .expect("prefix image too large (>2M states); increase --prefix-len")
    };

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

pub fn cmd_cegis_surf(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let mode = parse_mode(cur.next_str());
    assert!(
        matches!(mode, Mode::Sort | Mode::Median),
        "cegis-surf currently supports Mode::Sort and Mode::Median"
    );
    let n: usize = cur.next_parse();
    let seconds: f64 = cur.next_parse();

    let mut sym = false;
    let mut threads = thread_count();
    let mut seed_file = String::new();
    let mut prefix_len = 0usize;
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("CEGIS_{mode:?}_N{n}");
    let mut depth_bias = false;
    let mut max_depth = 999usize;
    let mut bridge = 2usize;
    let mut escape_rate = 1500u64;
    let mut rng = 42u64;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--sym" => sym = cur.next_bool_flag(),
            "--threads" => threads = cur.next_parse(),
            "--seed" => seed_file = cur.next_string(),
            "--prefix-len" => prefix_len = cur.next_parse(),
            "--out" => out_dir = cur.next_path(),
            "--tag" => tag = cur.next_string(),
            "--depth" => depth_bias = true,
            "--max-depth" => max_depth = cur.next_parse(),
            "--bridge" => bridge = cur.next_parse(),
            "--escape" => escape_rate = cur.next_parse(),
            "--rng" => rng = cur.next_parse(),
            _ => panic!("unknown flag: {flag}"),
        }
    }
    if !n.is_multiple_of(2) {
        sym = false;
    }
    assert!(
        !seed_file.is_empty(),
        "cegis-surf requires --seed <file.json>"
    );

    let flat = load_layered(&seed_file, n);
    assert!(
        prefix_len <= flat.len(),
        "--prefix-len {prefix_len} exceeds seed length {}",
        flat.len()
    );
    let prefix = flat[..prefix_len].to_vec();
    let seed_ops = nw_to_ops(n, &flat[prefix_len..], sym);

    run_cegis_surf(CegisSurfConfig {
        n,
        mode,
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

pub fn cmd_super_sat(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let mode = parse_mode(cur.next_str());
    let n: usize = cur.next_parse();
    let d_rem: usize = cur.next_parse();
    let timeout_sec: f64 = cur.next_parse();

    let mut sym = n.is_multiple_of(2);
    let mut seed_file = String::new();
    let mut states_file = String::new();
    let mut plen = 0usize;
    let mut max_ce: Option<usize> = None;
    let mut minimize_size = false;
    let mut use_cegis = false;
    let mut no_win_opt = false;
    let mut wire_ready: Option<Vec<usize>> = None;
    let mut wire_deadline: Option<Vec<usize>> = None;
    let mut max_spans: Option<Vec<usize>> = None;
    let mut kissat_cfg: Option<String> = None;
    let mut fixed_tail_file = String::new();
    #[cfg(feature = "sat")]
    let mut sat_image_ms: Option<u64> = None;
    let mut rng_seed: u64 = 42;
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("SSAT_{mode:?}");

    let parse_csv = |s: &str, expect: usize| -> Vec<usize> {
        let v: Vec<usize> = s
            .split(',')
            .map(|t| t.trim().parse::<usize>().expect("valid usize in csv"))
            .collect();
        assert_eq!(v.len(), expect, "expected {expect} values, got {}", v.len());
        v
    };

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--sym" => sym = cur.next_bool_flag(),
            "--seed" => seed_file = cur.next_string(),
            "--states-file" => states_file = cur.next_string(),
            "--prefix-len" => plen = cur.next_parse(),
            "--max-ce" => max_ce = Some(cur.next_parse()),
            "--min-size" => minimize_size = true,
            "--cegis" => use_cegis = true,
            "--no-win-opt" => no_win_opt = true,
            "--ready" => wire_ready = Some(parse_csv(cur.next_str(), n)),
            "--deadline" => wire_deadline = Some(parse_csv(cur.next_str(), n)),
            "--max-spans" => max_spans = Some(parse_csv(cur.next_str(), d_rem)),
            "--kissat" => kissat_cfg = Some(cur.next_string()),
            "--fixed-tail" => fixed_tail_file = cur.next_string(),
            #[cfg(feature = "sat")]
            "--sat-image-ms" => sat_image_ms = Some(cur.next_parse()),
            "--seed-rng" => rng_seed = cur.next_parse(),
            "--out" => out_dir = cur.next_path(),
            "--tag" => tag = cur.next_string(),
            _ => panic!("unknown flag: {flag}"),
        }
    }
    if !n.is_multiple_of(2) {
        sym = false;
    }

    assert!(
        !seed_file.is_empty() || !states_file.is_empty(),
        "super-sat requires --seed <file.json> or --states-file <file>"
    );
    let flat = if seed_file.is_empty() {
        assert_eq!(plen, 0, "--prefix-len requires --seed");
        Vec::new()
    } else {
        let f = load_layered(&seed_file, n);
        assert!(
            plen <= f.len(),
            "--prefix-len {plen} exceeds seed length {}",
            f.len()
        );
        f
    };
    let pref = &flat[..plen];
    let (s1, s2) = if !states_file.is_empty() {
        (load_states_file(&states_file), Vec::new())
    } else {
        let img = compute_prefix_outputs_u64(n, mode, sym, pref, 500_000);
        #[cfg(feature = "sat")]
        let img = img.or_else(|| {
            let ms = sat_image_ms?;
            assert!(matches!(mode, Mode::Sort), "SAT image requires sort mode");
            crate::sat::sort_image_sat(n, pref, 500_000, ms).map(|s| (s, Vec::new()))
        });
        img.expect("prefix image too large")
    };
    let _ = std::fs::create_dir_all(&out_dir);

    let fixed_tail = if fixed_tail_file.is_empty() {
        Vec::new()
    } else {
        no_win_opt = true;
        load_layered(&fixed_tail_file, n)
    };

    let cfg = SuperSatConfig {
        n,
        mode,
        sym,
        d_layers: d_rem,
        max_ce: max_ce.map(|k| k.saturating_sub(pref.len() + fixed_tail.len())),
        minimize_size,
        use_cegis,
        timeout_ms: (timeout_sec * 1000.0) as u64,
        per_min_step_ms: ((timeout_sec * 500.0) as u64).max(2000),
        seed: rng_seed,
        wire_ready,
        wire_deadline,
        no_win_opt,
        kissat_cfg,
        fixed_tail,
        max_spans,
    };

    if let Some(full) = synthesize_from_prefix(&cfg, pref, &s1, &s2) {
        let ok = if !states_file.is_empty() && seed_file.is_empty() {
            let all_ok = s1.iter().all(|&x| {
                let y = eval_ces_u64(x, &full);
                y == sorted_target_u64(n, y.count_ones() as usize)
            });
            println!("  [verify] states-file exact check ({} states): {all_ok}", s1.len());
            Some(all_ok)
        } else {
            let r = verify_cadical_exact(n, mode, &full, 30_000);
            println!("  [verify] CaDiCaL exact check: {r:?}");
            r
        };
        if ok == Some(true) {
            let fname = format!("{tag}_N{n}_L{}_D{}.json", full.len(), compute_depth(&full));
            let path = out_dir.join(&fname);
            save_json(&path, n, &full);
            println!("  saved verified -> {}", path.display());
        }
    }
}

#[cfg(feature = "sat")]
pub fn cmd_prove_depth(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let mode = parse_mode(cur.next_str());
    assert_eq!(mode, Mode::Median, "prove-depth currently supports median");
    let n: usize = cur.next_parse();
    let target_depth: usize = cur.next_parse();

    let mut max_ce: Option<usize> = None;
    let mut per_prefix_timeout_sec = 60.0f64;
    let mut threads = thread_count();
    let mut out_dir = PathBuf::from("med_proofs");
    let mut drat_dir: Option<PathBuf> = None;
    let mut resume_file: Option<PathBuf> = None;
    let mut shard_mod: Option<(usize, usize)> = None;
    let mut tag = format!("MED_N{n}_D{target_depth}");

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--max-ce" => max_ce = Some(cur.next_parse()),
            "--timeout" => per_prefix_timeout_sec = cur.next_parse(),
            "--threads" => threads = cur.next_parse(),
            "--out" => out_dir = cur.next_path(),
            "--drat-dir" => drat_dir = Some(cur.next_path()),
            "--resume" => resume_file = Some(cur.next_path()),
            "--shard-mod" => {
                let rem: usize = cur.next_parse();
                let m: usize = cur.next_parse();
                shard_mod = Some((rem, m));
            }
            "--tag" => tag = cur.next_string(),
            _ => panic!("unknown flag: {flag}"),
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

pub fn cmd_xpollinate(args: &[String]) {
    let mut cur = ArgCursor::new(args, 2);
    let mode = parse_mode(cur.next_str());
    let net = load_json(cur.next_str());
    let mut out_dir = PathBuf::from("forge_records");
    let mut tag = format!("XPOL_N{}", net.n);

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--out" => out_dir = cur.next_path(),
            "--tag" => tag = cur.next_string(),
            _ => panic!("unknown flag: {flag}"),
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

    let can_wire_fix = match mode {
        Mode::Sort => net.n >= 2,
        Mode::Median => net.n >= 2 && net.n.is_multiple_of(2),
        Mode::TopK(k) => k + 1 < net.n,
        Mode::Trimmed(_) => false,
    };
    if can_wire_fix {
        let (rl, rd, red) = best_wire_fix_reduction(net.n, mode, &pruned, true);
        let ok_r = if mode != Mode::Sort {
            verify_selection_cg64(net.n - 1, mode, &red)
                .or_else(|| verify_cadical_exact(net.n - 1, mode, &red, 10_000))
        } else {
            verify_cadical_exact(net.n - 1, mode, &red, 10_000)
        };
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
        println!("  [2] wire-fix skipped (not sound for {mode:?} at N={})", net.n);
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
    let mut cur = ArgCursor::new(args, 2);
    let mode = parse_mode(cur.next_str());
    let n: usize = cur.next_parse();
    let out_path = cur.next_str();

    let mut sym = n.is_multiple_of(2);
    let mut seed_file = String::new();
    let mut plen_opt: Option<usize> = None;
    #[cfg(feature = "sat")]
    let mut sat_image_ms = None;

    while let Some(flag) = cur.next_flag() {
        match flag {
            "--sym" => sym = cur.next_bool_flag(),
            "--seed" => seed_file = cur.next_string(),
            "--prefix-len" => plen_opt = Some(cur.next_parse()),
            #[cfg(feature = "sat")]
            "--sat-image-ms" => sat_image_ms = Some(cur.next_parse()),
            _ => panic!("unknown flag: {flag}"),
        }
    }
    if !n.is_multiple_of(2) {
        sym = false;
    }

    assert!(!seed_file.is_empty(), "export requires --seed <file.json>");
    let flat = load_layered(&seed_file, n);
    let plen = plen_opt.unwrap_or(0);
    assert!(
        plen <= flat.len(),
        "--prefix-len {plen} exceeds seed length {}",
        flat.len()
    );
    let pref = &flat[..plen];
    let seed_ops = nw_to_ops(n, &flat[plen..], sym);
    let image = compute_prefix_outputs_u64(n, mode, sym, pref, 2_000_000);
    #[cfg(feature = "sat")]
    let image = image.or_else(|| {
        let ms = sat_image_ms?;
        assert!(matches!(mode, Mode::Sort), "SAT image requires sort mode");
        crate::sat::sort_image_sat(n, pref, 2_000_000, ms).map(|s| (s, Vec::new()))
    });
    let (s1, s2) = image.expect("prefix image too large or SAT enumeration timed out");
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
    let mut cur = ArgCursor::new(args, 2);
    let mode_str = cur.next_str();
    let path = cur.next_str();
    if mode_str == "dpx" {
        let net = load_dpx_json(path);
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
    let mode = parse_mode(mode_str);
    let net = load_json(path);
    let l = net.nw.len();
    let d = compute_depth(&net.nw);

    if matches!(mode, Mode::Median | Mode::TopK(_) | Mode::Trimmed(_)) {
        if let Some(ok) = verify_selection_cg64(net.n, mode, &net.nw) {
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
        None => {
            eprintln!(
                "FAIL (SAT timeout or sat feature disabled): {:?} N={} L={} D={}",
                mode, net.n, l, d
            );
            std::process::exit(1);
        }
    }
}
