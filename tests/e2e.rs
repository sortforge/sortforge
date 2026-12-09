//! Fast end-to-end CLI tests covering every `sortforge` subcommand, SAT/UNSAT proofs,
//! positive/negative mutation checks, constructive/PQC builders, and codelet emission.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "sf_e2e_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        Self(p)
    }
    fn p(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_string()
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_raw(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sortforge"))
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("spawn sortforge")
}

fn run(cmd: &str) -> Output {
    let parts: Vec<&str> = cmd.split_whitespace().collect();
    run_raw(&parts)
}

fn out_str(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn ok(cmd: &str, must_contain: &str) -> String {
    let o = run(cmd);
    let s = out_str(&o);
    assert!(o.status.success(), "`{cmd}` failed:\n{s}");
    assert!(
        s.contains(must_contain),
        "`{cmd}` missing `{must_contain}`:\n{s}"
    );
    s
}

fn fail(cmd: &str) {
    let o = run(cmd);
    assert!(
        !o.status.success(),
        "`{cmd}` unexpectedly succeeded:\n{}",
        out_str(&o)
    );
}

fn find_json(dir: &Path) -> String {
    fs::read_dir(dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .find(|p| p.extension().and_then(|s| s.to_str()) == Some("json"))
        .expect("no json produced")
        .to_str()
        .unwrap()
        .to_string()
}

/// Drop the last gate `[a, b]` (or `[a, b, c]`) from either a `"layers"` or `"nw"` JSON array.
/// Safe on both multi-gate arrays and single-gate final layers (e.g. `[[2, 4]]` -> `[]`).
fn corrupt_last_gate_str(s: &str) -> String {
    let key_pos = s
        .find("\"layers\"")
        .or_else(|| s.find("\"nw\""))
        .expect("missing layers/nw key");
    let arr_start = key_pos + s[key_pos..].find('[').expect("missing array start");
    let mut depth = 0usize;
    let mut arr_end = arr_start;
    for (rel, b) in s[arr_start..].bytes().enumerate() {
        match b {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    arr_end = arr_start + rel;
                    break;
                }
            }
            _ => {}
        }
    }
    let slice = &s[arr_start..=arr_end];
    let open = arr_start + slice.rfind('[').expect("missing inner gate '['");
    let close = open + s[open..].find(']').expect("missing inner gate ']'");
    // If preceded by a comma (ignoring whitespace), drop the comma too; if preceded by `[`
    // (single-gate final layer), drop only the `[a, b]` pair so the layer becomes `[]`.
    let mut cut_start = open;
    let bytes = s.as_bytes();
    let mut i = open;
    while i > arr_start {
        i -= 1;
        if bytes[i].is_ascii_whitespace() {
            continue;
        }
        if bytes[i] == b',' {
            cut_start = i;
        }
        break;
    }
    format!("{}{}", &s[..cut_start], &s[close + 1..])
}

fn corrupt_last_gate(src_rel: &str, dst: &str) {
    let s = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(src_rel)).unwrap();
    fs::write(dst, corrupt_last_gate_str(&s)).unwrap();
}

#[test]
fn e2e_verify_and_corrupt_rejection() {
    let tmp = TempDir::new("verify");

    // Verify corrupt_last_gate_str handles single-gate final layers cleanly without mangling JSON.
    let single_gate_layer = r#"{"N": 4, "layers": [[[0, 1], [2, 3]], [[1, 2]]]}"#;
    assert_eq!(
        corrupt_last_gate_str(single_gate_layer),
        r#"{"N": 4, "layers": [[[0, 1], [2, 3]], []]}"#
    );

    for (cmd, needle) in [
        (
            "verify dpx experimental/records/dpx/Sort_10_D5_I54.json",
            "EXACT_DPX_PASS",
        ),
        (
            "verify dpx experimental/records/dpx/Merge_4x4_D2_I20.json",
            "EXACT_DPX_PASS",
        ),
        (
            "verify median records/median/Median_29_115_14.json",
            "EXACT_CG64_PASS",
        ),
        (
            "verify topk:4 experimental/records/oblivious/Top4_12_27_6.json",
            "EXACT_CG64_PASS",
        ),
        (
            "verify trimmed:2 experimental/records/oblivious/Trimmed2_16_36_5.json",
            "EXACT_CG64_PASS",
        ),
    ] {
        ok(cmd, needle);
    }

    // Negative mutation checks: dropping 1 gate MUST fail verification
    let bad_dpx = tmp.p("bad_dpx.json");
    corrupt_last_gate("experimental/records/dpx/Sort_8_D4_I32.json", &bad_dpx);
    fail(&format!("verify dpx {bad_dpx}"));

    let bad_med = tmp.p("bad_med.json");
    corrupt_last_gate("records/median/Median_29_115_14.json", &bad_med);
    fail(&format!("verify median {bad_med}"));

    let bad_topk = tmp.p("bad_topk.json");
    corrupt_last_gate("experimental/records/oblivious/Top4_12_27_6.json", &bad_topk);
    fail(&format!("verify topk:4 {bad_topk}"));

    let bad_trim = tmp.p("bad_trim.json");
    corrupt_last_gate(
        "experimental/records/oblivious/Trimmed2_16_36_5.json",
        &bad_trim,
    );
    fail(&format!("verify trimmed:2 {bad_trim}"));

    #[cfg(feature = "sat")]
    {
        ok(
            "verify sort data/optimal_sort/Sort_8_19_6.json",
            "EXACT_SAT_UNSAT_PASS",
        );
        let bad_sort = tmp.p("bad_sort.json");
        corrupt_last_gate("data/optimal_sort/Sort_8_19_6.json", &bad_sort);
        fail(&format!("verify sort {bad_sort}"));

        // Representative DPX families (Sort, Merge, Merge3, Median, TopK, ByzTrim3) + dpx-build
        for path in [
            "experimental/records/dpx/Sort_18_D7_I132.json",
            "experimental/records/dpx/Merge_12x12_D3_I92.json",
            "experimental/records/dpx/Merge3_3x3x3_D3_I24.json",
            "experimental/records/dpx/Median_11_D4_I44.json",
            "experimental/records/dpx/SortedTop2_9_D3_I22.json",
            "experimental/records/dpx/TopKMerge_4x4_K4_D2_I18.json",
            "experimental/records/dpx/ByzTrim3_N24_F4_D4_I128.json",
        ] {
            ok(&format!("verify dpx {path}"), "EXACT_DPX_PASS");
        }
        let am3 = tmp.p("am3.json");
        ok(
            &format!("dpx-build am3-sort 18 --verify --out {am3}"),
            "EXACT_DPX_PASS",
        );
        ok(&format!("verify dpx {am3}"), "EXACT_DPX_PASS");
        ok("dpx-build am3-merge 8 8 --verify", "EXACT_DPX_PASS");
        ok("dpx-build byz-trim3 24 4 --verify", "EXACT_DPX_PASS");
    }
}

#[test]
fn e2e_construct_pqc_and_emit() {
    let tmp = TempDir::new("c_pqc_emit");

    // Universal general-N constructive + promoted periodic + new leaf sorters
    let p = ok("construct periodic 16 4 --verify", "EXACT_PERIODIC_PASS");
    assert!(p.contains("sigma=55"), "{p}");
    for (args, expected) in [
        ("24", "L=120 D=13"),
        ("40", "L=265 D=17"),
        ("48", "L=346 D=19"),
        ("58 --min-depth", "L=475 D=19"),
        ("59 --min-depth", "L=484 D=19"),
        ("64", "L=521 D=20"),
    ] {
        #[cfg(feature = "sat")]
        ok(&format!("construct {args} --verify"), expected);
        #[cfg(not(feature = "sat"))]
        ok(&format!("construct {args}"), expected);
    }
    let s256 = tmp.p("s256.json");
    ok(&format!("construct 256 --out {s256}"), "L=3639 D=41");
    assert!(Path::new(&s256).exists());
    ok("construct 256 --min-depth", "L=3711 D=34");
    ok("construct 256 --pareto", "PARETO FRONTIER Sort_256");
    ok("construct 512", "L=9327 D=49");
    ok("construct 1024", "L=23093");

    // PQC builders (verifying improved M_8(8) D=13 depths)
    let s128 = tmp.p("pqc128.json");
    ok(
        &format!("pqc-build 128 --out {s128}"),
        "Sort_128: L=1411 D=32",
    );
    let s761 = tmp.p("s761.json");
    ok(
        &format!("pqc-build 761 --out {s761}"),
        "Sort_761: L=16155 D=57",
    );
    assert!(Path::new(&s761).exists());
    ok("pqc-build 512", "D=52");
    ok("pqc-build 1024", "D=67");
    ok("pqc-build 2048", "D=79");

    // Emit all 13 targets listed + representative hardware/crypto codelets
    let list = ok("emit --list", "cuda-dpx");
    for tgt in [
        "cuda-xor",
        "triton",
        "metal",
        "hip-wave64",
        "avx2",
        "avx512",
        "neon",
        "scalar-cpp",
        "scalar-rust",
        "tfhe-rs",
        "ckks-heir",
        "mp-spdz",
    ] {
        assert!(list.contains(tgt), "missing emit target {tgt}");
    }
    ok(
        "emit cuda-dpx experimental/records/dpx/Sort_9_D4_I36.json --dpx-type fp16-kv",
        "sort3",
    );
    ok(
        "emit cuda-xor experimental/records/warp/ilp/ilp_32x4_topk8_S8.json",
        "__shfl_xor_sync",
    );
    ok(
        "emit triton experimental/records/wave64/W64_Median64_D20.json",
        "tl.where",
    );
    ok(
        "emit avx2 experimental/records/tier/simd2_2x8_topk8_r8_1cross.json",
        "_mm256_",
    );
    ok(
        "emit neon experimental/records/crossbar/neon_4x4_topk8_p4.json",
        "vminq_",
    );
    ok(
        "emit scalar-cpp experimental/records/crossbar/halfce_median_11.json",
        "min",
    );
    ok(
        "emit ckks-heir experimental/records/ckks/Median_16_D8_R24_L50.json --ckks-format mlir",
        "tensor_ext.rotate",
    );
    ok(
        "emit ckks-heir experimental/records/ckks/Median_16_D8_R24_L50.json --ckks-format python",
        "eval_step(diff)",
    );
    ok(
        "emit tfhe-rs experimental/records/oblivious/Top2_16_28_5.json",
        "fhe_min",
    );
}

#[test]
fn e2e_surf_and_cegis_roundtrip() {
    let tmp = TempDir::new("surf");
    let sd = tmp.0.join("sort");
    let md = tmp.0.join("med");

    ok(
        &format!(
            "surf sort 6 0.05 --threads 2 --sym 1 --prefix-len 3 --out {} --tag t",
            sd.display()
        ),
        "surf64",
    );
    #[cfg(feature = "sat")]
    ok(
        &format!("verify sort {}", find_json(&sd)),
        "EXACT_SAT_UNSAT_PASS",
    );

    ok(
        &format!(
            "surf median 5 0.05 --threads 2 --prefix-len 2 --out {} --tag m",
            md.display()
        ),
        "surf64",
    );
    ok(
        &format!("verify median {}", find_json(&md)),
        "EXACT_CG64_PASS",
    );

    // Custom --states-file input to surf (4-wire unsorted binary states)
    let st_file = tmp.p("states4.txt");
    fs::write(&st_file, "# 4-wire states\n0x01\n0x02\n0x03\n0x04\n0x05\n0x06\n0x07\n0x09\n0x0a\n0x0b\n0x0d\n").unwrap();
    let sfd = tmp.0.join("surf_st");
    ok(
        &format!(
            "surf sort 4 0.05 --states-file {st_file} --sym 0 --threads 2 --out {} --tag sf",
            sfd.display()
        ),
        "surf64",
    );
    assert!(Path::new(&find_json(&sfd)).exists());

    // Seed cegis-surf with a valid suboptimal 6-wire bubble-sort (L=15, D=9, no single-redundant gate)
    // and a suboptimal 5-wire median (bubble5, L=10) so both sort & median improve and verify!
    #[cfg(feature = "sat")]
    {
        let cd = tmp.0.join("cegis");
        let bubble6 = tmp.p("bubble6.json");
        fs::write(
            &bubble6,
            r#"{"N": 6, "nw": [[0,1],[1,2],[2,3],[3,4],[4,5],[0,1],[1,2],[2,3],[3,4],[0,1],[1,2],[2,3],[0,1],[1,2],[0,1]]}"#,
        )
        .unwrap();
        ok(
            &format!(
                "cegis-surf sort 6 0.25 --seed {bubble6} --prefix-len 0 --sym 0 --threads 2 --out {} --tag c",
                cd.display()
            ),
            "cegis-surf",
        );
        ok(
            &format!("verify sort {}", find_json(&cd)),
            "EXACT_SAT_UNSAT_PASS",
        );

        let cm = tmp.0.join("cegis_med");
        let bubble5 = tmp.p("bubble5.json");
        fs::write(
            &bubble5,
            r#"{"N": 5, "nw": [[0,1],[1,2],[2,3],[3,4],[0,1],[1,2],[2,3],[0,1],[1,2],[0,1]]}"#,
        )
        .unwrap();
        ok(
            &format!(
                "cegis-surf median 5 0.25 --seed {bubble5} --prefix-len 0 --sym 0 --threads 2 --out {} --tag cm",
                cm.display()
            ),
            "cegis-surf",
        );
        ok(
            &format!("verify median {}", find_json(&cm)),
            "EXACT_CG64_PASS",
        );
    }
}

#[cfg(feature = "sat")]
#[test]
fn e2e_sat_forges_and_provers() {
    let tmp = TempDir::new("sat_forges");

    // dpx-forge (UNSAT + SAT + merge3 + verify)
    let s5 = tmp.p("s5.json");
    let m3 = tmp.p("m3.json");
    ok("dpx-forge sort 4 2", "UNSAT");
    ok(&format!("dpx-forge sort 5 3 --out {s5}"), "VERIFIED DPX");
    ok(&format!("verify dpx {s5}"), "EXACT_DPX_PASS");
    ok(
        &format!("dpx-forge merge3:2x2x2 6 3 --out {m3}"),
        "VERIFIED DPX",
    );
    ok(&format!("verify dpx {m3}"), "EXACT_DPX_PASS");

    // xor-forge & stride-forge (SAT + UNSAT)
    ok(
        &format!(
            "xor-forge topk:2 4 2 --pow2 --timeout 10 --out {}",
            tmp.p("xor")
        ),
        "VERIFIED",
    );
    ok(
        &format!(
            "xor-forge sort 4 2 --pow2 --timeout 10 --out {}",
            tmp.p("xor_unsat")
        ),
        "UNSAT",
    );
    ok(
        &format!(
            "stride-forge sort 4 3 --std --timeout 10 --out {}",
            tmp.p("str")
        ),
        "VERIFIED",
    );
    ok(
        &format!(
            "stride-forge sort 4 2 --std --timeout 10 --out {}",
            tmp.p("str_unsat")
        ),
        "UNSAT",
    );
    ok(
        &format!(
            "stride-forge trimmed:1 4 3 --std --timeout 10 --out {}",
            tmp.p("str_trim")
        ),
        "VERIFIED",
    );

    // stream-forge (classical SAT/UNSAT + DPX + XOR)
    ok(
        &format!(
            "stream-forge mmerge-unsorted:2x4 classical 1 --timeout 10 --out {}",
            tmp.p("sc.json")
        ),
        "VERIFIED",
    );
    ok(
        "stream-forge mmerge:2x4 classical 2 --timeout 10",
        "PROVEN UNSAT",
    );
    ok(
        &format!(
            "stream-forge mmerge:2x4 dpx 2 --timeout 10 --out {}",
            tmp.p("sd.json")
        ),
        "VERIFIED",
    );
    ok(
        &format!(
            "stream-forge mmerge:2x4 xor 3 --masks 7,2,1 --timeout 10 --out {}",
            tmp.p("sx.json")
        ),
        "VERIFIED",
    );

    // tier-forge (simd-1reg, simd-2reg, warp-tier UNSAT + SAT)
    ok(
        &format!(
            "tier-forge simd-1reg 8 topk:4 4 1 --timeout 10 --out {}",
            tmp.p("t1.json")
        ),
        "VERIFIED",
    );
    ok(
        &format!(
            "tier-forge simd-2reg 4 topk:4 4 --scan 16 --timeout 10 --out {}",
            tmp.p("t2.json")
        ),
        "VERIFIED",
    );
    ok(
        "tier-forge warp-tier 4 2 topk:4 3 --timeout 10",
        "PROVEN UNSAT",
    );
    ok(
        &format!(
            "tier-forge warp-tier 4 2 topk:4 4 --timeout 10 --out {}",
            tmp.p("tw.json")
        ),
        "VERIFIED",
    );

    // window-forge & crossbar-forge (UNSAT + SAT + constructive + bounds rejection)
    fail("window-forge 2D_3x5 4 --timeout 5");
    ok("window-forge 2D_3x3 4 --timeout 10", "UNSAT");
    ok(
        &format!(
            "window-forge 2D_3x3 5 --timeout 15 --out {}",
            tmp.p("w3.json")
        ),
        "VERIFIED",
    );
    ok("crossbar-forge neon-2x4 topk:4 3 2 --timeout 10", "UNSAT");
    ok("crossbar-forge half-ce median 5 5 10 --timeout 10", "VERIFIED");
    ok("crossbar-forge half-ce topk:2 4 2 5 --timeout 10", "UNSAT");
    ok("crossbar-forge cayley-4x8", "0 blends");

    // prove-depth (UNSAT + SAT + verify)
    let p5 = tmp.0.join("p5");
    ok(
        &format!(
            "prove-depth median 5 4 --threads 2 --timeout 10 --out {}",
            tmp.p("p5u")
        ),
        "DM(5) >= 5",
    );
    ok(
        &format!(
            "prove-depth median 5 5 --threads 2 --timeout 10 --out {}",
            p5.display()
        ),
        "FOUND",
    );
    ok(
        &format!("verify median {}", find_json(&p5)),
        "EXACT_CG64_PASS",
    );

    // super-sat (default + --min-size + --cegis) & xpollinate (sort + median)
    let ss = tmp.0.join("ss");
    ok(
        &format!(
            "super-sat sort 6 3 10 --seed data/optimal_sort/Sort_6_12_5.json --prefix-len 5 --out {}",
            ss.display()
        ),
        "Some(true)",
    );
    ok(
        &format!("verify sort {}", find_json(&ss)),
        "EXACT_SAT_UNSAT_PASS",
    );

    let ss_mc = tmp.0.join("ss_mc");
    ok(
        &format!(
            "super-sat sort 6 3 10 --seed data/optimal_sort/Sort_6_12_5.json --prefix-len 5 --min-size --cegis --out {}",
            ss_mc.display()
        ),
        "Some(true)",
    );
    ok(
        &format!("verify sort {}", find_json(&ss_mc)),
        "EXACT_SAT_UNSAT_PASS",
    );

    // super-sat with --states-file, --fixed-tail, --ready, --deadline, --max-spans, --kissat, --seed-rng
    let st4 = tmp.p("ss_states4.txt");
    fs::write(&st4, "1\n2\n3\n4\n5\n6\n7\n9\n10\n11\n13\n").unwrap();
    let tail4 = tmp.p("ss_tail4.json");
    fs::write(&tail4, r#"{"N": 4, "nw": [[1, 2]]}"#).unwrap();
    let ss_ext = tmp.0.join("ss_ext");
    ok(
        &format!(
            "super-sat sort 4 2 10 --states-file {st4} --fixed-tail {tail4} --no-win-opt --ready 0,0,0,0 --deadline 2,2,2,2 --max-spans 3,3 --kissat sat --seed-rng 7 --sym 0 --out {}",
            ss_ext.display()
        ),
        "states-file exact check (11 states): true",
    );
    ok(
        &format!("verify sort {}", find_json(&ss_ext)),
        "EXACT_SAT_UNSAT_PASS",
    );

    ok(
        &format!(
            "xpollinate sort data/optimal_sort/Sort_6_12_5.json --out {}",
            tmp.p("xp_sort")
        ),
        "verified=Some(true)",
    );
    let xp_med = tmp.0.join("xp_med");
    ok(
        &format!(
            "xpollinate median experimental/records/oblivious/Median_16_50_8.json --out {}",
            xp_med.display()
        ),
        "verified=Some(true)",
    );
    ok(
        &format!("verify median {}", find_json(&xp_med)),
        "EXACT_CG64_PASS",
    );
}
