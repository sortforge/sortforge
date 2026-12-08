//! Fast, high-signal end-to-end tests covering every SortForge CLI engine:
//! `verify` (positive + corrupted negative), `surf`, `cegis-surf`, `dpx-forge`,
//! `stream-forge`, `xor-forge`, `stride-forge`, `tier-forge`, `prove-depth`,
//! `super-sat`, and `xpollinate`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "sortforge_e2e_{}_{}_{}",
            std::process::id(),
            tag,
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create e2e temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_sortforge")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn run(args: &[&str]) -> Output {
    Command::new(bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to run sortforge binary")
}

fn combined_out(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn assert_ok(out: &Output, ctx: &str) -> String {
    let text = combined_out(out);
    assert!(
        out.status.success(),
        "{ctx} failed (status={:?}):\n{text}",
        out.status
    );
    text
}

fn find_json_in(dir: &Path) -> PathBuf {
    fs::read_dir(dir)
        .expect("read temp dir")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .find(|p| p.extension().and_then(|s| s.to_str()) == Some("json"))
        .expect("expected generated JSON file")
}

/// Remove the last `[...]` gate from a network JSON (`nw` or DPX `layers`) to construct a guaranteed-broken mutant.
fn corrupt_last_gate(src: &Path, dst: &Path) {
    let raw = fs::read_to_string(src).expect("read valid JSON");
    let start = raw.rfind('[').expect("last gate [");
    let end = start + raw[start..].find(']').expect("last gate ]");
    let mut prefix = raw[..start].trim_end().to_string();
    if prefix.ends_with(',') {
        prefix.pop();
    }
    let mutated = format!("{prefix}{}", &raw[end + 1..]);
    fs::write(dst, mutated).expect("write corrupted JSON");
}

#[test]
fn e2e_verify_records_and_reject_corrupted() {
    let tmp = TempDir::new("verify");

    // 1. Valid committed records across DPX (Sort + Merge) and CG64 Median
    let dpx_sort = assert_ok(
        &run(&["verify", "dpx", "records/dpx/Sort_10_D5_I58.json"]),
        "verify dpx Sort_10",
    );
    assert!(dpx_sort.contains("EXACT_DPX_PASS"), "{dpx_sort}");

    let dpx_merge = assert_ok(
        &run(&["verify", "dpx", "records/dpx/Merge_4x4_D2_I20.json"]),
        "verify dpx Merge_4x4",
    );
    assert!(dpx_merge.contains("EXACT_DPX_PASS"), "{dpx_merge}");

    let med = assert_ok(
        &run(&[
            "verify",
            "median",
            "records/world_records/Median_29_115_14.json",
        ]),
        "verify median N=29",
    );
    assert!(med.contains("EXACT_CG64_PASS"), "{med}");

    // 2. Negative mutation checks: deleting 1 gate MUST be rejected with non-zero exit!
    let bad_dpx = tmp.path().join("bad_dpx.json");
    corrupt_last_gate(
        &repo_root().join("records/dpx/Sort_8_D4_I32.json"),
        &bad_dpx,
    );
    let out = run(&["verify", "dpx", bad_dpx.to_str().unwrap()]);
    assert!(
        !out.status.success(),
        "corrupted DPX network must fail verify:\n{}",
        combined_out(&out)
    );

    let bad_med = tmp.path().join("bad_med.json");
    corrupt_last_gate(
        &repo_root().join("records/world_records/Median_29_115_14.json"),
        &bad_med,
    );
    let out = run(&["verify", "median", bad_med.to_str().unwrap()]);
    assert!(
        !out.status.success(),
        "corrupted Median network must fail verify:\n{}",
        combined_out(&out)
    );

    #[cfg(feature = "sat")]
    {
        let sort_ok = assert_ok(
            &run(&["verify", "sort", "records/optimal_sort/Sort_8_19_6.json"]),
            "verify sort N=8",
        );
        assert!(sort_ok.contains("EXACT_SAT_UNSAT_PASS"), "{sort_ok}");

        let bad_sort = tmp.path().join("bad_sort.json");
        corrupt_last_gate(
            &repo_root().join("records/optimal_sort/Sort_8_19_6.json"),
            &bad_sort,
        );
        let out = run(&["verify", "sort", bad_sort.to_str().unwrap()]);
        assert!(
            !out.status.success(),
            "corrupted Sort network must fail verify:\n{}",
            combined_out(&out)
        );

        // Large-N DPX SAT UNSAT + Antipodal Mod-3 + Mod-3 3-way merge verification (plus negative mutation check)
        for path in [
            "records/dpx/Sort_18_D7_I132.json",
            "records/dpx/Sort_24_D8_I232.json",
            "records/dpx/Sort_27_D9_I228.json",
            "records/dpx/Sort_48_D12_I690.json",
            "records/dpx/Sort_64_D15_I1016.json",
            "records/dpx/Sort_81_D16_I1200.json",
            "records/dpx/Merge_12x12_D3_I92.json",
            "records/dpx/Merge_32x32_D4_I316.json",
            "records/dpx/Merge3_9x9x9_D5_I120.json",
            "records/dpx/Median_15_D5_I70.json",
            "records/dpx/SortedTop2_27_D4_I76.json",
            "records/dpx/SortedTop3_81_D7_I356.json",
            "records/dpx/TopKMerge_9x9_K9_D3_I42.json",
            "records/dpx/TopKMerge_32x32_K32_D4_I204.json",
            "records/dpx/ByzTrim3_N24_F4_D4_I128.json",
            "records/dpx/ByzTrim3_N48_F5_D5_I320.json",
        ] {
            let ok = assert_ok(&run(&["verify", "dpx", path]), path);
            assert!(ok.contains("EXACT_DPX_PASS"), "{ok}");
        }
        // Native constructive DPX builders (`dpx-build`) roundtrip + exact verification
        let am3_out = tmp.path().join("am3_sort18.json");
        let built = assert_ok(
            &run(&[
                "dpx-build",
                "am3-sort",
                "18",
                "--verify",
                "--out",
                am3_out.to_str().unwrap(),
            ]),
            "dpx-build am3-sort 18",
        );
        assert!(built.contains("EXACT_DPX_PASS"), "{built}");
        let v_built = assert_ok(
            &run(&["verify", "dpx", am3_out.to_str().unwrap()]),
            "verify saved am3-sort 18",
        );
        assert!(v_built.contains("EXACT_DPX_PASS"), "{v_built}");
        let m16 = assert_ok(
            &run(&["dpx-build", "am3-merge", "16", "16", "--verify"]),
            "dpx-build am3-merge 16 16",
        );
        assert!(
            m16.contains("D=4") && m16.contains("EXACT_DPX_PASS"),
            "{m16}"
        );
        let byz = assert_ok(
            &run(&["dpx-build", "byz-trim3", "24", "4", "--verify"]),
            "dpx-build byz-trim3 24 4",
        );
        assert!(
            byz.contains("D=4") && byz.contains("EXACT_DPX_PASS"),
            "{byz}"
        );
        let bad_dpx27 = tmp.path().join("bad_dpx27.json");
        corrupt_last_gate(
            &repo_root().join("records/dpx/Sort_27_D9_I228.json"),
            &bad_dpx27,
        );
        let out = run(&["verify", "dpx", bad_dpx27.to_str().unwrap()]);
        assert!(
            !out.status.success(),
            "corrupted large-N DPX Sort_27 must fail SAT verify:\n{}",
            combined_out(&out)
        );
    }
}

#[test]
fn e2e_surf_sort_and_median_roundtrip() {
    let tmp = TempDir::new("surf");
    let sort_dir = tmp.path().join("sort");
    let med_dir = tmp.path().join("med");

    // Sort N=6 (symmetric AVX2 oracle + Block-0 checkpoints + strip_dead_ops)
    let out = assert_ok(
        &run(&[
            "surf",
            "sort",
            "6",
            "0.15",
            "--threads",
            "2",
            "--out",
            sort_dir.to_str().unwrap(),
            "--rng",
            "7",
        ]),
        "surf sort 6",
    );
    assert!(out.contains("SURF64 DONE"), "{out}");
    let sort_json = find_json_in(&sort_dir);
    #[cfg(feature = "sat")]
    {
        let v = assert_ok(
            &run(&["verify", "sort", sort_json.to_str().unwrap()]),
            "verify surf sort 6",
        );
        assert!(v.contains("EXACT_SAT_UNSAT_PASS"), "{v}");
    }
    let _ = sort_json;

    // Median N=7 (asymmetric odd-N dual-slice AVX2 oracle + Block-1 secondary killer)
    let out = assert_ok(
        &run(&[
            "surf",
            "median",
            "7",
            "0.15",
            "--threads",
            "2",
            "--out",
            med_dir.to_str().unwrap(),
            "--rng",
            "7",
        ]),
        "surf median 7",
    );
    assert!(out.contains("SURF64 DONE"), "{out}");
    let med_json = find_json_in(&med_dir);
    let v = assert_ok(
        &run(&["verify", "median", med_json.to_str().unwrap()]),
        "verify surf median 7",
    );
    assert!(v.contains("EXACT_CG64_PASS"), "{v}");
}

#[cfg(feature = "sat")]
#[test]
fn e2e_cegis_surf_sort() {
    let tmp = TempDir::new("cegis");
    let out = assert_ok(
        &run(&[
            "cegis-surf",
            "sort",
            "8",
            "0.2",
            "--seed",
            "records/optimal_sort/Sort_8_19_6.json",
            "--threads",
            "2",
            "--out",
            tmp.path().to_str().unwrap(),
            "--rng",
            "7",
        ]),
        "cegis-surf sort 8",
    );
    assert!(out.contains("CEGIS-SURF DONE"), "{out}");
    assert!(out.contains("(19,6)"), "{out}");
}

#[cfg(feature = "sat")]
#[test]
fn e2e_dpx_forge_sat_unsat_and_verify() {
    let tmp = TempDir::new("dpx");

    // 1. Exact UNSAT check: Sort_4 at D=2 is mathematically impossible
    let unsat = assert_ok(&run(&["dpx-forge", "sort", "4", "2"]), "dpx sort 4 D=2");
    assert!(unsat.contains("UNSAT"), "{unsat}");

    // 2. Sort_5 D=3 SAT + round-trip verify
    let s5_path = tmp.path().join("sort5.json");
    let sat = assert_ok(
        &run(&[
            "dpx-forge",
            "sort",
            "5",
            "3",
            "--out",
            s5_path.to_str().unwrap(),
        ]),
        "dpx sort 5 D=3",
    );
    assert!(sat.contains("FOUND VERIFIED DPX"), "{sat}");
    let v = assert_ok(
        &run(&["verify", "dpx", s5_path.to_str().unwrap()]),
        "verify dpx sort5",
    );
    assert!(v.contains("EXACT_DPX_PASS"), "{v}");

    // 3. Merge_3x3 D=2 with exact optimal instruction bound (12 insns) + Layer-0 pruning
    let m3_path = tmp.path().join("merge3x3.json");
    let m3 = assert_ok(
        &run(&[
            "dpx-forge",
            "merge:3x3",
            "6",
            "2",
            "--max-insns",
            "12",
            "--out",
            m3_path.to_str().unwrap(),
        ]),
        "dpx merge:3x3 D=2 I<=12",
    );
    assert!(m3.contains("FOUND VERIFIED DPX"), "{m3}");
    let vm = assert_ok(
        &run(&["verify", "dpx", m3_path.to_str().unwrap()]),
        "verify dpx merge3x3",
    );
    assert!(vm.contains("EXACT_DPX_PASS"), "{vm}");
}

#[cfg(feature = "sat")]
#[test]
fn e2e_stream_forge_classical_dpx_xor() {
    let tmp = TempDir::new("stream");

    // Classical SAT + UNSAT (exercises Layer-0 intra-run pruning + SWAR transpose)
    let out_cl = tmp.path().join("mmerge_2x4.json");
    let cl_sat = assert_ok(
        &run(&[
            "stream-forge",
            "mmerge:2x4",
            "classical",
            "3",
            "--timeout",
            "10",
            "--out",
            out_cl.to_str().unwrap(),
        ]),
        "stream classical mmerge:2x4 D=3",
    );
    assert!(cl_sat.contains("VERIFIED ALL"), "{cl_sat}");
    assert!(out_cl.exists());

    let cl_unsat = assert_ok(
        &run(&[
            "stream-forge",
            "mmerge:2x4",
            "classical",
            "2",
            "--timeout",
            "10",
        ]),
        "stream classical mmerge:2x4 D=2",
    );
    assert!(cl_unsat.contains("PROVEN UNSAT"), "{cl_unsat}");

    // DPX streaming halves
    let out_dpx = tmp.path().join("stream_2x2p4_dpx.json");
    let dpx_sat = assert_ok(
        &run(&[
            "stream-forge",
            "stream:2x2+4",
            "dpx",
            "3",
            "--timeout",
            "10",
            "--out",
            out_dpx.to_str().unwrap(),
        ]),
        "stream dpx 2x2+4 D=3",
    );
    assert!(dpx_sat.contains("VERIFIED ALL"), "{dpx_sat}");

    // Parallel XOR schedule scan
    let out_xor = tmp.path().join("mmerge_2x4_xor.json");
    let xor_sat = assert_ok(
        &run(&[
            "stream-forge",
            "mmerge-unsorted:2x4",
            "xor",
            "3",
            "--scan",
            "24",
            "--timeout",
            "10",
            "--out",
            out_xor.to_str().unwrap(),
        ]),
        "stream xor mmerge-unsorted:2x4 D=3",
    );
    assert!(xor_sat.contains("FOUND & VERIFIED ALL"), "{xor_sat}");
}

#[cfg(feature = "sat")]
#[test]
fn e2e_xor_and_stride_forge_sat_unsat() {
    let tmp = TempDir::new("xor_stride");

    // xor-forge Sort_4 D=3 SAT & D=2 UNSAT
    let x_sat = assert_ok(
        &run(&[
            "xor-forge",
            "sort",
            "4",
            "3",
            "--pow2",
            "--timeout",
            "10",
            "--out",
            tmp.path().to_str().unwrap(),
        ]),
        "xor-forge sort 4 D=3",
    );
    assert!(x_sat.contains("VERIFIED 2^4 SAT"), "{x_sat}");

    let x_unsat = assert_ok(
        &run(&["xor-forge", "sort", "4", "2", "--pow2", "--timeout", "10"]),
        "xor-forge sort 4 D=2",
    );
    assert!(x_unsat.contains("PROVEN UNSAT"), "{x_unsat}");

    // stride-forge parallel --scan Median_8 D=5 SAT + Sort_4 D=2 UNSAT
    let s_sat = assert_ok(
        &run(&[
            "stride-forge",
            "median",
            "8",
            "5",
            "--std",
            "--scan",
            "100",
            "--timeout",
            "10",
            "--out",
            tmp.path().to_str().unwrap(),
        ]),
        "stride-forge median 8 D=5 scan",
    );
    assert!(s_sat.contains("VERIFIED 2^8 SAT"), "{s_sat}");

    let s_unsat = assert_ok(
        &run(&["stride-forge", "sort", "4", "2", "--std", "--timeout", "10"]),
        "stride-forge sort 4 D=2",
    );
    assert!(s_unsat.contains("PROVEN UNSAT"), "{s_unsat}");
}

#[cfg(feature = "sat")]
#[test]
fn e2e_tier_forge_simd_and_warp() {
    let tmp = TempDir::new("tier");

    let s1_path = tmp.path().join("simd1_topk4.json");
    let s1 = assert_ok(
        &run(&[
            "tier-forge",
            "simd-1reg",
            "8",
            "topk:4",
            "4",
            "1",
            "--timeout",
            "10",
            "--out",
            s1_path.to_str().unwrap(),
        ]),
        "tier-forge simd-1reg L=8 topk:4 D=4 C=1",
    );
    assert!(s1.contains("VERIFIED"), "{s1}");
    assert!(s1_path.exists());

    let s2_path = tmp.path().join("simd2_2x4_topk4.json");
    let s2 = assert_ok(
        &run(&[
            "tier-forge",
            "simd-2reg",
            "4",
            "topk:4",
            "4",
            "--scan",
            "16",
            "--timeout",
            "10",
            "--out",
            s2_path.to_str().unwrap(),
        ]),
        "tier-forge simd-2reg 4 topk:4 R=4 scan",
    );
    assert!(s2.contains("VERIFIED"), "{s2}");
    assert!(s2_path.exists());

    let wt_unsat = assert_ok(
        &run(&[
            "tier-forge",
            "warp-tier",
            "4",
            "2",
            "topk:4",
            "3",
            "--timeout",
            "10",
        ]),
        "tier-forge warp-tier 4x2 topk:4 R=3 UNSAT",
    );
    assert!(wt_unsat.contains("PROVEN UNSAT"), "{wt_unsat}");

    let wt_path = tmp.path().join("warp_4x2.json");
    let wt = assert_ok(
        &run(&[
            "tier-forge",
            "warp-tier",
            "4",
            "2",
            "topk:4",
            "4",
            "--timeout",
            "10",
            "--out",
            wt_path.to_str().unwrap(),
        ]),
        "tier-forge warp-tier 4x2 topk:4 R=4 SAT",
    );
    assert!(wt.contains("VERIFIED"), "{wt}");
    assert!(wt_path.exists());
}

#[cfg(feature = "sat")]
#[test]
fn e2e_prove_depth_exact_unsat_and_sat() {
    let tmp = TempDir::new("prove");

    // 1. Exact lower bound DM(9) >= 6 (22 exact prefixes, exercises MRV subsumption + bitset + SAT)
    let unsat = assert_ok(
        &run(&[
            "prove-depth",
            "median",
            "9",
            "5",
            "--threads",
            "2",
            "--timeout",
            "15",
            "--out",
            tmp.path().to_str().unwrap(),
        ]),
        "prove-depth median 9 D=5",
    );
    assert!(unsat.contains("DM(9) >= 6"), "{unsat}");

    // 2. Positive SAT check: Median(5) DOES exist at D=5 (while D=4 is UNSAT)
    let unsat5 = assert_ok(
        &run(&[
            "prove-depth",
            "median",
            "5",
            "4",
            "--threads",
            "2",
            "--timeout",
            "15",
            "--out",
            tmp.path().to_str().unwrap(),
        ]),
        "prove-depth median 5 D=4 UNSAT",
    );
    assert!(unsat5.contains("DM(5) >= 5"), "{unsat5}");

    let sat_dir = tmp.path().join("sat5");
    let sat = assert_ok(
        &run(&[
            "prove-depth",
            "median",
            "5",
            "5",
            "--threads",
            "2",
            "--timeout",
            "15",
            "--out",
            sat_dir.to_str().unwrap(),
        ]),
        "prove-depth median 5 D=5 SAT",
    );
    assert!(sat.contains("VERIFIED") || sat.contains("FOUND"), "{sat}");
    let med5_json = find_json_in(&sat_dir);
    let v = assert_ok(
        &run(&["verify", "median", med5_json.to_str().unwrap()]),
        "verify proved median 5",
    );
    assert!(v.contains("EXACT_CG64_PASS"), "{v}");
}

#[cfg(feature = "sat")]
#[test]
fn e2e_super_sat_and_xpollinate() {
    let tmp = TempDir::new("ssat_xpol");
    let ssat_dir = tmp.path().join("ssat");
    let xpol_dir = tmp.path().join("xpol");

    let ssat = assert_ok(
        &run(&[
            "super-sat",
            "sort",
            "6",
            "3",
            "10",
            "--seed",
            "records/optimal_sort/Sort_6_12_5.json",
            "--prefix-len",
            "5",
            "--out",
            ssat_dir.to_str().unwrap(),
        ]),
        "super-sat sort 6",
    );
    assert!(ssat.contains("Some(true)"), "{ssat}");
    let ssat_json = find_json_in(&ssat_dir);
    let v = assert_ok(
        &run(&["verify", "sort", ssat_json.to_str().unwrap()]),
        "verify super-sat sort 6",
    );
    assert!(v.contains("EXACT_SAT_UNSAT_PASS"), "{v}");

    let xpol = assert_ok(
        &run(&[
            "xpollinate",
            "sort",
            "records/optimal_sort/Sort_6_12_5.json",
            "--out",
            xpol_dir.to_str().unwrap(),
        ]),
        "xpollinate sort 6",
    );
    assert!(xpol.contains("verified=Some(true)"), "{xpol}");
}

#[test]
fn e2e_pqc_build_and_emit_targets() {
    let tmp = TempDir::new("pqc_emit");

    let pqc_out = tmp.path().join("Sort_761.json");
    let pqc = assert_ok(
        &run(&["pqc-build", "761", "--out", pqc_out.to_str().unwrap()]),
        "pqc-build 761",
    );
    assert!(pqc.contains("Sort_761: L=16155 D=57"), "{pqc}");
    assert!(pqc_out.exists());

    let list = assert_ok(&run(&["emit", "--list"]), "emit --list");
    for tgt in &[
        "cuda-xor",
        "cuda-dpx",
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
        assert!(list.contains(tgt), "missing emit target {tgt} in:\n{list}");
    }

    let dpx_code = assert_ok(
        &run(&[
            "emit",
            "cuda-dpx",
            "records/dpx/Sort_9_D4_I36.json",
            "--dpx-type",
            "fp16-kv",
        ]),
        "emit cuda-dpx fp16-kv",
    );
    assert!(
        dpx_code.contains("VIMNMX3") || dpx_code.contains("sort3"),
        "{dpx_code}"
    );

    let heir_code = assert_ok(
        &run(&[
            "emit",
            "ckks-heir",
            "records/ckks/Median_16_D8_R24_L50.json",
            "--ckks-format",
            "mlir",
        ]),
        "emit ckks-heir mlir",
    );
    assert!(heir_code.contains("tensor_ext.rotate"), "{heir_code}");

    let tfhe_code = assert_ok(
        &run(&["emit", "tfhe-rs", "records/oblivious/Top2_16_28_5.json"]),
        "emit tfhe-rs",
    );
    assert!(
        tfhe_code.contains("Half-CE") || tfhe_code.contains("fhe_min"),
        "{tfhe_code}"
    );
}

#[cfg(feature = "sat")]
#[test]
fn e2e_window_forge_and_crossbar_forge() {
    let tmp = TempDir::new("win_xbar");

    // Window-forge: prove 2D_3x3 D=4 UNSAT and synthesize D=5 optimal
    let win_unsat = assert_ok(
        &run(&["window-forge", "2D_3x3", "4", "--timeout", "10"]),
        "window-forge 2D_3x3 D=4 UNSAT",
    );
    assert!(win_unsat.contains("UNSAT"), "{win_unsat}");

    let win_out = tmp.path().join("2D_3x3.json");
    let win_sat = assert_ok(
        &run(&[
            "window-forge",
            "2D_3x3",
            "5",
            "--max-ce",
            "10",
            "--timeout",
            "15",
            "--out",
            win_out.to_str().unwrap(),
        ]),
        "window-forge 2D_3x3 D=5 SAT",
    );
    assert!(
        win_sat.contains("VERIFIED") || win_sat.contains("FOUND"),
        "{win_sat}"
    );
    assert!(win_out.exists());

    // Crossbar-forge: NEON 2x4 TopK4 exact optimality (2 UNSAT, 3 SAT) + Cayley 4x8
    let neon_unsat = assert_ok(
        &run(&[
            "crossbar-forge",
            "neon-2x4",
            "topk:4",
            "3",
            "2",
            "--timeout",
            "10",
        ]),
        "crossbar-forge neon-2x4 topk:4 P=2 UNSAT",
    );
    assert!(neon_unsat.contains("UNSAT"), "{neon_unsat}");

    let cayley = assert_ok(
        &run(&["crossbar-forge", "cayley-4x8"]),
        "crossbar-forge cayley-4x8",
    );
    assert!(cayley.contains("0 blends"), "{cayley}");
}

#[test]
fn e2e_construct_universal_and_periodic() {
    let tmp = TempDir::new("construct");

    let p = assert_ok(
        &run(&["construct", "periodic", "16", "4", "--verify"]),
        "construct periodic 16 4",
    );
    assert!(p.contains("sigma=55"), "{p}");
    assert!(p.contains("EXACT_PERIODIC_PASS"), "{p}");

    let s256_path = tmp.path().join("Sort_256.json");
    let s256 = assert_ok(
        &run(&["construct", "256", "--out", s256_path.to_str().unwrap()]),
        "construct 256",
    );
    assert!(s256.contains("L=3671 D=40"), "{s256}");
    assert!(s256_path.exists());

    let s512 = assert_ok(&run(&["construct", "512"]), "construct 512");
    assert!(s512.contains("L=9381 D=50"), "{s512}");

    let s1024 = assert_ok(&run(&["construct", "1024"]), "construct 1024");
    assert!(s1024.contains("L=23221"), "{s1024}");
}
