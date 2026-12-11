//! `sortforge ttsort` — Standalone Verified Constant-Time SIMD Sorting Library Generator.
//!
//! Generates the complete, zero-dependency, release-ready `ttsort` v0.0.1 repository
//! (`github.com/sortforge/ttsort`) powered by **VPM-Sort (`0.25 N log^2 N - 0.39 N log N`)**
//! and **GF(2) free-MINMAX-axis-swap hypercube leaves**:
//! - Native **AVX-512** (`int32x16` + `vpminsq`/`vpmaxsq` `int64x8` + masked Top-16)
//! - Native **AVX2** (`int32x8` + 3-insn `int64x4` + Belady `Sort_16_60` + Top-8)
//! - Native **ARM64 NEON** (`int32x4` + branchless `int64x2` + Top-4)
//! - **Portable C99** (100% UB-free unsigned-borrow branchless Knuth 5.2.2M fallback)
//! - Single-instruction `jmp *fn` runtime CPUID/HWCAP dispatch
//! - Zero-dependency `#![no_std]` Rust crate (`rust/`), CMake/Make, CI, and CT binary auditor

mod avx2;
mod avx512;
mod common;
mod dispatch;
mod gf2;
mod harness;
mod neon;
mod pkg;
mod portable;

use std::fs;
use std::io;
use std::path::Path;

/// Write the complete, standalone-ready `ttsort` v0.0.1 repository into `out_dir`.
pub fn write_ttsort_package(out_dir: &Path) -> io::Result<()> {
    for sub in [
        "include",
        "src",
        "tests",
        "bench",
        "scripts",
        "proofs",
        "rust/src",
        ".github/workflows",
    ] {
        fs::create_dir_all(out_dir.join(sub))?;
    }

    for proof_file in [
        "PeriodicMerge.lean",
        "VerticalTransposeSort.lean",
        "VpmSort.lean",
    ] {
        let src = Path::new("proofs").join(proof_file);
        if src.exists() {
            fs::copy(&src, out_dir.join("proofs").join(proof_file))?;
        }
    }
    if Path::new("lean-toolchain").exists() {
        fs::copy("lean-toolchain", out_dir.join("proofs/lean-toolchain"))?;
    }

    fs::write(
        out_dir.join("include/ttsort.h"),
        dispatch::generate_header(),
    )?;
    fs::write(
        out_dir.join("src/ttsort_internal.h"),
        dispatch::generate_internal_header(),
    )?;
    fs::write(
        out_dir.join("src/ttsort_vpm.inc"),
        common::generate_vpm_inc(),
    )?;
    fs::write(
        out_dir.join("src/ttsort_merge.inc"),
        common::generate_merge_inc(),
    )?;
    fs::write(
        out_dir.join("src/ttsort_topk.inc"),
        common::generate_topk_inc(),
    )?;
    fs::write(
        out_dir.join("src/ttsort_dispatch.c"),
        dispatch::generate_dispatch(),
    )?;
    fs::write(out_dir.join("src/ttsort_avx2.c"), avx2::generate_avx2())?;
    fs::write(
        out_dir.join("src/ttsort_avx512.c"),
        avx512::generate_avx512(),
    )?;
    fs::write(out_dir.join("src/ttsort_neon.c"), neon::generate_neon())?;
    fs::write(
        out_dir.join("src/ttsort_portable.c"),
        portable::generate_portable(),
    )?;

    pkg::write_packaging_files(out_dir)?;
    Ok(())
}
