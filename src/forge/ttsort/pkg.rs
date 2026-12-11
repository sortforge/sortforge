//! Standalone repository packaging for `ttsort` v0.0.1 (`github.com/sortforge/ttsort`):
//! - `Makefile`, `CMakeLists.txt`, `.github/workflows/ci.yml`, `LICENSE`, `README.md`
//! - Exemplary zero-dependency `#![no_std]` Rust crate (`rust/`) with `CtSort` trait,
//!   `#![deny(missing_docs, unsafe_op_in_unsafe_fn)]`, runnable doctests, and zero clippy warnings.

use std::fs;
use std::io;
use std::path::Path;

use super::harness::{AUDIT_CT_PY, BENCH_TTSORT_C, TEST_TTSORT_C};

pub(crate) fn write_packaging_files(out_dir: &Path) -> io::Result<()> {
    fs::write(out_dir.join(".gitignore"), GITIGNORE)?;
    fs::write(out_dir.join("Makefile"), MAKEFILE)?;
    fs::write(out_dir.join("CMakeLists.txt"), CMAKE_LISTS)?;
    fs::write(out_dir.join("LICENSE"), LICENSE_TEXT)?;
    fs::write(out_dir.join("README.md"), README_MD)?;
    fs::write(out_dir.join("tests/test_ttsort.c"), TEST_TTSORT_C)?;
    fs::write(out_dir.join("bench/bench_ttsort.c"), BENCH_TTSORT_C)?;
    fs::write(out_dir.join("scripts/audit_ct_binary.py"), AUDIT_CT_PY)?;
    fs::write(out_dir.join(".github/workflows/ci.yml"), CI_YML)?;
    fs::write(out_dir.join("proofs/lakefile.toml"), PROOFS_LAKEFILE)?;
    fs::write(out_dir.join("rust/Cargo.toml"), RUST_CARGO_TOML)?;
    fs::write(out_dir.join("rust/build.rs"), RUST_BUILD_RS)?;
    fs::write(out_dir.join("rust/src/lib.rs"), RUST_LIB_RS)?;
    Ok(())
}

const GITIGNORE: &str = r#"build/
proofs/.lake/
rust/target/
rust/Cargo.lock
*.o
*.a
*.so
*.dylib
.DS_Store
"#;

const MAKEFILE: &str = r#"CC      ?= cc
AR      ?= ar
CFLAGS  ?= -O3 -std=c99 -fno-strict-aliasing -Wall -Wextra -Werror -Iinclude -Isrc
HDRS    := include/ttsort.h src/ttsort_internal.h src/ttsort_vpm.inc src/ttsort_merge.inc src/ttsort_topk.inc
UNAME_M := $(shell uname -m)

ifeq ($(filter x86_64 amd64,$(UNAME_M)),$(UNAME_M))
  DISP_FLAGS := -DTTSORT_ENABLE_AVX2 -DTTSORT_ENABLE_AVX512
  OBJS       := build/ttsort_dispatch.o build/ttsort_avx2.o build/ttsort_avx512.o build/ttsort_portable.o
  AUDIT_OBJS := build/ttsort_avx2.o build/ttsort_avx512.o build/ttsort_portable.o
else ifeq ($(filter aarch64 arm64,$(UNAME_M)),$(UNAME_M))
  DISP_FLAGS := -DTTSORT_ENABLE_NEON
  OBJS       := build/ttsort_dispatch.o build/ttsort_neon.o build/ttsort_portable.o
  AUDIT_OBJS := build/ttsort_neon.o build/ttsort_portable.o
else
  DISP_FLAGS :=
  OBJS       := build/ttsort_dispatch.o build/ttsort_portable.o
  AUDIT_OBJS := build/ttsort_portable.o
endif

.PHONY: all lib test bench audit clean

all: lib test audit

lib: build/libttsort.a

build:
	@mkdir -p build

build/ttsort_dispatch.o: src/ttsort_dispatch.c $(HDRS) | build
	$(CC) $(CFLAGS) $(DISP_FLAGS) -c $< -o $@

build/ttsort_avx2.o: src/ttsort_avx2.c $(HDRS) | build
	$(CC) $(CFLAGS) -mavx2 -DTTSORT_ENABLE_AVX2 -c $< -o $@

build/ttsort_avx512.o: src/ttsort_avx512.c $(HDRS) | build
	$(CC) $(CFLAGS) -mavx512f -mavx512vl -mavx512dq -DTTSORT_ENABLE_AVX2 -DTTSORT_ENABLE_AVX512 -c $< -o $@

build/ttsort_neon.o: src/ttsort_neon.c $(HDRS) | build
	$(CC) $(CFLAGS) -DTTSORT_ENABLE_NEON -c $< -o $@

build/ttsort_portable.o: src/ttsort_portable.c $(HDRS) | build
	$(CC) $(CFLAGS) -c $< -o $@

build/libttsort.a: $(OBJS)
	$(AR) rcs $@ $(OBJS)

build/test_ttsort: tests/test_ttsort.c build/libttsort.a
	$(CC) $(CFLAGS) $(DISP_FLAGS) tests/test_ttsort.c build/libttsort.a -lm -o $@

build/bench_ttsort: bench/bench_ttsort.c build/libttsort.a
	$(CC) $(CFLAGS) $(DISP_FLAGS) bench/bench_ttsort.c build/libttsort.a -o $@

test: build/test_ttsort
	./build/test_ttsort

bench: build/bench_ttsort
	./build/bench_ttsort

audit: $(AUDIT_OBJS)
	python3 scripts/audit_ct_binary.py $(AUDIT_OBJS)

clean:
	rm -rf build
"#;

const CMAKE_LISTS: &str = r#"cmake_minimum_required(VERSION 3.16)
project(ttsort VERSION 0.0.1 LANGUAGES C)

set(CMAKE_C_STANDARD 99)
set(CMAKE_C_STANDARD_REQUIRED ON)

set(TTSORT_SOURCES
    src/ttsort_dispatch.c
    src/ttsort_portable.c
)

add_library(ttsort STATIC ${TTSORT_SOURCES})
add_library(ttsort::ttsort ALIAS ttsort)

target_include_directories(ttsort
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
        $<INSTALL_INTERFACE:include>
    PRIVATE
        ${CMAKE_CURRENT_SOURCE_DIR}/src
)

if(NOT MSVC)
    target_compile_options(ttsort PRIVATE -fno-strict-aliasing)
endif()

if(CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64|amd64)$")
    target_sources(ttsort PRIVATE src/ttsort_avx2.c src/ttsort_avx512.c)
    target_compile_definitions(ttsort PRIVATE TTSORT_ENABLE_AVX2 TTSORT_ENABLE_AVX512)
    if(NOT MSVC)
        set_source_files_properties(src/ttsort_avx2.c PROPERTIES COMPILE_OPTIONS "-mavx2")
        set_source_files_properties(src/ttsort_avx512.c PROPERTIES COMPILE_OPTIONS "-mavx512f;-mavx512vl;-mavx512dq")
    endif()
elseif(CMAKE_SYSTEM_PROCESSOR MATCHES "^(aarch64|arm64|ARM64)$")
    target_sources(ttsort PRIVATE src/ttsort_neon.c)
    target_compile_definitions(ttsort PRIVATE TTSORT_ENABLE_NEON)
endif()

option(TTSORT_BUILD_TESTS "Build ttsort tests" ON)
if(TTSORT_BUILD_TESTS)
    enable_testing()
    add_executable(test_ttsort tests/test_ttsort.c)
    target_link_libraries(test_ttsort PRIVATE ttsort m)
    add_test(NAME ttsort_tests COMMAND test_ttsort)
endif()
"#;

const LICENSE_TEXT: &str = r#"Dual-licensed under MIT or Apache-2.0 at your option.

MIT License — Copyright (c) 2026 SortForge / Tony Totomanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"#;

const README_MD: &str = r#"# ttsort

Constant-time SIMD sorting and selection in C99 with Rust bindings.

`ttsort` replaces the 1968 Batcher sorting networks in `djbsort` with **VPM-Sort**, a 4-way periodic merge algorithm discovered by SortForge and proved correct in Lean 4. It supports AVX-512, AVX2, ARM64 NEON, and portable C99 with automatic runtime CPU dispatch.

## Benchmarks

![ttsort vs djbsort sortbench](docs/sortbench.svg)

Measured inside `djbsort-20260621`'s `sortbench` harness across 313 geometric sizes from 8 to 131,072, 256 unaligned odd-stride permutations per size, stabilized quartiles, verified against `std::sort`. Values are cycles per byte on x86-64 and ns per byte on ARM64; lower is faster.

### Summary across `sortbench` sizes

| Architecture | Backend | Type | Geomean vs `djbsort` | Geomean `N >= 1024` | Peak | Wins |
|---|---|---|---:|---:|---:|---:|
| x86-64 | AVX2 | `int32` | 1.05x | 1.07x | 1.63x | 265 / 313 |
| x86-64 | AVX2 | `int64` | 1.21x | 1.30x | 1.68x | 271 / 313 |
| x86-64 | AVX-512 | `int32` | 1.11x | 1.23x | 2.09x | 231 / 313 |
| x86-64 | AVX-512 | `int64` | 2.26x | 2.52x | 3.99x | 313 / 313 |
| ARM64 | NEON | `int32` | 1.10x | 1.14x | 1.30x | 215 / 265 |
| ARM64 | NEON | `int64` | 1.12x | 1.13x | 1.31x | 244 / 265 |

ARM64 rows cover the 265 `sortbench` sizes from 64 to 131,072 (8 interleaved runs, 512 timings per size) because the 41.7 ns hardware timer quantizes smaller single-call timings; both `int32` and `int64` win 169 / 169 sizes for `N >= 1024`. Exact cycle counts depend on microarchitecture.

### `int32` cycles/byte

| N | AVX2 `djbsort` | AVX2 `ttsort` | Speedup | AVX-512 `djbsort` | AVX-512 `ttsort` | Speedup |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 0.87 | 0.70 | 1.24x | 0.53 | 0.47 | 1.12x |
| 64 | 0.50 | 0.44 | 1.13x | 0.42 | 0.42 | 0.98x |
| 128 | 0.50 | 0.47 | 1.06x | 0.51 | 0.43 | 1.17x |
| 256 | 0.70 | 0.65 | 1.09x | 0.68 | 0.57 | 1.19x |
| 512 | 0.88 | 0.85 | 1.05x | 0.76 | 0.63 | 1.20x |
| 1,024 | 1.07 | 1.08 | 0.99x | 0.95 | 0.76 | 1.25x |
| 2,048 | 1.30 | 1.11 | 1.17x | 1.17 | 0.89 | 1.31x |
| 4,096 | 1.56 | 1.35 | 1.16x | 1.40 | 0.98 | 1.43x |
| 8,192 | 1.81 | 1.61 | 1.13x | 1.67 | 1.23 | 1.35x |
| 16,384 | 2.13 | 1.89 | 1.13x | 2.51 | 1.55 | 1.63x |
| 32,768 | 2.47 | 2.23 | 1.11x | 2.35 | 1.91 | 1.23x |
| 65,536 | 2.77 | 2.61 | 1.06x | 3.44 | 2.23 | 1.54x |
| 131,072 | 3.18 | 3.08 | 1.03x | 3.20 | 2.60 | 1.23x |

### `int64` cycles/byte

| N | AVX2 `djbsort` | AVX2 `ttsort` | Speedup | AVX-512 `djbsort` | AVX-512 `ttsort` | Speedup |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 0.90 | 0.84 | 1.08x | 0.60 | 0.53 | 1.13x |
| 64 | 0.87 | 0.84 | 1.04x | 0.64 | 0.37 | 1.72x |
| 128 | 1.27 | 1.05 | 1.22x | 1.01 | 0.51 | 2.00x |
| 256 | 1.66 | 1.26 | 1.32x | 1.27 | 0.52 | 2.44x |
| 512 | 2.09 | 1.54 | 1.35x | 1.62 | 0.59 | 2.72x |
| 1,024 | 2.59 | 1.80 | 1.44x | 1.96 | 0.72 | 2.72x |
| 2,048 | 3.12 | 2.20 | 1.42x | 2.59 | 0.81 | 3.19x |
| 4,096 | 3.68 | 2.62 | 1.41x | 3.11 | 1.21 | 2.57x |
| 8,192 | 4.33 | 3.14 | 1.38x | 3.58 | 1.40 | 2.57x |
| 16,384 | 5.01 | 3.70 | 1.35x | 4.30 | 1.73 | 2.48x |
| 32,768 | 5.64 | 4.35 | 1.30x | 4.81 | 2.05 | 2.35x |
| 65,536 | 6.52 | 4.98 | 1.31x | 5.46 | 2.46 | 2.22x |
| 131,072 | 7.33 | 5.67 | 1.29x | 6.29 | 2.88 | 2.18x |

### Constant-time Top-8 `int32`

Median cycles on x86-64 AVX2 compared to full `djbsort`.

| N | `djbsort` full sort | `ttsort` top-8 | Speedup |
|---:|---:|---:|---:|
| 256 | 726 | 302 | 2.40x |
| 1,024 | 4,240 | 970 | 4.37x |
| 4,096 | 24,232 | 2,974 | 8.15x |
| 16,384 | 140,126 | 11,838 | 11.84x |
| 65,536 | 717,922 | 46,780 | 15.35x |

## VPM-Sort

`djbsort` uses Batcher 2-way merge networks with `0.25 N log² N - 0.25 N log N` comparisons.

**VPM-Sort** replaces 2-way merging with a 4-way recursive periodic merge built from an 8-comparator periodic finisher and optimal 4-way base mergers. This drops the comparison count to `0.25 N log² N - 0.39 N log N` while running across SIMD lanes with no intra-vector shuffles inside the merge tree.

Each pass through the periodic merger does twice as many compare-exchanges per load and store in 11 vector registers, cutting L1 and L2 memory traffic relative to 2-way merging. Correctness for all power-of-2 sizes and all SIMD widths is proved in Lean 4.

## Build and verify

```bash
make test    # build libttsort.a, run exhaustive, differential, and dudect tests
make audit   # check compiled object files for forbidden instructions and secret branches
make bench   # measure cycle counts on this CPU
```

## Usage

### C

```c
#include "ttsort.h"

int32_t data[1024];
ttsort_int32(data, 1024);

int32_t top8[8];
ttsort_int32_topk(data, 1024, 8, top8);
```

Supported types: `int32`, `uint32`, `float32`, `int64`, `uint64`, `float64`, ascending and descending. Also includes constant-time `topk`, `topk_largest`, `kv_i32_u32`, and `median`.

### Rust

```rust
let mut xs = [42i32, -7, 13, 0, 99];
ttsort::sort(&mut xs);

let mut buf = [0i32; 2];
let top = ttsort::topk(&xs, &mut buf);
```

## Verification

The VPM-Sort algorithm, base mergers, and 11-register sliding-window pipeline are proved correct for all power-of-2 sizes and all SIMD widths in `proofs/VpmSort.lean` using core Lean 4 with zero external dependencies:

```bash
cd proofs && lake build VpmSort
```

Compiled C binaries are verified in CI with exhaustive, differential, and UBSan/ASan tests, `dudect` Welch's t-tests, and `scripts/audit_ct_binary.py` checking for zero secret-dependent branches, zero `vpmaskmov`, zero `div` or `idiv`, and zero `vpcmpgtb` or `vpblendvb` on AVX2.

## License

MIT or Apache-2.0.
"#;

const CI_YML: &str = r#"name: CI

on:
  push:
    branches: [main]
  pull_request:

jobs:
  linux-x86_64:
    runs-on: ubuntu-latest
    strategy:
      matrix:
        cc: [gcc, clang]
    steps:
      - uses: actions/checkout@v7
      - name: Build, test, and CT-audit C99 library (${{ matrix.cc }})
        run: make CC=${{ matrix.cc }} all
      - name: Portable UBSan + ASan verification
        run: |
          ${{ matrix.cc }} -O2 -std=c99 -Wall -Wextra -Werror -fsanitize=undefined,address \
            -Iinclude -Isrc tests/test_ttsort.c src/ttsort_dispatch.c src/ttsort_portable.c -lm -o build/test_ubsan
          ./build/test_ubsan
      - name: Rust no_std crate tests, fmt & clippy
        working-directory: rust
        run: |
          cargo fmt --check
          cargo clippy --all-targets -- -D warnings
          cargo test --release

  macos-arm64:
    runs-on: macos-15
    steps:
      - uses: actions/checkout@v7
      - name: Build & test ARM64 NEON library
        run: make lib test
      - name: Rust no_std crate tests (ARM64 NEON)
        working-directory: rust
        run: cargo test --release

  lean-proof:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - name: Install elan and verify VpmSort.lean
        working-directory: proofs
        run: |
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          export PATH="$HOME/.elan/bin:$PATH"
          lake build VpmSort
"#;

const PROOFS_LAKEFILE: &str = r#"name = "ttsort_proofs"
version = "0.0.1"
defaultTargets = ["VpmSort"]

[[lean_lib]]
name = "TtsortProofs"
roots = ["PeriodicMerge", "VerticalTransposeSort", "VpmSort"]
"#;

const RUST_CARGO_TOML: &str = r#"[package]
name = "ttsort"
version = "0.0.1"
edition = "2024"
rust-version = "1.85"
license = "MIT OR Apache-2.0"
description = "Constant-time SIMD sorting and selection using VPM-Sort"
repository = "https://github.com/sortforge/ttsort"
keywords = ["sorting", "constant-time", "simd", "cryptography", "no-std"]
categories = ["algorithms", "cryptography", "no-std"]

[lints.rust]
missing_docs = "deny"
missing_debug_implementations = "deny"
unsafe_op_in_unsafe_fn = "deny"
unreachable_pub = "warn"

[lints.clippy]
pedantic = { level = "warn", priority = -1 }
"#;

const RUST_BUILD_RS: &str = r#"//! Build script compiling the C99 `ttsort` backends into `libttsort.a`.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

const SOURCES: &[&str] = &[
    "include/ttsort.h",
    "src/ttsort_internal.h",
    "src/ttsort_vpm.inc",
    "src/ttsort_merge.inc",
    "src/ttsort_topk.inc",
    "src/ttsort_dispatch.c",
    "src/ttsort_avx2.c",
    "src/ttsort_avx512.c",
    "src/ttsort_neon.c",
    "src/ttsort_portable.c",
];

struct Toolchain<'a> {
    cc: String,
    ar: String,
    root: &'a Path,
}

impl Toolchain<'_> {
    fn compile(&self, src: &str, out: &Path, flags: &[&str]) {
        let status = Command::new(&self.cc)
            .args([
                "-O3",
                "-std=c99",
                "-fno-strict-aliasing",
                "-Wall",
                "-Wextra",
            ])
            .arg(format!("-I{}", self.root.join("include").display()))
            .arg(format!("-I{}", self.root.join("src").display()))
            .args(flags)
            .arg("-c")
            .arg(self.root.join(src))
            .arg("-o")
            .arg(out)
            .status()
            .expect("failed to invoke C compiler");
        assert!(status.success(), "C compilation failed for {src}");
    }

    fn archive(&self, lib: &Path, objs: &[PathBuf]) {
        let status = Command::new(&self.ar)
            .arg("rcs")
            .arg(lib)
            .args(objs)
            .status()
            .expect("failed to invoke archiver");
        assert!(status.success(), "archiving {} failed", lib.display());
    }
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .parent()
        .expect("rust crate must sit inside the ttsort repository");
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();

    println!("cargo::rerun-if-env-changed=CC");
    println!("cargo::rerun-if-env-changed=AR");
    for rel in SOURCES {
        println!("cargo::rerun-if-changed={}", root.join(rel).display());
    }

    let tc = Toolchain {
        cc: env::var("CC").unwrap_or_else(|_| "cc".to_owned()),
        ar: env::var("AR").unwrap_or_else(|_| "ar".to_owned()),
        root,
    };

    let mut objs = Vec::with_capacity(4);
    let portable = out_dir.join("ttsort_portable.o");
    tc.compile("src/ttsort_portable.c", &portable, &[]);
    objs.push(portable);

    let dispatch = out_dir.join("ttsort_dispatch.o");
    match arch.as_str() {
        "x86_64" => {
            let avx2 = out_dir.join("ttsort_avx2.o");
            let avx512 = out_dir.join("ttsort_avx512.o");
            tc.compile(
                "src/ttsort_avx2.c",
                &avx2,
                &["-mavx2", "-DTTSORT_ENABLE_AVX2"],
            );
            tc.compile(
                "src/ttsort_avx512.c",
                &avx512,
                &[
                    "-mavx512f",
                    "-mavx512vl",
                    "-mavx512dq",
                    "-DTTSORT_ENABLE_AVX2",
                    "-DTTSORT_ENABLE_AVX512",
                ],
            );
            tc.compile(
                "src/ttsort_dispatch.c",
                &dispatch,
                &["-DTTSORT_ENABLE_AVX2", "-DTTSORT_ENABLE_AVX512"],
            );
            objs.push(avx2);
            objs.push(avx512);
        }
        "aarch64" => {
            let neon = out_dir.join("ttsort_neon.o");
            tc.compile("src/ttsort_neon.c", &neon, &["-DTTSORT_ENABLE_NEON"]);
            tc.compile(
                "src/ttsort_dispatch.c",
                &dispatch,
                &["-DTTSORT_ENABLE_NEON"],
            );
            objs.push(neon);
        }
        _ => tc.compile("src/ttsort_dispatch.c", &dispatch, &[]),
    }
    objs.push(dispatch);

    tc.archive(&out_dir.join("libttsort.a"), &objs);

    println!("cargo::rustc-link-search=native={}", out_dir.display());
    println!("cargo::rustc-link-lib=static=ttsort");
}
"#;

const RUST_LIB_RS: &str = r#"//! Constant-time SIMD sorting and selection backed by VPM-Sort.
//!
//! Dispatches at runtime across AVX-512, AVX2, ARM64 NEON, and portable C99.
//!
//! # Examples
//!
//! ```
//! let mut xs = [42i32, -7, 13, 0, 99];
//! ttsort::sort(&mut xs);
//! assert_eq!(xs, [-7, 0, 13, 42, 99]);
//!
//! let mut buf = [0i32; 2];
//! let top = ttsort::topk(&xs, &mut buf);
//! assert_eq!(top, [-7, 0]);
//! ```
#![no_std]

use core::ffi::{CStr, c_char, c_longlong};
use core::fmt;

mod ffi {
    use core::ffi::{c_char, c_longlong};

    unsafe extern "C" {
        pub(super) fn ttsort_backend_name() -> *const c_char;

        pub(super) fn ttsort_int32(x: *mut i32, n: c_longlong);
        pub(super) fn ttsort_int32_down(x: *mut i32, n: c_longlong);
        pub(super) fn ttsort_uint32(x: *mut u32, n: c_longlong);
        pub(super) fn ttsort_uint32_down(x: *mut u32, n: c_longlong);
        pub(super) fn ttsort_float32(x: *mut f32, n: c_longlong);
        pub(super) fn ttsort_float32_down(x: *mut f32, n: c_longlong);

        pub(super) fn ttsort_int64(x: *mut i64, n: c_longlong);
        pub(super) fn ttsort_int64_down(x: *mut i64, n: c_longlong);
        pub(super) fn ttsort_uint64(x: *mut u64, n: c_longlong);
        pub(super) fn ttsort_uint64_down(x: *mut u64, n: c_longlong);
        pub(super) fn ttsort_float64(x: *mut f64, n: c_longlong);
        pub(super) fn ttsort_float64_down(x: *mut f64, n: c_longlong);

        pub(super) fn ttsort_int32_topk(x: *const i32, n: c_longlong, k: c_longlong, out: *mut i32);
        pub(super) fn ttsort_int32_topk_largest(
            x: *const i32,
            n: c_longlong,
            k: c_longlong,
            out: *mut i32,
        );
        pub(super) fn ttsort_int64_topk(x: *const i64, n: c_longlong, k: c_longlong, out: *mut i64);
        pub(super) fn ttsort_int64_topk_largest(
            x: *const i64,
            n: c_longlong,
            k: c_longlong,
            out: *mut i64,
        );

        pub(super) fn ttsort_kv_i32_u32(keys: *mut i32, vals: *mut u32, n: c_longlong);

        pub(super) fn ttsort_int32_median(x: *const i32, n: c_longlong) -> i32;
        pub(super) fn ttsort_int64_median(x: *const i64, n: c_longlong) -> i64;
    }
}

/// Active SIMD backend selected at runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Backend {
    /// x86-64 AVX-512.
    Avx512,
    /// x86-64 AVX2.
    Avx2,
    /// ARM64 NEON.
    Neon,
    /// Portable scalar C99 fallback.
    Portable,
}

impl Backend {
    /// Returns the lowercase backend identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Avx512 => "avx512",
            Self::Avx2 => "avx2",
            Self::Neon => "neon",
            Self::Portable => "portable",
        }
    }
}

impl fmt::Display for Backend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Returns the active runtime-selected backend.
#[must_use]
pub fn backend() -> Backend {
    // SAFETY: `ttsort_backend_name` returns a static NUL-terminated ASCII literal.
    let name = unsafe {
        let ptr: *const c_char = ffi::ttsort_backend_name();
        CStr::from_ptr(ptr)
    };
    match name.to_bytes() {
        b"avx512" => Backend::Avx512,
        b"avx2" => Backend::Avx2,
        b"neon" => Backend::Neon,
        _ => Backend::Portable,
    }
}

#[inline]
fn ffi_len(len: usize) -> c_longlong {
    c_longlong::try_from(len).expect("slice length exceeds c_longlong::MAX")
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for i32 {}
    impl Sealed for u32 {}
    impl Sealed for f32 {}
    impl Sealed for i64 {}
    impl Sealed for u64 {}
    impl Sealed for f64 {}
}

/// Element types supported by constant-time [`sort`] and [`sort_down`].
///
/// Floating-point types follow IEEE-754 total order with `-0.0 < +0.0`.
pub trait Sortable: sealed::Sealed + Sized {
    /// Sorts `xs` in ascending order in constant time.
    fn ct_sort(xs: &mut [Self]);

    /// Sorts `xs` in descending order in constant time.
    fn ct_sort_down(xs: &mut [Self]);
}

/// Element types supported by constant-time [`topk`], [`topk_largest`], and [`median`].
pub trait Selectable: Sortable {
    /// Writes the smallest elements of `xs` into `out` in ascending order.
    fn ct_topk<'a>(xs: &[Self], out: &'a mut [Self]) -> &'a mut [Self];

    /// Writes the largest elements of `xs` into `out` in descending order.
    fn ct_topk_largest<'a>(xs: &[Self], out: &'a mut [Self]) -> &'a mut [Self];

    /// Returns the lower median of `xs`, or `None` if empty.
    fn ct_median(xs: &[Self]) -> Option<Self>;
}

macro_rules! impl_sortable {
    ($($ty:ty => ($asc:ident, $desc:ident)),+ $(,)?) => {
        $(
            impl Sortable for $ty {
                #[inline]
                fn ct_sort(xs: &mut [Self]) {
                    if xs.len() <= 1 {
                        return;
                    }
                    // SAFETY: `xs` is non-empty and valid for `xs.len()` mutable elements.
                    unsafe { ffi::$asc(xs.as_mut_ptr(), ffi_len(xs.len())) }
                }

                #[inline]
                fn ct_sort_down(xs: &mut [Self]) {
                    if xs.len() <= 1 {
                        return;
                    }
                    // SAFETY: `xs` is non-empty and valid for `xs.len()` mutable elements.
                    unsafe { ffi::$desc(xs.as_mut_ptr(), ffi_len(xs.len())) }
                }
            }
        )+
    };
}

macro_rules! impl_selectable {
    ($($ty:ty => ($topk:ident, $topk_max:ident, $med:ident)),+ $(,)?) => {
        $(
            impl Selectable for $ty {
                #[inline]
                fn ct_topk<'a>(xs: &[Self], out: &'a mut [Self]) -> &'a mut [Self] {
                    let k = out.len().min(xs.len());
                    if k == 0 {
                        return &mut out[..0];
                    }
                    // SAFETY: `xs` is valid for `xs.len()` reads and `out` for `k` writes.
                    unsafe {
                        ffi::$topk(xs.as_ptr(), ffi_len(xs.len()), ffi_len(k), out.as_mut_ptr());
                    }
                    &mut out[..k]
                }

                #[inline]
                fn ct_topk_largest<'a>(xs: &[Self], out: &'a mut [Self]) -> &'a mut [Self] {
                    let k = out.len().min(xs.len());
                    if k == 0 {
                        return &mut out[..0];
                    }
                    // SAFETY: `xs` is valid for `xs.len()` reads and `out` for `k` writes.
                    unsafe {
                        ffi::$topk_max(
                            xs.as_ptr(),
                            ffi_len(xs.len()),
                            ffi_len(k),
                            out.as_mut_ptr(),
                        );
                    }
                    &mut out[..k]
                }

                #[inline]
                fn ct_median(xs: &[Self]) -> Option<Self> {
                    if xs.is_empty() {
                        return None;
                    }
                    // SAFETY: `xs` is non-empty and valid for `xs.len()` reads.
                    Some(unsafe { ffi::$med(xs.as_ptr(), ffi_len(xs.len())) })
                }
            }
        )+
    };
}

impl_sortable! {
    i32 => (ttsort_int32, ttsort_int32_down),
    u32 => (ttsort_uint32, ttsort_uint32_down),
    f32 => (ttsort_float32, ttsort_float32_down),
    i64 => (ttsort_int64, ttsort_int64_down),
    u64 => (ttsort_uint64, ttsort_uint64_down),
    f64 => (ttsort_float64, ttsort_float64_down),
}

impl_selectable! {
    i32 => (ttsort_int32_topk, ttsort_int32_topk_largest, ttsort_int32_median),
    i64 => (ttsort_int64_topk, ttsort_int64_topk_largest, ttsort_int64_median),
}

/// Sorts `xs` in ascending order in constant time.
#[inline]
pub fn sort<T: Sortable>(xs: &mut [T]) {
    T::ct_sort(xs);
}

/// Sorts `xs` in descending order in constant time.
#[inline]
pub fn sort_down<T: Sortable>(xs: &mut [T]) {
    T::ct_sort_down(xs);
}

/// Writes the smallest `out.len().min(xs.len())` elements of `xs` in ascending order into `out`
/// and returns the written prefix.
#[inline]
pub fn topk<'a, T: Selectable>(xs: &[T], out: &'a mut [T]) -> &'a mut [T] {
    T::ct_topk(xs, out)
}

/// Writes the largest `out.len().min(xs.len())` elements of `xs` in descending order into `out`
/// and returns the written prefix.
#[inline]
pub fn topk_largest<'a, T: Selectable>(xs: &[T], out: &'a mut [T]) -> &'a mut [T] {
    T::ct_topk_largest(xs, out)
}

/// Sorts `keys` ascending in constant time while permuting `vals` in lockstep.
///
/// # Panics
///
/// Panics if `keys.len() != vals.len()`.
#[inline]
pub fn sort_kv(keys: &mut [i32], vals: &mut [u32]) {
    assert_eq!(keys.len(), vals.len(), "keys and vals length mismatch");
    if keys.len() <= 1 {
        return;
    }
    // SAFETY: `keys` and `vals` are non-empty, disjoint mutable slices of equal length.
    unsafe {
        ffi::ttsort_kv_i32_u32(keys.as_mut_ptr(), vals.as_mut_ptr(), ffi_len(keys.len()));
    }
}

/// Returns the constant-time lower median `sorted[(n - 1) / 2]`, or `None` if `xs` is empty.
#[must_use]
#[inline]
pub fn median<T: Selectable>(xs: &[T]) -> Option<T> {
    T::ct_median(xs)
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::string::ToString;
    use std::vec::Vec;

    fn next_u64(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *state
    }

    fn next_u32(state: &mut u64) -> u32 {
        let [_, _, _, _, b4, b5, b6, b7] = next_u64(state).to_le_bytes();
        u32::from_le_bytes([b4, b5, b6, b7])
    }

    fn next_i32(state: &mut u64) -> i32 {
        i32::from_ne_bytes(next_u32(state).to_ne_bytes())
    }

    #[test]
    fn detects_backend() {
        let b = backend();
        assert!(matches!(
            b,
            Backend::Avx512 | Backend::Avx2 | Backend::Neon | Backend::Portable
        ));
        assert_eq!(b.to_string(), b.as_str());
    }

    #[test]
    fn sorts_all_integer_types() {
        let mut rng = 0x1234_5678_9abc_def0_u64;
        for n in [
            0, 1, 2, 7, 8, 16, 32, 64, 128, 256, 512, 761, 1024, 2048, 4096,
        ] {
            let mut a: Vec<i32> = (0..n).map(|_| next_i32(&mut rng)).collect();
            let mut expected = a.clone();
            sort(&mut a);
            expected.sort_unstable();
            assert_eq!(a, expected);
            sort_down(&mut a);
            expected.reverse();
            assert_eq!(a, expected);

            let mut u: Vec<u32> = (0..n).map(|_| next_u32(&mut rng)).collect();
            let mut u_expected = u.clone();
            sort(&mut u);
            u_expected.sort_unstable();
            assert_eq!(u, u_expected);

            let mut a64: Vec<i64> = (0..n)
                .map(|_| i64::from_ne_bytes(next_u64(&mut rng).to_ne_bytes()))
                .collect();
            let mut expected64 = a64.clone();
            sort(&mut a64);
            expected64.sort_unstable();
            assert_eq!(a64, expected64);
            sort_down(&mut a64);
            expected64.reverse();
            assert_eq!(a64, expected64);

            let mut u64s: Vec<u64> = (0..n).map(|_| next_u64(&mut rng)).collect();
            let mut u64_expected = u64s.clone();
            sort(&mut u64s);
            u64_expected.sort_unstable();
            assert_eq!(u64s, u64_expected);
        }
    }

    #[test]
    fn sorts_floats_in_ieee754_total_order() {
        let mut f = [
            3.5_f32,
            -0.0,
            0.0,
            f32::NEG_INFINITY,
            f32::INFINITY,
            -1e20,
            1e-30,
            -3.5,
        ];
        sort(&mut f);
        assert_eq!(f[0].to_bits(), f32::NEG_INFINITY.to_bits());
        assert_eq!(f[f.len() - 1].to_bits(), f32::INFINITY.to_bits());
        assert_eq!(f[3].to_bits(), (-0.0_f32).to_bits());
        assert_eq!(f[4].to_bits(), 0.0_f32.to_bits());

        let mut d = [2.25_f64, -0.0, 0.0, f64::NEG_INFINITY, f64::INFINITY, -2.25];
        sort(&mut d);
        assert_eq!(d[2].to_bits(), (-0.0_f64).to_bits());
        assert_eq!(d[3].to_bits(), 0.0_f64.to_bits());
        sort_down(&mut d);
        assert_eq!(d[0].to_bits(), f64::INFINITY.to_bits());
        assert_eq!(d[d.len() - 1].to_bits(), f64::NEG_INFINITY.to_bits());
    }

    #[test]
    fn selects_topk_kv_and_median() {
        assert_eq!(median::<i32>(&[]), None);
        assert_eq!(median::<i64>(&[]), None);
        let mut empty_out = [99_i32; 4];
        assert_eq!(topk(&[], &mut empty_out), []);
        assert_eq!(topk(&[7_i32, 3], &mut empty_out), &[3, 7]);

        let mut rng = 0xfedc_ba98_7654_3210_u64;
        let xs: Vec<i32> = (0..1024).map(|_| next_i32(&mut rng)).collect();
        let mut sorted = xs.clone();
        sorted.sort_unstable();

        let mut top8 = [0_i32; 8];
        assert_eq!(topk(&xs, &mut top8), &sorted[..8]);

        let mut max8 = [0_i32; 8];
        let mut exp_max = sorted[sorted.len() - 8..].to_vec();
        exp_max.reverse();
        assert_eq!(topk_largest(&xs, &mut max8), &exp_max[..]);
        assert_eq!(median(&xs), Some(sorted[(xs.len() - 1) / 2]));

        let xs64: Vec<i64> = (0..512)
            .map(|_| i64::from_ne_bytes(next_u64(&mut rng).to_ne_bytes()))
            .collect();
        let mut s64 = xs64.clone();
        s64.sort_unstable();
        let mut t64 = [0_i64; 12];
        assert_eq!(topk(&xs64, &mut t64), &s64[..12]);
        let mut m64 = [0_i64; 12];
        let mut exp64 = s64[s64.len() - 12..].to_vec();
        exp64.reverse();
        assert_eq!(topk_largest(&xs64, &mut m64), &exp64[..]);
        assert_eq!(median(&xs64), Some(s64[(xs64.len() - 1) / 2]));

        let mut keys = xs.clone();
        let mut vals: Vec<u32> = (0..1024_u32).collect();
        sort_kv(&mut keys, &mut vals);
        assert_eq!(keys, sorted);
        for (&k, &v) in keys.iter().zip(&vals) {
            assert_eq!(xs[v as usize], k);
        }
    }
}
"#;
