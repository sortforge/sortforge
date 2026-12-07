use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=CADICAL_LIB_DIR");

    if std::env::var_os("CARGO_FEATURE_SAT").is_none() {
        return;
    }

    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let candidates = [
        std::env::var_os("CADICAL_LIB_DIR").map(PathBuf::from),
        Some(manifest.join("third_party/cadical/build")),
        Some(manifest.join("../deps/cadical/build")),
    ];

    let lib_dir = candidates
        .into_iter()
        .flatten()
        .find(|d| d.join("libcadical.a").exists())
        .unwrap_or_else(|| {
            panic!(
                "libcadical.a not found. Run `./scripts/build-cadical.sh`, set CADICAL_LIB_DIR, \
                 or build without SAT via `cargo build --release --no-default-features`."
            )
        });

    println!("cargo:rustc-link-search=native={}", lib_dir.display());
    println!("cargo:rustc-link-lib=static=cadical");
    println!("cargo:rustc-link-lib=dylib=stdc++");

    if std::env::var_os("CARGO_FEATURE_KISSAT").is_some() {
        println!("cargo:rerun-if-env-changed=KISSAT_LIB_DIR");
        let k_candidates = [
            std::env::var_os("KISSAT_LIB_DIR").map(PathBuf::from),
            Some(manifest.join("third_party/kissat/build")),
            Some(PathBuf::from("/root/kissat/build")),
        ];
        let k_dir = k_candidates
            .into_iter()
            .flatten()
            .find(|d| d.join("libkissat.a").exists())
            .expect("libkissat.a not found (set KISSAT_LIB_DIR or build third_party/kissat)");
        println!("cargo:rustc-link-search=native={}", k_dir.display());
        println!("cargo:rustc-link-lib=static=kissat");
    }
}
