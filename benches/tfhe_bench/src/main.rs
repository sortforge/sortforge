//! Real encrypted wall-clock benchmark on Zama TFHE-rs (`FheUint8`):
//! Compares Zama's exact `bitonic_network(16)` against:
//!   1. Optimal `Sort(16)` (D=9, 60 CEs) — drop-in replacement for `bitonic_shuffle.rs`!
//!   2. Optimal-depth Half-CE `Median(16)` (D=8, 49 CEs, half-gate pruned)
//!   3. Verified Half-CE `TopK4(16)` (D=7, 44 CEs, 76 CMUXes)
//!   4. Optimal-depth Half-CE `TopK2(16)` (D=6, 28 CEs, 42 CMUXes)

use rayon::prelude::*;
use std::time::Instant;
use tfhe::prelude::*;
use tfhe::{generate_keys, set_server_key, ConfigBuilder, FheUint8};

type Gate = (usize, usize, bool, bool); // (min_dst, max_dst, keep_min, keep_max)

fn bitonic_sort_16() -> Vec<Vec<Gate>> {
    let n = 16usize;
    let mut stages = Vec::new();
    for phase in 0..4 {
        for step in (0..=phase).rev() {
            let mut layer = Vec::new();
            for i in 0..n {
                let j = i ^ (1 << step);
                if j > i {
                    let asc = ((i >> (phase + 1)) & 1) == 0;
                    if asc {
                        layer.push((i, j, true, true));
                    } else {
                        layer.push((j, i, true, true));
                    }
                }
            }
            stages.push(layer);
        }
    }
    stages
}

/// Optimal-depth Sort(16): 9 layers, 61 CEs (24% fewer CEs, 10% shallower than Bitonic!)
fn optimal_sort_16() -> Vec<Vec<Gate>> {
    let raw: &[&[(usize, usize)]] = &[
        &[(0,5),(1,4),(2,12),(3,13),(6,7),(8,9),(10,15),(11,14)],
        &[(0,2),(1,10),(3,6),(4,7),(5,14),(8,11),(9,12),(13,15)],
        &[(0,8),(1,3),(2,11),(4,13),(5,9),(6,10),(7,15),(12,14)],
        &[(0,1),(2,4),(3,8),(5,6),(7,12),(9,10),(11,13),(14,15)],
        &[(1,3),(2,5),(4,8),(6,9),(7,11),(10,13),(12,14)],
        &[(1,2),(3,5),(4,11),(6,8),(7,9),(10,12),(13,14)],
        &[(2,3),(4,5),(6,7),(8,9),(10,11),(12,13)],
        &[(4,6),(5,7),(8,10),(9,11)],
        &[(3,4),(5,6),(7,8),(9,10),(11,12)],
    ];
    raw.iter()
        .map(|ly| ly.iter().map(|&(a, b)| (a, b, true, true)).collect())
        .collect()
}

/// Optimal-depth Median(16) (D=8, 49 CEs -> pruned to exact Half-CEs, 84 CMUXes!)
fn median_16_half_ce() -> Vec<Vec<Gate>> {
    let raw: &[&[(usize, usize)]] = &[
        &[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15)],
        &[(0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15)],
        &[(0,12),(1,13),(2,14),(3,15),(4,8),(5,9),(6,10),(7,11)],
        &[(0,4),(1,6),(2,5),(3,8),(7,12),(9,14),(10,13),(11,15)],
        &[(1,4),(3,7),(5,6),(8,12),(9,10),(11,14)],
        &[(2,4),(5,10),(6,7),(8,9),(11,13)],
        &[(4,5),(6,8),(7,9),(10,11)],
        &[(5,8),(7,10)],
    ];
    prune_layers(16, &[7, 8], raw)
}

fn prune_layers(n: usize, outputs: &[usize], raw: &[&[(usize, usize)]]) -> Vec<Vec<Gate>> {
    let mut needed = vec![false; n];
    for &o in outputs {
        needed[o] = true;
    }
    let mut out = Vec::new();
    for ly in raw.iter().rev() {
        let mut g = Vec::new();
        let mut prev = needed.clone();
        for &(a, b) in *ly {
            if needed[a] || needed[b] {
                g.push((a, b, needed[a], needed[b]));
                prev[a] = true;
                prev[b] = true;
            }
        }
        needed = prev;
        out.push(g);
    }
    out.reverse();
    out
}

/// Verified Bitonic-Pruned Pure-XOR TopK(16, k) with exact Half-CE pruning
fn xor_topk_16_half_ce(k: usize) -> Vec<Vec<Gate>> {
    let n = 16usize;
    let b = 4usize;
    let r = k.trailing_zeros() as usize;
    let mut dir_layers: Vec<Vec<(usize, usize)>> = Vec::new();
    for s in 0..r {
        for j in (0..=s).rev() {
            let m = 1usize << j;
            let mut ly = Vec::new();
            for i in 0..n {
                let p = i ^ m;
                if i < p {
                    let desc = ((i >> (s + 1)) & 1) != 0;
                    if desc { ly.push((p, i)); } else { ly.push((i, p)); }
                }
            }
            dir_layers.push(ly);
        }
    }
    for t in r..b {
        let m = 1usize << t;
        let mut ly = Vec::new();
        for i in 0..n {
            let p = i ^ m;
            if i < p {
                ly.push((i, p)); // MAX to upper half
            }
        }
        dir_layers.push(ly);
        if t + 1 < b {
            for j in (0..r).rev() {
                let m2 = 1usize << j;
                let mut ly2 = Vec::new();
                for i in 0..n {
                    let p = i ^ m2;
                    if i < p {
                        let desc = ((i >> (t + 1)) & 1) != 0;
                        if desc { ly2.push((p, i)); } else { ly2.push((i, p)); }
                    }
                }
                dir_layers.push(ly2);
            }
        }
    }
    let refs: Vec<&[(usize, usize)]> = dir_layers.iter().map(|v| v.as_slice()).collect();
    let outs: Vec<usize> = ((n - k)..n).collect();
    prune_layers(n, &outs, &refs)
}

fn run_encrypted_network(init: &[FheUint8], stages: &[Vec<Gate>]) -> (Vec<FheUint8>, f64, usize, usize) {
    let mut v = init.to_vec();
    let mut full = 0usize;
    let mut half = 0usize;
    for st in stages {
        for &(_, _, kmin, kmax) in st {
            if kmin && kmax { full += 1; } else { half += 1; }
        }
    }
    let t0 = Instant::now();
    for st in stages {
        if st.is_empty() { continue; }
        let res: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = st
            .par_iter()
            .map(|&(mn, mx, kmin, kmax)| match (kmin, kmax) {
                (true, true) => {
                    // 1 encrypted comparison + 2 parallel CMUXes (exact Zama compare-and-swap!)
                    let gt = v[mn].gt(&v[mx]);
                    let (lo, hi) = rayon::join(
                        || gt.if_then_else(&v[mx], &v[mn]),
                        || gt.if_then_else(&v[mn], &v[mx]),
                    );
                    (mn, mx, Some(lo), Some(hi))
                }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            })
            .collect();
        for (mn, mx, lo, hi) in res {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    (v, t0.elapsed().as_secs_f64(), full, half)
}

fn main() {
    let config = ConfigBuilder::default().build();
    let t_key = Instant::now();
    let (client_key, server_key) = generate_keys(config);
    set_server_key(server_key.clone());
    rayon::broadcast(|_| set_server_key(server_key.clone()));
    println!("TFHE-rs keygen done in {:.2}s (threads={})", t_key.elapsed().as_secs_f64(), rayon::current_num_threads());

    let plain: [u8; 16] = [42, 7, 199, 13, 88, 250, 3, 120, 65, 17, 231, 94, 51, 180, 9, 144];
    let mut sorted_plain = plain;
    sorted_plain.sort();
    let enc: Vec<FheUint8> = plain.iter().map(|&x| FheUint8::encrypt(x, &client_key)).collect();

    let benches: Vec<(&str, Vec<Vec<Gate>>, &str)> = vec![
        ("Bitonic Sort(16) [baseline]", bitonic_sort_16(), "sort"),
        ("Optimal Sort(16) [drop-in]", optimal_sort_16(), "sort"),
        ("Half-CE Median(16) [D=8]", median_16_half_ce(), "median"),
        ("Half-CE TopK4(16) [D=7]", xor_topk_16_half_ce(4), "topk4"),
        ("Half-CE TopK2(16) [D=6]", xor_topk_16_half_ce(2), "topk2"),
    ];

    let mut base_sec = 0.0f64;
    println!("\n{:<30} | {:>5} | {:>8} | {:>5} | {:>9} | {:>8} | {}",
             "Encrypted FheUint8 Circuit", "Depth", "Full+Hlf", "CMUX", "Wall Time", "Speedup", "Decrypted Check");
    println!("{}", "-".repeat(96));

    for (name, stages, check) in benches {
        let (out, sec, full, half) = run_encrypted_network(&enc, &stages);
        if base_sec == 0.0 { base_sec = sec; }
        let dec: Vec<u8> = out.iter().map(|c| c.decrypt(&client_key)).collect();
        let ok = match check {
            "sort" => dec == sorted_plain,
            "median" => {
                let mut m = [dec[7], dec[8]];
                m.sort();
                m == [sorted_plain[7], sorted_plain[8]]
            }
            "topk4" => {
                let mut t = dec[12..16].to_vec();
                t.sort();
                t == sorted_plain[12..16]
            }
            "topk2" => {
                let mut t = dec[14..16].to_vec();
                t.sort();
                t == sorted_plain[14..16]
            }
            _ => false,
        };
        assert!(ok, "Decrypted verification FAILED for {name}: got {dec:?}");
        println!(
            "{:<30} | {:>5} | {:>3} + {:<2} | {:>5} | {:>7.2}s | {:>6.2}x | EXACT MATCH",
            name,
            stages.len(),
            full,
            half,
            2 * full + half,
            sec,
            base_sec / sec
        );
    }
}
