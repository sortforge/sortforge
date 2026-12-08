//! Command-line subcommand handlers for `sortforge`.

mod forge;
mod search;

pub use forge::{
    cmd_construct, cmd_crossbar_forge, cmd_dpx_build, cmd_dpx_forge, cmd_emit, cmd_pqc_build,
    cmd_stream_forge, cmd_stride_forge, cmd_tier_forge, cmd_window_forge, cmd_xor_forge,
};
pub use search::{
    cmd_cegis_surf, cmd_export, cmd_prove_depth, cmd_super_sat, cmd_surf, cmd_verify,
    cmd_xpollinate,
};

use crate::network::{load_json, split_layers, Mode, CE};
use crate::verify::cluster::compute_prefix_outputs_u64;
use std::fmt::Debug;
use std::path::PathBuf;
use std::str::FromStr;

/// Lightweight cursor over CLI arguments starting at a given positional offset.
struct ArgCursor<'a> {
    args: &'a [String],
    pos: usize,
}

impl<'a> ArgCursor<'a> {
    fn new(args: &'a [String], start: usize) -> Self {
        Self { args, pos: start }
    }

    fn next_flag(&mut self) -> Option<&'a str> {
        let arg = self.args.get(self.pos)?;
        self.pos += 1;
        Some(arg.as_str())
    }

    fn next_str(&mut self) -> &'a str {
        let s = self.args[self.pos].as_str();
        self.pos += 1;
        s
    }

    fn next_string(&mut self) -> String {
        self.next_str().to_string()
    }

    fn next_path(&mut self) -> PathBuf {
        PathBuf::from(self.next_str())
    }

    fn next_parse<T: FromStr>(&mut self) -> T
    where
        T::Err: Debug,
    {
        self.next_str().parse().unwrap()
    }

    fn next_parse_expect<T: FromStr>(&mut self, msg: &str) -> T
    where
        T::Err: Debug,
    {
        self.next_str().parse().expect(msg)
    }

    fn next_bool_flag(&mut self) -> bool {
        self.next_str() != "0"
    }

    #[cfg(feature = "sat")]
    fn next_csv_usize(&mut self) -> Vec<usize> {
        self.next_str()
            .split(',')
            .map(|x| x.parse::<usize>().unwrap())
            .collect()
    }
}

fn parse_mode(s: &str) -> Mode {
    if let Some(rest) = s.strip_prefix("topk:") {
        return Mode::TopK(rest.parse().expect("invalid topk:K"));
    }
    if let Some(rest) = s.strip_prefix("trimmed:") {
        return Mode::Trimmed(rest.parse().expect("invalid trimmed:T"));
    }
    match s {
        "sort" => Mode::Sort,
        "median" => Mode::Median,
        other => panic!("unknown mode: {other} (use sort|median|topk:K|trimmed:T)"),
    }
}

fn thread_count() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8)
}

fn load_layered(path: &str, expected_n: usize) -> Vec<CE> {
    let net = load_json(path);
    assert_eq!(net.n, expected_n, "seed N mismatch");
    split_layers(&net.nw).into_iter().flatten().collect()
}

fn verify_exact_cg64(n: usize, mode: Mode, nw: &[CE]) -> Option<bool> {
    let (s1, s2) = compute_prefix_outputs_u64(n, mode, false, nw, 2_000_000)?;
    match mode {
        Mode::Median => {
            if s1.is_empty() || s2.is_empty() {
                return Some(false);
            }
            let m = n / 2;
            let ok = if !n.is_multiple_of(2) {
                s1.iter().all(|&x| ((x >> m) & 1) == 0) && s2.iter().all(|&x| ((x >> m) & 1) == 1)
            } else {
                s1.iter()
                    .all(|&x| ((x >> (m - 1)) & 1) == 0 && ((x >> m) & 1) == 0)
                    && s2
                        .iter()
                        .all(|&x| ((x >> (m - 1)) & 1) == 1 && ((x >> m) & 1) == 1)
            };
            Some(ok)
        }
        Mode::TopK(k) => {
            if s1.is_empty() {
                return Some(false);
            }
            let target = (((1u128 << k) - 1) << (n - k)) as u64;
            Some(s1.iter().all(|&x| x == target))
        }
        Mode::Trimmed(t) => {
            if s1.is_empty() || s2.is_empty() {
                return Some(false);
            }
            let top_target = (((1u128 << t) - 1) << (n - t)) as u64;
            let bot_mask = ((1u128 << t) - 1) as u64;
            let mid_hi = (((1u128 << (n - t)) - 1) << t) as u64;
            let ok1 = s1.iter().all(|&x| x == top_target);
            let ok2 = s2
                .iter()
                .all(|&x| (x & bot_mask) == 0 && (x & mid_hi) == mid_hi);
            Some(ok1 && ok2)
        }
        Mode::Sort => None,
    }
}

pub fn print_usage() {
    eprintln!("sortforge — comparator network synthesizer, prover, and verifier\n");
    eprintln!("Usage:");
    eprintln!("  sortforge surf         <sort|median|topk:K|trimmed:T> <N> <sec> [--seed f] [--prefix-len P] [--sym 0|1] [--max-depth D] [--depth] [--escape R] [--threads T]");
    eprintln!("  sortforge cegis-surf   sort <N> <sec> --seed f [--prefix-len P] [--sym 0|1] [--max-depth D] [--bridge B] [--depth] [--escape R] [--threads T]");
    eprintln!("  sortforge super-sat    <sort|median> <N> <d_rem> <sec> --seed f --prefix-len P [--sym 0|1] [--max-ce K] [--min-size] [--cegis]");
    eprintln!("  sortforge prove-depth  median <N> <D> [--max-ce L] [--timeout S] [--threads T] [--drat-dir dir] [--resume file] [--shard-mod R M] [--out dir] [--tag TAG]");
    eprintln!("  sortforge xor-forge    <sort|median|topk:K|sorted-topk:K|trimmed:T> <N> <D> [--pow2] [--masks m1,m2,...] [--scan T] [--timeout S] [--out dir]");
    eprintln!("  sortforge stride-forge <sort|median|topk:K|sorted-topk:K|trimmed:T> <N> <D> [--std] [--hypercube] [--strides d1,d2,...] [--scan T] [--timeout S] [--out dir]");
    eprintln!(
        "  sortforge dpx-forge    <sort|merge:AxB|merge3:AxBxC> <N> <D> [--max-insns K] [--out file.json]"
    );
    eprintln!(
        "  sortforge dpx-build      <am3-sort N | am3-merge A B | byz-trim3 N F> [--verify] [--out file.json]"
    );
    eprintln!(
        "  sortforge construct      <N [--min-size|--min-depth|--pareto] [--verify] [--out file.json] | periodic <g> <d> [--verify] | bench <maxN>>"
    );
    eprintln!(
        "  sortforge stream-forge <stream:K+B|stream:MxBLK+B|mmerge:MxK|mmerge-unsorted:MxK|mmerge-full:MxK> <classical|xor|dpx> <D> [--min-gates] [--timeout S] [--masks m1,m2,...] [--out file.json]"
    );
    eprintln!(
        "  sortforge tier-forge     <simd-1reg|simd-2reg|warp-tier> ... [--timeout S] [--out file.json]"
    );
    eprintln!(
        "  sortforge window-forge   <2D_3x3|2D_5x5|3D_3x3x3|1D_W5|...> <D> [--max-ce L] [--max-ops K] [--timeout S] [--out file.json]"
    );
    eprintln!(
        "  sortforge crossbar-forge <avx512-1reg|neon-2x4|half-ce|cayley-4x8|stream-avx2> ... [--timeout S] [--out file.json]"
    );
    eprintln!("  sortforge pqc-build      <512|761|768|1024|2048|4096|all> [--out file.json|dir]");
    eprintln!(
        "  sortforge emit           <cuda-xor|cuda-dpx|triton|metal|hip-wave64|avx2|avx512|neon|scalar-cpp|scalar-rust|tfhe-rs|ckks-heir|mp-spdz> <file.json> [--fn NAME] [--kv] [--dpx-type MODE] [--out FILE]"
    );
    eprintln!("  sortforge xpollinate     <sort|median> <file.json> [--out dir] [--tag TAG]");
    eprintln!(
        "  sortforge export       <sort|median> <N> <out.bin> --seed f [--prefix-len P] [--sym 0|1]"
    );
    eprintln!("  sortforge verify       <sort|median|topk:K|trimmed:T|dpx> <file.json>");
}
