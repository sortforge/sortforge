//! GF(2) free-MINMAX-axis-swap hypercube AVX2 kernel synthesizer (`int32`, `N in {16, 32, 64, 128}`).
//!
//! Starts from SortForge's optimal vertical leaves (`Sort_2_1`, `Sort_4_5`, `Sort_8_19`,
//! `Sort_16_60`), tracks exact wire IDs per YMM lane across every bitonic merge stage,
//! and applies two structural rules:
//! 1. **Even-bit-0 canonical flip:** on cross-register mirror stages, always flip the
//!    odd-bit-0 register so subsequent register-level stages run with zero shuffles.
//! 2. **Block-matched self-register pairing:** sort self-paired registers by their
//!    8-element output block set `{w >> 3}` first, collapsing extra shuffle stages.

use std::fmt::Write;

use super::common::SORT16_60;

type LaneWires = [usize; 8];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IntraOp {
    Pshufd(u8),
    Perm128(u8),
    Permq(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SplitMode {
    ShufpsEvenOdd,
    Unpack64,
    Perm128,
    Unpack32,
}

struct SplitPlan {
    cost: usize,
    pre_a: Option<IntraOp>,
    pre_b: Option<IntraOp>,
    mode: SplitMode,
    post_b: Vec<IntraOp>,
}

const ALL_SPLIT_MODES: [SplitMode; 4] = [
    SplitMode::ShufpsEvenOdd,
    SplitMode::Unpack64,
    SplitMode::Perm128,
    SplitMode::Unpack32,
];

fn sorted_lanes(mut v: LaneWires) -> LaneWires {
    v.sort_unstable();
    v
}

fn xor_lanes(v: LaneWires, mask: usize) -> LaneWires {
    std::array::from_fn(|i| v[i] ^ mask)
}

fn block_mask(v: LaneWires) -> u32 {
    v.iter().fold(0u32, |acc, &w| acc | (1u32 << (w / 8)))
}

fn apply_intra(src: LaneWires, ops: &[IntraOp]) -> LaneWires {
    let mut cur = src;
    for &op in ops {
        let prev = cur;
        match op {
            IntraOp::Pshufd(imm) => {
                for (i, slot) in cur.iter_mut().enumerate() {
                    let base = if i < 4 { 0 } else { 4 };
                    let idx = ((imm >> (2 * (i % 4))) & 3) as usize;
                    *slot = prev[base + idx];
                }
            }
            IntraOp::Perm128(_) => {
                cur[..4].copy_from_slice(&prev[4..]);
                cur[4..].copy_from_slice(&prev[..4]);
            }
            IntraOp::Permq(imm) => {
                for k in 0..4 {
                    let idx = ((imm >> (2 * k)) & 3) as usize;
                    cur[2 * k] = prev[2 * idx];
                    cur[2 * k + 1] = prev[2 * idx + 1];
                }
            }
        }
    }
    cur
}

fn try_pshufd(src: LaneWires, dst: LaneWires) -> Option<IntraOp> {
    let mut imm = 0u8;
    for half in [0usize, 4] {
        for k in 0..4 {
            let idx = (0..4).find(|&j| src[half + j] == dst[half + k])?;
            if half == 0 {
                imm |= (idx as u8) << (2 * k);
            } else if ((imm >> (2 * k)) & 3) as usize != idx {
                return None;
            }
        }
    }
    Some(IntraOp::Pshufd(imm))
}

fn try_permq(src: LaneWires, dst: LaneWires) -> Option<IntraOp> {
    let ps = [
        (src[0], src[1]),
        (src[2], src[3]),
        (src[4], src[5]),
        (src[6], src[7]),
    ];
    let pt = [
        (dst[0], dst[1]),
        (dst[2], dst[3]),
        (dst[4], dst[5]),
        (dst[6], dst[7]),
    ];
    let mut imm = 0u8;
    for (k, &pair) in pt.iter().enumerate() {
        let idx = ps.iter().position(|&p| p == pair)?;
        imm |= (idx as u8) << (2 * k);
    }
    Some(IntraOp::Permq(imm))
}

fn find_intra_shuf(src: LaneWires, dst: LaneWires) -> Option<Vec<IntraOp>> {
    if src == dst {
        return Some(Vec::new());
    }
    if let Some(op) = try_pshufd(src, dst) {
        return Some(vec![op]);
    }
    let swapped = apply_intra(src, &[IntraOp::Perm128(0x01)]);
    if swapped == dst {
        return Some(vec![IntraOp::Perm128(0x01)]);
    }
    if let Some(op) = try_pshufd(swapped, dst) {
        return Some(vec![IntraOp::Perm128(0x01), op]);
    }
    if let Some(op) = try_permq(src, dst) {
        return Some(vec![op]);
    }
    for pimm in [0xB1u8, 0x4E, 0x1B, 0xD8, 0x72, 0x8D, 0x27] {
        let s2 = apply_intra(src, &[IntraOp::Pshufd(pimm)]);
        if let Some(op) = try_permq(s2, dst) {
            return Some(vec![IntraOp::Pshufd(pimm), op]);
        }
    }
    None
}

fn apply_split(a: LaneWires, b: LaneWires, mode: SplitMode) -> (LaneWires, LaneWires) {
    match mode {
        SplitMode::ShufpsEvenOdd => (
            [a[0], a[2], b[0], b[2], a[4], a[6], b[4], b[6]],
            [a[1], a[3], b[1], b[3], a[5], a[7], b[5], b[7]],
        ),
        SplitMode::Unpack64 => (
            [a[0], a[1], b[0], b[1], a[4], a[5], b[4], b[5]],
            [a[2], a[3], b[2], b[3], a[6], a[7], b[6], b[7]],
        ),
        SplitMode::Perm128 => (
            [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]],
            [a[4], a[5], a[6], a[7], b[4], b[5], b[6], b[7]],
        ),
        SplitMode::Unpack32 => (
            [a[0], b[0], a[1], b[1], a[4], b[4], a[5], b[5]],
            [a[2], b[2], a[3], b[3], a[6], b[6], a[7], b[7]],
        ),
    }
}

fn align_penalty(v: LaneWires) -> usize {
    if block_mask(v).count_ones() != 1 {
        return 0;
    }
    let blk = v[0] / 8;
    let want = std::array::from_fn(|i| blk * 8 + i);
    find_intra_shuf(v, want).map_or(99, |ops| ops.len())
}

fn push_intra_c(stmts: &mut Vec<String>, reg: usize, ops: &[IntraOp]) {
    for &op in ops {
        match op {
            IntraOp::Pshufd(imm) => {
                stmts.push(format!(
                    "v{reg} = _mm256_shuffle_epi32(v{reg}, 0x{imm:02X});"
                ));
            }
            IntraOp::Perm128(imm) => {
                stmts.push(format!(
                    "v{reg} = _mm256_permute2x128_si256(v{reg}, v{reg}, 0x{imm:02X});"
                ));
            }
            IntraOp::Permq(imm) => {
                stmts.push(format!(
                    "v{reg} = _mm256_permute4x64_epi64(v{reg}, 0x{imm:02X});"
                ));
            }
        }
    }
}

fn push_split_c(stmts: &mut Vec<String>, ra: usize, rb: usize, mode: SplitMode) {
    let mac = match mode {
        SplitMode::ShufpsEvenOdd => "SPLIT_EO",
        SplitMode::Unpack64 => "SPLIT_U64",
        SplitMode::Perm128 => "SPLIT_P128",
        SplitMode::Unpack32 => "SPLIT_U32",
    };
    stmts.push(format!("{mac}(v{ra}, v{rb});"));
}

fn minmax_swap_wires(a: LaneWires, b: LaneWires, bit: usize) -> (LaneWires, LaneWires) {
    let mut na = [0usize; 8];
    let mut nb = [0usize; 8];
    for l in 0..8 {
        if ((a[l] >> bit) & 1) == 0 {
            na[l] = a[l];
            nb[l] = b[l];
        } else {
            na[l] = b[l];
            nb[l] = a[l];
        }
    }
    (na, nb)
}

fn find_self_split(wa: LaneWires, wb: LaneWires, xmask: usize) -> SplitPlan {
    let mut best: Option<SplitPlan> = None;
    for mode in ALL_SPLIT_MODES {
        let (na, nb) = apply_split(wa, wb, mode);
        if sorted_lanes(xor_lanes(na, xmask)) == sorted_lanes(nb) {
            if let Some(post_b) = find_intra_shuf(nb, xor_lanes(na, xmask)) {
                let cost = 2 + post_b.len();
                if best.as_ref().is_none_or(|b| cost < b.cost) {
                    best = Some(SplitPlan {
                        cost,
                        pre_a: None,
                        pre_b: None,
                        mode,
                        post_b,
                    });
                }
            }
        }
    }
    if let Some(plan) = best {
        return plan;
    }
    for pimm in [0xD8u8, 0xB1, 0x4E, 0x1B] {
        let op = IntraOp::Pshufd(pimm);
        let pa = apply_intra(wa, &[op]);
        let pb = apply_intra(wb, &[op]);
        for mode in [
            SplitMode::ShufpsEvenOdd,
            SplitMode::Unpack64,
            SplitMode::Perm128,
        ] {
            let (na, nb) = apply_split(pa, pb, mode);
            if sorted_lanes(xor_lanes(na, xmask)) == sorted_lanes(nb) {
                if let Some(post_b) = find_intra_shuf(nb, xor_lanes(na, xmask)) {
                    let cost = 4 + post_b.len();
                    if best.as_ref().is_none_or(|b| cost < b.cost) {
                        best = Some(SplitPlan {
                            cost,
                            pre_a: Some(op),
                            pre_b: Some(op),
                            mode,
                            post_b,
                        });
                    }
                }
            }
        }
    }
    best.expect("GF(2) self-pair split not found")
}

fn find_unshuffle_split(wa: LaneWires, wb: LaneWires, target_cnt: u32) -> SplitPlan {
    const PRE_OPS: [Option<IntraOp>; 6] = [
        None,
        Some(IntraOp::Pshufd(0xB1)),
        Some(IntraOp::Pshufd(0x4E)),
        Some(IntraOp::Pshufd(0x1B)),
        Some(IntraOp::Pshufd(0xD8)),
        Some(IntraOp::Perm128(0x01)),
    ];
    let mut best: Option<SplitPlan> = None;
    for &pre_a in &PRE_OPS {
        let oa: Vec<IntraOp> = pre_a.into_iter().collect();
        let pa = apply_intra(wa, &oa);
        for &pre_b in &PRE_OPS {
            let ob: Vec<IntraOp> = pre_b.into_iter().collect();
            let pb = apply_intra(wb, &ob);
            for mode in ALL_SPLIT_MODES {
                let (na, nb) = apply_split(pa, pb, mode);
                if block_mask(na).count_ones() <= target_cnt
                    && block_mask(nb).count_ones() <= target_cnt
                {
                    let cost =
                        2 * (oa.len() + ob.len()) + 4 + 2 * (align_penalty(na) + align_penalty(nb));
                    if best.as_ref().is_none_or(|b| cost < b.cost) {
                        best = Some(SplitPlan {
                            cost,
                            pre_a,
                            pre_b,
                            mode,
                            post_b: Vec::new(),
                        });
                    }
                }
            }
        }
    }
    best.expect("GF(2) final unshuffle stuck")
}

/// Emit a zero-XOR, branchless, in-register AVX2 `int32` sorting kernel for `n in {16, 32, 64, 128}`.
/// When `masked` is true, emits a `(n/2)..n` variable-length kernel using overlapping masked
/// vector loads and reverse-order stores (zero stack buffer, zero `vpblendvb`/`vpmaskmov`).
pub(crate) fn emit_gf2_i32_kernel(out: &mut String, n: usize, fname: &str, masked: bool) {
    let k = n / 8;
    let half_k = k / 2;
    let log_k = k.trailing_zeros() as usize;
    let log_n = n.trailing_zeros() as usize;
    let mut wires: Vec<LaneWires> = (0..k).map(|r| std::array::from_fn(|l| r + l * k)).collect();

    if masked {
        let _ = writeln!(
            out,
            "TTSORT_NOINLINE static void {fname}(int32_t *x, long long n) {{"
        );
        for r in 0..half_k {
            let _ = writeln!(out, "    __m256i v{r} = LOAD(x + {});", 8 * r);
        }
        out.push_str("    __m256i tt_inf = _mm256_set1_epi32(INT32_MAX);\n");
        for r in half_k..k {
            let hi = 8 * (r + 1);
            let lo = 8 * r;
            let _ = writeln!(
                out,
                "    long long p{r} = (n < {hi}) ? n : {hi}; __m256i d{r} = _mm256_sub_epi32(_mm256_setr_epi32({},{},{},{},{},{},{},{}), _mm256_set1_epi32((int)p{r}));",
                lo, lo+1, lo+2, lo+3, lo+4, lo+5, lo+6, lo+7
            );
            let _ = writeln!(
                out,
                "    __m256i v{r} = _mm256_castps_si256(_mm256_blendv_ps(_mm256_castsi256_ps(tt_inf), _mm256_castsi256_ps(_mm256_permutevar8x32_epi32(LOAD(x + p{r} - 8), d{r})), _mm256_castsi256_ps(d{r})));"
            );
        }
    } else {
        let _ = writeln!(out, "TTSORT_NOINLINE static void {fname}(int32_t *x) {{");
        for r in (0..k).step_by(2) {
            let j = r + 1;
            let _ = writeln!(
                out,
                "    __m256i v{r} = LOAD(x + {}), v{j} = LOAD(x + {});",
                8 * r,
                8 * j
            );
        }
    }

    let mut stmts: Vec<String> = Vec::with_capacity(n * 3);

    // Phase 0: SortForge optimal vertical leaf on `k` registers (zero shuffles)
    let init_pairs: &[(usize, usize)] = match k {
        2 => &[(0, 1)],
        4 => &[(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)],
        8 => &[
            (0, 2),
            (1, 3),
            (4, 6),
            (5, 7),
            (0, 4),
            (1, 5),
            (2, 6),
            (3, 7),
            (0, 1),
            (2, 3),
            (4, 5),
            (6, 7),
            (2, 4),
            (3, 5),
            (1, 4),
            (3, 6),
            (1, 2),
            (3, 4),
            (5, 6),
        ],
        16 => &SORT16_60,
        _ => unreachable!("unsupported GF(2) kernel width {n}"),
    };
    for &(a, b) in init_pairs {
        stmts.push(format!("MINMAX32(v{a}, v{b});"));
    }

    // Phase 1: Bitonic merge stages p = log_k .. log_n - 1
    for p in log_k..log_n {
        let mut stages = Vec::with_capacity(p + 1);
        stages.push((p, (2usize << p) - 1));
        for d in (0..p).rev() {
            stages.push((d, 1usize << d));
        }
        for (d, xmask) in stages {
            let orig_sets: Vec<LaneWires> = wires.iter().map(|&v| sorted_lanes(v)).collect();
            let xor_sets: Vec<LaneWires> = wires
                .iter()
                .map(|&v| sorted_lanes(xor_lanes(v, xmask)))
                .collect();
            let mut used = vec![false; k];
            let mut self_regs = Vec::new();
            let mut cross_pairs = Vec::new();
            for r in 0..k {
                if used[r] {
                    continue;
                }
                let partner = orig_sets.iter().position(|&s| s == xor_sets[r]).unwrap();
                if partner == r {
                    self_regs.push(r);
                    used[r] = true;
                } else {
                    cross_pairs.push((r, partner));
                    used[r] = true;
                    used[partner] = true;
                }
            }

            // Cross-register pairs with the even-bit-0 canonical flip rule
            for (mut ra, mut rb) in cross_pairs {
                if (wires[ra][0] & 1) == 1 && (wires[rb][0] & 1) == 0 {
                    std::mem::swap(&mut ra, &mut rb);
                }
                let ops_b = find_intra_shuf(wires[rb], xor_lanes(wires[ra], xmask));
                let ops_a = find_intra_shuf(wires[ra], xor_lanes(wires[rb], xmask));
                match (ops_b, ops_a) {
                    (Some(ob), oa) if oa.as_ref().is_none_or(|a| ob.len() <= a.len()) => {
                        push_intra_c(&mut stmts, rb, &ob);
                        wires[rb] = apply_intra(wires[rb], &ob);
                    }
                    (_, Some(oa)) => {
                        push_intra_c(&mut stmts, ra, &oa);
                        wires[ra] = apply_intra(wires[ra], &oa);
                    }
                    _ => panic!("GF(2) cross-pair intra shuffle not found"),
                }
                if wires[ra].iter().all(|&x| ((x >> d) & 1) == 1) {
                    stmts.push(format!("MINMAX32(v{rb}, v{ra});"));
                } else {
                    stmts.push(format!("MINMAX32(v{ra}, v{rb});"));
                    let (na, nb) = minmax_swap_wires(wires[ra], wires[rb], d);
                    wires[ra] = na;
                    wires[rb] = nb;
                }
            }

            // Self-paired registers: match same 8-element block set `{w >> 3}` first
            self_regs.sort_by_key(|&r| {
                let bits: LaneWires = std::array::from_fn(|l| (wires[r][l] >> d) & 1);
                let pos: LaneWires = std::array::from_fn(|l| {
                    wires[r]
                        .iter()
                        .position(|&x| x == (wires[r][l] ^ xmask))
                        .unwrap()
                });
                (block_mask(wires[r]), bits, pos)
            });
            for &[ra, rb] in self_regs.as_chunks::<2>().0 {
                let plan = find_self_split(wires[ra], wires[rb], xmask);
                if let Some(op) = plan.pre_a {
                    push_intra_c(&mut stmts, ra, &[op]);
                    wires[ra] = apply_intra(wires[ra], &[op]);
                }
                if let Some(op) = plan.pre_b {
                    push_intra_c(&mut stmts, rb, &[op]);
                    wires[rb] = apply_intra(wires[rb], &[op]);
                }
                push_split_c(&mut stmts, ra, rb, plan.mode);
                let (sa, sb) = apply_split(wires[ra], wires[rb], plan.mode);
                wires[ra] = sa;
                wires[rb] = sb;
                push_intra_c(&mut stmts, rb, &plan.post_b);
                wires[rb] = apply_intra(wires[rb], &plan.post_b);
                stmts.push(format!("MINMAX32(v{ra}, v{rb});"));
                let (fa, fb) = minmax_swap_wires(wires[ra], wires[rb], d);
                wires[ra] = fa;
                wires[rb] = fb;
            }
        }
    }

    // Phase 2: Pure-split unshuffle into contiguous 8-element blocks
    for _ in 0..4 {
        if wires.iter().all(|&v| block_mask(v).count_ones() == 1) {
            break;
        }
        let mut used = vec![false; k];
        for ra in 0..k {
            if used[ra] {
                continue;
            }
            let ba = block_mask(wires[ra]);
            if ba.count_ones() == 1 {
                used[ra] = true;
                continue;
            }
            let rb = ((ra + 1)..k)
                .find(|&r| !used[r] && block_mask(wires[r]) == ba)
                .unwrap();
            used[ra] = true;
            used[rb] = true;
            let plan = find_unshuffle_split(wires[ra], wires[rb], ba.count_ones() / 2);
            if let Some(op) = plan.pre_a {
                push_intra_c(&mut stmts, ra, &[op]);
                wires[ra] = apply_intra(wires[ra], &[op]);
            }
            if let Some(op) = plan.pre_b {
                push_intra_c(&mut stmts, rb, &[op]);
                wires[rb] = apply_intra(wires[rb], &[op]);
            }
            push_split_c(&mut stmts, ra, rb, plan.mode);
            let (na, nb) = apply_split(wires[ra], wires[rb], plan.mode);
            wires[ra] = na;
            wires[rb] = nb;
        }
    }

    // Phase 3: Final intra-register lane alignment + store (reverse block order when masked)
    let mut reg_for_blk = vec![0usize; k];
    for (r, &reg_wires) in wires.iter().enumerate() {
        let blk = reg_wires[0] / 8;
        reg_for_blk[blk] = r;
        let want = std::array::from_fn(|i| blk * 8 + i);
        let ops = find_intra_shuf(reg_wires, want).expect("GF(2) final align failed");
        push_intra_c(&mut stmts, r, &ops);
        if !masked {
            stmts.push(format!("STORE(x + {}, v{r});", blk * 8));
        }
    }
    if masked {
        stmts.push("__m256i tt_r07 = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);".to_string());
        for blk in (half_k..k).rev() {
            let r = reg_for_blk[blk];
            stmts.push(format!(
                "STORE(x + p{blk} - 8, _mm256_permutevar8x32_epi32(v{r}, _mm256_add_epi32(tt_r07, _mm256_set1_epi32((int)p{blk}))));"
            ));
        }
        for blk in (0..half_k).rev() {
            let r = reg_for_blk[blk];
            stmts.push(format!("STORE(x + {}, v{r});", blk * 8));
        }
    }

    // Pack statements cleanly to ~100 columns for readable, compact C output.
    let mut line = String::from("    ");
    for s in &stmts {
        if line.len() > 4 && line.len() + 1 + s.len() > 100 {
            out.push_str(&line);
            out.push('\n');
            line.clear();
            line.push_str("    ");
        }
        if line.len() > 4 {
            line.push(' ');
        }
        line.push_str(s);
    }
    if line.len() > 4 {
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("}\n\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gf2_synthesizer_emits_expected_minmax_counts() {
        let cases = [(16usize, 10usize), (32, 29), (64, 79), (128, 204)];
        for (n, expected_mm) in cases {
            let mut c = String::new();
            emit_gf2_i32_kernel(&mut c, n, &format!("test_gf2_{n}"), false);
            let mm = c.matches("MINMAX32(").count();
            assert_eq!(mm, expected_mm, "unexpected MINMAX32 count for N={n}");
            assert!(!c.contains("xor"), "GF(2) kernel must be zero-XOR");
            assert!(!c.contains("if ("), "GF(2) _up kernel must be branchless");
        }
    }
}
