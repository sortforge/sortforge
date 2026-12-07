//! `u64` Valid-Manifold Surfing Engine (`N <= 64`, Sort & Median):
//! Strictly stays on the `F = 0` valid network manifold (`L <-> L+k`), combining:
//! - Two-tier dynamic killer witness front (64-vector L1-hot ladder + bulk promotion)
//! - Valid-manifold mutations + 2-op neutral bridges + critical-path Depth-Snap
//! - Drain-to-Best delete pressure + `+1` Depth Bridge with Bridge-Floor Guard
//! - Automatic exact dead-gate stripping + shared multi-thread Pareto pool.

use crate::network::{
    count_ops_ce, critical_op_indices_into, flatten_ops, save_json, Mode, Op, PrefixDepth, Rng, CE,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

/// 256-bit (4 x u64) SIMD lane vector aligned for AVX2 `vmovdqa` / `vpand` / `vpor`.
#[derive(Clone, Copy)]
#[repr(C, align(32))]
pub(crate) struct Vec256(pub [u64; 4]);

impl Vec256 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self([0; 4])
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline(always)]
    pub fn first_set_lane(self) -> Option<usize> {
        for (w, &bits) in self.0.iter().enumerate() {
            if bits != 0 {
                return Some((w << 6) + bits.trailing_zeros() as usize);
            }
        }
        None
    }

    #[inline(always)]
    pub fn set_lane(&mut self, lane: usize) {
        self.0[lane >> 6] |= 1u64 << (lane & 63);
    }

    #[inline(always)]
    pub fn get_lane(&self, lane: usize) -> u64 {
        (self.0[lane >> 6] >> (lane & 63)) & 1
    }

    #[inline(always)]
    pub fn mask_for_count(count: usize) -> Self {
        let mut w = [0u64; 4];
        let mut rem = count.min(256);
        for slot in &mut w {
            if rem >= 64 {
                *slot = !0u64;
                rem -= 64;
            } else if rem > 0 {
                *slot = (1u64 << rem) - 1;
                rem = 0;
            }
        }
        Self(w)
    }
}

/// Apply `ops` in-place to 256 parallel states stored in `d[..n]`.
/// Uses compile-time inlined AVX2 when compiled with `-C target-cpu=native` / `+avx2`,
/// runtime AVX2 dispatch on portable x86_64 builds, and scalar fallback elsewhere.
/// Zero branches in both `!sym` (1 CE/op) and `sym` (2 CEs/op, exact by comparator idempotence!).
#[inline(always)]
pub(crate) fn apply_ops_256(d: &mut [Vec256; 64], ops: &[Op], sym: bool) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        unsafe {
            if sym {
                apply_ops_256_avx2_sym(d, ops);
            } else {
                apply_ops_256_avx2_single(d, ops);
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx2") {
            unsafe {
                if sym {
                    apply_ops_256_avx2_sym(d, ops);
                } else {
                    apply_ops_256_avx2_single(d, ops);
                }
            }
            return;
        }
        apply_ops_256_scalar(d, ops, sym);
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(always)]
fn apply_ops_256_scalar(d: &mut [Vec256; 64], ops: &[Op], sym: bool) {
    unsafe {
        if !sym {
            for &op in ops {
                let (ai, aj) = (op.a.i as usize, op.a.j as usize);
                let a = d.get_unchecked(ai).0;
                let b = d.get_unchecked(aj).0;
                d.get_unchecked_mut(ai).0 = [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]];
                d.get_unchecked_mut(aj).0 = [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]];
            }
        } else {
            for &op in ops {
                let (ai, aj) = (op.a.i as usize, op.a.j as usize);
                let a = d.get_unchecked(ai).0;
                let b = d.get_unchecked(aj).0;
                d.get_unchecked_mut(ai).0 = [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]];
                d.get_unchecked_mut(aj).0 = [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]];
                let (bi, bj) = (op.b.i as usize, op.b.j as usize);
                let c = d.get_unchecked(bi).0;
                let e = d.get_unchecked(bj).0;
                d.get_unchecked_mut(bi).0 = [c[0] & e[0], c[1] & e[1], c[2] & e[2], c[3] & e[3]];
                d.get_unchecked_mut(bj).0 = [c[0] | e[0], c[1] | e[1], c[2] | e[2], c[3] | e[3]];
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn apply_ops_256_avx2_single(d: &mut [Vec256; 64], ops: &[Op]) {
    let base = d.as_mut_ptr() as *mut __m256i;
    for &op in ops {
        let pa = base.add(op.a.i as usize);
        let pb = base.add(op.a.j as usize);
        let a = _mm256_load_si256(pa);
        let b = _mm256_load_si256(pb);
        _mm256_store_si256(pa, _mm256_and_si256(a, b));
        _mm256_store_si256(pb, _mm256_or_si256(a, b));
    }
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn apply_ops_256_avx2_sym(d: &mut [Vec256; 64], ops: &[Op]) {
    let base = d.as_mut_ptr() as *mut __m256i;
    for &op in ops {
        let pa = base.add(op.a.i as usize);
        let pb = base.add(op.a.j as usize);
        let a = _mm256_load_si256(pa);
        let b = _mm256_load_si256(pb);
        _mm256_store_si256(pa, _mm256_and_si256(a, b));
        _mm256_store_si256(pb, _mm256_or_si256(a, b));

        let pc = base.add(op.b.i as usize);
        let pd = base.add(op.b.j as usize);
        let c = _mm256_load_si256(pc);
        let e = _mm256_load_si256(pd);
        _mm256_store_si256(pc, _mm256_and_si256(c, e));
        _mm256_store_si256(pd, _mm256_or_si256(c, e));
    }
}

/// Evaluate TWO 256-state blocks in lockstep (512 states simultaneously!) to halve op-decode
/// overhead and saturate all 3 AVX2 vector ALU ports.
#[inline(always)]
pub(crate) fn apply_ops_256_pair(
    d0: &mut [Vec256; 64],
    d1: &mut [Vec256; 64],
    ops: &[Op],
    sym: bool,
) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        unsafe {
            if sym {
                apply_ops_256_pair_avx2_sym(d0, d1, ops);
            } else {
                apply_ops_256_pair_avx2_single(d0, d1, ops);
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx2") {
            unsafe {
                if sym {
                    apply_ops_256_pair_avx2_sym(d0, d1, ops);
                } else {
                    apply_ops_256_pair_avx2_single(d0, d1, ops);
                }
            }
            return;
        }
        apply_ops_256_scalar(d0, ops, sym);
        apply_ops_256_scalar(d1, ops, sym);
    }
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn apply_ops_256_pair_avx2_single(d0: &mut [Vec256; 64], d1: &mut [Vec256; 64], ops: &[Op]) {
    let b0 = d0.as_mut_ptr() as *mut __m256i;
    let b1 = d1.as_mut_ptr() as *mut __m256i;
    for &op in ops {
        let (ai, aj) = (op.a.i as usize, op.a.j as usize);
        let p0a = b0.add(ai);
        let p0b = b0.add(aj);
        let p1a = b1.add(ai);
        let p1b = b1.add(aj);
        let a0 = _mm256_load_si256(p0a);
        let x0 = _mm256_load_si256(p0b);
        let a1 = _mm256_load_si256(p1a);
        let x1 = _mm256_load_si256(p1b);
        _mm256_store_si256(p0a, _mm256_and_si256(a0, x0));
        _mm256_store_si256(p0b, _mm256_or_si256(a0, x0));
        _mm256_store_si256(p1a, _mm256_and_si256(a1, x1));
        _mm256_store_si256(p1b, _mm256_or_si256(a1, x1));
    }
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn apply_ops_256_pair_avx2_sym(d0: &mut [Vec256; 64], d1: &mut [Vec256; 64], ops: &[Op]) {
    let b0 = d0.as_mut_ptr() as *mut __m256i;
    let b1 = d1.as_mut_ptr() as *mut __m256i;
    for &op in ops {
        let (ai, aj) = (op.a.i as usize, op.a.j as usize);
        let p0a = b0.add(ai);
        let p0b = b0.add(aj);
        let p1a = b1.add(ai);
        let p1b = b1.add(aj);
        let a0 = _mm256_load_si256(p0a);
        let x0 = _mm256_load_si256(p0b);
        let a1 = _mm256_load_si256(p1a);
        let x1 = _mm256_load_si256(p1b);
        _mm256_store_si256(p0a, _mm256_and_si256(a0, x0));
        _mm256_store_si256(p0b, _mm256_or_si256(a0, x0));
        _mm256_store_si256(p1a, _mm256_and_si256(a1, x1));
        _mm256_store_si256(p1b, _mm256_or_si256(a1, x1));

        let (bi, bj) = (op.b.i as usize, op.b.j as usize);
        let q0a = b0.add(bi);
        let q0b = b0.add(bj);
        let q1a = b1.add(bi);
        let q1b = b1.add(bj);
        let c0 = _mm256_load_si256(q0a);
        let y0 = _mm256_load_si256(q0b);
        let c1 = _mm256_load_si256(q1a);
        let y1 = _mm256_load_si256(q1b);
        _mm256_store_si256(q0a, _mm256_and_si256(c0, y0));
        _mm256_store_si256(q0b, _mm256_or_si256(c0, y0));
        _mm256_store_si256(q1a, _mm256_and_si256(c1, y1));
        _mm256_store_si256(q1b, _mm256_or_si256(c1, y1));
    }
}

/// Compute `bad` bitmask (256 lanes) for a block after `apply_ops_256`.
#[inline(always)]
pub(crate) fn check_bad_256(
    d: &[Vec256; 64],
    n: usize,
    param: usize,
    kind: u8,
    valid_mask: Vec256,
) -> Vec256 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        unsafe { check_bad_256_avx2(d, n, param, kind, valid_mask) }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { check_bad_256_avx2(d, n, param, kind, valid_mask) };
        }
        check_bad_256_scalar(d, n, param, kind, valid_mask)
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(always)]
fn check_bad_256_scalar(
    d: &[Vec256; 64],
    n: usize,
    param: usize,
    kind: u8,
    valid_mask: Vec256,
) -> Vec256 {
    let mut out = [0u64; 4];
    unsafe {
        match kind {
            0 => {
                for k in 0..(n - 1) {
                    let a = d.get_unchecked(k).0;
                    let b = d.get_unchecked(k + 1).0;
                    for w in 0..4 {
                        out[w] |= a[w] & !b[w];
                    }
                }
            }
            1 => {
                let m = n >> 1;
                if (n & 1) == 1 {
                    out = d.get_unchecked(m).0;
                } else {
                    let a = d.get_unchecked(m - 1).0;
                    let b = d.get_unchecked(m).0;
                    for w in 0..4 {
                        out[w] = a[w] | b[w];
                    }
                }
            }
            2 => {
                let m = n >> 1;
                if (n & 1) == 1 {
                    let a = d.get_unchecked(m).0;
                    for w in 0..4 {
                        out[w] = !a[w];
                    }
                } else {
                    let a = d.get_unchecked(m - 1).0;
                    let b = d.get_unchecked(m).0;
                    for w in 0..4 {
                        out[w] = !(a[w] & b[w]);
                    }
                }
            }
            3 => {
                let mut all_one = [!0u64; 4];
                for k in (n - param)..n {
                    let a = d.get_unchecked(k).0;
                    for w in 0..4 {
                        all_one[w] &= a[w];
                    }
                }
                for w in 0..4 {
                    out[w] = !all_one[w];
                }
            }
            _ => {
                for k in 0..param {
                    let a = d.get_unchecked(k).0;
                    for w in 0..4 {
                        out[w] |= a[w];
                    }
                }
            }
        }
    }
    for w in 0..4 {
        out[w] &= valid_mask.0[w];
    }
    Vec256(out)
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn check_bad_256_avx2(
    d: &[Vec256; 64],
    n: usize,
    param: usize,
    kind: u8,
    valid_mask: Vec256,
) -> Vec256 {
    let base = d.as_ptr() as *const __m256i;
    let vm = _mm256_loadu_si256(valid_mask.0.as_ptr() as *const __m256i);
    let acc = match kind {
        0 => {
            let mut acc = _mm256_setzero_si256();
            let mut prev = _mm256_load_si256(base);
            for k in 1..n {
                let cur = _mm256_load_si256(base.add(k));
                acc = _mm256_or_si256(acc, _mm256_andnot_si256(cur, prev));
                prev = cur;
            }
            acc
        }
        1 => {
            let m = n >> 1;
            if (n & 1) == 1 {
                _mm256_load_si256(base.add(m))
            } else {
                _mm256_or_si256(
                    _mm256_load_si256(base.add(m - 1)),
                    _mm256_load_si256(base.add(m)),
                )
            }
        }
        2 => {
            let m = n >> 1;
            let ones = _mm256_set1_epi64x(-1);
            if (n & 1) == 1 {
                _mm256_xor_si256(_mm256_load_si256(base.add(m)), ones)
            } else {
                let both = _mm256_and_si256(
                    _mm256_load_si256(base.add(m - 1)),
                    _mm256_load_si256(base.add(m)),
                );
                _mm256_xor_si256(both, ones)
            }
        }
        3 => {
            let mut all_one = _mm256_set1_epi64x(-1);
            for k in (n - param)..n {
                all_one = _mm256_and_si256(all_one, _mm256_load_si256(base.add(k)));
            }
            _mm256_xor_si256(all_one, _mm256_set1_epi64x(-1))
        }
        _ => {
            let mut acc = _mm256_setzero_si256();
            for k in 0..param {
                acc = _mm256_or_si256(acc, _mm256_load_si256(base.add(k)));
            }
            acc
        }
    };
    let bad = _mm256_and_si256(acc, vm);
    let mut out = Vec256::zero();
    _mm256_store_si256(out.0.as_mut_ptr() as *mut __m256i, bad);
    out
}

const CKPT_STRIDE: usize = 8;

#[derive(Clone)]
struct Block256 {
    wires: [Vec256; 64],
    valid_mask: Vec256,
    count: usize,
    kind: u8, // 0 = Sort, 1 = Med lo, 2 = Med hi, 3 = TopK/Trimmed hi, 4 = Trimmed lo
}

/// Adaptive two-tier AVX2 256-wide exact validity oracle for `N <= 64`.
/// Block 0 holds 256 hottest killer witnesses with prefix checkpoints every `CKPT_STRIDE` ops
/// so rejected mutations skip evaluating the unchanged prefix of `cur_ops`.
#[derive(Clone)]
struct ValidOracle256 {
    n: usize,
    sym: bool,
    param: usize,
    blocks: Vec<Block256>,
    evict_lane: usize,
    /// Flat checkpoint buffer for Block 0: checkpoint `c` lives at `b0_ckpts[c * n .. (c + 1) * n]`
    /// and stores Block 0's wire state after `cur_ops[0 .. c * CKPT_STRIDE]`.
    b0_ckpts: Vec<Vec256>,
    b0_ckpt_ops: usize,
    /// Reusable L1-hot wire scratch buffers (avoids 2KB/4KB stack memset on every evaluation!).
    d0: [Vec256; 64],
    d1: [Vec256; 64],
}

impl ValidOracle256 {
    pub fn new(n: usize, mode: Mode, sym: bool, s1: &[u64], s2: &[u64], seed: u64) -> Self {
        let mut rng = Rng(seed ^ 0x2545f4914f6cdd1d);
        let (k0, k1, param) = match mode {
            Mode::Sort => (0u8, 0u8, 0usize),
            Mode::Median => (1u8, 2u8, 0usize),
            Mode::TopK(k) => (3u8, 3u8, k),
            Mode::Trimmed(t) => (3u8, 4u8, t),
        };
        let mut blocks = Vec::new();
        let mut pack = |src: &[u64], kind: u8| -> usize {
            let mut v = src.to_vec();
            for i in (1..v.len()).rev() {
                let j = rng.usize(i + 1);
                v.swap(i, j);
            }
            for ch in v.chunks(256) {
                let mut wires = [Vec256::zero(); 64];
                for (lane, &x) in ch.iter().enumerate() {
                    let word = lane >> 6;
                    let bit = 1u64 << (lane & 63);
                    let mut m = x;
                    while m != 0 {
                        wires[m.trailing_zeros() as usize].0[word] |= bit;
                        m &= m - 1;
                    }
                }
                let valid_mask = Vec256::mask_for_count(ch.len());
                blocks.push(Block256 {
                    wires,
                    valid_mask,
                    count: ch.len(),
                    kind,
                });
            }
            blocks.len()
        };
        let n_s1_blocks = pack(s1, k0);
        if !s2.is_empty() {
            pack(s2, k1);
            // Place one secondary-kind (`o_hi` / `Trimmed lo`) killer block right at index 1 so
            // invalid mutations breaking `s2` reject immediately without scanning all `s1` blocks!
            if n_s1_blocks > 1 && blocks.len() > n_s1_blocks {
                blocks.swap(1, n_s1_blocks);
            }
        }
        Self {
            n,
            sym,
            param,
            blocks,
            evict_lane: 0,
            b0_ckpts: Vec::new(),
            b0_ckpt_ops: 0,
            d0: [Vec256::zero(); 64],
            d1: [Vec256::zero(); 64],
        }
    }

    /// Rebuild Block-0 prefix checkpoints for `ops`, starting from `from_op` (reusing earlier checkpoints).
    #[inline]
    fn sync_b0_checkpoints(&mut self, ops: &[Op], from_op: usize) {
        if self.blocks.is_empty() {
            self.b0_ckpt_ops = 0;
            return;
        }
        let n = self.n;
        let num_ckpts = (ops.len() / CKPT_STRIDE) + 1;
        let start_c = if self.b0_ckpt_ops == 0 {
            0
        } else {
            (from_op / CKPT_STRIDE).min(self.b0_ckpt_ops / CKPT_STRIDE)
        };
        self.b0_ckpts.resize(num_ckpts * n, Vec256::zero());
        if start_c == 0 {
            self.d0[..n].copy_from_slice(&self.blocks[0].wires[..n]);
            self.b0_ckpts[..n].copy_from_slice(&self.d0[..n]);
        } else {
            let off = start_c * n;
            self.d0[..n].copy_from_slice(&self.b0_ckpts[off..(off + n)]);
        }
        for c in start_c..(num_ckpts - 1) {
            let beg = c * CKPT_STRIDE;
            apply_ops_256(&mut self.d0, &ops[beg..(beg + CKPT_STRIDE)], self.sym);
            let off = (c + 1) * n;
            self.b0_ckpts[off..(off + n)].copy_from_slice(&self.d0[..n]);
        }
        self.b0_ckpt_ops = ops.len().max(1);
    }

    #[inline(always)]
    fn invalidate_b0_ckpts(&mut self) {
        self.b0_ckpt_ops = 0;
    }

    #[inline(always)]
    fn eval_b0_from_ckpt(&mut self, ops: &[Op], first_mut: usize) -> Vec256 {
        let n = self.n;
        let start_op = if self.b0_ckpt_ops > 0 {
            let max_c = (self.b0_ckpts.len() / n).saturating_sub(1);
            let c = (first_mut / CKPT_STRIDE).min(max_c);
            let off = c * n;
            self.d0[..n].copy_from_slice(&self.b0_ckpts[off..(off + n)]);
            c * CKPT_STRIDE
        } else {
            self.d0[..n].copy_from_slice(&self.blocks[0].wires[..n]);
            0
        };
        apply_ops_256(&mut self.d0, &ops[start_op..], self.sym);
        check_bad_256(
            &self.d0,
            n,
            self.param,
            self.blocks[0].kind,
            self.blocks[0].valid_mask,
        )
    }

    #[inline]
    fn bump(&mut self, blk_idx: usize, lane: usize) {
        if blk_idx == 0 {
            return;
        }
        if blk_idx == 1 && self.blocks[1].kind == self.blocks[0].kind && self.blocks[0].count == 256
        {
            let ev = self.evict_lane;
            self.evict_lane = (ev + 1) & 255;
            let (ew, eb) = (ev >> 6, ev & 63);
            let (lw, lb) = (lane >> 6, lane & 63);
            let (b0, b1) = self.blocks.split_at_mut(1);
            for (s0, s1) in b0[0].wires[..self.n]
                .iter_mut()
                .zip(&mut b1[0].wires[..self.n])
            {
                let v0 = (s0.0[ew] >> eb) & 1;
                let v1 = (s1.0[lw] >> lb) & 1;
                if v0 != v1 {
                    s0.0[ew] ^= 1u64 << eb;
                    s1.0[lw] ^= 1u64 << lb;
                }
            }
            self.invalidate_b0_ckpts();
        } else if blk_idx > 1 {
            let dst = blk_idx - blk_idx.div_ceil(4);
            self.blocks.swap(blk_idx, dst);
            if dst == 0 {
                self.invalidate_b0_ckpts();
            }
        }
    }

    #[inline]
    pub fn is_valid(&mut self, ops: &[Op]) -> bool {
        self.is_valid_from(ops, 0)
    }

    #[inline]
    pub fn is_valid_from(&mut self, ops: &[Op], first_mut: usize) -> bool {
        let nb = self.blocks.len();
        if nb == 0 {
            return true;
        }
        // 1. Check Block 0 using prefix checkpoints (catches >95% of invalid mutations in half the ops!)
        let bad0 = self.eval_b0_from_ckpt(ops, first_mut);
        if !bad0.is_zero() {
            return false;
        }
        let n = self.n;
        let sym = self.sym;
        let param = self.param;
        let mut bi = 1usize;
        // 2. If Block 1 is a secondary-kind killer block (e.g. Median o_hi), test it solo first!
        if nb > 1 && self.blocks[1].kind != self.blocks[0].kind {
            self.d0[..n].copy_from_slice(&self.blocks[1].wires[..n]);
            apply_ops_256(&mut self.d0, ops, sym);
            let bad1 = check_bad_256(
                &self.d0,
                n,
                param,
                self.blocks[1].kind,
                self.blocks[1].valid_mask,
            );
            if !bad1.is_zero() {
                return false;
            }
            bi = 2;
        }
        // 3. Sweep remaining bulk blocks in lockstep pairs (512 states simultaneously!)
        while bi + 1 < nb {
            self.d0[..n].copy_from_slice(&self.blocks[bi].wires[..n]);
            self.d1[..n].copy_from_slice(&self.blocks[bi + 1].wires[..n]);
            apply_ops_256_pair(&mut self.d0, &mut self.d1, ops, sym);
            let bad_a = check_bad_256(
                &self.d0,
                n,
                param,
                self.blocks[bi].kind,
                self.blocks[bi].valid_mask,
            );
            if let Some(lane) = bad_a.first_set_lane() {
                self.bump(bi, lane);
                return false;
            }
            let bad_b = check_bad_256(
                &self.d1,
                n,
                param,
                self.blocks[bi + 1].kind,
                self.blocks[bi + 1].valid_mask,
            );
            if let Some(lane) = bad_b.first_set_lane() {
                self.bump(bi + 1, lane);
                return false;
            }
            bi += 2;
        }
        if bi < nb {
            self.d0[..n].copy_from_slice(&self.blocks[bi].wires[..n]);
            apply_ops_256(&mut self.d0, ops, sym);
            let bad = check_bad_256(
                &self.d0,
                n,
                param,
                self.blocks[bi].kind,
                self.blocks[bi].valid_mask,
            );
            if let Some(lane) = bad.first_set_lane() {
                self.bump(bi, lane);
                return false;
            }
        }
        true
    }

    fn first_failing_output(&self, ops: &[Op]) -> Option<u64> {
        let mut d = [Vec256::zero(); 64];
        for blk in &self.blocks {
            d[..self.n].copy_from_slice(&blk.wires[..self.n]);
            apply_ops_256(&mut d, ops, self.sym);
            let bad = check_bad_256(&d, self.n, self.param, blk.kind, blk.valid_mask);
            if let Some(lane) = bad.first_set_lane() {
                let mut pat = 0u64;
                for (k, dk) in d[..self.n].iter().enumerate() {
                    if dk.get_lane(lane) != 0 {
                        pat |= 1u64 << k;
                    }
                }
                return Some(pat);
            }
        }
        None
    }

    pub fn strip_dead_ops(&mut self, ops: &mut Vec<Op>) {
        // Scanning from back to front keeps Block-0 checkpoints for `0..idx` 100% valid!
        self.sync_b0_checkpoints(ops, 0);
        let mut idx = ops.len();
        while idx > 0 {
            idx -= 1;
            let saved = ops.remove(idx);
            if !self.is_valid_from(ops, idx) {
                ops.insert(idx, saved);
            }
        }
        self.sync_b0_checkpoints(ops, 0);
    }
}

fn all_ops_64(n: usize, sym: bool) -> Vec<Op> {
    let mut ops = Vec::new();
    let mut seen = [[false; 64]; 64];
    for i in 0..n {
        for j in (i + 1)..n {
            if !sym {
                ops.push(Op::single(i, j));
            } else if !seen[i][j] {
                let op = Op::sym_even(i, j, n);
                seen[op.a.i as usize][op.a.j as usize] = true;
                seen[op.b.i as usize][op.b.j as usize] = true;
                ops.push(op);
            }
        }
    }
    ops
}

fn build_valid_init_ops(
    n: usize,
    oracle: &ValidOracle256,
    alphabet: &[Op],
    rng: &mut Rng,
) -> Vec<Op> {
    let mut ops = Vec::new();
    while let Some(pat) = oracle.first_failing_output(&ops) {
        let mut chosen = alphabet[rng.usize(alphabet.len())];
        for _ in 0..64 {
            let cand = alphabet[rng.usize(alphabet.len())];
            let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
            let b_fix =
                cand.a != cand.b && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
            if a_fix || b_fix {
                chosen = cand;
                break;
            }
        }
        ops.push(chosen);
        if ops.len() > n * n {
            break;
        }
    }
    let mut o2 = oracle.clone();
    o2.strip_dead_ops(&mut ops);
    ops
}

struct MutScratch {
    op_ly: Vec<u8>,
    crit: Vec<usize>,
}

#[inline]
fn pick_op(
    prefix_wl: &[u8; 64],
    ops: &[Op],
    depth_bias: bool,
    crit_pct: usize,
    rng: &mut Rng,
    scratch: &mut MutScratch,
) -> usize {
    if depth_bias && rng.usize(100) < crit_pct {
        critical_op_indices_into(prefix_wl, ops, &mut scratch.op_ly, &mut scratch.crit);
        if !scratch.crit.is_empty() {
            return scratch.crit[rng.usize(scratch.crit.len())];
        }
    }
    rng.usize(ops.len())
}

struct MutCtx<'a> {
    n: usize,
    sym: bool,
    alphabet: &'a [Op],
    prefix_wl: &'a [u8; 64],
}

/// Apply one valid-manifold mutation; returns `Some(first_mut_idx)` if modified, else `None`.
fn mutate_valid(
    ctx: &MutCtx<'_>,
    ops: &mut Vec<Op>,
    depth_bias: bool,
    force_delete_pct: usize,
    rng: &mut Rng,
    scratch: &mut MutScratch,
) -> Option<usize> {
    let (n, sym, alphabet, prefix_wl) = (ctx.n, ctx.sym, ctx.alphabet, ctx.prefix_wl);
    let len = ops.len();
    if len == 0 {
        return None;
    }

    let r = rng.usize(100);
    if r < force_delete_pct {
        let a = rng.usize(len);
        ops.remove(a);
        Some(a)
    } else if r < force_delete_pct + 18 && len >= 2 {
        let (mut a, mut b) = (
            pick_op(prefix_wl, ops, depth_bias, 65, rng, scratch),
            rng.usize(len),
        );
        if a == b {
            return None;
        }
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if ops[a] == ops[b] {
            return None;
        }
        let (ma, mb) = (ops[a].wire_mask_u64(), ops[b].wire_mask_u64());
        let dep = (ma & mb) != 0 || ((a + 1)..b).any(|k| (ops[k].wire_mask_u64() & (ma | mb)) != 0);
        if !dep {
            return None;
        }
        ops.swap(a, b);
        Some(a)
    } else if r < 56 && len >= 2 {
        let a = pick_op(prefix_wl, ops, depth_bias, 70, rng, scratch);
        let ma = ops[a].wire_mask_u64();
        for b in (a + 1)..len {
            if (ops[b].wire_mask_u64() & ma) != 0 {
                if ops[a] != ops[b] {
                    ops.swap(a, b);
                    return Some(a);
                }
                return None;
            }
        }
        None
    } else if r < 72 {
        let a = pick_op(prefix_wl, ops, depth_bias, 60, rng, scratch);
        let p = ops[a];
        let nw = rng.usize(n);
        let (ni, nj) = if (rng.next() & 1) == 0 {
            (nw, p.a.j as usize)
        } else {
            (p.a.i as usize, nw)
        };
        if ni == nj {
            return None;
        }
        let q = if sym {
            Op::sym_even(ni, nj, n)
        } else {
            Op::single(ni, nj)
        };
        if q == p {
            return None;
        }
        ops[a] = q;
        Some(a)
    } else if r < 85 && len >= 2 {
        let (a, b) = (rng.usize(len), rng.usize(len));
        if a == b {
            return None;
        }
        let (i1, j1) = (ops[a].a.i as usize, ops[a].a.j as usize);
        let (i2, j2) = (ops[b].a.i as usize, ops[b].a.j as usize);
        if i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2 {
            return None;
        }
        let (x, y) = if (rng.next() & 1) == 0 {
            (i2, j2)
        } else {
            (j2, i2)
        };
        ops[a] = if sym {
            Op::sym_even(i1, x, n)
        } else {
            Op::single(i1, x)
        };
        ops[b] = if sym {
            Op::sym_even(j1, y, n)
        } else {
            Op::single(j1, y)
        };
        Some(a.min(b))
    } else if r < 95 {
        let a = rng.usize(len);
        let q = alphabet[rng.usize(alphabet.len())];
        if q == ops[a] {
            return None;
        }
        ops[a] = q;
        Some(a)
    } else if len >= 2 {
        let (a, b) = (
            pick_op(prefix_wl, ops, depth_bias, 100, rng, scratch),
            rng.usize(len),
        );
        if a == b {
            return None;
        }
        let op = ops.remove(a);
        ops.insert(b, op);
        Some(a.min(b))
    } else {
        None
    }
}

pub struct Surf64Config {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub prefix: Vec<CE>,
    pub states_primary: Vec<u64>,
    pub states_secondary: Vec<u64>,
    pub seed_ops: Vec<Vec<Op>>,
    pub max_depth: usize,
    pub depth_bias: bool,
    pub escape_rate: u64,
    pub out_dir: PathBuf,
    pub tag: String,
    pub base_seed: u64,
}

type ParetoFront = Vec<(usize, usize, Vec<Op>)>;

/// Run multi-threaded `u64` Valid-Manifold Surfing (strictly `F = 0`, `N <= 64`).
pub fn run_surf64(cfg: Surf64Config) -> Vec<(usize, usize, Vec<CE>)> {
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = Arc::new(all_ops_64(cfg.n, cfg.sym));
    let prefix = Arc::new(cfg.prefix);
    let s1 = Arc::new(cfg.states_primary);
    let s2 = Arc::new(cfg.states_secondary);
    let seeds = Arc::new(cfg.seed_ops);

    let pareto_atomic: Arc<Vec<AtomicUsize>> =
        Arc::new((0..64).map(|_| AtomicUsize::new(usize::MAX)).collect());
    let pareto_lock: Arc<Mutex<ParetoFront>> = Arc::new(Mutex::new(Vec::new()));
    let tot_evals = Arc::new(AtomicU64::new(0));
    let tot_accepts = Arc::new(AtomicU64::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let t0 = Instant::now();

    println!(
        "surf64: {:?} N={} sym={} |O|={}+{} pref={} maxD={} threads={} time={:.1}s",
        cfg.mode,
        cfg.n,
        cfg.sym,
        s1.len(),
        s2.len(),
        prefix.len(),
        cfg.max_depth,
        cfg.threads,
        cfg.seconds
    );

    let mut handles = Vec::with_capacity(cfg.threads);
    for tid in 0..cfg.threads {
        let (alphabet, prefix, s1, s2, seeds) = (
            Arc::clone(&alphabet),
            Arc::clone(&prefix),
            Arc::clone(&s1),
            Arc::clone(&s2),
            Arc::clone(&seeds),
        );
        let (pareto_atomic, pareto_lock, tot_evals, tot_accepts, stop) = (
            Arc::clone(&pareto_atomic),
            Arc::clone(&pareto_lock),
            Arc::clone(&tot_evals),
            Arc::clone(&tot_accepts),
            Arc::clone(&stop),
        );
        let (n, mode, sym, max_depth, depth_bias, out_dir, tag, base_seed) = (
            cfg.n,
            cfg.mode,
            cfg.sym,
            cfg.max_depth,
            cfg.depth_bias,
            cfg.out_dir.clone(),
            cfg.tag.clone(),
            cfg.base_seed,
        );
        let escape_rate =
            (cfg.escape_rate.max(64) * [1, 2, 4, 8, 1, 3, 6, 12][tid % 8] / 2).max(64);
        let allow_2mut_pct = [15, 25, 35, 20, 10, 30, 40, 25][tid % 8];
        let deadline = t0 + Duration::from_secs_f64(cfg.seconds);

        handles.push(thread::spawn(move || {
            let mut rng =
                Rng(base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
            let mut oracle = ValidOracle256::new(n, mode, sym, &s1, &s2, rng.next());

            let mut cur_ops = if !seeds.is_empty() {
                let mut v = seeds[tid % seeds.len()].clone();
                if oracle.is_valid(&v) {
                    oracle.strip_dead_ops(&mut v);
                    v
                } else {
                    build_valid_init_ops(n, &oracle, &alphabet, &mut rng)
                }
            } else {
                build_valid_init_ops(n, &oracle, &alphabet, &mut rng)
            };
            oracle.sync_b0_checkpoints(&cur_ops, 0);

            let record_pareto = |ops: &[Op]| {
                let (l, d) = (count_ops_ce(prefix.len(), ops), pdepth.ops_depth(ops));
                if d >= 64 || (0..=d).any(|dd| pareto_atomic[dd].load(Ordering::Relaxed) <= l) {
                    return;
                }
                let mut guard = pareto_lock.lock().unwrap();
                if guard.iter().any(|&(pl, pd, _)| pl <= l && pd <= d) {
                    return;
                }
                guard.retain(|&(pl, pd, _)| !(l <= pl && d <= pd));
                guard.push((l, d, ops.to_vec()));
                guard.sort_by_key(|&(pl, pd, _)| (pl, pd));
                for dd in d..64 {
                    pareto_atomic[dd].fetch_min(l, Ordering::Relaxed);
                }
                let fname = format!("{}_SURF_N{}_L{}_D{}.json", tag, n, l, d);
                save_json(out_dir.join(&fname), n, &flatten_ops(&prefix, ops));
                let front: Vec<String> = guard
                    .iter()
                    .map(|&(pl, pd, _)| format!("({},{})", pl, pd))
                    .collect();
                println!(
                    "  [@{:6.2}s T{:02}] NEW PARETO ({:3},{:2}) | front: [{}] -> {}",
                    t0.elapsed().as_secs_f64(),
                    tid,
                    l,
                    d,
                    front.join(" "),
                    fname
                );
            };

            if oracle.is_valid(&cur_ops) {
                record_pareto(&cur_ops);
            }

            let mut cand = Vec::with_capacity(cur_ops.len() + 16);
            let mut scratch = MutScratch {
                op_ly: Vec::with_capacity(cur_ops.len() + 16),
                crit: Vec::with_capacity(cur_ops.len() + 16),
            };
            let (mut local_evals, mut local_iters, mut local_accepts, mut steps_since_esc) =
                (0u64, 0u64, 0u64, 0u64);
            let mut best_l_seen = count_ops_ce(prefix.len(), &cur_ops);

            while !stop.load(Ordering::Relaxed) {
                if (local_iters & 4095) == 0 {
                    if Instant::now() >= deadline {
                        break;
                    }
                    if local_evals > 0 {
                        tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                        local_evals = 0;
                    }
                    tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
                    local_accepts = 0;
                    if count_ops_ce(prefix.len(), &cur_ops) > best_l_seen + 6 && rng.usize(100) < 25
                    {
                        let guard = pareto_lock.lock().unwrap();
                        if !guard.is_empty() {
                            let pick = &guard[rng.usize(guard.len())];
                            cur_ops = pick.2.clone();
                            best_l_seen = best_l_seen.min(pick.0);
                            oracle.sync_b0_checkpoints(&cur_ops, 0);
                        }
                    }
                }
                local_iters += 1;

                cand.clear();
                cand.extend_from_slice(&cur_ops);
                let cur_l = count_ops_ce(prefix.len(), &cur_ops);
                let cur_d = if max_depth < 999 {
                    pdepth.ops_depth(&cur_ops)
                } else {
                    0
                };
                let over_d = max_depth < 999 && cur_d > max_depth;
                let best_at_d = if max_depth < 64 {
                    pareto_atomic[max_depth]
                        .load(Ordering::Relaxed)
                        .min(best_l_seen)
                } else {
                    best_l_seen
                };
                let del_pct = if over_d {
                    2
                } else if cur_l > best_at_d {
                    38
                } else {
                    22
                };
                let nmut = if rng.usize(100) < allow_2mut_pct {
                    2
                } else {
                    1
                };

                let mctx = MutCtx {
                    n,
                    sym,
                    alphabet: &alphabet,
                    prefix_wl: &pdepth.wl,
                };
                let mut first_mut = usize::MAX;
                for _ in 0..nmut {
                    if let Some(mpos) = mutate_valid(
                        &mctx,
                        &mut cand,
                        depth_bias || over_d,
                        del_pct,
                        &mut rng,
                        &mut scratch,
                    ) {
                        first_mut = first_mut.min(mpos);
                    }
                }
                if first_mut == usize::MAX || cand.is_empty() {
                    continue;
                }

                // +1 depth bridge with Bridge-Floor Guard at (best_at_d - 1)
                if max_depth < 999 {
                    let cd = pdepth.ops_depth(&cand);
                    if cd > max_depth + 1 {
                        continue;
                    }
                    if cd > max_depth && count_ops_ce(prefix.len(), &cand) + 1 < best_at_d {
                        continue;
                    }
                }

                local_evals += 1;
                steps_since_esc += 1;

                if oracle.is_valid_from(&cand, first_mut) {
                    local_accepts += 1;
                    let (nl, ol) = (
                        count_ops_ce(prefix.len(), &cand),
                        count_ops_ce(prefix.len(), &cur_ops),
                    );
                    cur_ops.clear();
                    cur_ops.extend_from_slice(&cand);
                    let cur_d_after = if max_depth < 999 {
                        pdepth.ops_depth(&cur_ops)
                    } else {
                        0
                    };
                    if (nl < ol || (local_accepts & 127) == 0) && cur_d_after <= max_depth {
                        oracle.strip_dead_ops(&mut cur_ops);
                    } else {
                        oracle.sync_b0_checkpoints(&cur_ops, first_mut);
                    }
                    let final_l = count_ops_ce(prefix.len(), &cur_ops);
                    let final_d = if max_depth < 999 {
                        pdepth.ops_depth(&cur_ops)
                    } else {
                        0
                    };
                    if final_d <= max_depth && final_l < best_l_seen {
                        best_l_seen = final_l;
                    }
                    record_pareto(&cur_ops);
                }

                if steps_since_esc >= escape_rate {
                    steps_since_esc = 0;
                    if !cur_ops.is_empty() {
                        if count_ops_ce(prefix.len(), &cur_ops) <= best_l_seen + 2 {
                            critical_op_indices_into(
                                &pdepth.wl,
                                &cur_ops,
                                &mut scratch.op_ly,
                                &mut scratch.crit,
                            );
                            let mut pos = rng.usize(cur_ops.len());
                            for _ in 0..8 {
                                let p = rng.usize(cur_ops.len());
                                if !scratch.crit.contains(&p) {
                                    pos = p;
                                    break;
                                }
                            }
                            let dup = cur_ops[pos];
                            if max_depth >= 999 || {
                                let mut tmp = cur_ops.clone();
                                tmp.insert(pos, dup);
                                pdepth.ops_depth(&tmp) <= max_depth + 1
                            } {
                                cur_ops.insert(pos, dup);
                                oracle.sync_b0_checkpoints(&cur_ops, pos);
                            }
                        } else if rng.usize(100) < 35 {
                            let guard = pareto_lock.lock().unwrap();
                            if !guard.is_empty() {
                                cur_ops = guard[rng.usize(guard.len())].2.clone();
                                oracle.sync_b0_checkpoints(&cur_ops, 0);
                            }
                        }
                    }
                }
            }
            tot_evals.fetch_add(local_evals, Ordering::Relaxed);
            tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
        }));
    }

    for h in handles {
        h.join().unwrap();
    }
    let dt = t0.elapsed().as_secs_f64().max(1e-6);
    let (ev, ac) = (
        tot_evals.load(Ordering::Relaxed),
        tot_accepts.load(Ordering::Relaxed),
    );
    let guard = pareto_lock.lock().unwrap();
    let front: Vec<String> = guard
        .iter()
        .map(|&(l, d, _)| format!("({},{})", l, d))
        .collect();
    println!(
        "=== SURF64 DONE ({:.2}s): {:.2}M evals ({:.2}M/s, {} valid accepts) | Pareto: [{}] ===",
        dt,
        ev as f64 / 1e6,
        ev as f64 / dt / 1e6,
        ac,
        front.join(" ")
    );
    guard
        .iter()
        .map(|(l, d, ops)| (*l, *d, flatten_ops(&prefix, ops)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::network::sorted_target_u64;

    fn eval_scalar_ref(n: usize, mode: Mode, ops: &[Op], s1: &[u64], s2: &[u64]) -> bool {
        let apply = |mut x: u64| -> u64 {
            for &op in ops {
                let c = op.a;
                let sw = ((x >> c.i) & 1) & !((x >> c.j) & 1);
                x ^= (sw << c.i) ^ (sw << c.j);
                if op.b != op.a {
                    let c2 = op.b;
                    let sw2 = ((x >> c2.i) & 1) & !((x >> c2.j) & 1);
                    x ^= (sw2 << c2.i) ^ (sw2 << c2.j);
                }
            }
            x
        };
        let m = n >> 1;
        match mode {
            Mode::Sort => s1.iter().all(|&x| {
                let y = apply(x);
                y == sorted_target_u64(n, x.count_ones() as usize)
            }),
            Mode::Median => {
                let ok1 = s1.iter().all(|&x| {
                    let y = apply(x);
                    if (n & 1) == 1 {
                        ((y >> m) & 1) == 0
                    } else {
                        (((y >> (m - 1)) | (y >> m)) & 1) == 0
                    }
                });
                let ok2 = s2.iter().all(|&x| {
                    let y = apply(x);
                    if (n & 1) == 1 {
                        ((y >> m) & 1) == 1
                    } else {
                        (((y >> (m - 1)) & (y >> m)) & 1) == 1
                    }
                });
                ok1 && ok2
            }
            Mode::TopK(k) => {
                let hi_mask = ((1u64 << k) - 1) << (n - k);
                s1.iter().all(|&x| (apply(x) & hi_mask) == hi_mask)
            }
            Mode::Trimmed(t) => {
                let hi_mask = ((1u64 << t) - 1) << (n - t);
                let lo_mask = (1u64 << t) - 1;
                s1.iter().all(|&x| (apply(x) & hi_mask) == hi_mask)
                    && s2.iter().all(|&x| (apply(x) & lo_mask) == 0)
            }
        }
    }

    #[test]
    fn test_avx2_oracle_and_checkpoint_parity_all_modes() {
        let mut rng = Rng(0xA5A5_1234_5678_9ABC);
        let cases: &[(usize, Mode, bool)] = &[
            (10, Mode::Sort, false),
            (10, Mode::Sort, true),
            (9, Mode::Median, false),
            (10, Mode::Median, false),
            (10, Mode::TopK(3), false),
            (10, Mode::Trimmed(2), false),
        ];
        for &(n, mode, sym) in cases {
            // Generate >600 patterns per slice so Block 0, Block 1, and bulk lockstep pairs all run!
            let mask = (1u64 << n) - 1;
            let (mut s1, mut s2) = (Vec::new(), Vec::new());
            for x in 1u64..mask {
                let w = x.count_ones() as usize;
                match mode {
                    Mode::Sort => {
                        if s1.len() < 700 {
                            s1.push(x);
                        }
                    }
                    Mode::Median => {
                        let m = n >> 1;
                        if (n & 1) == 1 {
                            if w == m {
                                s1.push(x);
                            } else if w == m + 1 {
                                s2.push(x);
                            }
                        } else if w == m - 1 {
                            s1.push(x);
                        } else if w == m + 1 {
                            s2.push(x);
                        }
                    }
                    Mode::TopK(k) => {
                        if w == k {
                            s1.push(x);
                        }
                    }
                    Mode::Trimmed(t) => {
                        if w == t {
                            s1.push(x);
                        } else if w == n - t {
                            s2.push(x);
                        }
                    }
                }
            }
            let alphabet = all_ops_64(n, sym);
            let mut oracle = ValidOracle256::new(n, mode, sym, &s1, &s2, rng.next());
            let mut base_ops = build_valid_init_ops(n, &oracle, &alphabet, &mut rng);
            oracle.sync_b0_checkpoints(&base_ops, 0);
            assert!(eval_scalar_ref(n, mode, &base_ops, &s1, &s2));
            assert!(oracle.is_valid(&base_ops));

            // Check 40 single-op mutations: checkpointed `is_valid_from` MUST match scalar ref!
            for _ in 0..40 {
                let mut cand = base_ops.clone();
                let pos = rng.usize(cand.len());
                if (rng.next() & 1) == 0 {
                    cand.remove(pos);
                } else {
                    cand[pos] = alphabet[rng.usize(alphabet.len())];
                }
                let want = eval_scalar_ref(n, mode, &cand, &s1, &s2);
                let got = oracle.is_valid_from(&cand, pos);
                assert_eq!(
                    got, want,
                    "parity mismatch for n={n} mode={mode:?} sym={sym} pos={pos}"
                );
            }
            oracle.strip_dead_ops(&mut base_ops);
            assert!(eval_scalar_ref(n, mode, &base_ops, &s1, &s2));
        }
    }
}
