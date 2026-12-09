//! Shared 256-lane AVX2 SIMD comparator kernels, two-tier adaptive killer-witness `KindPool`
//! + `Oracle256`, valid-manifold mutation engine, dead-gate stripping, and shared Pareto pool (`N <= 64`).

use crate::network::{
    count_ops_ce, critical_op_indices_into, flatten_ops, save_json, Mode, Op, PrefixDepth, Rng, CE,
};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

pub(crate) const CKPT_STRIDE: usize = 8;
pub(crate) const MAX_PARETO_D: usize = 256;

/// Validate `2 <= n <= 64` and mode parameters before entering unchecked AVX2 `[Vec256; 64]` kernels.
pub(crate) fn validate_mode_n(n: usize, mode: Mode) {
    assert!((2..=64).contains(&n), "requires 2 <= N <= 64, got {n}");
    match mode {
        Mode::Sort | Mode::Median => {}
        Mode::TopK(k) => assert!(k >= 1 && k < n, "TopK({k}) requires 1 <= k < N={n}"),
        Mode::Trimmed(t) => assert!(
            t >= 1 && 2 * t < n,
            "Trimmed({t}) requires 1 <= t and 2*t < N={n}"
        ),
    }
}

/// Validate all comparator wire indices are strictly `< n` so unchecked SIMD indexing is sound.
pub(crate) fn validate_wire_bounds(n: usize, prefix: &[CE], ops: &[Op]) {
    for &ce in prefix {
        assert!(
            (ce.i as usize) < n && (ce.j as usize) < n,
            "prefix CE ({},{}) out of bounds for N={n}",
            ce.i,
            ce.j
        );
    }
    for &op in ops {
        assert!(
            (op.a.i as usize) < n
                && (op.a.j as usize) < n
                && (op.b.i as usize) < n
                && (op.b.j as usize) < n,
            "op ({},{})/({},{}) out of bounds for N={n}",
            op.a.i,
            op.a.j,
            op.b.i,
            op.b.j
        );
    }
}

pub(crate) fn mode_kinds(mode: Mode) -> (u8, u8, usize) {
    match mode {
        Mode::Sort => (0, 0, 0),
        Mode::Median => (1, 2, 0),
        Mode::TopK(k) => (3, 3, k),
        Mode::Trimmed(t) => (3, 4, t),
    }
}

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
}

/// Apply `ops` in-place to 256 parallel states stored in `d[..n]`.
#[inline(always)]
pub(crate) fn apply_ops_256(d: &mut [Vec256; 64], ops: &[Op], sym: bool) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    unsafe {
        if sym {
            apply_ops_256_avx2_sym(d, ops);
        } else {
            apply_ops_256_avx2_single(d, ops);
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
fn ce_scalar(d: &mut [Vec256; 64], ce: CE) {
    unsafe {
        let (ai, aj) = (ce.i as usize, ce.j as usize);
        let (a, b) = (d.get_unchecked(ai).0, d.get_unchecked(aj).0);
        d.get_unchecked_mut(ai).0 = [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]];
        d.get_unchecked_mut(aj).0 = [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]];
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(always)]
fn apply_ops_256_scalar(d: &mut [Vec256; 64], ops: &[Op], sym: bool) {
    for &op in ops {
        ce_scalar(d, op.a);
        if sym {
            ce_scalar(d, op.b);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn apply_ops_256_avx2_single(d: &mut [Vec256; 64], ops: &[Op]) {
    let base = d.as_mut_ptr() as *mut __m256i;
    for &op in ops {
        let (pa, pb) = (base.add(op.a.i as usize), base.add(op.a.j as usize));
        let (a, b) = (_mm256_load_si256(pa), _mm256_load_si256(pb));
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
        for ce in [op.a, op.b] {
            let (pa, pb) = (base.add(ce.i as usize), base.add(ce.j as usize));
            let (a, b) = (_mm256_load_si256(pa), _mm256_load_si256(pb));
            _mm256_store_si256(pa, _mm256_and_si256(a, b));
            _mm256_store_si256(pb, _mm256_or_si256(a, b));
        }
    }
}

/// Evaluate TWO 256-state blocks in lockstep (512 states simultaneously).
#[inline(always)]
pub(crate) fn apply_ops_256_pair(
    d0: &mut [Vec256; 64],
    d1: &mut [Vec256; 64],
    ops: &[Op],
    sym: bool,
) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    unsafe {
        if sym {
            apply_ops_256_pair_avx2_sym(d0, d1, ops);
        } else {
            apply_ops_256_pair_avx2_single(d0, d1, ops);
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
    let (b0, b1) = (d0.as_mut_ptr() as *mut __m256i, d1.as_mut_ptr() as *mut __m256i);
    for &op in ops {
        let (ai, aj) = (op.a.i as usize, op.a.j as usize);
        let (p0a, p0b, p1a, p1b) = (b0.add(ai), b0.add(aj), b1.add(ai), b1.add(aj));
        let (a0, x0) = (_mm256_load_si256(p0a), _mm256_load_si256(p0b));
        let (a1, x1) = (_mm256_load_si256(p1a), _mm256_load_si256(p1b));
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
    let (b0, b1) = (d0.as_mut_ptr() as *mut __m256i, d1.as_mut_ptr() as *mut __m256i);
    for &op in ops {
        for ce in [op.a, op.b] {
            let (ai, aj) = (ce.i as usize, ce.j as usize);
            let (p0a, p0b, p1a, p1b) = (b0.add(ai), b0.add(aj), b1.add(ai), b1.add(aj));
            let (a0, x0) = (_mm256_load_si256(p0a), _mm256_load_si256(p0b));
            let (a1, x1) = (_mm256_load_si256(p1a), _mm256_load_si256(p1b));
            _mm256_store_si256(p0a, _mm256_and_si256(a0, x0));
            _mm256_store_si256(p0b, _mm256_or_si256(a0, x0));
            _mm256_store_si256(p1a, _mm256_and_si256(a1, x1));
            _mm256_store_si256(p1b, _mm256_or_si256(a1, x1));
        }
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
    unsafe {
        check_bad_256_avx2(d, n, param, kind, valid_mask)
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
                    let (a, b) = (d.get_unchecked(k).0, d.get_unchecked(k + 1).0);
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
                    let (a, b) = (d.get_unchecked(m - 1).0, d.get_unchecked(m).0);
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
                    let (a, b) = (d.get_unchecked(m - 1).0, d.get_unchecked(m).0);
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
            let (mut acc, mut prev) = (_mm256_setzero_si256(), _mm256_load_si256(base));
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
                _mm256_or_si256(_mm256_load_si256(base.add(m - 1)), _mm256_load_si256(base.add(m)))
            }
        }
        2 => {
            let (m, ones) = (n >> 1, _mm256_set1_epi64x(-1));
            let v = if (n & 1) == 1 {
                _mm256_load_si256(base.add(m))
            } else {
                _mm256_and_si256(_mm256_load_si256(base.add(m - 1)), _mm256_load_si256(base.add(m)))
            };
            _mm256_xor_si256(v, ones)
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
    let mut out = Vec256::zero();
    _mm256_store_si256(out.0.as_mut_ptr() as *mut __m256i, _mm256_and_si256(acc, vm));
    out
}

#[derive(Clone)]
pub(crate) struct Block256 {
    pub wires: [Vec256; 64],
    pub valid_mask: Vec256,
    pub count: usize,
}

impl Block256 {
    pub fn empty() -> Self {
        Self { wires: [Vec256::zero(); 64], valid_mask: Vec256::zero(), count: 0 }
    }

    #[inline(always)]
    pub fn push(&mut self, pat: u64) -> bool {
        if self.count >= 256 {
            return false;
        }
        let lane = self.count;
        let (word, bit) = (lane >> 6, 1u64 << (lane & 63));
        let mut m = pat;
        while m != 0 {
            self.wires[m.trailing_zeros() as usize].0[word] |= bit;
            m &= m - 1;
        }
        self.valid_mask.set_lane(lane);
        self.count += 1;
        true
    }

    #[inline]
    pub fn extract_lane(&self, n: usize, lane: usize) -> u64 {
        let mut pat = 0u64;
        for (w, sw) in self.wires[..n].iter().enumerate() {
            if sw.get_lane(lane) != 0 {
                pat |= 1u64 << w;
            }
        }
        pat
    }

    #[inline]
    pub fn overwrite_lane(&mut self, n: usize, dst_lane: usize, pat: u64) {
        let (dw, db) = (dst_lane >> 6, 1u64 << (dst_lane & 63));
        for (w, dst_w) in self.wires[..n].iter_mut().enumerate() {
            if ((pat >> w) & 1) != 0 {
                dst_w.0[dw] |= db;
            } else {
                dst_w.0[dw] &= !db;
            }
        }
    }

    pub fn pack_slice(src: &[u64], rng: &mut Rng) -> Vec<Block256> {
        let mut v = src.to_vec();
        for i in (1..v.len()).rev() {
            v.swap(i, rng.usize(i + 1));
        }
        v.chunks(256)
            .map(|ch| {
                let mut blk = Block256::empty();
                for &x in ch {
                    blk.push(x);
                }
                blk
            })
            .collect()
    }
}

/// Two-tier single-kind adaptive witness pool:
/// L1-hot `hot` block with `CKPT_STRIDE` checkpoints + immutable `shared` bulk blocks (zero per-thread
/// megabyte cloning) + append-only `dyn_blocks` (never reordered, eliminating partial tail-block leaks).
#[derive(Clone)]
pub(crate) struct KindPool {
    kind: u8,
    hot: Block256,
    hot_is_complete: bool,
    shared: Arc<Vec<Block256>>,
    dyn_blocks: Vec<Block256>,
    order: Vec<usize>,
    evict_lane: usize,
    b0_ckpts: Vec<Vec256>,
    b0_ckpt_ops: usize,
}

impl KindPool {
    pub fn from_shared(shared: Arc<Vec<Block256>>, kind: u8, rng: &mut Rng) -> Self {
        let nb = shared.len();
        let (hot, hot_is_complete, mut order) = match nb {
            0 => (Block256::empty(), true, Vec::new()),
            1 => (shared[0].clone(), true, Vec::new()),
            _ => (shared[rng.usize(nb - 1)].clone(), false, (0..nb).collect()),
        };
        for i in (1..order.len()).rev() {
            order.swap(i, rng.usize(i + 1));
        }
        Self {
            kind,
            hot,
            hot_is_complete,
            shared,
            dyn_blocks: Vec::new(),
            order,
            evict_lane: 0,
            b0_ckpts: Vec::new(),
            b0_ckpt_ops: 0,
        }
    }

    pub fn new_dynamic(kind: u8) -> Self {
        Self {
            kind,
            hot: Block256::empty(),
            hot_is_complete: true,
            shared: Arc::new(Vec::new()),
            dyn_blocks: Vec::new(),
            order: Vec::new(),
            evict_lane: 0,
            b0_ckpts: Vec::new(),
            b0_ckpt_ops: 0,
        }
    }

    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.hot.count == 0 && self.shared.is_empty() && self.dyn_blocks.is_empty()
    }

    #[inline(always)]
    fn get_block(&self, idx: usize) -> &Block256 {
        let ns = self.shared.len();
        if idx < ns { &self.shared[idx] } else { &self.dyn_blocks[idx - ns] }
    }

    #[inline]
    fn promote_pat(&mut self, n: usize, pat: u64) {
        if self.hot.count < 256 {
            self.hot.push(pat);
        } else {
            let ev = self.evict_lane;
            self.evict_lane = (ev + 1) & 255;
            self.hot.overwrite_lane(n, ev, pat);
        }
        self.b0_ckpt_ops = 0;
    }

    pub fn push_pattern(&mut self, n: usize, pat: u64, promote_front: bool) {
        let need_new = self.dyn_blocks.is_empty() || self.dyn_blocks.last().unwrap().count == 256;
        if need_new {
            self.dyn_blocks.push(Block256::empty());
        }
        self.dyn_blocks.last_mut().unwrap().push(pat);
        if self.hot_is_complete {
            if self.shared.is_empty() && self.dyn_blocks.len() == 1 {
                self.hot.push(pat);
                self.b0_ckpt_ops = 0;
            } else {
                self.hot_is_complete = false;
                self.order = (0..(self.shared.len() + self.dyn_blocks.len())).collect();
                if promote_front {
                    self.promote_pat(n, pat);
                }
            }
        } else {
            if need_new {
                self.order.push(self.shared.len() + self.dyn_blocks.len() - 1);
            }
            if promote_front {
                self.promote_pat(n, pat);
            }
        }
    }

    #[inline]
    fn bump(&mut self, n: usize, order_pos: usize, lane: usize) {
        let pat = self.get_block(self.order[order_pos]).extract_lane(n, lane);
        self.promote_pat(n, pat);
        if order_pos > 0 {
            self.order.swap(order_pos, order_pos - order_pos.div_ceil(4));
        }
    }

    #[inline]
    fn sync_ckpts(&mut self, n: usize, sym: bool, ops: &[Op], from_op: usize, d0: &mut [Vec256; 64]) {
        if self.hot.count == 0 {
            self.b0_ckpt_ops = 0;
            return;
        }
        let num_ckpts = (ops.len() / CKPT_STRIDE) + 1;
        let start_c = if self.b0_ckpt_ops == 0 {
            0
        } else {
            (from_op / CKPT_STRIDE).min(self.b0_ckpt_ops / CKPT_STRIDE)
        };
        self.b0_ckpts.resize(num_ckpts * n, Vec256::zero());
        if start_c == 0 {
            d0[..n].copy_from_slice(&self.hot.wires[..n]);
            self.b0_ckpts[..n].copy_from_slice(&d0[..n]);
        } else {
            d0[..n].copy_from_slice(&self.b0_ckpts[(start_c * n)..((start_c + 1) * n)]);
        }
        for c in start_c..(num_ckpts - 1) {
            apply_ops_256(d0, &ops[(c * CKPT_STRIDE)..((c + 1) * CKPT_STRIDE)], sym);
            self.b0_ckpts[((c + 1) * n)..((c + 2) * n)].copy_from_slice(&d0[..n]);
        }
        self.b0_ckpt_ops = ops.len().max(1);
    }

    #[allow(clippy::too_many_arguments)]
    #[inline]
    fn is_valid_from(
        &mut self,
        n: usize,
        param: usize,
        sym: bool,
        ops: &[Op],
        first_mut: usize,
        d0: &mut [Vec256; 64],
        d1: &mut [Vec256; 64],
    ) -> bool {
        if self.is_empty() {
            return true;
        }
        let start_op = if self.b0_ckpt_ops > 0 {
            let c = (first_mut / CKPT_STRIDE).min((self.b0_ckpts.len() / n).saturating_sub(1));
            d0[..n].copy_from_slice(&self.b0_ckpts[(c * n)..((c + 1) * n)]);
            c * CKPT_STRIDE
        } else {
            d0[..n].copy_from_slice(&self.hot.wires[..n]);
            0
        };
        apply_ops_256(d0, &ops[start_op..], sym);
        if !check_bad_256(d0, n, param, self.kind, self.hot.valid_mask).is_zero() {
            return false;
        }
        if self.hot_is_complete {
            return true;
        }
        let (nb, kind) = (self.order.len(), self.kind);
        let mut oi = 0usize;
        while oi + 1 < nb {
            let (ba, bb) = (self.get_block(self.order[oi]), self.get_block(self.order[oi + 1]));
            d0[..n].copy_from_slice(&ba.wires[..n]);
            d1[..n].copy_from_slice(&bb.wires[..n]);
            let (va, vb) = (ba.valid_mask, bb.valid_mask);
            apply_ops_256_pair(d0, d1, ops, sym);
            if let Some(lane) = check_bad_256(d0, n, param, kind, va).first_set_lane() {
                self.bump(n, oi, lane);
                return false;
            }
            if let Some(lane) = check_bad_256(d1, n, param, kind, vb).first_set_lane() {
                self.bump(n, oi + 1, lane);
                return false;
            }
            oi += 2;
        }
        if oi < nb {
            let blk = self.get_block(self.order[oi]);
            d0[..n].copy_from_slice(&blk.wires[..n]);
            let vm = blk.valid_mask;
            apply_ops_256(d0, ops, sym);
            if let Some(lane) = check_bad_256(d0, n, param, kind, vm).first_set_lane() {
                self.bump(n, oi, lane);
                return false;
            }
        }
        true
    }

    fn first_failing_output(&self, n: usize, param: usize, sym: bool, ops: &[Op]) -> Option<u64> {
        if self.is_empty() {
            return None;
        }
        let mut d = [Vec256::zero(); 64];
        let check_blk = |blk: &Block256, d: &mut [Vec256; 64]| -> Option<u64> {
            d[..n].copy_from_slice(&blk.wires[..n]);
            apply_ops_256(d, ops, sym);
            let lane = check_bad_256(d, n, param, self.kind, blk.valid_mask).first_set_lane()?;
            let mut pat = 0u64;
            for (k, dk) in d[..n].iter().enumerate() {
                if dk.get_lane(lane) != 0 {
                    pat |= 1u64 << k;
                }
            }
            Some(pat)
        };
        if self.hot_is_complete {
            return check_blk(&self.hot, &mut d);
        }
        self.shared.iter().chain(&self.dyn_blocks).find_map(|blk| check_blk(blk, &mut d))
    }
}

/// Unified 256-lane AVX2 oracle shared by `surf64` (static shared primary+secondary pools)
/// and `cegis_surf` (dynamic single-kind CEGIS pool).
pub(crate) struct Oracle256 {
    n: usize,
    sym: bool,
    param: usize,
    primary: KindPool,
    secondary: Option<KindPool>,
    d0: [Vec256; 64],
    d1: [Vec256; 64],
}

impl Oracle256 {
    pub fn from_packed(
        n: usize,
        mode: Mode,
        sym: bool,
        b1: Arc<Vec<Block256>>,
        b2: Arc<Vec<Block256>>,
        seed: u64,
    ) -> Self {
        let mut rng = Rng(seed ^ 0x2545f4914f6cdd1d);
        let (k0, k1, param) = mode_kinds(mode);
        let secondary = (!b2.is_empty()).then(|| KindPool::from_shared(b2, k1, &mut rng));
        Self {
            n,
            sym,
            param,
            primary: KindPool::from_shared(b1, k0, &mut rng),
            secondary,
            d0: [Vec256::zero(); 64],
            d1: [Vec256::zero(); 64],
        }
    }

    pub fn new_dynamic(n: usize, mode: Mode, sym: bool) -> Self {
        let (k0, k1, param) = mode_kinds(mode);
        Self {
            n,
            sym,
            param,
            primary: KindPool::new_dynamic(k0),
            secondary: (k1 != k0).then(|| KindPool::new_dynamic(k1)),
            d0: [Vec256::zero(); 64],
            d1: [Vec256::zero(); 64],
        }
    }

    #[inline]
    pub fn push_pattern(&mut self, pat: u64, is_hi: bool, promote_front: bool) {
        if is_hi {
            if let Some(ref mut sec) = self.secondary {
                sec.push_pattern(self.n, pat, promote_front);
                return;
            }
        }
        self.primary.push_pattern(self.n, pat, promote_front);
    }

    #[inline]
    pub fn sync_ckpts(&mut self, ops: &[Op], from_op: usize) {
        self.primary.sync_ckpts(self.n, self.sym, ops, from_op, &mut self.d0);
        if let Some(ref mut sec) = self.secondary {
            sec.sync_ckpts(self.n, self.sym, ops, from_op, &mut self.d0);
        }
    }

    #[inline]
    pub fn is_valid(&mut self, ops: &[Op]) -> bool {
        self.is_valid_from(ops, 0)
    }

    #[inline]
    pub fn is_valid_from(&mut self, ops: &[Op], first_mut: usize) -> bool {
        if !self.primary.is_valid_from(
            self.n, self.param, self.sym, ops, first_mut, &mut self.d0, &mut self.d1,
        ) {
            return false;
        }
        if let Some(ref mut sec) = self.secondary {
            if !sec.is_valid_from(
                self.n, self.param, self.sym, ops, first_mut, &mut self.d0, &mut self.d1,
            ) {
                return false;
            }
        }
        true
    }

    pub fn first_failing_output(&self, ops: &[Op]) -> Option<u64> {
        self.first_failing_output_kind(ops).map(|(p, _)| p)
    }

    pub fn first_failing_output_kind(&self, ops: &[Op]) -> Option<(u64, u8)> {
        self.primary
            .first_failing_output(self.n, self.param, self.sym, ops)
            .map(|p| (p, self.primary.kind))
            .or_else(|| {
                self.secondary.as_ref().and_then(|s| {
                    s.first_failing_output(self.n, self.param, self.sym, ops)
                        .map(|p| (p, s.kind))
                })
            })
    }

    /// Backward dead-op stripping keeping Block-0 checkpoints for `0..idx` 100% valid.
    pub fn strip_dead_ops(&mut self, ops: &mut Vec<Op>) {
        self.sync_ckpts(ops, 0);
        let mut idx = ops.len();
        while idx > 0 {
            idx -= 1;
            let saved = ops.remove(idx);
            if !self.is_valid_from(ops, idx) {
                ops.insert(idx, saved);
            }
        }
        self.sync_ckpts(ops, 0);
    }
}

pub(crate) fn all_ops_64(n: usize, sym: bool) -> Vec<Op> {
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

pub(crate) struct MutScratch {
    pub op_ly: Vec<u16>,
    pub crit: Vec<usize>,
}

impl MutScratch {
    pub fn with_capacity(cap: usize) -> Self {
        Self { op_ly: Vec::with_capacity(cap), crit: Vec::with_capacity(cap) }
    }
}

#[inline]
pub(crate) fn pick_op(
    prefix_wl: &[u16; 64],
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

pub(crate) struct MutCtx<'a> {
    pub n: usize,
    pub sym: bool,
    pub alphabet: &'a [Op],
    pub prefix_wl: &'a [u16; 64],
    pub allow_conj: bool,
}

/// Atomic `2 -> 1` contraction: deletes 2 (preferentially wire-coupled) ops and inserts 1
/// wire-coupled op = strictly net `-1` CE (or `-1..-3` CEs in `sym` mode).
#[inline]
fn contract_2_to_1(
    ctx: &MutCtx<'_>,
    ops: &mut Vec<Op>,
    depth_bias: bool,
    rng: &mut Rng,
    scratch: &mut MutScratch,
) -> Option<usize> {
    let (n, sym, prefix_wl) = (ctx.n, ctx.sym, ctx.prefix_wl);
    let len = ops.len();
    if len < 2 {
        return None;
    }
    let a0 = pick_op(prefix_wl, ops, depth_bias, 65, rng, scratch);
    let ma = ops[a0].wire_mask_u64();

    let b0 = if rng.usize(100) < 80 {
        let lo = a0.saturating_sub(24);
        let hi = (a0 + 25).min(len);
        let (mut chosen, mut seen) = (None, 0usize);
        for (k, op) in ops[lo..hi].iter().enumerate() {
            let idx = lo + k;
            if idx != a0 && (op.wire_mask_u64() & ma) != 0 {
                seen += 1;
                if seen == 1 || rng.usize(seen) == 0 {
                    chosen = Some(idx);
                }
            }
        }
        chosen.unwrap_or_else(|| {
            let k = rng.usize(len - 1);
            if k >= a0 { k + 1 } else { k }
        })
    } else {
        let mut chosen = None;
        for _ in 0..8 {
            let k = rng.usize(len);
            if k != a0 {
                chosen = Some(k);
                if (ops[k].wire_mask_u64() & ma) != 0 {
                    break;
                }
            }
        }
        chosen?
    };

    let (a, b) = if a0 < b0 { (a0, b0) } else { (b0, a0) };
    let (op_a, op_b) = (ops[a], ops[b]);
    let orig_ces = op_a.nce() + op_b.nce();

    let b_ce = if sym && op_b.b != op_b.a {
        let a_mask = (1u64 << op_a.a.i) | (1u64 << op_a.a.j);
        let ba_mask = (1u64 << op_b.a.i) | (1u64 << op_b.a.j);
        let bb_mask = (1u64 << op_b.b.i) | (1u64 << op_b.b.j);
        if (a_mask & ba_mask) == 0 && (a_mask & bb_mask) != 0 {
            op_b.b
        } else {
            op_b.a
        }
    } else {
        op_b.a
    };

    let mut wires = [0u8; 4];
    let mut nw = 0usize;
    for w in [op_a.a.i, op_a.a.j, b_ce.i, b_ce.j] {
        if !wires[..nw].contains(&w) {
            wires[nw] = w;
            nw += 1;
        }
    }

    let (u, v) = if nw == 3 && rng.usize(100) < 75 {
        let pairs = [(wires[0], wires[1]), (wires[0], wires[2]), (wires[1], wires[2])];
        let third = pairs.iter().find_map(|&(x, y)| {
            let ce = CE::new(x as usize, y as usize);
            (ce != op_a.a && ce != b_ce).then_some((x as usize, y as usize))
        });
        if rng.usize(100) < 75 {
            third.unwrap_or((wires[0] as usize, wires[1] as usize))
        } else {
            let (x, y) = pairs[rng.usize(3)];
            (x as usize, y as usize)
        }
    } else if nw >= 3 && rng.usize(100) < 65 {
        let i1 = rng.usize(nw);
        let mut i2 = rng.usize(nw - 1);
        if i2 >= i1 {
            i2 += 1;
        }
        (wires[i1] as usize, wires[i2] as usize)
    } else {
        let u = wires[rng.usize(nw)] as usize;
        let mut v = rng.usize(n - 1);
        if v >= u {
            v += 1;
        }
        (u, v)
    };

    let new_op = if sym { Op::sym_even(u, v, n) } else { Op::single(u, v) };
    if new_op.nce() >= orig_ces {
        return None;
    }

    ops.remove(b);
    ops.remove(a);
    let rem_len = len - 2;
    let roll = rng.usize(100);
    let ins_pos = if roll < 35 {
        a
    } else if roll < 70 {
        b - 1
    } else if roll < 90 {
        a + rng.usize((b - 1) - a + 1)
    } else {
        rng.usize(rem_len + 1)
    };
    ops.insert(ins_pos, new_op);
    Some(a.min(ins_pos))
}

/// Apply one valid-manifold mutation; returns `Some(first_mut_idx)` if modified, else `None`.
/// Delete and `2 -> 1` contraction probabilities are sampled independently so all neutral moves
/// remain uniformly reachable at every `(del_pct, contract_pct)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn mutate_valid(
    ctx: &MutCtx<'_>,
    ops: &mut Vec<Op>,
    depth_bias: bool,
    del_pct: usize,
    contract_pct: usize,
    rng: &mut Rng,
    scratch: &mut MutScratch,
) -> Option<usize> {
    let (n, sym, alphabet, prefix_wl) = (ctx.n, ctx.sym, ctx.alphabet, ctx.prefix_wl);
    let len = ops.len();
    if len == 0 {
        return None;
    }
    let d_roll = rng.usize(100);
    if d_roll < del_pct {
        let a = rng.usize(len);
        ops.remove(a);
        return Some(a);
    }
    if d_roll < del_pct + contract_pct && len >= 2 {
        return contract_2_to_1(ctx, ops, depth_bias, rng, scratch);
    }
    let mk_op = |i: usize, j: usize| if sym { Op::sym_even(i, j, n) } else { Op::single(i, j) };
    let r = rng.usize(100);
    if r < 24 && len >= 2 {
        let (mut a, mut b) = (pick_op(prefix_wl, ops, depth_bias, 65, rng, scratch), rng.usize(len));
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
        if (ma & mb) == 0 && !((a + 1)..b).any(|k| (ops[k].wire_mask_u64() & (ma | mb)) != 0) {
            return None;
        }
        ops.swap(a, b);
        Some(a)
    } else if r < 46 && len >= 2 {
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
    } else if r < 66 {
        let a = pick_op(prefix_wl, ops, depth_bias, 60, rng, scratch);
        let p = ops[a];
        let nw = rng.usize(n);
        let (ni, nj) = if (rng.next() & 1) == 0 { (nw, p.a.j as usize) } else { (p.a.i as usize, nw) };
        if ni == nj {
            return None;
        }
        let q = mk_op(ni, nj);
        if q == p {
            return None;
        }
        ops[a] = q;
        Some(a)
    } else if r < 80 && len >= 2 {
        let (a, b) = (rng.usize(len), rng.usize(len));
        if a == b {
            return None;
        }
        let (i1, j1) = (ops[a].a.i as usize, ops[a].a.j as usize);
        let (i2, j2) = (ops[b].a.i as usize, ops[b].a.j as usize);
        if i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2 {
            return None;
        }
        let (x, y) = if (rng.next() & 1) == 0 { (i2, j2) } else { (j2, i2) };
        ops[a] = mk_op(i1, x);
        ops[b] = mk_op(j1, y);
        Some(a.min(b))
    } else if ctx.allow_conj && r < 86 && !sym && len >= 4 {
        let (pos, u, v) = (rng.usize(len), rng.usize(n) as u8, rng.usize(n) as u8);
        if u == v {
            return None;
        }
        let mut changed = false;
        for op in &mut ops[pos..] {
            let swap_w = |w: u8| if w == u { v } else if w == v { u } else { w };
            let (na, nb) = (swap_w(op.a.i), swap_w(op.a.j));
            if na != op.a.i || nb != op.a.j {
                *op = Op::single(na as usize, nb as usize);
                changed = true;
            }
        }
        changed.then_some(pos)
    } else if r < 94 {
        let a = rng.usize(len);
        let q = alphabet[rng.usize(alphabet.len())];
        if q == ops[a] {
            return None;
        }
        ops[a] = q;
        Some(a)
    } else if len >= 2 {
        let (a, b) = (pick_op(prefix_wl, ops, depth_bias, 100, rng, scratch), rng.usize(len));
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

/// Thread-safe `(L, D)` Pareto front shared across worker threads, supporting arbitrary depths.
pub(crate) struct ParetoPool {
    atomic: Vec<AtomicUsize>,
    front: Mutex<Vec<(usize, usize, Vec<Op>)>>,
    kind_tag: &'static str,
    label: &'static str,
}

impl ParetoPool {
    pub fn new(kind_tag: &'static str, label: &'static str) -> Self {
        Self {
            atomic: (0..MAX_PARETO_D).map(|_| AtomicUsize::new(usize::MAX)).collect(),
            front: Mutex::new(Vec::new()),
            kind_tag,
            label,
        }
    }

    pub fn seed(&self, l: usize, d: usize, ops: Vec<Op>) {
        self.front.lock().unwrap().push((l, d, ops));
        for slot in self.atomic.iter().skip(d) {
            slot.fetch_min(l, Ordering::Relaxed);
        }
    }

    #[inline(always)]
    pub fn best_l_at(&self, d: usize) -> usize {
        if d < MAX_PARETO_D { self.atomic[d].load(Ordering::Relaxed) } else { usize::MAX }
    }

    #[inline(always)]
    pub fn is_potentially_pareto(&self, l: usize, d: usize) -> bool {
        d >= MAX_PARETO_D || l < self.atomic[d].load(Ordering::Relaxed)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn record(
        &self,
        n: usize,
        prefix: &[CE],
        pdepth: &PrefixDepth,
        ops: &[Op],
        out_dir: &Path,
        tag: &str,
        tid: usize,
        t0: Instant,
    ) {
        let (l, d) = (count_ops_ce(prefix.len(), ops), pdepth.ops_depth(ops));
        if !self.is_potentially_pareto(l, d) {
            return;
        }
        let mut guard = self.front.lock().unwrap();
        if guard.iter().any(|&(pl, pd, _)| pl <= l && pd <= d) {
            return;
        }
        guard.retain(|&(pl, pd, _)| !(l <= pl && d <= pd));
        guard.push((l, d, ops.to_vec()));
        guard.sort_by_key(|&(pl, pd, _)| (pl, pd));
        for slot in self.atomic.iter().skip(d) {
            slot.fetch_min(l, Ordering::Relaxed);
        }
        let fname = format!("{}_{}_N{}_L{}_D{}.json", tag, self.kind_tag, n, l, d);
        save_json(out_dir.join(&fname), n, &flatten_ops(prefix, ops));
        let front: Vec<String> = guard.iter().map(|&(pl, pd, _)| format!("({pl},{pd})")).collect();
        println!(
            "  [@{:6.2}s T{:02}] {} ({:3},{:2}) | front: [{}] -> {}",
            t0.elapsed().as_secs_f64(),
            tid,
            self.label,
            l,
            d,
            front.join(" "),
            fname
        );
    }

    pub fn random_pick(&self, rng: &mut Rng) -> Option<(usize, usize, Vec<Op>)> {
        let guard = self.front.lock().unwrap();
        (!guard.is_empty()).then(|| {
            let pick = &guard[rng.usize(guard.len())];
            (pick.0, pick.1, pick.2.clone())
        })
    }

    pub fn snapshot_summary(&self, prefix: &[CE]) -> (String, Vec<(usize, usize, Vec<CE>)>) {
        let guard = self.front.lock().unwrap();
        let front: Vec<String> = guard.iter().map(|&(l, d, _)| format!("({l},{d})")).collect();
        let out = guard.iter().map(|(l, d, ops)| (*l, *d, flatten_ops(prefix, ops))).collect();
        (front.join(" "), out)
    }
}
