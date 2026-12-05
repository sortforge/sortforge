//! Monomorphized AVX2 256-lane evaluator (`AvxCore<W>` for W in {16, 24, 32}).
//!
//! Zero enum dispatch on the hot path, register-direct lane extraction (no store-forwarding
//! stall), L1-hot 4-slot sparse checkpoints for both Hunt and Repair-SA, instant fail-budget
//! abort, and Guided Local Search (GLS) per-lane witness weights.

use crate::network::{Mode, Op};
use std::arch::x86_64::*;

#[derive(Clone, Copy)]
#[repr(align(32))]
pub struct WireBlock<const W: usize> {
    pub w: [__m256i; W],
}

#[derive(Clone)]
pub struct AvxChunk<const W: usize> {
    pub block: WireBlock<W>,
    pub valid_mask: __m256i,
    pub check_kind: u8,
    pub count: usize,
    pub raw: [u32; 256],
}

impl<const W: usize> AvxChunk<W> {
    pub fn from_states(n: usize, states: &[u32], check_kind: u8) -> Self {
        let count = states.len().min(256);
        let mut lanes = [[0u64; 4]; W];
        let mut raw = [0u32; 256];
        for (k, &x) in states.iter().take(count).enumerate() {
            raw[k] = x;
            let (word, bit) = (k >> 6, 1u64 << (k & 63));
            let mut m = x;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                if b < n && b < W { lanes[b][word] |= bit; }
            }
        }
        let mut vm = [0u64; 4];
        for k in 0..count { vm[k >> 6] |= 1u64 << (k & 63); }
        unsafe {
            let mut w = [_mm256_setzero_si256(); W];
            for b in 0..n.min(W) {
                w[b] = _mm256_loadu_si256(lanes[b].as_ptr() as *const __m256i);
            }
            Self {
                block: WireBlock { w },
                valid_mask: _mm256_loadu_si256(vm.as_ptr() as *const __m256i),
                check_kind,
                count,
                raw,
            }
        }
    }

    #[inline]
    pub fn set_lane(&mut self, n: usize, lane: usize, x: u32) {
        self.raw[lane] = x;
        if lane >= self.count {
            self.count = lane + 1;
            let mut vm = [0u64; 4];
            for k in 0..self.count { vm[k >> 6] |= 1u64 << (k & 63); }
            unsafe { self.valid_mask = _mm256_loadu_si256(vm.as_ptr() as *const __m256i); }
        }
        let (word, bit) = (lane >> 6, 1u64 << (lane & 63));
        unsafe {
            for b in 0..n.min(W) {
                let ptr = (&mut self.block.w[b] as *mut __m256i) as *mut u64;
                let cur = *ptr.add(word);
                *ptr.add(word) = if ((x >> b) & 1) != 0 { cur | bit } else { cur & !bit };
            }
        }
    }
}

/// Register-direct 256-bit -> [u64; 4] extraction (avoids x86 store-to-load forwarding stall).
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn unpack_u64x4(v: __m256i) -> [u64; 4] {
    let lo = _mm256_castsi256_si128(v);
    let hi = _mm256_extracti128_si256::<1>(v);
    [
        _mm_cvtsi128_si64(lo) as u64,
        _mm_extract_epi64::<1>(lo) as u64,
        _mm_cvtsi128_si64(hi) as u64,
        _mm_extract_epi64::<1>(hi) as u64,
    ]
}

#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn popcnt_m256(v: __m256i) -> u32 {
    let [w0, w1, w2, w3] = unpack_u64x4(v);
    w0.count_ones() + w1.count_ones() + w2.count_ones() + w3.count_ones()
}

#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn first_bad_lane(bad: __m256i) -> usize {
    for (wi, w) in unpack_u64x4(bad).into_iter().enumerate() {
        if w != 0 { return (wi << 6) + w.trailing_zeros() as usize; }
    }
    0
}

#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn run_ops<const W: usize>(w: &mut [__m256i; W], ops: &[Op]) {
    for &op in ops {
        let (i0, j0) = (op.a.i as usize, op.a.j as usize);
        let (a0, b0) = (*w.get_unchecked(i0), *w.get_unchecked(j0));
        *w.get_unchecked_mut(i0) = _mm256_and_si256(a0, b0);
        *w.get_unchecked_mut(j0) = _mm256_or_si256(a0, b0);

        let (i1, j1) = (op.b.i as usize, op.b.j as usize);
        let (a1, b1) = (*w.get_unchecked(i1), *w.get_unchecked(j1));
        *w.get_unchecked_mut(i1) = _mm256_and_si256(a1, b1);
        *w.get_unchecked_mut(j1) = _mm256_or_si256(a1, b1);
    }
}

#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn check_bad<const W: usize>(w: &[__m256i; W], n: usize, kind: u8, vm: __m256i) -> __m256i {
    let bad = match kind {
        0 => {
            let mut acc = _mm256_setzero_si256();
            for b in 0..(n - 1) {
                acc = _mm256_or_si256(acc, _mm256_andnot_si256(*w.get_unchecked(b + 1), *w.get_unchecked(b)));
            }
            acc
        }
        1 => {
            let m = n >> 1;
            if (n & 1) == 1 { *w.get_unchecked(m) } else { _mm256_or_si256(*w.get_unchecked(m - 1), *w.get_unchecked(m)) }
        }
        _ => {
            let (m, ones) = (n >> 1, _mm256_set1_epi64x(-1));
            let ok = if (n & 1) == 1 { *w.get_unchecked(m) } else { _mm256_and_si256(*w.get_unchecked(m - 1), *w.get_unchecked(m)) };
            _mm256_andnot_si256(ok, ones)
        }
    };
    _mm256_and_si256(bad, vm)
}

#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn sum_gls_weights(bad: __m256i, weights: &[u16; 256]) -> u64 {
    let mut sum = 0u64;
    for (wi, mut m) in unpack_u64x4(bad).into_iter().enumerate() {
        let base = wi << 6;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            sum += *weights.get_unchecked(base + b) as u64;
        }
    }
    sum
}

/// Branchless fast-pass + instant fail-budget abort Soft-Error & GLS scorer.
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
#[inline(always)]
unsafe fn error_stats_gls<const W: usize>(
    w: &[__m256i; W],
    n: usize,
    kind: u8,
    vm: __m256i,
    weights: &[u16; 256],
    gls_active: bool,
    rem_budget: u32,
) -> (u32, u64, u32) {
    let bad = check_bad(w, n, kind, vm);
    if _mm256_testz_si256(bad, bad) != 0 {
        return (0, 0, 0);
    }
    let cnt = popcnt_m256(bad);
    if cnt > rem_budget {
        return (cnt, (cnt as u64) * 100, 0);
    }
    let wsum = if gls_active { sum_gls_weights(bad, weights) } else { (cnt as u64) * 100 };
    match kind {
        0 => {
            let (mut inv_sum, mut wm) = (0u64, 0u32);
            for b in 0..(n - 1) {
                let inv = _mm256_and_si256(_mm256_andnot_si256(*w.get_unchecked(b + 1), *w.get_unchecked(b)), bad);
                if _mm256_testz_si256(inv, inv) == 0 {
                    inv_sum += popcnt_m256(inv) as u64;
                    wm |= (1u32 << b) | (1u32 << (b + 1));
                }
            }
            (cnt, wsum + inv_sum, wm)
        }
        1 => {
            let m = n >> 1;
            let mut extra = cnt as u64;
            let mut wm = if (n & 1) == 1 { 1u32 << m } else { (1u32 << (m - 1)) | (1u32 << m) };
            for b in 0..=m {
                let wb = _mm256_and_si256(*w.get_unchecked(b), bad);
                if _mm256_testz_si256(wb, wb) == 0 {
                    extra += popcnt_m256(wb) as u64;
                    wm |= 1u32 << b;
                }
            }
            (cnt, wsum + extra, wm)
        }
        _ => {
            let m = n >> 1;
            let wm = if (n & 1) == 1 { 1u32 << m } else { (1u32 << (m - 1)) | (1u32 << m) };
            (cnt, wsum + cnt as u64, wm)
        }
    }
}

/// 4-slot L1-resident sparse checkpoint ring for 256 hot states (used by both Hunt and Repair-SA).
struct SparseCkpt<const W: usize> {
    pos: [usize; 4],
    ckpt: [WireBlock<W>; 4],
    valid: bool,
}

impl<const W: usize> SparseCkpt<W> {
    fn new(init: WireBlock<W>) -> Self {
        Self { pos: [0; 4], ckpt: [init; 4], valid: false }
    }

    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    #[inline]
    unsafe fn sync(&mut self, base: WireBlock<W>, ops: &[Op], dirty: usize) {
        let m = ops.len();
        let new_pos = [0, m / 4, m / 2, (3 * m) / 4];
        let mut s0 = 0usize;
        if self.valid && self.pos == new_pos && dirty > 0 {
            for s in (0..4).rev() {
                if self.pos[s] <= dirty { s0 = s; break; }
            }
        } else {
            self.pos = new_pos;
            self.ckpt[0] = base;
        }
        let mut cur = self.ckpt[s0];
        let mut idx = self.pos[s0];
        for s in (s0 + 1)..4 {
            let tgt = self.pos[s];
            if tgt > idx {
                run_ops(&mut cur.w, ops.get_unchecked(idx..tgt));
                idx = tgt;
            }
            self.ckpt[s] = cur;
        }
        self.valid = true;
    }

    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    #[inline(always)]
    unsafe fn eval_from(&self, fallback: WireBlock<W>, ops: &[Op], dirty: usize) -> [__m256i; W] {
        if !self.valid {
            let mut w = fallback.w;
            run_ops(&mut w, ops);
            return w;
        }
        let slot = if dirty >= self.pos[3] && self.pos[3] <= ops.len() { 3 }
            else if dirty >= self.pos[2] && self.pos[2] <= ops.len() { 2 }
            else if dirty >= self.pos[1] && self.pos[1] <= ops.len() { 1 }
            else { 0 };
        let mut w = self.ckpt[slot].w;
        run_ops(&mut w, ops.get_unchecked(self.pos[slot]..));
        w
    }
}

struct HotBuffer<const W: usize> {
    chunk: AvxChunk<W>,
    ckpt: SparseCkpt<W>,
    ring: usize,
    enabled: bool,
}

impl<const W: usize> HotBuffer<W> {
    fn new(n: usize, states: &[u32], kind: u8) -> Self {
        let seed: Vec<u32> = if states.len() <= 256 {
            states.to_vec()
        } else {
            let step = states.len() / 256;
            (0..256).map(|k| states[k * step]).collect()
        };
        let chunk = AvxChunk::from_states(n, &seed, kind);
        let ckpt = SparseCkpt::new(chunk.block);
        Self { enabled: !seed.is_empty(), chunk, ckpt, ring: 0 }
    }

    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    #[inline(always)]
    unsafe fn passes(&self, n: usize, ops: &[Op], dirty: usize) -> bool {
        if !self.enabled { return true; }
        let w = self.ckpt.eval_from(self.chunk.block, ops, dirty);
        let bad = check_bad(&w, n, self.chunk.check_kind, self.chunk.valid_mask);
        _mm256_testz_si256(bad, bad) != 0
    }

    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    #[inline]
    unsafe fn record_killer(&mut self, n: usize, x: u32, incumbent: &[Op]) {
        if !self.enabled { return; }
        for off in 1..=8 {
            let idx = self.ring.wrapping_sub(off) & 255;
            if idx < self.chunk.count && self.chunk.raw[idx] == x { return; }
        }
        self.chunk.set_lane(n, self.ring & 255, x);
        self.ring = (self.ring + 1) & 255;
        self.ckpt.sync(self.chunk.block, incumbent, 0);
    }
}

pub struct AvxCore<const W: usize> {
    n: usize,
    chunks: Vec<AvxChunk<W>>,
    mid_pos: usize,
    mid_ckpts: Vec<WireBlock<W>>,
    mid_valid: bool,
    hot0: HotBuffer<W>,
    hot1: HotBuffer<W>,
    repair_c0: SparseCkpt<W>,
    gls_weights: Vec<[u16; 256]>,
    gls_active: bool,
}

impl<const W: usize> AvxCore<W> {
    pub fn new(n: usize, mode: Mode, s1: &[u32], s2: &[u32]) -> Self {
        let kind0 = match mode { Mode::Sort => 0, Mode::Median => 1 };
        let mut chunks: Vec<AvxChunk<W>> = s1.chunks(256).map(|c| AvxChunk::from_states(n, c, kind0)).collect();
        chunks.extend(s2.chunks(256).map(|c| AvxChunk::from_states(n, c, 2)));
        let nch = chunks.len();
        let mid_ckpts = if nch <= 256 { chunks.iter().map(|c| c.block).collect() } else { Vec::new() };
        let c0 = chunks.first().map(|c| c.block).unwrap_or_else(|| unsafe {
            WireBlock { w: [_mm256_setzero_si256(); W] }
        });
        Self {
            n,
            hot0: HotBuffer::new(n, s1, kind0),
            hot1: HotBuffer::new(n, s2, 2),
            repair_c0: SparseCkpt::new(c0),
            gls_weights: vec![[100u16; 256]; nch],
            gls_active: false,
            mid_pos: 0,
            mid_ckpts,
            mid_valid: false,
            chunks,
        }
    }

    #[inline]
    pub fn sync_incumbent(&mut self, ops: &[Op], dirty: usize) {
        unsafe {
            if self.hot0.enabled { self.hot0.ckpt.sync(self.hot0.chunk.block, ops, dirty); }
            if self.hot1.enabled { self.hot1.ckpt.sync(self.hot1.chunk.block, ops, dirty); }
        }
        let nm = ops.len() / 2;
        if dirty < self.mid_pos || nm != self.mid_pos {
            self.mid_valid = false;
            self.mid_pos = nm;
        }
    }

    #[inline]
    pub fn sync_repair(&mut self, ops: &[Op], dirty: usize) {
        if let Some(ch0) = self.chunks.first() {
            unsafe { self.repair_c0.sync(ch0.block, ops, dirty); }
        }
    }

    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    #[inline]
    pub unsafe fn is_valid(&mut self, cand: &[Op], dirty: usize, incumbent: &[Op]) -> bool {
        if !self.hot0.passes(self.n, cand, dirty) || !self.hot1.passes(self.n, cand, dirty) {
            return false;
        }
        if !self.mid_ckpts.is_empty() && dirty >= self.mid_pos && self.mid_pos > 0 && !self.mid_valid {
            let pref = incumbent.get_unchecked(..self.mid_pos.min(incumbent.len()));
            for (ci, ch) in self.chunks.iter().enumerate() {
                let mut wb = ch.block;
                run_ops(&mut wb.w, pref);
                *self.mid_ckpts.get_unchecked_mut(ci) = wb;
            }
            self.mid_valid = true;
        }
        let use_mid = !self.mid_ckpts.is_empty() && self.mid_valid && dirty >= self.mid_pos && self.mid_pos <= cand.len();
        let tail = cand.get_unchecked(if use_mid { self.mid_pos } else { 0 }..);

        for ci in 0..self.chunks.len() {
            let ch = self.chunks.get_unchecked(ci);
            let mut w = if use_mid { self.mid_ckpts.get_unchecked(ci).w } else { ch.block.w };
            run_ops(&mut w, tail);
            let bad = check_bad(&w, self.n, ch.check_kind, ch.valid_mask);
            if _mm256_testz_si256(bad, bad) == 0 {
                let (killer, kind) = (ch.raw[first_bad_lane(bad)], ch.check_kind);
                if ci > 0 {
                    self.chunks.swap(ci, 0);
                    self.gls_weights.swap(ci, 0);
                    if !self.mid_ckpts.is_empty() { self.mid_ckpts.swap(ci, 0); }
                    self.repair_c0.valid = false;
                }
                if kind == 2 { self.hot1.record_killer(self.n, killer, incumbent); }
                else { self.hot0.record_killer(self.n, killer, incumbent); }
                return false;
            }
        }
        true
    }

    pub fn is_valid_full(&self, cand: &[Op]) -> bool {
        self.first_counterexample(cand).is_none()
    }

    pub fn first_counterexample(&self, cand: &[Op]) -> Option<(u32, u8)> {
        unsafe {
            for ch in &self.chunks {
                let mut w = ch.block.w;
                run_ops(&mut w, cand);
                let bad = check_bad(&w, self.n, ch.check_kind, ch.valid_mask);
                if _mm256_testz_si256(bad, bad) == 0 {
                    return Some((ch.raw[first_bad_lane(bad)], ch.check_kind));
                }
            }
            None
        }
    }

    pub fn extract_failing_states(&self, cand: &[Op], max_out: usize) -> Vec<(u32, u8)> {
        let mut out = Vec::new();
        unsafe {
            for ch in &self.chunks {
                let mut w = ch.block.w;
                run_ops(&mut w, cand);
                let bad = check_bad(&w, self.n, ch.check_kind, ch.valid_mask);
                if _mm256_testz_si256(bad, bad) == 0 {
                    for (wi, mut m) in unpack_u64x4(bad).into_iter().enumerate() {
                        let base = wi << 6;
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            out.push((ch.raw[base + b], ch.check_kind));
                            if out.len() >= max_out { return out; }
                        }
                    }
                }
            }
        }
        out
    }

    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    #[inline]
    pub unsafe fn soft_error_from(
        &mut self,
        cand: &[Op],
        dirty: usize,
        max_e: u64,
        max_f: u32,
    ) -> (u32, u64, u32) {
        let nch = self.chunks.len();
        if nch == 0 { return (0, 0, 0); }
        let (mut tot_f, mut tot_e, mut wm) = (0u32, 0u64, 0u32);

        for ci in 0..nch {
            let ch = self.chunks.get_unchecked(ci);
            let w = if ci == 0 {
                self.repair_c0.eval_from(ch.block, cand, dirty)
            } else {
                let mut wb = ch.block.w;
                run_ops(&mut wb, cand);
                wb
            };
            let rem = max_f.saturating_sub(tot_f);
            let (f, e, m) = error_stats_gls(&w, self.n, ch.check_kind, ch.valid_mask, self.gls_weights.get_unchecked(ci), self.gls_active, rem);
            if f > 0 {
                tot_f += f;
                tot_e += e;
                wm |= m;
                if tot_f > max_f || tot_e > max_e {
                    if ci > 0 {
                        let dst = ci >> 1;
                        self.chunks.swap(ci, dst);
                        self.gls_weights.swap(ci, dst);
                        if dst == 0 { self.repair_c0.valid = false; }
                        if !self.mid_ckpts.is_empty() { self.mid_ckpts.swap(ci, dst); }
                    }
                    return (tot_f, tot_e, wm);
                }
            }
        }
        (tot_f, tot_e, wm)
    }

    pub fn soft_error(&mut self, cand: &[Op], max_f: u32) -> (u32, u64, u32) {
        unsafe { self.soft_error_from(cand, 0, u64::MAX, max_f) }
    }

    pub fn gls_bump(&mut self, cur: &[Op], delta: u16) -> (u32, u64, u32) {
        unsafe {
            self.gls_active = true;
            let mut max_w = 100u16;
            for ci in 0..self.chunks.len() {
                let ch = self.chunks.get_unchecked(ci);
                let mut w = ch.block.w;
                run_ops(&mut w, cur);
                let bad = check_bad(&w, self.n, ch.check_kind, ch.valid_mask);
                if _mm256_testz_si256(bad, bad) == 0 {
                    let gw = self.gls_weights.get_unchecked_mut(ci);
                    for (wi, mut m) in unpack_u64x4(bad).into_iter().enumerate() {
                        let base = wi << 6;
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            let nw = gw[base + b].saturating_add(delta).min(2400);
                            gw[base + b] = nw;
                            max_w = max_w.max(nw);
                        }
                    }
                }
            }
            if max_w >= 1800 {
                for gw in &mut self.gls_weights {
                    for v in gw.iter_mut() { *v = (*v >> 1).max(100); }
                }
            }
            self.soft_error_from(cur, 0, u64::MAX, u32::MAX)
        }
    }

    pub fn reset_gls(&mut self) {
        self.gls_active = false;
        for gw in &mut self.gls_weights { gw.fill(100); }
    }
}
