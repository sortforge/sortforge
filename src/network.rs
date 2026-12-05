use std::fs;
use std::path::Path;

/// SplitMix64 PRNG with Lemire multiply-high range reduction (single MULQ, zero DIVQ).
#[derive(Clone, Copy)]
pub struct Rng(pub u64);

impl Rng {
    #[inline(always)]
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    #[inline(always)]
    pub fn usize(&mut self, bound: usize) -> usize {
        ((self.next() as u128 * bound as u128) >> 64) as usize
    }

    #[inline(always)]
    pub fn f64(&mut self) -> f64 {
        (self.next() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct CE {
    pub i: u8,
    pub j: u8,
}

impl CE {
    #[inline(always)]
    pub const fn new(a: usize, b: usize) -> Self {
        if a < b { Self { i: a as u8, j: b as u8 } } else { Self { i: b as u8, j: a as u8 } }
    }

    /// Branchless compare-and-swap on a single u32 bitvector.
    #[inline(always)]
    pub const fn apply_u32(self, x: u32) -> u32 {
        let swap = ((x >> self.i) & 1) & !((x >> self.j) & 1);
        x ^ (swap << self.i) ^ (swap << self.j)
    }
}

/// 4-byte aligned atomic op: single CE (`a == b`, idempotent for branchless AVX2)
/// or antipodal-symmetric disjoint pair (`a != b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(C, align(4))]
pub struct Op {
    pub a: CE,
    pub b: CE,
}

impl Op {
    #[inline(always)]
    pub const fn nce(self) -> usize {
        if self.a.i == self.b.i && self.a.j == self.b.j { 1 } else { 2 }
    }

    #[inline(always)]
    pub const fn single(i: usize, j: usize) -> Self {
        let ce = CE::new(i, j);
        Self { a: ce, b: ce }
    }

    #[inline(always)]
    pub const fn sym_even(i: usize, j: usize, n: usize) -> Self {
        let ce = CE::new(i, j);
        let mce = CE::new(n - 1 - ce.j as usize, n - 1 - ce.i as usize);
        if mce.i == ce.i && mce.j == ce.j {
            Self { a: ce, b: ce }
        } else if mce.i < ce.i || (mce.i == ce.i && mce.j < ce.j) {
            Self { a: mce, b: ce }
        } else {
            Self { a: ce, b: mce }
        }
    }

    #[inline(always)]
    pub const fn wire_mask(self) -> u32 {
        (1u32 << self.a.i) | (1u32 << self.a.j) | (1u32 << self.b.i) | (1u32 << self.b.j)
    }

    #[inline(always)]
    pub const fn to_u32(self) -> u32 {
        (self.a.i as u32) | ((self.a.j as u32) << 8) | ((self.b.i as u32) << 16) | ((self.b.j as u32) << 24)
    }

    #[inline(always)]
    pub const fn apply_u32(self, x: u32) -> u32 {
        let y = self.a.apply_u32(x);
        if self.nce() == 2 { self.b.apply_u32(y) } else { y }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Sort,
    Median,
}

#[derive(Clone, Debug)]
pub struct Network {
    pub n: usize,
    pub nw: Vec<CE>,
}

#[inline(always)]
pub const fn sorted_target(n: usize, wt: usize) -> u32 {
    if wt == 0 {
        0
    } else if wt >= n {
        if n == 32 { !0u32 } else { (1u32 << n) - 1 }
    } else {
        (((1u64 << wt) - 1) << (n - wt)) as u32
    }
}

#[inline(always)]
pub const fn full_wire_mask(n: usize) -> u32 {
    if n >= 32 { !0u32 } else { (1u32 << n) - 1 }
}

/// Precomputed wire depths after a fixed prefix so inner-loop depth checks never re-walk it.
#[derive(Clone, Copy)]
pub struct PrefixDepth {
    wl: [u8; 32],
    base_d: u8,
}

impl PrefixDepth {
    pub fn from_prefix(prefix: &[CE]) -> Self {
        let mut wl = [0u8; 32];
        let mut base_d = 0u8;
        for &ce in prefix {
            let ly = wl[ce.i as usize].max(wl[ce.j as usize]) + 1;
            wl[ce.i as usize] = ly;
            wl[ce.j as usize] = ly;
            base_d = base_d.max(ly);
        }
        Self { wl, base_d }
    }

    #[inline(always)]
    pub fn ops_depth(&self, ops: &[Op]) -> usize {
        let mut wl = self.wl;
        let mut d = self.base_d;
        for &op in ops {
            let ly = wl[op.a.i as usize].max(wl[op.a.j as usize]) + 1;
            wl[op.a.i as usize] = ly;
            wl[op.a.j as usize] = ly;
            d = d.max(ly);
            if op.a != op.b {
                let ly2 = wl[op.b.i as usize].max(wl[op.b.j as usize]) + 1;
                wl[op.b.i as usize] = ly2;
                wl[op.b.j as usize] = ly2;
                d = d.max(ly2);
            }
        }
        d as usize
    }
}

pub fn compute_depth(nw: &[CE]) -> usize {
    PrefixDepth::from_prefix(nw).base_d as usize
}

pub fn critical_op_indices(prefix: &[CE], ops: &[Op]) -> Vec<usize> {
    let mut wl = PrefixDepth::from_prefix(prefix).wl;
    let mut op_ly = vec![0u8; ops.len()];
    let mut max_d = 0u8;
    for (idx, &op) in ops.iter().enumerate() {
        let mut ly = wl[op.a.i as usize].max(wl[op.a.j as usize]) + 1;
        wl[op.a.i as usize] = ly;
        wl[op.a.j as usize] = ly;
        if op.a != op.b {
            let ly2 = wl[op.b.i as usize].max(wl[op.b.j as usize]) + 1;
            wl[op.b.i as usize] = ly2;
            wl[op.b.j as usize] = ly2;
            ly = ly.max(ly2);
        }
        op_ly[idx] = ly;
        max_d = max_d.max(ly);
    }
    let mut latest = [max_d; 32];
    let mut crit = Vec::new();
    for (idx, &op) in ops.iter().enumerate().rev() {
        let mut is_crit = false;
        let mut touch = |ce: CE| {
            let req = latest[ce.i as usize].min(latest[ce.j as usize]);
            if op_ly[idx] >= req { is_crit = true; }
            let prev = req.saturating_sub(1);
            latest[ce.i as usize] = prev;
            latest[ce.j as usize] = prev;
        };
        if op.a != op.b { touch(op.b); }
        touch(op.a);
        if is_crit { crit.push(idx); }
    }
    crit
}

pub fn split_layers(nw: &[CE]) -> Vec<Vec<CE>> {
    let mut layers: Vec<Vec<CE>> = Vec::new();
    let mut wl = [0usize; 32];
    for &ce in nw {
        let ly = wl[ce.i as usize].max(wl[ce.j as usize]);
        if layers.len() <= ly { layers.resize_with(ly + 1, Vec::new); }
        layers[ly].push(ce);
        wl[ce.i as usize] = ly + 1;
        wl[ce.j as usize] = ly + 1;
    }
    layers
}

pub fn flatten_ops(prefix: &[CE], ops: &[Op]) -> Vec<CE> {
    let mut out = Vec::with_capacity(prefix.len() + ops.len() * 2);
    out.extend_from_slice(prefix);
    for &op in ops {
        out.push(op.a);
        if op.a != op.b { out.push(op.b); }
    }
    out
}

#[inline(always)]
pub fn count_ops_ce(prefix_len: usize, ops: &[Op]) -> usize {
    ops.iter().fold(prefix_len, |acc, &op| acc + op.nce())
}

pub fn nw_to_ops(n: usize, nw: &[CE], sym: bool) -> Vec<Op> {
    if !sym {
        return nw.iter().map(|&c| Op::single(c.i as usize, c.j as usize)).collect();
    }
    let mut ops = Vec::new();
    for ly in split_layers(nw) {
        let mut used = vec![false; ly.len()];
        for a in 0..ly.len() {
            if used[a] { continue; }
            used[a] = true;
            let ce = ly[a];
            let mce = CE::new(n - 1 - ce.j as usize, n - 1 - ce.i as usize);
            if mce != ce {
                if let Some(b) = ((a + 1)..ly.len()).find(|&b| !used[b] && ly[b] == mce) {
                    used[b] = true;
                }
            }
            ops.push(Op::sym_even(ce.i as usize, ce.j as usize, n));
        }
    }
    ops
}

pub fn load_json<P: AsRef<Path>>(path: P) -> Network {
    let s = fs::read_to_string(path).expect("failed to read network JSON");
    let n = s
        .find("\"N\"")
        .and_then(|p| s[p + 3..].find(':').map(|c| &s[p + 4 + c..]))
        .map(|r| r.trim_start().chars().take_while(|c| c.is_ascii_digit()).collect::<String>())
        .and_then(|d| d.parse().ok())
        .expect("missing N in JSON");
    let arr = s[s.find("\"nw\"").expect("missing nw in JSON")..].find('[').unwrap()
        + s.find("\"nw\"").unwrap();
    let (mut nw, mut depth, mut nums, mut cur) = (Vec::new(), 0usize, Vec::new(), String::new());
    for ch in s[arr..].chars() {
        match ch {
            '[' => depth += 1,
            ']' => {
                if !cur.is_empty() { nums.push(cur.parse().unwrap()); cur.clear(); }
                if depth == 2 && nums.len() == 2 { nw.push(CE::new(nums[0], nums[1])); nums.clear(); }
                depth -= 1;
                if depth == 0 { break; }
            }
            '0'..='9' => cur.push(ch),
            _ if !cur.is_empty() => { nums.push(cur.parse().unwrap()); cur.clear(); }
            _ => {}
        }
    }
    Network { n, nw }
}

pub fn save_json<P: AsRef<Path>>(path: P, n: usize, nw: &[CE]) {
    let body: Vec<String> = nw.iter().map(|c| format!("[{}, {}]", c.i, c.j)).collect();
    let out = format!("{{\"N\": {}, \"L\": {}, \"D\": {}, \"nw\": [{}]}}\n", n, nw.len(), compute_depth(nw), body.join(", "));
    fs::write(path, out).expect("failed to write network JSON");
}

/// Gosper's hack: all N-bit integers with exact Hamming weight `w`.
pub fn gen_weight_slice(n: usize, w: usize) -> Vec<u32> {
    if w == 0 { return vec![0]; }
    if w > n { return vec![]; }
    let (mut out, mut x, lim) = (Vec::new(), (1u64 << w) - 1, 1u64 << n);
    while x < lim {
        out.push(x as u32);
        let c = x & x.wrapping_neg();
        let r = x + c;
        x = (((r ^ x) >> 2) / c) | r;
    }
    out
}

/// Bit-parallel u64 evaluation of `nw` over a batch of <=64 inputs.
#[inline]
pub fn run_u64_batch(n: usize, batch: &[u32], nw: &[CE]) -> [u64; 32] {
    let mut w = [0u64; 32];
    for (k, &x) in batch.iter().enumerate() {
        let bit = 1u64 << k;
        let mut m = x;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            if b < n { w[b] |= bit; }
        }
    }
    for &ce in nw {
        let (a, b) = (w[ce.i as usize], w[ce.j as usize]);
        w[ce.i as usize] = a & b;
        w[ce.j as usize] = a | b;
    }
    w
}

/// Clean-room independent verifier (separate from AVX2 engine).
pub fn verify_independent(n: usize, mode: Mode, nw: &[CE]) -> Result<bool, &'static str> {
    match mode {
        Mode::Sort => {
            if n > 23 { return Err("N > 23: run scripts/verify_sat.py"); }
            let mut batch = [0u32; 64];
            for base in (0..(1u32 << n)).step_by(64) {
                for k in 0..64 { batch[k] = base + k as u32; }
                let w = run_u64_batch(n, &batch, nw);
                if (0..(n - 1)).any(|b| (w[b] & !w[b + 1]) != 0) { return Ok(false); }
            }
            Ok(true)
        }
        Mode::Median => {
            if n > 24 { return Err("N > 24 median: run scripts/verify_sat.py"); }
            let m = n / 2;
            let slices = if n % 2 == 1 { vec![m, m + 1] } else { vec![m - 1, m, m + 1] };
            for wt in slices {
                for ch in gen_weight_slice(n, wt).chunks(64) {
                    let w = run_u64_batch(n, ch, nw);
                    let mask = if ch.len() == 64 { !0u64 } else { (1u64 << ch.len()) - 1 };
                    let bad = if n % 2 == 1 {
                        (wt == m && (w[m] & mask) != 0) || (wt == m + 1 && (w[m] & mask) != mask)
                    } else {
                        (wt == m - 1 && ((w[m - 1] | w[m]) & mask) != 0)
                            || (wt == m + 1 && ((w[m - 1] & w[m]) & mask) != mask)
                            || (wt == m && ((w[m - 1] ^ w[m]) & mask) != mask)
                    };
                    if bad { return Ok(false); }
                }
            }
            Ok(true)
        }
    }
}
