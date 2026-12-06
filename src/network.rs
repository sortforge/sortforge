//! Core comparator network primitives (`N <= 64`), exact depth / critical-path analysis,
//! JSON I/O, and shared GPU binary state export (`0x53464732`).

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
        if a < b {
            Self {
                i: a as u8,
                j: b as u8,
            }
        } else {
            Self {
                i: b as u8,
                j: a as u8,
            }
        }
    }

    /// Branchless compare-and-swap on a single `u64` bitvector (`N <= 64`).
    #[cfg(feature = "sat")]
    #[inline(always)]
    pub const fn apply_u64(self, x: u64) -> u64 {
        let swap = ((x >> self.i) & 1) & !((x >> self.j) & 1);
        x ^ (swap << self.i) ^ (swap << self.j)
    }
}

/// 4-byte aligned atomic op: single CE (`a == b`) or antipodal-symmetric pair (`a != b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(C, align(4))]
pub struct Op {
    pub a: CE,
    pub b: CE,
}

impl Op {
    #[inline(always)]
    pub const fn nce(self) -> usize {
        if self.a.i == self.b.i && self.a.j == self.b.j {
            1
        } else {
            2
        }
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
    pub const fn wire_mask_u64(self) -> u64 {
        (1u64 << self.a.i) | (1u64 << self.a.j) | (1u64 << self.b.i) | (1u64 << self.b.j)
    }

    #[inline(always)]
    pub const fn to_u32(self) -> u32 {
        (self.a.i as u32)
            | ((self.a.j as u32) << 8)
            | ((self.b.i as u32) << 16)
            | ((self.b.j as u32) << 24)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Sort,
    Median,
    /// Unordered Top-K: places the `k` largest inputs in wires `(n - k)..n`.
    TopK(usize),
    /// Trimmed selection: isolates bottom `t` in `0..t` and top `t` in `(n - t)..n`
    /// (middle `n - 2t` values sit unordered in `t..(n - t)`).
    Trimmed(usize),
}

#[derive(Clone, Debug)]
pub struct Network {
    pub n: usize,
    pub nw: Vec<CE>,
}

#[cfg(feature = "sat")]
#[inline(always)]
pub fn eval_ces_u64(mut x: u64, nw: &[CE]) -> u64 {
    for &ce in nw {
        x = ce.apply_u64(x);
    }
    x
}

/// Mirror-complement of `x` on `n` wires: bit `i` becomes `1 - bit(n - 1 - i)`.
#[inline(always)]
pub const fn rev_comp_u64(n: usize, x: u64) -> u64 {
    let mut y = 0u64;
    let mut b = 0;
    while b < n {
        if ((x >> b) & 1) == 0 {
            y |= 1u64 << (n - 1 - b);
        }
        b += 1;
    }
    y
}

#[inline(always)]
pub const fn sorted_target_u64(n: usize, wt: usize) -> u64 {
    if wt == 0 {
        0
    } else if wt >= n {
        full_wire_mask_u64(n)
    } else {
        let ones = if wt >= 64 { !0u64 } else { (1u64 << wt) - 1 };
        ones << (n - wt)
    }
}

#[inline(always)]
pub const fn full_wire_mask_u64(n: usize) -> u64 {
    if n >= 64 {
        !0u64
    } else {
        (1u64 << n) - 1
    }
}

/// Precomputed wire depths after a fixed prefix so inner-loop depth checks never re-walk it.
#[derive(Clone, Copy)]
pub struct PrefixDepth {
    pub wl: [u8; 64],
    pub base_d: u8,
}

impl PrefixDepth {
    pub fn from_prefix(prefix: &[CE]) -> Self {
        let mut wl = [0u8; 64];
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
    let mut latest = [max_d; 64];
    let mut crit = Vec::new();
    for (idx, &op) in ops.iter().enumerate().rev() {
        let mut is_crit = false;
        let mut touch = |ce: CE| {
            let req = latest[ce.i as usize].min(latest[ce.j as usize]);
            if op_ly[idx] >= req {
                is_crit = true;
            }
            let prev = req.saturating_sub(1);
            latest[ce.i as usize] = prev;
            latest[ce.j as usize] = prev;
        };
        if op.a != op.b {
            touch(op.b);
        }
        touch(op.a);
        if is_crit {
            crit.push(idx);
        }
    }
    crit
}

pub fn split_layers(nw: &[CE]) -> Vec<Vec<CE>> {
    let mut layers: Vec<Vec<CE>> = Vec::new();
    let mut wl = [0usize; 64];
    for &ce in nw {
        let ly = wl[ce.i as usize].max(wl[ce.j as usize]);
        if layers.len() <= ly {
            layers.resize_with(ly + 1, Vec::new);
        }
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
        if op.a != op.b {
            out.push(op.b);
        }
    }
    out
}

#[inline(always)]
pub fn count_ops_ce(prefix_len: usize, ops: &[Op]) -> usize {
    ops.iter().fold(prefix_len, |acc, &op| acc + op.nce())
}

pub fn nw_to_ops(n: usize, nw: &[CE], sym: bool) -> Vec<Op> {
    if !sym {
        return nw
            .iter()
            .map(|&c| Op::single(c.i as usize, c.j as usize))
            .collect();
    }
    let mut ops = Vec::new();
    for ly in split_layers(nw) {
        let mut used = vec![false; ly.len()];
        for a in 0..ly.len() {
            if used[a] {
                continue;
            }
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
        .map(|r| {
            r.trim_start()
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
        })
        .and_then(|d| d.parse().ok())
        .expect("missing N in JSON");
    let nw_pos = s.find("\"nw\"").expect("missing nw in JSON");
    let arr = nw_pos + s[nw_pos..].find('[').unwrap();
    let (mut nw, mut depth, mut nums, mut cur) = (Vec::new(), 0usize, Vec::new(), String::new());
    for ch in s[arr..].chars() {
        match ch {
            '[' => depth += 1,
            ']' => {
                if !cur.is_empty() {
                    nums.push(cur.parse().unwrap());
                    cur.clear();
                }
                if depth == 2 && nums.len() == 2 {
                    nw.push(CE::new(nums[0], nums[1]));
                    nums.clear();
                }
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            '0'..='9' => cur.push(ch),
            _ if !cur.is_empty() => {
                nums.push(cur.parse().unwrap());
                cur.clear();
            }
            _ => {}
        }
    }
    Network { n, nw }
}

pub fn save_json<P: AsRef<Path>>(path: P, n: usize, nw: &[CE]) {
    let mut layers = split_layers(nw);
    for layer in &mut layers {
        layer.sort_unstable_by_key(|c| (c.i, c.j));
    }
    let symmetric = layers.iter().all(|layer| {
        layer.iter().all(|c| {
            let mirror = CE::new(n - 1 - c.j as usize, n - 1 - c.i as usize);
            layer.contains(&mirror)
        })
    });
    let mut out = format!(
        "{{\n  \"N\": {},\n  \"L\": {},\n  \"D\": {},\n  \"symmetric\": {},\n  \"nw\": [\n",
        n,
        nw.len(),
        layers.len(),
        symmetric
    );
    for (idx, layer) in layers.iter().enumerate() {
        let row: Vec<String> = layer.iter().map(|c| format!("[{},{}]", c.i, c.j)).collect();
        let comma = if idx + 1 < layers.len() { "," } else { "" };
        out.push_str(&format!("    {}{}\n", row.join(", "), comma));
    }
    out.push_str("  ]\n}\n");
    fs::write(path, out).expect("failed to write network JSON");
}

/// Write binary witness + prefix + seed bundle (`0x53464732`) consumed by `cuda/sortforge_surf64.cu`.
pub fn write_gpu_bin<P: AsRef<Path>>(
    path: P,
    n: usize,
    mode: Mode,
    sym: bool,
    prefix: &[CE],
    seed_ops: &[Op],
    states: (&[u64], &[u64]),
) -> usize {
    let (s1, s2) = states;
    let mut buf =
        Vec::with_capacity(32 + 4 * (prefix.len() + seed_ops.len()) + 8 * (s1.len() + s2.len()));
    let push_u32 = |b: &mut Vec<u8>, v: u32| b.extend_from_slice(&v.to_le_bytes());
    push_u32(&mut buf, 0x53464732);
    push_u32(&mut buf, n as u32);
    push_u32(&mut buf, if mode == Mode::Sort { 0 } else { 1 });
    push_u32(&mut buf, if sym { 1 } else { 0 });
    push_u32(&mut buf, prefix.len() as u32);
    push_u32(&mut buf, seed_ops.len() as u32);
    push_u32(&mut buf, s1.len() as u32);
    push_u32(&mut buf, s2.len() as u32);
    for &ce in prefix {
        push_u32(&mut buf, (ce.i as u32) | ((ce.j as u32) << 8));
    }
    for &op in seed_ops {
        push_u32(&mut buf, op.to_u32());
    }
    for &x in s1 {
        buf.extend_from_slice(&x.to_le_bytes());
    }
    for &x in s2 {
        buf.extend_from_slice(&x.to_le_bytes());
    }
    fs::write(path, &buf).expect("failed to write GPU state binary");
    buf.len()
}
