//! Hopper/Blackwell (SM90+) DPX 3-input sorting and merging network synthesizer & verifier.
//!
//! Models 3-input `Sort3(a, b, c)` gates (4 instructions: `VIMNMX3` min/max + 2x `LOP3.LUT 0x96`)
//! combined with 2-input `Sort2(a, b)` gates (2 instructions: `IMNMX` min/max).

use std::fs;
#[cfg(feature = "sat")]
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DpxGate {
    Sort2(usize, usize),
    Sort3(usize, usize, usize),
}

impl DpxGate {
    pub fn wires(self) -> Vec<usize> {
        match self {
            DpxGate::Sort2(a, b) => vec![a, b],
            DpxGate::Sort3(a, b, c) => vec![a, b, c],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DpxTask {
    Sort,
    Merge(usize, usize),
}

impl DpxTask {
    pub fn parse(s: &str) -> Self {
        if s == "sort" {
            return DpxTask::Sort;
        }
        if let Some(rest) = s.strip_prefix("merge:") {
            let parts: Vec<&str> = rest.split('x').collect();
            if parts.len() == 2 {
                let a: usize = parts[0].parse().expect("invalid merge:AxB");
                let b: usize = parts[1].parse().expect("invalid merge:AxB");
                return DpxTask::Merge(a, b);
            }
        }
        panic!("unknown dpx task: {s} (use sort or merge:AxB)");
    }

    pub fn label(self) -> String {
        match self {
            DpxTask::Sort => "sort".to_string(),
            DpxTask::Merge(a, b) => format!("merge:{a}x{b}"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct DpxNetwork {
    pub n: usize,
    pub task: DpxTask,
    pub layers: Vec<Vec<DpxGate>>,
}

impl DpxNetwork {
    pub fn stats(&self) -> (usize, usize, usize, usize) {
        let mut s3 = 0usize;
        let mut s2 = 0usize;
        for layer in &self.layers {
            for &g in layer {
                match g {
                    DpxGate::Sort3(_, _, _) => s3 += 1,
                    DpxGate::Sort2(_, _) => s2 += 1,
                }
            }
        }
        (self.layers.len(), 4 * s3 + 2 * s2, s3, s2)
    }
}

#[inline]
fn eval_dpx_u64(layers: &[Vec<DpxGate>], mut v: u64, descending: bool) -> u64 {
    for layer in layers {
        for &gate in layer {
            match gate {
                DpxGate::Sort2(a, b) => {
                    let ba = (v >> a) & 1;
                    let bb = (v >> b) & 1;
                    let lo = ba & bb;
                    let hi = ba | bb;
                    let (na, nb) = if descending { (hi, lo) } else { (lo, hi) };
                    v = (v & !((1u64 << a) | (1u64 << b))) | (na << a) | (nb << b);
                }
                DpxGate::Sort3(a, b, c) => {
                    let ba = (v >> a) & 1;
                    let bb = (v >> b) & 1;
                    let bc = (v >> c) & 1;
                    let lo = ba & bb & bc;
                    let hi = ba | bb | bc;
                    let mid = (ba & bb) | (ba & bc) | (bb & bc);
                    let (na, nb, nc) = if descending {
                        (hi, mid, lo)
                    } else {
                        (lo, mid, hi)
                    };
                    v = (v & !((1u64 << a) | (1u64 << b) | (1u64 << c)))
                        | (na << a)
                        | (nb << b)
                        | (nc << c);
                }
            }
        }
    }
    v
}

#[inline]
fn sorted_bits_u64(n: usize, ones: u32, descending: bool) -> u64 {
    if ones == 0 {
        return 0;
    }
    let block = (1u64 << ones) - 1;
    if descending {
        block
    } else {
        block << (n - ones as usize)
    }
}

/// Exhaustively verifies a 3-input + 2-input DPX network across all 0-1 inputs
/// (both ascending and descending), checking wire disjointness per layer.
pub fn verify_dpx_exhaustive(net: &DpxNetwork) -> Result<(usize, usize, usize, usize), String> {
    assert!(net.n <= 24, "exhaustive DPX verifier supports N <= 24");
    for (li, layer) in net.layers.iter().enumerate() {
        let mut used = 0u64;
        for &g in layer {
            let ws = g.wires();
            for &w in &ws {
                if w >= net.n {
                    return Err(format!("layer {li}: wire {w} >= N={}", net.n));
                }
                if (used >> w) & 1 != 0 {
                    return Err(format!("layer {li}: wire {w} used twice in same layer"));
                }
                used |= 1u64 << w;
            }
            if ws.windows(2).any(|p| p[0] >= p[1]) {
                return Err(format!("layer {li}: non-standard wire order {ws:?}"));
            }
        }
    }

    match net.task {
        DpxTask::Sort => {
            for desc in [false, true] {
                for mask in 0u64..(1u64 << net.n) {
                    let out = eval_dpx_u64(&net.layers, mask, desc);
                    let want = sorted_bits_u64(net.n, mask.count_ones(), desc);
                    if out != want {
                        return Err(format!(
                            "Sort({}) desc={} failed on mask=0x{:x}: got 0x{:x}, want 0x{:x}",
                            net.n, desc, mask, out, want
                        ));
                    }
                }
            }
        }
        DpxTask::Merge(a, b) => {
            if a + b != net.n {
                return Err(format!("Merge({a},{b}) wire mismatch with N={}", net.n));
            }
            for desc in [false, true] {
                for ones_a in 0..=a {
                    let va = sorted_bits_u64(a, ones_a as u32, desc);
                    for ones_b in 0..=b {
                        let vb = sorted_bits_u64(b, ones_b as u32, desc);
                        let mask = va | (vb << a);
                        let out = eval_dpx_u64(&net.layers, mask, desc);
                        let want = sorted_bits_u64(net.n, (ones_a + ones_b) as u32, desc);
                        if out != want {
                            return Err(format!(
                                "Merge({a},{b}) desc={} failed on ({ones_a},{ones_b}): got 0x{:x}, want 0x{:x}",
                                desc, out, want
                            ));
                        }
                    }
                }
            }
        }
    }
    Ok(net.stats())
}

#[cfg(feature = "sat")]
pub fn save_dpx_json(path: &Path, net: &DpxNetwork) {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("create dpx output dir");
        }
    }
    let (depth, insns, s3, s2) = net.stats();
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"N\": {},\n", net.n));
    out.push_str(&format!("  \"task\": \"{}\",\n", net.task.label()));
    out.push_str(&format!("  \"depth\": {depth},\n"));
    out.push_str(&format!("  \"insns\": {insns},\n"));
    out.push_str(&format!("  \"sort3\": {s3},\n"));
    out.push_str(&format!("  \"sort2\": {s2},\n"));
    out.push_str("  \"layers\": [\n");
    for (li, layer) in net.layers.iter().enumerate() {
        out.push_str("    [");
        for (gi, g) in layer.iter().enumerate() {
            if gi > 0 {
                out.push_str(", ");
            }
            match *g {
                DpxGate::Sort2(a, b) => out.push_str(&format!("[{a}, {b}]")),
                DpxGate::Sort3(a, b, c) => out.push_str(&format!("[{a}, {b}, {c}]")),
            }
        }
        out.push(']');
        if li + 1 < net.layers.len() {
            out.push(',');
        }
        out.push('\n');
    }
    out.push_str("  ]\n}\n");
    fs::write(path, out).expect("write dpx json");
}

pub fn load_dpx_json(path: &str) -> DpxNetwork {
    let raw = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed to read {path}: {e}"));

    let parse_usize_field = |key: &str| -> usize {
        let needle = format!("\"{key}\"");
        let pos = raw
            .find(&needle)
            .unwrap_or_else(|| panic!("missing {needle} in {path}"));
        let after = &raw[pos + needle.len()..];
        let colon = after.find(':').unwrap();
        let num_str: String = after[colon + 1..]
            .chars()
            .skip_while(|c| !c.is_ascii_digit())
            .take_while(|c| c.is_ascii_digit())
            .collect();
        num_str.parse().unwrap()
    };

    let n = parse_usize_field("N");
    let task = if let Some(pos) = raw.find("\"task\"") {
        let after = &raw[pos + 6..];
        let q1 = after.find('"').unwrap();
        let rest = &after[q1 + 1..];
        let q2 = rest.find('"').unwrap();
        DpxTask::parse(&rest[..q2])
    } else {
        DpxTask::Sort
    };

    let lpos = raw
        .find("\"layers\"")
        .unwrap_or_else(|| panic!("missing \"layers\" in {path}"));
    let bytes = &raw.as_bytes()[lpos..];
    let mut i = bytes.iter().position(|&b| b == b'[').unwrap() + 1;
    let mut layers: Vec<Vec<DpxGate>> = Vec::new();
    let mut depth = 1usize;
    let mut cur_layer: Vec<DpxGate> = Vec::new();
    let mut cur_gate: Vec<usize> = Vec::new();
    let mut num_buf = String::new();

    while i < bytes.len() && depth > 0 {
        let ch = bytes[i] as char;
        if ch.is_ascii_digit() {
            num_buf.push(ch);
        } else {
            if !num_buf.is_empty() {
                cur_gate.push(num_buf.parse().unwrap());
                num_buf.clear();
            }
            match ch {
                '[' => {
                    depth += 1;
                    if depth == 2 {
                        cur_layer.clear();
                    } else if depth == 3 {
                        cur_gate.clear();
                    }
                }
                ']' => {
                    if depth == 3 {
                        let gate = match cur_gate.as_slice() {
                            [a, b] => DpxGate::Sort2(*a, *b),
                            [a, b, c] => DpxGate::Sort3(*a, *b, *c),
                            other => panic!("invalid DPX gate arity in {path}: {other:?}"),
                        };
                        cur_layer.push(gate);
                        cur_gate.clear();
                    } else if depth == 2 {
                        layers.push(std::mem::take(&mut cur_layer));
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        i += 1;
    }

    DpxNetwork { n, task, layers }
}

#[cfg(feature = "sat")]
pub struct DpxForgeConfig {
    pub n: usize,
    pub task: DpxTask,
    pub depth: usize,
    pub max_insns: Option<usize>,
    pub out_path: Option<std::path::PathBuf>,
}

#[cfg(feature = "sat")]
pub fn run_dpx_forge(cfg: DpxForgeConfig) {
    use crate::sat::Sat;
    use std::time::Instant;

    let t0 = Instant::now();
    let n = cfg.n;
    let d_max = cfg.depth;
    assert!((3..=16).contains(&n), "dpx-forge supports 3 <= N <= 16");
    if let DpxTask::Merge(a, b) = cfg.task {
        assert_eq!(a + b, n, "merge:AxB must satisfy A + B == N");
    }

    // Enumerate candidate 2-input and 3-input gates per layer
    let mut g2_list: Vec<(usize, usize)> = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            g2_list.push((a, b));
        }
    }
    let mut g3_list: Vec<(usize, usize, usize)> = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                g3_list.push((a, b, c));
            }
        }
    }

    let mut sat = Sat::new(120_000);
    let mut g2_vars: Vec<Vec<i32>> = vec![Vec::with_capacity(g2_list.len()); d_max];
    let mut g3_vars: Vec<Vec<i32>> = vec![Vec::with_capacity(g3_list.len()); d_max];
    let mut idle_vars: Vec<Vec<i32>> = vec![Vec::with_capacity(n); d_max];

    for d in 0..d_max {
        for _ in 0..g2_list.len() {
            g2_vars[d].push(sat.new_var());
        }
        for _ in 0..g3_list.len() {
            g3_vars[d].push(sat.new_var());
        }
        for _ in 0..n {
            idle_vars[d].push(sat.new_var());
        }
    }

    // Per-wire exactly-one-of (incident gates + idle) per layer
    for d in 0..d_max {
        for (w, &idle_w) in idle_vars[d].iter().enumerate() {
            let mut inc: Vec<i32> = Vec::new();
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                if a == w || b == w {
                    inc.push(g2_vars[d][gi]);
                }
            }
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                if a == w || b == w || c == w {
                    inc.push(g3_vars[d][gi]);
                }
            }
            // idle[d][w] <=> none of inc is true
            for &g in &inc {
                sat.add_clause(&[-idle_w, -g]);
            }
            let mut at_least_one = Vec::with_capacity(inc.len() + 1);
            at_least_one.push(idle_w);
            at_least_one.extend_from_slice(&inc);
            sat.add_clause(&at_least_one);
            // Pairwise at-most-one among incident gates (use Sinz counter for large inc)
            if inc.len() <= 8 {
                for i in 0..inc.len() {
                    for j in (i + 1)..inc.len() {
                        sat.add_clause(&[-inc[i], -inc[j]]);
                    }
                }
            } else {
                let m = inc.len();
                let mut s = Vec::with_capacity(m - 1);
                for _ in 0..(m - 1) {
                    s.push(sat.new_var());
                }
                sat.add_clause(&[-inc[0], s[0]]);
                for i in 1..(m - 1) {
                    sat.add_clause(&[-inc[i], s[i]]);
                    sat.add_clause(&[-s[i - 1], s[i]]);
                    sat.add_clause(&[-inc[i], -s[i - 1]]);
                }
                sat.add_clause(&[-inc[m - 1], -s[m - 2]]);
            }
        }
    }

    // Optional instruction bound: each Sort2 = 2 insns (1 unit), each Sort3 = 4 insns (2 units)
    if let Some(max_insns) = cfg.max_insns {
        let cap = max_insns / 2;
        let mut units: Vec<i32> = Vec::new();
        for d in 0..d_max {
            for &v in &g2_vars[d] {
                units.push(v);
            }
            for &v in &g3_vars[d] {
                units.push(v);
                units.push(v);
            }
        }
        // Sinz sequential counter: sum(units) <= cap
        let m = units.len();
        if cap == 0 {
            for &u in &units {
                sat.add_clause(&[-u]);
            }
        } else if cap < m {
            let mut prev = Vec::with_capacity(cap);
            for _ in 0..cap {
                prev.push(sat.new_var());
            }
            sat.add_clause(&[-units[0], prev[0]]);
            for &p in prev.iter().skip(1) {
                sat.add_clause(&[-p]);
            }
            for (idx, &u) in units.iter().enumerate().skip(1) {
                sat.add_clause(&[-u, -prev[cap - 1]]);
                if idx + 1 < m {
                    let mut cur = Vec::with_capacity(cap);
                    for _ in 0..cap {
                        cur.push(sat.new_var());
                    }
                    sat.add_clause(&[-u, cur[0]]);
                    sat.add_clause(&[-prev[0], cur[0]]);
                    for j in 1..cap {
                        sat.add_clause(&[-prev[j], cur[j]]);
                        sat.add_clause(&[-u, -prev[j - 1], cur[j]]);
                    }
                    prev = cur;
                }
            }
        }
    }

    let add_pattern = |sat: &mut Sat, mask: u64| {
        let mut wire_lits: Vec<Vec<i32>> = vec![Vec::with_capacity(n); d_max + 1];
        for layer_lits in &mut wire_lits {
            for _ in 0..n {
                layer_lits.push(sat.new_var());
            }
        }
        // Input assignment
        for (w, &wl) in wire_lits[0].iter().enumerate() {
            let bit = ((mask >> w) & 1) != 0;
            sat.add_clause(&[if bit { wl } else { -wl }]);
        }
        // Output target (ascending sorted)
        let target = sorted_bits_u64(n, mask.count_ones(), false);
        for (w, &wl) in wire_lits[d_max].iter().enumerate() {
            let bit = ((target >> w) & 1) != 0;
            sat.add_clause(&[if bit { wl } else { -wl }]);
        }
        // Transition clauses
        for d in 0..d_max {
            for w in 0..n {
                let idl = idle_vars[d][w];
                let x = wire_lits[d][w];
                let y = wire_lits[d + 1][w];
                sat.add_clause(&[-idl, -x, y]);
                sat.add_clause(&[-idl, x, -y]);
            }
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                let g = g2_vars[d][gi];
                let (xa, xb) = (wire_lits[d][a], wire_lits[d][b]);
                let (ya, yb) = (wire_lits[d + 1][a], wire_lits[d + 1][b]);
                // ya = xa & xb
                sat.add_clause(&[-g, -ya, xa]);
                sat.add_clause(&[-g, -ya, xb]);
                sat.add_clause(&[-g, -xa, -xb, ya]);
                // yb = xa | xb
                sat.add_clause(&[-g, -xa, yb]);
                sat.add_clause(&[-g, -xb, yb]);
                sat.add_clause(&[-g, xa, xb, -yb]);
            }
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                let g = g3_vars[d][gi];
                let (xa, xb, xc) = (wire_lits[d][a], wire_lits[d][b], wire_lits[d][c]);
                let (ya, yb, yc) = (
                    wire_lits[d + 1][a],
                    wire_lits[d + 1][b],
                    wire_lits[d + 1][c],
                );
                // ya = xa & xb & xc
                sat.add_clause(&[-g, -ya, xa]);
                sat.add_clause(&[-g, -ya, xb]);
                sat.add_clause(&[-g, -ya, xc]);
                sat.add_clause(&[-g, -xa, -xb, -xc, ya]);
                // yc = xa | xb | xc
                sat.add_clause(&[-g, -xa, yc]);
                sat.add_clause(&[-g, -xb, yc]);
                sat.add_clause(&[-g, -xc, yc]);
                sat.add_clause(&[-g, xa, xb, xc, -yc]);
                // yb = maj3(xa, xb, xc)
                sat.add_clause(&[-g, -xa, -xb, yb]);
                sat.add_clause(&[-g, -xa, -xc, yb]);
                sat.add_clause(&[-g, -xb, -xc, yb]);
                sat.add_clause(&[-g, xa, xb, -yb]);
                sat.add_clause(&[-g, xa, xc, -yb]);
                sat.add_clause(&[-g, xb, xc, -yb]);
            }
        }
    };

    // Seed initial patterns (all inputs for Merge or N <= 6; structured seeds otherwise)
    let mut added = 0usize;
    match cfg.task {
        DpxTask::Merge(a, b) => {
            for ones_a in 0..=a {
                let va = sorted_bits_u64(a, ones_a as u32, false);
                for ones_b in 0..=b {
                    let vb = sorted_bits_u64(b, ones_b as u32, false);
                    let m = va | (vb << a);
                    if m != sorted_bits_u64(n, (ones_a + ones_b) as u32, false) {
                        add_pattern(&mut sat, m);
                        added += 1;
                    }
                }
            }
        }
        DpxTask::Sort => {
            if n <= 6 {
                for m in 1u64..((1u64 << n) - 1) {
                    if m != sorted_bits_u64(n, m.count_ones(), false) {
                        add_pattern(&mut sat, m);
                        added += 1;
                    }
                }
            } else {
                // Reverse-sorted prefixes + alternating patterns
                for k in 1..n {
                    let m = (1u64 << k) - 1;
                    add_pattern(&mut sat, m);
                    added += 1;
                }
                let alt1 = 0x5555_5555_5555_5555u64 & ((1u64 << n) - 1);
                let alt2 = 0xAAAA_AAAA_AAAA_AAAAu64 & ((1u64 << n) - 1);
                add_pattern(&mut sat, alt1);
                add_pattern(&mut sat, alt2);
                added += 2;
            }
        }
    }

    println!(
        "[dpx-forge] task={} N={} D={} max_insns={:?} (seeded {} patterns)",
        cfg.task.label(),
        n,
        d_max,
        cfg.max_insns,
        added
    );

    let mut round = 0usize;
    loop {
        round += 1;
        let res = sat.solve();
        if res == 20 {
            println!(
                "UNSAT ({:.2}s, {} rounds, {} patterns): no DPX {} network for N={} D={} max_insns={:?}",
                t0.elapsed().as_secs_f64(),
                round,
                added,
                cfg.task.label(),
                n,
                d_max,
                cfg.max_insns
            );
            return;
        }
        if res != 10 {
            println!(
                "UNKNOWN / interrupted after {:.2}s",
                t0.elapsed().as_secs_f64()
            );
            return;
        }

        let mut layers: Vec<Vec<DpxGate>> = Vec::with_capacity(d_max);
        for d in 0..d_max {
            let mut layer = Vec::new();
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                if sat.val_true(g3_vars[d][gi]) {
                    layer.push(DpxGate::Sort3(a, b, c));
                }
            }
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                if sat.val_true(g2_vars[d][gi]) {
                    layer.push(DpxGate::Sort2(a, b));
                }
            }
            layers.push(layer);
        }
        let net = DpxNetwork {
            n,
            task: cfg.task,
            layers,
        };

        // Find counterexamples (up to 16 per CEGIS round)
        let mut cexs: Vec<u64> = Vec::new();
        match cfg.task {
            DpxTask::Sort => {
                for m in 0u64..(1u64 << n) {
                    if eval_dpx_u64(&net.layers, m, false)
                        != sorted_bits_u64(n, m.count_ones(), false)
                    {
                        cexs.push(m);
                        if cexs.len() >= 16 {
                            break;
                        }
                    }
                }
            }
            DpxTask::Merge(a, b) => {
                'outer: for ones_a in 0..=a {
                    let va = sorted_bits_u64(a, ones_a as u32, false);
                    for ones_b in 0..=b {
                        let vb = sorted_bits_u64(b, ones_b as u32, false);
                        let m = va | (vb << a);
                        if eval_dpx_u64(&net.layers, m, false)
                            != sorted_bits_u64(n, (ones_a + ones_b) as u32, false)
                        {
                            cexs.push(m);
                            if cexs.len() >= 16 {
                                break 'outer;
                            }
                        }
                    }
                }
            }
        }

        if cexs.is_empty() {
            let (depth, insns, s3, s2) = verify_dpx_exhaustive(&net).expect("exact DPX verify");
            println!(
                "FOUND VERIFIED DPX {} N={}: D={} insns={} ({}xSort3 + {}xSort2) in {:.2}s ({} rounds, {} patterns)",
                cfg.task.label(),
                n,
                depth,
                insns,
                s3,
                s2,
                t0.elapsed().as_secs_f64(),
                round,
                added
            );
            if let Some(ref p) = cfg.out_path {
                save_dpx_json(p, &net);
                println!("Saved to {}", p.display());
            }
            return;
        }

        for m in cexs {
            add_pattern(&mut sat, m);
            added += 1;
        }
    }
}
