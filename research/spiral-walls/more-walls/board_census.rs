// Fast, low-RAM exhaustive multi-lap periodic wall search over ALL concrete periodic boards of width p and depth D.
// Usage: board_census_v2 <p> <D> <minrise> <variants> [max_cycle_m=3]
//   p: even horizontal period (2, 4, 6, 8)
//   D: board depth (p * D <= 24; row 0 != 0, white above row 0; ant forbidden from reading y <= -D)
//   minrise: minimum height gain per lap (e.g., 0 to include rise-0 laps, 1 for strictly rising laps)
//   variants: 1 (whole periodic wall) or 3 (also white behind ant left/right)
//   max_cycle_m: maximum cycle length m to enumerate (default 3)
//
// Optimizations over board_census_orig.rs (100% mathematically equivalent):
// 1. Flat Vec<u32> lookup table (64 MB for 24 bits) instead of HashMap<u32, u32> (~130+ MB).
// 2. Compact 12-byte Edge struct instead of 20-byte tuple.
// 3. Reused Vec buffers in Sim::go (eliminates hundreds of millions of heap allocations).
// 4. Precomputed x % p lookup table.
// 5. Zero-allocation canonical word lookup on cache hits.
// 6. Memory-tight iterative Tarjan SCC using u32 offsets (< 450 MB peak RAM for p*D=24).

use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

const W: i32 = 2048;
const H: i32 = 64;
const UP: i32 = 20;
const CAP: usize = 3000;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];

#[derive(Clone, Copy)]
struct Edge {
    from: u32,
    to: u32,
    meta: u32, // bit 31: west; bits 24..30: (rise + 64) as u8; bits 0..23: word_id
}

impl Edge {
    #[inline(always)]
    fn new(from: u32, to: u32, rise: i32, west: bool, word_id: u32) -> Self {
        debug_assert!(rise >= -64 && rise <= 63);
        debug_assert!(word_id < (1 << 24));
        let meta = ((west as u32) << 31) | (((rise + 64) as u32 & 0x7f) << 24) | word_id;
        Edge { from, to, meta }
    }
    #[inline(always)]
    fn west(self) -> bool {
        (self.meta >> 31) != 0
    }
    #[inline(always)]
    fn rise(self) -> i32 {
        ((self.meta >> 24) & 0x7f) as i32 - 64
    }
    #[inline(always)]
    fn word_id(self) -> u32 {
        self.meta & 0x00ff_ffff
    }
}

struct Sim {
    p: i32,
    depth: i32,
    stamp: Vec<u32>,
    col: Vec<bool>,
    id: u32,
    turns: Vec<bool>,
    rec0: Vec<(usize, i32, usize)>,
    rec1: Vec<(usize, i32, usize)>,
    back0: Vec<i32>,
    back1: Vec<i32>,
    xmod: Vec<u8>,
    fails: [u64; 6],
    word_buf: Vec<u8>,
}

enum Out {
    Fail(usize),
    Run(u32, i32, bool), // raw target board (un-canonicalized), rise_h, west; turn word stored in sim.word_buf
}

#[inline(always)]
fn canon_board(b: u32, p: i32, depth: i32) -> u32 {
    if p <= 2 {
        return b;
    }
    let full = (1u32 << p) - 1;
    let mut best = b;
    let mut t = 2;
    while t < p {
        let mut nb = 0u32;
        let mut r = 0;
        while r < depth {
            let row = (b >> (r * p)) & full;
            let rot = ((row << t) | (row >> (p - t))) & full;
            nb |= rot << (r * p);
            r += 1;
        }
        if nb < best {
            best = nb;
        }
        t += 2;
    }
    best
}

impl Sim {
    fn new(p: i32, depth: i32) -> Self {
        let mut xmod = vec![0u8; W as usize];
        for i in 0..W {
            let x = i - W / 2;
            xmod[i as usize] = x.rem_euclid(p) as u8;
        }
        Sim {
            p,
            depth,
            stamp: vec![0; (W * H) as usize],
            col: vec![false; (W * H) as usize],
            id: 0,
            turns: Vec::with_capacity(CAP),
            rec0: Vec::with_capacity(256),
            rec1: Vec::with_capacity(256),
            back0: Vec::with_capacity(256),
            back1: Vec::with_capacity(256),
            xmod,
            fails: [0; 6],
            word_buf: Vec::with_capacity(256),
        }
    }

    #[inline]
    fn go(&mut self, board: u32, x0: i32, y0: i32, d0: usize, variant: u8) -> Out {
        let p = self.p;
        self.id = self.id.wrapping_add(1);
        if self.id == 0 {
            self.stamp.fill(0);
            self.id = 1;
        }
        self.turns.clear();
        self.rec0.clear();
        self.rec1.clear();
        self.back0.clear();
        self.back1.clear();
        self.back0.push(0);
        self.back1.push(0);

        let (mut x, mut y, mut d) = (x0, y0, d0);
        let (mut far0, mut far1) = (x0, x0);

        while self.turns.len() < CAP {
            if y >= UP {
                return Out::Fail(0);
            }
            if -y >= self.depth {
                return Out::Fail(1);
            }
            let xi = (x + W / 2) as usize;
            let a = ((UP - y) * W) as usize + xi;
            let c = if self.stamp[a] == self.id {
                self.col[a]
            } else if y > 0 {
                false
            } else if (variant == 1 && x > x0 + 1) || (variant == 2 && x < x0 - 1) {
                false
            } else {
                let bit = ((-y) * p + self.xmod[xi] as i32) as usize;
                ((board >> bit) & 1) == 1
            };
            self.stamp[a] = self.id;
            self.col[a] = !c;
            self.turns.push(!c);
            d = if c { (d + 3) & 3 } else { (d + 1) & 3 };
            x += DX[d];
            y += DY[d];

            // side 0 (west): x0 - x
            let dist0 = x0 - x;
            let best0 = x0 - far0;
            if dist0 <= best0 {
                let b = self.back0.last_mut().unwrap();
                let dlt = best0 - dist0;
                if dlt > *b {
                    *b = dlt;
                }
            } else {
                far0 = x;
                if dist0 % p == 0 {
                    let t = self.turns.len();
                    self.rec0.push((t, y, d));
                    self.back0.push(0);
                    if let Some(o) = self.check_periodic(board, 0, far0) {
                        return o;
                    }
                    if dist0 > W / 2 - 120 {
                        return Out::Fail(2);
                    }
                }
            }

            // side 1 (east): x - x0
            let dist1 = x - x0;
            let best1 = far1 - x0;
            if dist1 <= best1 {
                let b = self.back1.last_mut().unwrap();
                let dlt = best1 - dist1;
                if dlt > *b {
                    *b = dlt;
                }
            } else {
                far1 = x;
                if dist1 % p == 0 {
                    let t = self.turns.len();
                    self.rec1.push((t, y, d));
                    self.back1.push(0);
                    if let Some(o) = self.check_periodic(board, 1, far1) {
                        return o;
                    }
                    if dist1 > W / 2 - 120 {
                        return Out::Fail(2);
                    }
                }
            }
        }
        Out::Fail(2)
    }

    fn check_periodic(&mut self, board: u32, side: usize, far: i32) -> Option<Out> {
        let p = self.p;
        let (rec, back): (&[(usize, i32, usize)], &[i32]) = if side == 0 {
            (&self.rec0, &self.back0)
        } else {
            (&self.rec1, &self.back1)
        };
        let k = rec.len();
        for mult in 1..=3usize {
            if k < 3 * mult + 1 {
                return None;
            }
            let (a, b, c) = (rec[k - 1], rec[k - 1 - mult], rec[k - 1 - 2 * mult]);
            if (a.1, a.2) != (b.1, b.2) || a.0 - b.0 != b.0 - c.0 {
                continue;
            }
            let len = a.0 - b.0;
            let mut m = 3usize;
            let mut way = 0i32;
            loop {
                if k < m * mult + 1
                    || rec[k - 1].0 < m * len
                    || rec[k - 1 - m * mult].0 != a.0 - m * len
                {
                    break;
                }
                for &bv in &back[k - m * mult..k] {
                    if bv > way {
                        way = bv;
                    }
                }
                if (m * mult) as i32 * p >= way + 2 * (mult as i32) * p {
                    let e = a.0;
                    if self.turns[e - (m - 1) * len..e] != self.turns[e - m * len..e - len] {
                        break;
                    }
                    if mult > 1 {
                        return Some(Out::Fail(3));
                    }
                    let start = e - len;
                    return Some(self.extract_wall(board, side, far, way, start, e));
                }
                m += 1;
            }
        }
        None
    }

    fn extract_wall(
        &mut self,
        board: u32,
        side: usize,
        far: i32,
        way: i32,
        w_start: usize,
        w_end: usize,
    ) -> Out {
        let p = self.p;
        let base = if side == 0 {
            far + way + 1
        } else {
            far - way - p
        };
        let cell = |xc: i32, y: i32| -> u8 {
            let x = base + (xc - base).rem_euclid(p);
            let xi = (x + W / 2) as usize;
            let a = ((UP - y) * W) as usize + xi;
            if self.stamp[a] == self.id {
                return self.col[a] as u8;
            }
            if y > 0 {
                return 0;
            }
            if -y >= self.depth {
                return 2;
            }
            let bit = ((-y) * p + self.xmod[xi] as i32) as usize;
            ((board >> bit) & 1) as u8
        };
        let mut top = UP - 1;
        loop {
            if -top >= self.depth {
                return Out::Fail(4);
            }
            let mut any = false;
            for x in 0..p {
                match cell(x, top) {
                    1 => any = true,
                    2 => return Out::Fail(1),
                    _ => {}
                }
            }
            if any {
                break;
            }
            top -= 1;
        }
        let shift = top.rem_euclid(2);
        let mut nb = 0u32;
        for r in 0..self.depth {
            for x in 0..p {
                let c = cell(x - shift, top - r);
                if c == 2 {
                    return Out::Fail(1);
                }
                if c == 1 {
                    nb |= 1u32 << (r * p + x);
                }
            }
        }
        self.word_buf.clear();
        for &t in &self.turns[w_start..w_end] {
            self.word_buf.push(if t { b'R' } else { b'L' });
        }
        Out::Run(nb, top, side == 0)
    }
}

fn canon_word_bytes(w: &[u8], ww: &mut Vec<u8>, out: &mut Vec<u8>) {
    let n = w.len();
    ww.clear();
    ww.extend_from_slice(w);
    ww.extend_from_slice(w);
    let mut best_i = 0usize;
    for i in 1..n {
        if ww[i..i + n] > ww[best_i..best_i + n] {
            best_i = i;
        }
    }
    let r = &ww[best_i..best_i + n];
    let q = (1..=n)
        .find(|&q| n % q == 0 && r[q..] == r[..n - q])
        .unwrap();
    out.clear();
    if q == n {
        out.extend_from_slice(r);
    } else {
        out.push(b'(');
        out.extend_from_slice(&r[..q]);
        out.extend_from_slice(b")^");
        let rep = (n / q).to_string();
        out.extend_from_slice(rep.as_bytes());
    }
}

fn prim(w: &str) -> String {
    w.find(")^").map_or(w.to_string(), |k| w[1..k].to_string())
}

fn show_board(b: u32, p: i32, depth: i32) -> String {
    (0..depth)
        .map(|r| {
            (0..p)
                .map(|x| if (b >> (r * p + x)) & 1 == 1 { 'X' } else { '.' })
                .collect::<String>()
        })
        .collect::<Vec<_>>()
        .join("/")
}

fn tarjan_scc_filtered(n: usize, edges: &[Edge], dir_mask: u8) -> Vec<u32> {
    let mut start = vec![0u32; n + 1];
    let mut m_edges = 0usize;
    for e in edges {
        if ((dir_mask >> if e.west() { 0 } else { 1 }) & 1) == 1 {
            start[e.from as usize + 1] += 1;
            m_edges += 1;
        }
    }
    for i in 0..n {
        start[i + 1] += start[i];
    }
    let mut to = vec![0u32; m_edges];
    let mut at = start.clone();
    for e in edges {
        if ((dir_mask >> if e.west() { 0 } else { 1 }) & 1) == 1 {
            let u = e.from as usize;
            to[at[u] as usize] = e.to;
            at[u] += 1;
        }
    }
    drop(at);

    let mut idx = vec![0u32; n];
    let mut low = vec![0u32; n];
    let mut comp = vec![u32::MAX; n];
    let mut t = 0u32;
    let mut c = 0u32;
    let mut st: Vec<u32> = Vec::new();
    let mut call: Vec<(u32, u32)> = Vec::new();

    for r in 0..n {
        if idx[r] != 0 || start[r] == start[r + 1] {
            continue;
        }
        call.push((r as u32, start[r]));
        t += 1;
        idx[r] = t;
        low[r] = t;
        st.push(r as u32);
        while let Some(&(v_u32, ptr)) = call.last() {
            let v = v_u32 as usize;
            if ptr < start[v + 1] {
                call.last_mut().unwrap().1 += 1;
                let w = to[ptr as usize] as usize;
                if idx[w] == 0 {
                    t += 1;
                    idx[w] = t;
                    low[w] = t;
                    st.push(w as u32);
                    call.push((w as u32, start[w]));
                } else if comp[w] == u32::MAX {
                    if idx[w] < low[v] {
                        low[v] = idx[w];
                    }
                }
            } else {
                call.pop();
                if let Some(&(u_u32, _)) = call.last() {
                    let u = u_u32 as usize;
                    if low[v] < low[u] {
                        low[u] = low[v];
                    }
                }
                if low[v] == idx[v] {
                    loop {
                        let w = st.pop().unwrap() as usize;
                        comp[w] = c;
                        if w == v {
                            break;
                        }
                    }
                    c += 1;
                }
            }
        }
    }
    comp
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 4 {
        eprintln!("Usage: board_census_v2 <p> <D> <minrise> <variants> [max_m=3]");
        std::process::exit(1);
    }
    let p: i32 = args[0].parse().unwrap();
    let depth: i32 = args[1].parse().unwrap();
    let minrise: i32 = args[2].parse().unwrap();
    let variants: u8 = args[3].parse().unwrap();
    let max_m: usize = args.get(4).map_or(3, |s| s.parse().unwrap());
    assert!(p % 2 == 0 && p * depth <= 24);

    let t0 = Instant::now();
    let total_bits = (p * depth) as u32;
    let total_raw = 1usize << total_bits;
    let row0_mask = (1u32 << p) - 1;

    let mut raw_to_id = vec![u32::MAX; total_raw];
    let mut boards: Vec<u32> = Vec::with_capacity(total_raw / ((p / 2) as usize) + 1024);

    for b in 0..(total_raw as u32) {
        if (b & row0_mask) == 0 {
            continue;
        }
        let cb = canon_board(b, p, depth);
        if cb == b {
            let id = boards.len() as u32;
            boards.push(b);
            raw_to_id[b as usize] = id;
        }
    }
    // Fill non-canonical entries so lookup needs no canon_board call
    if p > 2 {
        for b in 0..(total_raw as u32) {
            if (b & row0_mask) == 0 || raw_to_id[b as usize] != u32::MAX {
                continue;
            }
            let cb = canon_board(b, p, depth);
            raw_to_id[b as usize] = raw_to_id[cb as usize];
        }
    }
    eprintln!(
        "# p={} D={}: {} canonical concrete boards generated in {:.2}s",
        p,
        depth,
        boards.len(),
        t0.elapsed().as_secs_f64()
    );

    let mut sim = Sim::new(p, depth);
    let mut word_to_id: HashMap<Box<[u8]>, u32> = HashMap::new();
    let mut words: Vec<String> = Vec::new();
    let mut edges: Vec<Edge> = Vec::with_capacity(boards.len());
    let mut runs = 0u64;

    let mut ww_buf: Vec<u8> = Vec::with_capacity(512);
    let mut cw_buf: Vec<u8> = Vec::with_capacity(256);
    let mut seen: Vec<(u32, u32)> = Vec::with_capacity(16);

    for (u_idx, &b) in boards.iter().enumerate() {
        seen.clear();
        for y in -(depth - 1)..=1 {
            for x in 0..p {
                for d in 0..4usize {
                    if (x + y + d as i32).rem_euclid(2) != 0 {
                        continue;
                    }
                    for v in 0..variants {
                        match sim.go(b, x, y, d, v) {
                            Out::Fail(k) => sim.fails[k] += 1,
                            Out::Run(nb, rise, west) => {
                                runs += 1;
                                if rise < minrise {
                                    continue;
                                }
                                let v_idx = raw_to_id[nb as usize];
                                if v_idx != u32::MAX {
                                    canon_word_bytes(&sim.word_buf, &mut ww_buf, &mut cw_buf);
                                    let wid = if let Some(&id) = word_to_id.get(cw_buf.as_slice()) {
                                        id
                                    } else {
                                        let id = words.len() as u32;
                                        let boxed: Box<[u8]> = cw_buf.as_slice().into();
                                        words.push(String::from_utf8(cw_buf.clone()).unwrap());
                                        word_to_id.insert(boxed, id);
                                        id
                                    };
                                    let e = Edge::new(u_idx as u32, v_idx, rise, west, wid);
                                    let key = (e.to, e.meta);
                                    if !seen.contains(&key) {
                                        seen.push(key);
                                        edges.push(e);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if (u_idx + 1) % 200_000 == 0 {
            eprintln!(
                "# {}/{} boards, {} edges, {} words, {:.1}s",
                u_idx + 1,
                boards.len(),
                edges.len(),
                words.len(),
                t0.elapsed().as_secs_f64()
            );
        }
    }

    // Free lookup table and word map before Tarjan SCC to keep peak RAM well under 700 MB
    drop(raw_to_id);
    drop(word_to_id);

    println!(
        "# EXHAUSTED concrete p={} D={} minrise={} variants={}: {} boards, {} edges, {} runs, {} words, {:.2}s",
        p,
        depth,
        minrise,
        variants,
        boards.len(),
        edges.len(),
        runs,
        words.len(),
        t0.elapsed().as_secs_f64()
    );
    println!(
        "# fails: up={} deep={} cap={} mult={} gone={}",
        sim.fails[0], sim.fails[1], sim.fails[2], sim.fails[3], sim.fails[4]
    );

    let n = boards.len();
    for (name, dir_mask) in [("west", 1u8), ("east", 2u8)] {
        let comp = tarjan_scc_filtered(n, &edges, dir_mask);
        let mut inner: Vec<Edge> = edges
            .iter()
            .copied()
            .filter(|e| {
                ((dir_mask >> if e.west() { 0 } else { 1 }) & 1) == 1
                    && comp[e.from as usize] != u32::MAX
                    && comp[e.from as usize] == comp[e.to as usize]
            })
            .collect();
        inner.sort_unstable_by_key(|e| (e.from, e.to));

        let mut scc_edges: HashMap<u32, usize> = HashMap::new();
        for e in &inner {
            *scc_edges.entry(comp[e.from as usize]).or_insert(0) += 1;
        }
        let mut cyclic_nodes = 0usize;
        for i in 0..n {
            if comp[i] != u32::MAX && scc_edges.contains_key(&comp[i]) {
                cyclic_nodes += 1;
            }
        }
        drop(comp);

        println!(
            "== {name}: {} edges inside {} cyclic SCCs (nodes in cyclic SCCs: {})",
            inner.len(),
            scc_edges.len(),
            cyclic_nodes
        );

        let mut start = vec![0u32; n + 1];
        for e in &inner {
            start[e.from as usize + 1] += 1;
        }
        for i in 0..n {
            start[i + 1] += start[i];
        }

        type CycleKey = (usize, Vec<(String, i32)>);
        let mut groups: BTreeMap<CycleKey, (Vec<Edge>, u64)> = BTreeMap::new();
        let mut path: Vec<Edge> = Vec::new();
        let mut in_path = vec![false; n];

        fn dfs_cyc(
            root: u32,
            u: u32,
            max_m: usize,
            inner: &[Edge],
            start: &[u32],
            words: &[String],
            path: &mut Vec<Edge>,
            in_path: &mut [bool],
            groups: &mut BTreeMap<CycleKey, (Vec<Edge>, u64)>,
        ) {
            let s0 = start[u as usize] as usize;
            let s1 = start[u as usize + 1] as usize;
            for &e in &inner[s0..s1] {
                let v = e.to;
                if v == root {
                    path.push(e);
                    let sum_rise: i32 = path.iter().map(|x| x.rise()).sum();
                    if sum_rise > 0 {
                        let k = path.len();
                        let seq: Vec<(String, i32)> = path
                            .iter()
                            .map(|x| (prim(&words[x.word_id() as usize]), x.rise()))
                            .collect();
                        let (best_seq, r) = (0..k)
                            .map(|r| {
                                (
                                    (0..k)
                                        .map(|i| seq[(i + r) % k].clone())
                                        .collect::<Vec<_>>(),
                                    r,
                                )
                            })
                            .min()
                            .unwrap();
                        if !(k > 1 && best_seq.iter().all(|x| *x == best_seq[0])) {
                            let entry = groups.entry((k, best_seq)).or_insert_with(|| {
                                ((0..k).map(|i| path[(i + r) % k]).collect(), 0)
                            });
                            entry.1 += 1;
                        }
                    }
                    path.pop();
                } else if v > root && path.len() + 1 < max_m && !in_path[v as usize] {
                    in_path[v as usize] = true;
                    path.push(e);
                    dfs_cyc(root, v, max_m, inner, start, words, path, in_path, groups);
                    path.pop();
                    in_path[v as usize] = false;
                }
            }
        }

        for r in 0..n {
            if start[r] < start[r + 1] {
                in_path[r] = true;
                dfs_cyc(
                    r as u32,
                    r as u32,
                    max_m,
                    &inner,
                    &start,
                    &words,
                    &mut path,
                    &mut in_path,
                    &mut groups,
                );
                in_path[r] = false;
            }
        }

        println!(
            "   cycles up to m={} with net rise > 0: {} distinct word-cycles",
            max_m,
            groups.len()
        );
        for ((k, _), (cyc, cnt)) in groups {
            println!("  {k} laps ({cnt} board cycles):");
            for e in cyc {
                let w = &words[e.word_id() as usize];
                let pw = prim(w);
                println!(
                    "    N={} +{} rows | {} -> {} | {}",
                    pw.len(),
                    e.rise(),
                    show_board(boards[e.from as usize], p, depth),
                    show_board(boards[e.to as usize], p, depth),
                    pw
                );
            }
        }
    }
}
