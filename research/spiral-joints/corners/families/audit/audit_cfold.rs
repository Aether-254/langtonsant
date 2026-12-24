use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::time::Instant;

const VS: &[u8] = b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
const N: usize = 32;

#[derive(Clone, Copy, Default)]
struct Col { base: i32, kn: u32, a0: u32, cur: u32 }
#[derive(Clone)]
struct St { c: [Col; N], x: i32, y: i32, h: u8, fm: i32 }
#[derive(Clone, Copy)]
struct P { b: i32, hh: i32, d: u32, chk: i32 }
#[derive(PartialEq, Debug)]
enum Ev { Ok(u8), Need, DieB, DieH, DieC }

fn fin(c: &Col, d: u32) -> bool {
    let mut w = [0u32; 8];
    let mut i = 32i32;
    while i > 0 {
        i -= 1;
        let k = (i as u32 % d) as usize;
        if c.kn >> i & 1 == 1 {
            if c.a0 >> i & 1 != w[k] { return false; }
            w[k] = c.cur >> i & 1;
        }
    }
    true
}

impl St {
    fn step(&mut self, p: &P, g: Option<bool>) -> Ev {
        let f = self.y - self.x;
        if f < self.fm - p.b { return Ev::DieB; }
        if f > self.fm {
            let o = self.fm - p.b;
            if o > p.chk && !fin(&self.c[(o as usize) % N], p.d) { return Ev::DieC; }
            self.fm = f;
            self.c[(f as usize) % N] = Col { base: self.y, kn: 0, a0: 0, cur: 0 };
        }
        let c = &mut self.c[(f as usize) % N];
        if c.kn == 0 { c.base = self.y; }
        let mut i = self.y - c.base;
        if i < 0 {
            let top = 31 - c.kn.leading_zeros() as i32;
            if top - i >= p.hh { return Ev::DieH; }
            let s = (-i) as u32;
            c.kn <<= s; c.a0 <<= s; c.cur <<= s; c.base = self.y; i = 0;
        } else if i >= p.hh {
            return Ev::DieH;
        }
        let r = 1u32 << i;
        if c.kn & r == 0 {
            match g {
                None => return Ev::Need,
                Some(w) => { c.kn |= r; if w { c.a0 |= r; c.cur |= r; } }
            }
        }
        let v = c.cur & r != 0;
        c.cur ^= r;
        self.h = (self.h + if v { 3 } else { 1 }) & 3;
        self.x += DX[self.h as usize];
        self.y += DY[self.h as usize];
        Ev::Ok(v as u8)
    }

    fn hash128(&self, p: &P) -> (u64, u64) {
        let mut h1: u64 = 0x9E3779B97F4A7C15;
        let mut h2: u64 = 0xD1B54A32D192ED03;
        let mut put = |v: u64| {
            h1 = (h1 ^ v).wrapping_mul(0xff51afd7ed558ccd);
            h1 ^= h1 >> 32;
            h1 = h1.wrapping_mul(0xc4ceb9fe1a85ec53);
            h1 ^= h1 >> 29;

            h2 = h2.wrapping_add(v).wrapping_mul(0x94d049bb133111eb);
            h2 ^= h2 >> 31;
            h2 = h2.wrapping_mul(0xbf58476d1ce4e5b9);
            h2 ^= h2 >> 27;
        };
        put((self.fm - (self.y - self.x)) as u64 | (self.h as u64) << 8);
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[(f as usize) % N];
            if c.kn == 0 {
                put(1 << 63);
                put(0);
            } else {
                put(((c.base - self.y + 4096) as u64) << 32 | c.kn as u64);
                put((c.a0 as u64) << 32 | c.cur as u64);
            }
        }
        (h1, h2)
    }

    fn pack_into(&self, p: &P, buf: &mut Vec<u32>) {
        buf.push(self.x as u32);
        buf.push(self.y as u32);
        buf.push(self.h as u32);
        buf.push(self.fm as u32);
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[(f as usize) % N];
            buf.push(c.base as u32);
            buf.push(c.kn);
            buf.push(c.a0);
            buf.push(c.cur);
        }
    }

    fn unpack(p: &P, v: &[u32]) -> St {
        let mut s = St {
            c: [Col::default(); N],
            x: v[0] as i32,
            y: v[1] as i32,
            h: v[2] as u8,
            fm: v[3] as i32,
        };
        let mut i = 4;
        for f in s.fm - p.b..=s.fm {
            s.c[(f as usize) % N] = Col { base: v[i] as i32, kn: v[i + 1], a0: v[i + 2], cur: v[i + 3] };
            i += 4;
        }
        s
    }
}

// Memory-efficient chunked queue of fixed-stride u32 slices (drops chunks as consumed!)
struct ChunkQueue {
    stride: usize,
    chunk_items: usize,
    chunks: VecDeque<Vec<u32>>,
    head_idx: usize,
    len: usize,
    peak_len: usize,
}

impl ChunkQueue {
    fn new(stride: usize) -> Self {
        ChunkQueue {
            stride,
            chunk_items: 4096,
            chunks: VecDeque::new(),
            head_idx: 0,
            len: 0,
            peak_len: 0,
        }
    }

    fn push_state(&mut self, s: &St, p: &P) {
        let need_new = match self.chunks.back() {
            None => true,
            Some(c) => c.len() >= self.chunk_items * self.stride,
        };
        if need_new {
            self.chunks.push_back(Vec::with_capacity(self.chunk_items * self.stride));
        }
        let back = self.chunks.back_mut().unwrap();
        s.pack_into(p, back);
        self.len += 1;
        if self.len > self.peak_len {
            self.peak_len = self.len;
        }
    }

    fn pop_state(&mut self, p: &P) -> Option<St> {
        if self.len == 0 {
            return None;
        }
        let front = self.chunks.front().unwrap();
        let off = self.head_idx * self.stride;
        let st = St::unpack(p, &front[off..off + self.stride]);
        self.head_idx += 1;
        self.len -= 1;
        if self.head_idx * self.stride >= front.len() {
            self.chunks.pop_front();
            self.head_idx = 0;
        }
        Some(st)
    }
}

fn main() {
    let a: Vec<i64> = env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let b = a[0] as i32;
    let hh = a[1] as i32;
    let cap = a[2] as usize;
    let t0 = Instant::now();

    let base = 1000;
    let p = P { b, hh, d: 2, chk: base + 60 };
    let vv = |i: usize| VS[i % 32] == b'L';
    let mut goal: HashMap<(u64, u64), (u8, u8)> = HashMap::new();
    let mut goal_h1: HashMap<u64, (u64, u8, u8)> = HashMap::new();
    let mut roots = vec![];
    for o in 0..2u8 {
        let mut s = St { c: [Col::default(); N], x: -base, y: 0, h: o, fm: base - 1 };
        let mut i = 0;
        while i < 32 * 60 {
            match s.step(&p, None) {
                Ev::Need => {
                    if i >= 32 * 40 {
                        let h128 = s.hash128(&p);
                        goal.insert(h128, (o, (i % 32) as u8));
                        goal_h1.insert(h128.0, (h128.1, o, (i % 32) as u8));
                        if o == 0 && i < 32 * 41 {
                            roots.push((s.clone(), i % 32));
                        }
                    }
                    assert_eq!(s.step(&p, Some(vv(i))), Ev::Ok(vv(i) as u8));
                }
                Ev::Ok(r) => assert_eq!(r, vv(i) as u8),
                e => { println!("V failed: {:?}", e); return; }
            }
            i += 1;
        }
    }

    const DEAD: u32 = u32::MAX;
    const G: u32 = 1 << 30;
    // Primary table keyed by h1 -> (h2, id). If h1 collides with different h2, record in overflow!
    let mut id_map: HashMap<u64, (u64, u32)> = HashMap::new();
    let mut overflow: HashMap<(u64, u64), u32> = HashMap::new();
    let mut h1_collisions = 0u64;
    let mut goal_h1_false_hits = 0u64;
    let mut ch: Vec<[u32; 2]> = vec![];
    let stride = 4 + 4 * (b as usize + 1);
    let mut q = ChunkQueue::new(stride);
    let mut die = [0u64; 3];

    let go = |s: &mut St, g: bool, out: &mut Option<&mut String>, die: &mut [u64; 3]| -> bool {
        let mut g = Some(g);
        loop {
            match s.step(&p, g) {
                Ev::Ok(r) => {
                    g = None;
                    if let Some(o) = out { o.push(if r == 1 { 'L' } else { 'R' }); }
                }
                Ev::Need => return true,
                Ev::DieB => { die[0] += 1; return false; }
                Ev::DieH => { die[1] += 1; return false; }
                Ev::DieC => { die[2] += 1; return false; }
            }
        }
    };

    macro_rules! add {
        ($u:expr) => {{
            let (h1, h2) = $u.hash128(&p);
            if let Some(&(t, f)) = goal.get(&(h1, h2)) {
                G + t as u32 * 32 + f as u32
            } else {
                if let Some(&(gh2, _, _)) = goal_h1.get(&h1) {
                    if gh2 != h2 {
                        goal_h1_false_hits += 1;
                    }
                }
                if let Some(&(eh2, eid)) = id_map.get(&h1) {
                    if eh2 == h2 {
                        eid
                    } else {
                        h1_collisions += 1;
                        if let Some(&oid) = overflow.get(&(h1, h2)) {
                            oid
                        } else {
                            let nid = ch.len() as u32;
                            overflow.insert((h1, h2), nid);
                            ch.push([DEAD; 2]);
                            q.push_state(&$u, &p);
                            nid
                        }
                    }
                } else {
                    let nid = ch.len() as u32;
                    id_map.insert(h1, (h2, nid));
                    ch.push([DEAD; 2]);
                    q.push_state(&$u, &p);
                    nid
                }
            }
        }};
    }

    let mut rc = vec![];
    for (s, ph) in &roots {
        let mut u = s.clone();
        let c = if go(&mut u, !vv(*ph), &mut None, &mut die) { add!(u) } else { DEAD };
        rc.push(c);
    }

    let mut n = 0usize;
    let mut full = true;
    while let Some(t) = q.pop_state(&p) {
        for g in 0..2 {
            let mut u = t.clone();
            if go(&mut u, g == 1, &mut None, &mut die) {
                let c = add!(u);
                ch[n][g] = c;
            }
        }
        n += 1;
        if ch.len() > cap { full = false; break; }
    }
    let total_states = ch.len();
    let peak_q = q.peak_len;
    drop(id_map);
    drop(overflow);
    drop(q);

    // Compute exact live states
    let m = ch.len();
    let mut d = vec![u32::MAX; m];
    loop {
        let mut changed = false;
        for i in (0..m).rev() {
            for g in 0..2 {
                let k = ch[i][g];
                let v = if k == DEAD { continue } else if k >= G { 0 } else if d[k as usize] == u32::MAX { continue } else { d[k as usize] };
                if v + 1 < d[i] { d[i] = v + 1; changed = true; }
            }
        }
        if !changed { break; }
    }

    let live_nodes: Vec<usize> = (0..m).filter(|&i| d[i] != u32::MAX).collect();
    let live_set: HashSet<usize> = live_nodes.iter().copied().collect();
    let mut live_edges = 0usize;
    let mut in_deg: HashMap<usize, usize> = HashMap::new();
    let mut out_deg: HashMap<usize, usize> = HashMap::new();
    let mut g_edges = Vec::new();
    for &i in &live_nodes {
        for g in 0..2 {
            let k = ch[i][g];
            if k != DEAD && (k >= G || live_set.contains(&(k as usize))) {
                live_edges += 1;
                *out_deg.entry(i).or_insert(0) += 1;
                if k >= G {
                    g_edges.push((i, g, (k - G) / 32, (k - G) % 32));
                } else {
                    *in_deg.entry(k as usize).or_insert(0) += 1;
                }
            }
        }
    }
    let mut live_roots = Vec::new();
    for (r, &c) in rc.iter().enumerate() {
        if c != DEAD && (c >= G || live_set.contains(&(c as usize))) {
            live_roots.push((roots[r].1, c));
            if c < G {
                *in_deg.entry(c as usize).or_insert(0) += 1;
            }
        }
    }

    println!(
        "AUDIT (B={}, H={}): states={} {} peak_q={} h1_coll={} goal_h1_false={} live_states={} live_edges={} live_roots={:?} g_edges={:?} elapsed={:.3}s",
        b, hh, total_states, if full { "EXHAUSTED" } else { "CAP_HIT" },
        peak_q, h1_collisions, goal_h1_false_hits, live_nodes.len(), live_edges, live_roots, g_edges, t0.elapsed().as_secs_f64()
    );

    // Dump compressed live automaton!
    let mut special: HashSet<usize> = HashSet::new();
    for &(_, c) in &live_roots {
        if c < G { special.insert(c as usize); }
    }
    for &i in &live_nodes {
        if *in_deg.get(&i).unwrap_or(&0) > 1 || *out_deg.get(&i).unwrap_or(&0) > 1 {
            special.insert(i);
        }
    }
    let mut sp_sorted: Vec<usize> = special.iter().copied().collect();
    sp_sorted.sort();
    println!("  Compressed live graph (special nodes = {}):", sp_sorted.len());
    for &u in &sp_sorted {
        for g in 0..2 {
            let k = ch[u][g];
            if k == DEAD || (k < G && !live_set.contains(&(k as usize))) {
                continue;
            }
            let mut guesses = vec![if g == 1 { 'L' } else { 'R' }];
            let mut cur = k;
            while cur < G && !special.contains(&(cur as usize)) {
                let mut nxt = DEAD;
                let mut ng = 0;
                for gg in 0..2 {
                    let kk = ch[cur as usize][gg];
                    if kk != DEAD && (kk >= G || live_set.contains(&(kk as usize))) {
                        nxt = kk;
                        ng = gg;
                        break;
                    }
                }
                guesses.push(if ng == 1 { 'L' } else { 'R' });
                cur = nxt;
            }
            let gstr: String = guesses.into_iter().collect();
            if cur >= G {
                println!("    S{} --[{} guesses: {}]--> GOAL(o={}, ph={})", u, gstr.len(), gstr, (cur - G) / 32, (cur - G) % 32);
            } else {
                println!("    S{} --[{} guesses: {}]--> S{}", u, gstr.len(), gstr, cur);
            }
        }
    }
}
