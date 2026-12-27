// Exhaustive short-word search for m-lap corners with EXACT trail black-square count (and white-trail filter!).
// Based on research/spiral-walls/convex/words.rs + wall.rs + side.rs (self-contained).
// Usage: words_white A B convex|concave N m [white_only=0|1]
use std::collections::{BTreeMap, HashMap, HashSet};

const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
const STACK: i32 = 40;
const M: i32 = 600;
const HM: i32 = 300;
const FAR: i32 = 26;
const REACH: i32 = 14;

struct Wall { word: Vec<u8>, d0: usize, s: i32, t: i32, h: i32, seen: BTreeMap<(i32, i32), u32>, flip: bool, table: Vec<bool> }

const WALLS: [(&str, &str, i32, i32, bool); 10] = [
    ("V32",  "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, false),
    ("W16",  "RRRRLRLRLLLLRLRL", 3, 1, false),
    ("W24",  "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, false),
    ("W48",  "RRRRLRRRRLLLLRLRRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRL", 2, 4, false),
    ("W48b", "RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL", 5, 1, false),
    ("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3, false),
    ("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1, false),
    ("E4",   "RRLL", 1, 1, true),
    ("E40",  "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL", 5, 1, true),
    ("E48",  "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 3, 1, true),
];

impl Wall {
    fn new(name: &str) -> Wall {
        let w = WALLS.iter().find(|w| w.0 == name).expect("unknown wall");
        let word: Vec<u8> = w.1.bytes().map(|b| (b == b'R') as u8).collect();
        for d0 in 0..4 {
            let (mut x, mut y, mut d, mut tr) = (0, 0, d0, vec![]);
            for &t in &word { tr.push((x, y)); d = (d + if t == 1 { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d]; }
            if d != d0 || y != 0 || (x < 0) == w.4 { continue; }
            let i = (0..tr.len()).max_by_key(|&i| (tr[i].1, usize::MAX - i)).unwrap();
            let mut word = word.clone(); word.rotate_left(i);
            let mut d = d0;
            for j in 0..i { let t = w.1.as_bytes()[j] == b'R'; d = (d + if t { 1 } else { 3 }) % 4; }
            let (a, b, s) = (tr[i].0, tr[i].1, x.abs());
            let m = if w.4 { -1 } else { 1 };
            let mut seen = BTreeMap::new();
            for &(x, y) in &tr { *seen.entry(((m * (x - a)).rem_euclid(s), y - b)).or_default() += 1; }
            let (mut t, h) = (m * w.2, w.3);
            if w.4 { for x in word.iter_mut() { *x ^= 1; } d = (4 - d) % 4; }
            let mut wall = Wall { word, d0: d, s, t, h, seen, flip: w.4, table: vec![] };
            let ok: Vec<i32> = (0..s).filter(|&u| { wall.t = u; (u + h) % 2 == 0 && wall.serves() }).collect();
            assert!(!ok.is_empty(), "wall does not repeat");
            if !ok.contains(&t.rem_euclid(s)) { t = ok[0]; }
            wall.t = t.rem_euclid(s);
            wall.table = (0..STACK * s).map(|i| wall.count(i % s, -(i / s))).collect();
            return wall;
        }
        panic!("no direction");
    }
    fn colour(&self, x: i32, y: i32) -> bool { y <= 0 && self.table[(-y * self.s + x.rem_euclid(self.s)) as usize] }
    fn count(&self, x: i32, y: i32) -> bool {
        let (mut n, mut a, mut b) = (0, x, y);
        for _ in 0..STACK { a += self.t; b += self.h; if b > 0 { break; } n += self.seen.get(&(a.rem_euclid(self.s), b)).copied().unwrap_or(0); }
        n % 2 == 1
    }
    fn serves(&self) -> bool {
        let mut board = HashMap::new();
        let (mut x, mut y, mut d) = (0, 0, self.d0);
        for i in 0..self.word.len() * 30 {
            let c = board.entry((x, y)).or_insert_with(|| self.count(x, y));
            let want = self.word[i % self.word.len()] == if self.flip { 1 } else { 0 };
            if *c != want { if i < self.word.len() * 12 { *c = want; } else { return false; } }
            *c = !*c;
            d = (d + self.word[i % self.word.len()] as usize * 2 + 3) % 4; x += DX[d]; y += DY[d];
        }
        true
    }
}

struct Side { w: Wall, track: Vec<(i32, i32, usize)> }
impl Side {
    fn new(name: &str) -> Side {
        let w = Wall::new(name);
        let (mut x, mut y, mut d, mut track) = (0i32, 0i32, w.d0, vec![]);
        for &t in &w.word {
            track.push((x.rem_euclid(w.s), y, d));
            d = (d + if t == 1 { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d];
        }
        assert!(d == w.d0 && x == -w.s && y == 0);
        Side { w, track }
    }
}

#[inline]
fn at(x: i32, y: i32) -> usize { ((y + HM) * M + x + HM) as usize }
type Ant = (i32, i32, usize);
#[inline]
fn go(a: Ant, right: u8) -> Ant { let d = (a.2 + 3 + 2 * right as usize) & 3; (a.0 + DX[d], a.1 + DY[d], d) }

struct S {
    a: Side, b: Side, bt: Vec<u8>, m: i32, lap: i32, used: usize, words: Vec<Vec<u8>>,
    convex: bool, sig: (i32, i32), n: usize, flip: u8, white_only: bool,
    now: Vec<u8>, first: Vec<u8>, count: Vec<u8>, seen: Vec<(i32, i32)>, word: Vec<u8>,
    nodes: u64, joins: u64, found: Vec<(Vec<Vec<u8>>, usize)>,
}

impl S {
    fn step(&mut self, a: Ant, right: u8) -> Option<(Ant, bool)> {
        let k = at(a.0, a.1);
        let col = 1 + (right ^ 1 ^ self.flip);
        if self.now[k] != 0 && self.now[k] != col { return None; }
        let new = self.now[k] == 0;
        if new { self.first[k] = col; self.seen.push((a.0, a.1)); }
        self.now[k] = 3 - col;
        self.count[k] += 1;
        Some((go(a, right), new))
    }
    fn back(&mut self, a: Ant, right: u8, new: bool) {
        let k = at(a.0, a.1);
        self.count[k] -= 1;
        if new { self.now[k] = 0; self.seen.pop(); } else { self.now[k] = 1 + (right ^ 1 ^ self.flip); }
    }
    fn search(&mut self, a: Ant, old: u64) {
        self.nodes += 1;
        let len = self.bt.len();
        let mut on = 0u64;
        let turn = if self.convex { 1 } else { 3 };
        for i in 0..len {
            if (self.b.track[i].2 + 4 - turn) & 3 == a.2 {
                on |= 1 << i;
                if old >> i & 1 == 0 { self.join(a, i); }
            }
        }
        if self.used + self.word.len() >= self.n { return; }
        for right in [1, 0] {
            if let Some((b, new)) = self.step(a, right) {
                let mut next = 0;
                for i in 0..len { if on >> i & 1 == 1 && self.bt[i] == right { next |= 1 << ((i + 1) % len); } }
                self.word.push(right);
                self.search(b, next);
                self.word.pop();
                self.back(a, right, new);
            }
        }
    }
    fn count_trail_orbits(&self) -> usize {
        // Count distinct sigma-orbits near the corner with ODD total visits along the full Z*sigma ray!
        let (sx, sy) = self.sig;
        let s = if self.convex { -1 } else { 1 };
        let mut checked: HashSet<(i32, i32)> = HashSet::new();
        let mut odd = 0usize;
        for &(x, y) in &self.seen {
            if x > FAR - 6 || y * s > FAR - 6 { continue; }
            // Canonical representative with 0 <= ry < sy
            let k = y.div_euclid(sy);
            let rep = (x - k * sx, y - k * sy);
            if !checked.insert(rep) { continue; }
            // Sum count along rep + j*sig inside safe region
            let mut tot = 0u32;
            let (mut px, mut py) = rep;
            while py <= HM - 60 && px.abs() < HM - 20 {
                tot += self.count[at(px, py)] as u32;
                px += sx; py += sy;
            }
            let (mut px, mut py) = (rep.0 - sx, rep.1 - sy);
            while py >= -HM + 60 && px.abs() < HM - 20 {
                tot += self.count[at(px, py)] as u32;
                px -= sx; py -= sy;
            }
            if tot % 2 == 1 { odd += 1; }
        }
        odd
    }
    fn join(&mut self, a: Ant, i: usize) {
        self.joins += 1;
        let (mut b, mut j, mut done, mut ok) = (a, i, vec![], true);
        let len = self.bt.len();
        let s = if self.convex { -1 } else { 1 };
        let limit_y = FAR + 36 - 6 * self.lap;
        while b.1 * s < limit_y {
            match self.step(b, self.bt[j]) {
                None => { ok = false; break; }
                Some((c, new)) => { done.push((b, self.bt[j], new)); b = c; }
            }
            j = (j + 1) % len;
        }
        if ok && self.lap + 1 < self.m {
            let w = std::mem::take(&mut self.word);
            self.used += w.len();
            self.words.push(w);
            self.lap += 1;
            self.start();
            self.lap -= 1;
            self.word = self.words.pop().unwrap();
            self.used -= self.word.len();
        } else if ok {
            let (sx, sy) = self.sig;
            let good = self.seen.iter().rev().all(|&(x, y)| {
                if x > FAR || y * s > FAR { return true; }
                let (mut n, mut p, mut q) = (0u32, x + sx, y + sy);
                while q <= HM - 60 && p.abs() < HM { n += self.count[at(p, q)] as u32; p += sx; q += sy; }
                n % 2 == self.first[at(x, y)] as u32 - 1
            });
            if good {
                let trail_odd = self.count_trail_orbits();
                if !self.white_only || trail_odd == 0 {
                    let mut w = self.words.clone();
                    w.push(self.word.clone());
                    self.found.push((w, trail_odd));
                }
            }
        }
        while let Some((b, r, new)) = done.pop() { self.back(b, r, new); }
    }
    fn start(&mut self) {
        let (l, len) = (self.lap, self.a.track.len());
        let t = (l * self.a.w.t) % self.a.w.s;
        let h = l * self.a.w.h;
        let mut done = vec![];
        let mut p: Ant = ((FAR + 32) / self.a.w.s * self.a.w.s + t, h, self.a.w.d0);
        let mut f = 0;
        let (from, to) = if l == 0 { (0, 1 - self.a.w.s) } else { (REACH, -REACH) };
        loop {
            let base = p.0 - if f == 0 { 0 } else { done_x(&self.a, f) };
            if base < to { break; }
            if base <= from {
                let before = self.found.len();
                for i in 0..self.bt.len() {
                    let q = if self.convex { 1 } else { 3 };
                    if (self.b.track[i].2 + 4 - q) & 3 == p.2 { self.join(p, i); }
                }
                let r = self.a.w.word[f];
                if self.used < self.n {
                    if let Some((q, new)) = self.step(p, 1 - r) {
                        self.word.push(1 - r);
                        self.search(q, 0);
                        self.word.pop();
                        self.back(p, 1 - r, new);
                    }
                }
                if l == 0 {
                    for (w, tr) in &self.found[before..] {
                        let tag = if *tr == 0 { " *** WHITE TRAIL! ***" } else { "" };
                        println!(
                            "phA={f} trail_orbits={tr}{tag}: lens={:?} words={}",
                            w.iter().map(|x| x.len()).collect::<Vec<_>>(),
                            w.iter().map(|x| x.iter().map(|&t| if t == 1 { 'R' } else { 'L' }).collect::<String>()).collect::<Vec<_>>().join(" | ")
                        );
                    }
                }
            }
            let r = self.a.w.word[f];
            let k = at(p.0, p.1);
            let old = self.now[k];
            if p.0 > FAR + 4 && old != 0 { self.now[k] = 1 + (r ^ 1 ^ self.flip); }
            let Some((q, new)) = self.step(p, r) else { break };
            done.push((p, r, new, old));
            p = q;
            f = (f + 1) % len;
        }
        while let Some((b, r, new, old)) = done.pop() { self.back(b, r, new); self.now[at(b.0, b.1)] = old; }
    }
}

fn done_x(a: &Side, f: usize) -> i32 {
    let mut p: Ant = (0, 0, a.w.d0);
    for &r in &a.w.word[..f] { p = go(p, r); }
    p.0
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let convex = a[3] == "convex";
    let (s1, s2) = (Side::new(&a[1]), Side::new(&a[2]));
    assert!(s1.w.flip == s2.w.flip);
    let flip = s1.w.flip as u8;
    let z = (M * M) as usize;
    let n: usize = a[4].parse().unwrap();
    let m: i32 = a[5].parse().unwrap();
    let white_only = a.get(6).map_or(false, |s| s == "1" || s == "white");
    let sig = (m * if convex { -s2.w.h } else { s2.w.h }, m * s1.w.h);
    let bt = s2.w.word.clone();
    let mut s = S {
        a: s1, b: s2, m, lap: 0, used: 0, words: vec![], bt, convex, sig, n, flip, white_only,
        now: vec![0; z], first: vec![0; z], count: vec![0; z], seen: vec![], word: vec![],
        nodes: 0, joins: 0, found: vec![],
    };
    s.start();
    let n_white = s.found.iter().filter(|x| x.1 == 0).count();
    println!(
        "SUMMARY {} {} {} N={} m={} white_only={}: nodes={} joins={} corners={} (white_trail={})",
        a[1], a[2], a[3], s.n, s.m, white_only as u8, s.nodes, s.joins, s.found.len(), n_white
    );
}
