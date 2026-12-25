// turns k flips popcap J adds seconds boards.txt out
// Take each spiral start, go to the last time its board has <= popcap squares, and walk back. At up to `flips` moments
// flip the square just left (= a wrong turn on the way back). Follow every such past for at most J steps after the last
// wrong turn, while it has <= popcap squares. If the past meets <= k squares, run that board forward (each board once).
// adds = 1: also boards with <= k-1 squares plus one square anywhere the ant reads in 6000 steps.
mod ant;
use ant::*;
use std::collections::HashSet;
use std::io::Write;
use std::time::Instant;
struct T { g: Vec<u8>, log: Vec<i32>, base: Vec<i32>, k: usize, flips: usize, cap: usize, j: usize, found: HashSet<Vec<P>>, new: Vec<Vec<P>>, walks: u64, cut: u64, ok: u64 }
impl T {
    fn board(&self, i: i32, h: usize) -> Vec<P> {
        let mut v: Vec<i32> = self.base.iter().chain(self.log.iter()).cloned().filter(|&q| self.g[q as usize] == 1).collect();
        v.sort_unstable(); v.dedup();
        norm(&v.iter().map(|&q| xy(q)).collect::<Vec<_>>(), xy(i), h)
    }
    fn rec(&mut self, mut i: i32, mut h: usize, mut n: usize, lev: usize, steps: usize) {
        self.walks += 1;
        let l0 = self.log.len();
        let mut best = if lev > 0 { (n, 0usize, i, h) } else { (usize::MAX, 0, i, h) };
        for t in 1..=steps {
            i -= D[h];
            if i < 0 || i as usize >= W * W { self.cut += 1; break; }
            let c = self.g[i as usize];
            if lev < self.flips { self.rec(i, if c == 1 { (h + 1) & 3 } else { (h + 3) & 3 }, n, lev + 1, self.j); }
            self.log.push(i); self.g[i as usize] ^= 1;
            if c == 1 { n -= 1; h = (h + 3) & 3 } else { n += 1; h = (h + 1) & 3 }
            if lev > 0 { if n < best.0 { best = (n, t, i, h) } if n > self.cap { break; } if t == steps { self.cut += 1 } }
        }
        while self.log.len() > l0 + if best.0 <= self.k { best.1 } else { 0 } { let q = self.log.pop().unwrap(); self.g[q as usize] ^= 1; }
        if best.0 <= self.k {
            self.ok += 1;
            let b = self.board(best.2, best.3);
            if self.found.insert(b.clone()) { self.new.push(b); }
            while self.log.len() > l0 { let q = self.log.pop().unwrap(); self.g[q as usize] ^= 1; }
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let n = |i: usize| a[i].parse::<usize>().unwrap();
    let (k, flips, cap, j, adds, secs) = (n(1), n(2), n(3), n(4), n(5), n(6) as f64);
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[8]).unwrap();
    let mut s = Sim::new();
    let mut t = T { g: vec![0; W * W], log: vec![], base: vec![], k, flips, cap, j, found: HashSet::new(), new: vec![], walks: 0, cut: 0, ok: 0 };
    let t0 = Instant::now(); let (mut fw, mut hits, mut unres, mut fadd, mut hadd) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut done = 0; let mut orbits: HashSet<Vec<P>> = HashSet::new(); let mut hist = std::collections::BTreeMap::new();
    let mut spiral = |s: &Sim, b: &[P], how: &str, out: &mut std::fs::File, orbits: &mut HashSet<Vec<P>>| {
        let b: Vec<P> = b.iter().cloned().filter(|&p| s.g[ix(p) as usize] & 2 != 0).collect();
        let r = back(&b, (0, 0), 0, 20000, 200); let w = norm(&r.2, r.3, r.4);
        if orbits.insert(w.clone()) { *hist.entry(r.0).or_insert(0) += 1; writeln!(out, "{} {} {}", r.0, how, show(&w)).unwrap(); if r.0 < 12 { println!("FOUND {} {}", r.0, show(&w)); } }
    };
    for line in std::fs::read_to_string(&a[7]).unwrap().lines() {
        if t0.elapsed().as_secs_f64() > secs { break; }
        let v: Vec<i32> = line.split(' ').last().unwrap().trim_matches(|c| c == '[' || c == ']').split(|c| c == ',' || c == '[' || c == ']').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        let b0: Vec<P> = v.chunks(2).map(|c| (c[0], c[1])).collect();
        // forward to the last time with <= cap squares
        let mut g = vec![0u8; W * W]; for &p in &b0 { g[ix(p) as usize] = 1 }
        let (mut i, mut h, mut m) = (MID, 0usize, b0.len()); let mut touched: Vec<i32> = b0.iter().map(|&p| ix(p)).collect(); let mut last = 0;
        for pass in 0..2 {
            if pass == 1 { g.fill(0); for &p in &b0 { g[ix(p) as usize] = 1 } i = MID; h = 0; m = b0.len(); }
            let end = if pass == 0 { 6000 } else { last };
            for u in 1..=end { let c = g[i as usize]; if pass == 1 { touched.push(i); } g[i as usize] ^= 1; if c == 1 { m -= 1; h = (h + 3) & 3 } else { m += 1; h = (h + 1) & 3 } i += D[h]; if pass == 0 && m <= cap { last = u } }
        }
        t.g = g; t.base = touched; t.log.clear();
        t.rec(i, h, m, 0, last + j);
        done += 1;
        for b in std::mem::take(&mut t.new) {
            fw += 1; let f = s.run(&b, 40000);
            if s.score >= 150 { hits += 1; spiral(&s, &b, "flip", &mut out, &mut orbits); } else if f != Fate::Highway { unres += 1; }
            if adds == 1 && b.len() < k {
                s.run(&b, 6000); let fr: Vec<P> = s.fresh_cells().skip(1).collect();
                for q in fr { if b.contains(&q) { continue; } let mut c = b.clone(); c.push(q); c.sort(); if t0.elapsed().as_secs_f64() > secs { break; }
                    fadd += 1; let f = s.run(&c, 40000); if s.score >= 150 { hadd += 1; spiral(&s, &c, "add", &mut out, &mut orbits); } else if f != Fate::Highway { unres += 1; } }
            }
        }
    }
    println!("k {} flips {} popcap {} J {} adds {}: starts done {} seconds {:.0} pasts {} cut at J {} pasts with <= k {} boards run {} spirals {} | plus one square: run {} spirals {} | unresolved {} | distinct orbits by smallest board {:?}",
        k, flips, cap, j, adds, done, t0.elapsed().as_secs_f64(), t.walks, t.cut, t.ok, fw, hits, fadd, hadd, unres, hist);
}
