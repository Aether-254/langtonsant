// Fast Langton's ant with an exact highway test and a wall score.
// White: turn right, black: turn left, flip, step. Heading 0 N,1 E,2 S,3 W. x east, y north.
#![allow(dead_code)]
pub const W: usize = 1024;
pub const MID: i32 = (W as i32 / 2) * W as i32 + W as i32 / 2;
pub const D: [i32; 4] = [W as i32, 1, -(W as i32), -1];
pub type P = (i32, i32);
pub fn ix(p: P) -> i32 { MID + p.1 * W as i32 + p.0 }
pub fn xy(i: i32) -> P { (i % W as i32 - W as i32 / 2, i / W as i32 - W as i32 / 2) }

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Fate { Highway, Long, Edge }

pub struct Sim {
    pub g: Vec<u8>,        // bit0 black now, bit1 already read
    pub fresh: Vec<i32>,   // cells in the order of their first read
    pub nf: usize,
    pub steps: u64,        // steps at the end of the run
    pub score: u32,        // number of sampled 64-turn windows that are V-periodic
    pub bb: [i32; 4],      // box of start squares and sampled positions
    wall: Vec<u32>,
    start: Vec<i32>,
    end: (i32, usize),     // ant and heading at the end of run()
}
impl Sim {
    pub fn new() -> Sim {
        let v = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
        let mut s = Sim { g: vec![0; W * W], fresh: vec![0; 1 << 21], nf: 0, steps: 0, score: 0, bb: [0; 4], wall: vec![], start: vec![], end: (MID, 0) };
        s.with_wall(v); s
    }
    pub fn with_wall(&mut self, v: &str) {
        let mut x: u32 = 0;
        for c in v.bytes() { x = x << 1 | (c == b'L') as u32; }
        self.wall = (0..32).map(|r| x.rotate_left(r)).collect();
    }
    fn clear(&mut self) {
        for k in 0..self.nf { self.g[self.fresh[k] as usize] = 0 }
        for k in 0..self.start.len() { self.g[self.start[k] as usize] = 0 }
        self.nf = 0;
    }
    /// Run from the ant at the middle facing north. cap = maximal number of steps.
    pub fn run(&mut self, black: &[P], cap: u64) -> Fate { self.run_from(black, (0, 0), 0, cap) }
    pub fn run_from(&mut self, black: &[P], a: P, h0: usize, cap: u64) -> Fate {
        self.clear();
        self.start = black.iter().map(|&p| ix(p)).collect();
        let mut bb = [a.0, a.0, a.1, a.1];
        for &p in black {
            self.g[ix(p) as usize] = 1;
            bb = [bb[0].min(p.0), bb[1].max(p.0), bb[2].min(p.1), bb[3].max(p.1)];
        }
        let (mut i, mut h) = (ix(a), h0);
        let (mut t, mut nf, mut w) = (0u64, 0usize, 0u64);
        let (mut lasti, mut lasth, mut lastd, mut same) = (i, h, 0i32, 0u32);
        self.score = 0;
        let mut fate = Fate::Long;
        let mut trail = [0i32; 104];
        while t < cap {
            let rec = same >= 2;
            for k in 0..104 {
                unsafe {
                    let c = *self.g.get_unchecked(i as usize);
                    *self.fresh.get_unchecked_mut(nf) = i;
                    nf += (c < 2) as usize;
                    *self.g.get_unchecked_mut(i as usize) = (c ^ 1) | 2;
                    if rec { trail[k] = i; }
                    let b = (c & 1) as usize;
                    w = w << 1 | b as u64;
                    h = (h + 1 + 2 * b) & 3;
                    i += *D.get_unchecked(h);
                }
                if k & 31 == 31 && w as u32 == (w >> 32) as u32 && self.wall.contains(&(w as u32)) { self.score += 1; }
            }
            t += 104;
            let (x, y) = xy(i);
            bb = [bb[0].min(x - 30), bb[1].max(x + 30), bb[2].min(y - 30), bb[3].max(y + 30)];
            let d = i - lasti;
            let diag = d.abs() == 2 * W as i32 + 2 || d.abs() == 2 * W as i32 - 2;
            if diag && h == lasth { same = if d == lastd { same + 1 } else { 1 } } else { same = 0 }
            if rec && same >= 3 && self.is_highway(&trail, d, bb) { fate = Fate::Highway; break; }
            lasti = i; lasth = h; lastd = d;
            if x.abs().max(y.abs()) > W as i32 / 2 - 110 || nf + 200 > self.fresh.len() { fate = Fate::Edge; break; }
        }
        self.nf = nf; self.steps = t; self.bb = bb; self.end = (i, h);
        fate
    }
    /// Exact: board before the block and board after it agree after the shift d on all rays from the block.
    fn is_highway(&self, trail: &[i32; 104], d: i32, bb: [i32; 4]) -> bool {
        let mut cells = trail.to_vec();
        cells.sort_unstable();
        let odd = |z: i32| (cells.partition_point(|&c| c <= z) - cells.partition_point(|&c| c < z)) & 1;
        let mut k = 0;
        while k < 104 {
            let z = cells[k];
            let mut q = z;
            loop {
                let (x, y) = xy(q);
                if x < bb[0] - 110 || x > bb[1] + 110 || y < bb[2] - 110 || y > bb[3] + 110 { break; }
                if q < 0 || (q + d) < 0 || q as usize >= W * W || (q + d) as usize >= W * W { return false; }
                if x.abs() > W as i32 / 2 - 4 { return false; }
                let before = (self.g[q as usize] & 1) as usize ^ odd(q);
                if before != (self.g[(q + d) as usize] & 1) as usize { return false; }
                q += d;
            }
            while k < 104 && cells[k] == z { k += 1; }
        }
        true
    }
    /// Go on for n more steps after run() (only to list more first reads).
    pub fn more(&mut self, n: usize) {
        let (mut i, mut h) = self.end;
        for _ in 0..n {
            let c = self.g[i as usize];
            if c < 2 { self.fresh[self.nf] = i; self.nf += 1; }
            self.g[i as usize] = (c ^ 1) | 2;
            h = (h + 1 + 2 * (c & 1) as usize) & 3; i += D[h];
            let (x, y) = xy(i); if x.abs().max(y.abs()) > W as i32 / 2 - 5 { break; }
        }
        self.end = (i, h);
    }
    pub fn fresh_cells(&self) -> impl Iterator<Item = P> + '_ { self.fresh[..self.nf].iter().map(|&i| xy(i)) }
}
/// Undo steps from (board, ant, heading); return (minimal population, steps back, board, ant, heading there).
pub fn back(black: &[P], a: P, h: usize, max: usize, giveup: usize) -> (usize, usize, Vec<P>, P, usize) {
    use std::collections::HashSet;
    let mut b: HashSet<P> = black.iter().cloned().collect();
    let (mut p, mut h) = (a, h);
    let dd: [P; 4] = [(0, 1), (1, 0), (0, -1), (-1, 0)];
    let mut best = (b.len(), 0, black.to_vec(), p, h);
    for t in 1..=max {
        p = (p.0 - dd[h].0, p.1 - dd[h].1);
        if b.remove(&p) { h = (h + 3) & 3 } else { b.insert(p); h = (h + 1) & 3 }
        if b.len() < best.0 { best = (b.len(), t, b.iter().cloned().collect(), p, h) }
        if b.len() > giveup { break; }
    }
    best
}
/// Put the ant at the origin facing north.
pub fn norm(b: &[P], a: P, h: usize) -> Vec<P> {
    let mut v: Vec<P> = b.iter().map(|&(x, y)| {
        let (mut x, mut y) = (x - a.0, y - a.1);
        for _ in 0..h { let t = (-y, x); x = t.0; y = t.1; }  // quarter turn left per heading
        (x, y)
    }).collect();
    v.sort(); v
}
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) }
    pub fn below(&mut self, n: usize) -> usize { ((self.next() >> 32) as usize * n) >> 32 }
    pub fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
}
pub fn show(b: &[P]) -> String { format!("[{}]", b.iter().map(|p| format!("[{},{}]", p.0, p.1)).collect::<Vec<_>>().join(",")) }

/// L ants run side by side (the processor waits less). Same rules and same highway test as Sim.
pub const L: usize = 3;
pub struct Lanes {
    pub s: Vec<Sim>,
    i: [i32; L], h: [u32; L], w: [u64; L], nf: [usize; L],
    t: [u64; L], n32: [u32; L],
    last: [(i32, u32, i32, u32); L], bb: [[i32; 4]; L],
    pub steps: u64,
}
#[derive(Clone, Copy, Debug)]
pub struct Out { pub fate: Fate, pub steps: u64, pub n32: u32, pub n64: u32, pub nf: usize }
impl Lanes {
    pub fn new() -> Lanes {
        Lanes { s: (0..L).map(|_| Sim::new()).collect(), i: [MID; L], h: [0; L], w: [0; L], nf: [0; L], t: [0; L], n32: [0; L], last: [(MID, 0, 0, 0); L], bb: [[0; 4]; L], steps: 0 }
    }
    pub fn start(&mut self, l: usize, black: &[P]) {
        let s = &mut self.s[l];
        s.nf = self.nf[l]; // also when the lane is stopped in the middle of a run
        s.clear();
        s.start = black.iter().map(|&p| ix(p)).collect();
        let mut bb = [0; 4];
        for &p in black { s.g[ix(p) as usize] = 1; bb = [bb[0].min(p.0), bb[1].max(p.0), bb[2].min(p.1), bb[3].max(p.1)]; }
        s.score = 0;
        self.i[l] = MID; self.h[l] = 0; self.w[l] = 0; self.nf[l] = 0; self.t[l] = 0; self.n32[l] = 0;
        self.last[l] = (MID, 0, 0, 0); self.bb[l] = bb;
    }
    /// 104 steps for all lanes; done(l, out) is Some for lanes that ended. stop = score that ends a run.
    pub fn block(&mut self, cap: u64, stop: u32) -> [Option<Out>; L] {
        // heading kept as 16*h so that the shift count (taken mod 64) picks the 16-bit step
        const T: u64 = (W as u64) | 1 << 16 | (((-(W as i32)) as u16 as u64) << 32) | ((-1i16) as u16 as u64) << 48;
        macro_rules! three { ($a:expr) => {{
            let a: usize = $a;
            let gp = [self.s[a].g.as_mut_ptr(), self.s[a + 1].g.as_mut_ptr(), self.s[a + 2].g.as_mut_ptr()];
            let fp = [self.s[a].fresh.as_mut_ptr(), self.s[a + 1].fresh.as_mut_ptr(), self.s[a + 2].fresh.as_mut_ptr()];
            unsafe {
                let (mut p0, mut p1, mut p2) = (gp[0].add(self.i[a] as usize), gp[1].add(self.i[a + 1] as usize), gp[2].add(self.i[a + 2] as usize));
                let (mut h0, mut h1, mut h2) = (self.h[a] as u64 * 16, self.h[a + 1] as u64 * 16, self.h[a + 2] as u64 * 16);
                let (mut w0, mut w1, mut w2) = (self.w[a], self.w[a + 1], self.w[a + 2]);
                let (mut f0, mut f1, mut f2) = (fp[0].add(self.nf[a]), fp[1].add(self.nf[a + 1]), fp[2].add(self.nf[a + 2]));
                macro_rules! one { ($p:ident, $h:ident, $w:ident, $f:ident, $g:expr) => {
                    let c = *$p as u64;
                    *$f = $p.offset_from($g) as i32;
                    $f = $f.add((c < 2) as usize);
                    *$p = ((c ^ 1) | 2) as u8;
                    let b = c & 1;
                    $w = $w * 2 + b;
                    $h = $h.wrapping_add(16 + 32 * b);
                    $p = $p.offset(T.wrapping_shr($h as u32) as i16 as isize);
                } }
                for m in [32usize, 32, 32, 8] {
                    for _ in 0..m {
                        one!(p0, h0, w0, f0, gp[0]); one!(p1, h1, w1, f1, gp[1]); one!(p2, h2, w2, f2, gp[2]);
                    }
                    if m == 32 { for (l, w) in [(a, w0), (a + 1, w1), (a + 2, w2)] {
                        let x = w as u32;
                        if self.s[l].wall.contains(&x) { self.n32[l] += 1; if x == (w >> 32) as u32 { self.s[l].score += 1 } }
                    } }
                }
                self.i[a] = p0.offset_from(gp[0]) as i32; self.i[a + 1] = p1.offset_from(gp[1]) as i32; self.i[a + 2] = p2.offset_from(gp[2]) as i32;
                self.h[a] = (h0 / 16 & 3) as u32; self.h[a + 1] = (h1 / 16 & 3) as u32; self.h[a + 2] = (h2 / 16 & 3) as u32;
                self.w[a] = w0; self.w[a + 1] = w1; self.w[a + 2] = w2;
                self.nf[a] = f0.offset_from(fp[0]) as usize; self.nf[a + 1] = f1.offset_from(fp[1]) as usize; self.nf[a + 2] = f2.offset_from(fp[2]) as usize;
            }
        }} }
        let mut a = 0; while a < L { three!(a); a += 3 }
        self.steps += 104 * L as u64;
        let mut out = [None; L];
        for l in 0..L {
            self.t[l] += 104;
            let (x, y) = xy(self.i[l]);
            let b = &mut self.bb[l];
            *b = [b[0].min(x - 30), b[1].max(x + 30), b[2].min(y - 30), b[3].max(y + 30)];
            let (li, lh, ld, mut same) = self.last[l];
            let d = self.i[l] - li;
            let diag = d.abs() == 2 * W as i32 + 2 || d.abs() == 2 * W as i32 - 2;
            if diag && self.h[l] == lh { same = if d == ld { same + 1 } else { 1 } } else { same = 0 }
            self.last[l] = (self.i[l], self.h[l], d, same);
            let mut fate = None;
            if same >= 2 {
                let mut trail = [0i32; 104];
                let i0 = self.i[l];
                for k in 0..104 {
                    let s = &mut self.s[l];
                    let p = self.i[l] as usize; let c = s.g[p];
                    trail[k] = p as i32;
                    if c < 2 { s.fresh[self.nf[l]] = p as i32; self.nf[l] += 1 }
                    s.g[p] = (c ^ 1) | 2;
                    let b = (c & 1) as u32; self.w[l] = self.w[l] << 1 | b as u64;
                    self.h[l] = (self.h[l] + 1 + 2 * b) & 3; self.i[l] += D[self.h[l] as usize];
                }
                self.t[l] += 104;
                let (x, y) = xy(self.i[l]); let b = &mut self.bb[l];
                *b = [b[0].min(x - 30), b[1].max(x + 30), b[2].min(y - 30), b[3].max(y + 30)];
                if self.i[l] - i0 == d && self.h[l] == self.last[l].1 && self.s[l].is_highway(&trail, d, self.bb[l]) { fate = Some(Fate::Highway) }
                self.last[l] = (self.i[l], self.h[l], self.i[l] - i0, if self.i[l] - i0 == d { same } else { 0 });
            }
            let (x, y) = xy(self.i[l]);
            if fate.is_none() && (self.t[l] >= cap || self.s[l].score >= stop) { fate = Some(Fate::Long) }
            if fate.is_none() && (x.abs().max(y.abs()) > W as i32 / 2 - 220 || self.nf[l] + 400 > self.s[l].fresh.len()) { fate = Some(Fate::Edge) }
            if let Some(fate) = fate {
                self.s[l].nf = self.nf[l]; self.s[l].steps = self.t[l]; self.s[l].bb = self.bb[l];
                out[l] = Some(Out { fate, steps: self.t[l], n32: self.n32[l], n64: self.s[l].score, nf: self.nf[l] });
            }
        }
        out
    }
}
