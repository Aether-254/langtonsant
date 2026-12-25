// All short words for a corner that is the same after m laps. No board, no window, no hashing.
//   ./words A B convex|concave N m [T]      N: turns of all m words together; with T (m = 1): test only this word
// For m = 1:
// One lap is: run along wall A, the word T of at most N turns, run along wall B. The lap before was the same, moved inwards by
// h_B along A and h_A across A. So the colour of a square before the lap is the parity of the visits of this lap to the
// squares p + sigma, p + 2 sigma, ... T starts with the first turn that differs from wall A. A turn is free on squares not yet
// seen in this lap and forced on the others. For m > 1 the m laps are done one after the other in the same way, and sigma is m
// times larger. Lap 2, 3, ... may leave wall A at most REACH columns before or behind the place where lap 1 left it.
// Rejection is exact; an accepted word still has to be run by a simulation (the far ends are not checked).
include!("../forward/wall.rs");
include!("side.rs");
const M: i32 = 600; const HM: i32 = 300; const FAR: i32 = 26; const REACH: i32 = 14;
fn at(x: i32, y: i32) -> usize { ((y + HM) * M + x + HM) as usize }
struct S { a: Side, b: Side, bt: Vec<u8>, m: i32, lap: i32, used: usize, words: Vec<Vec<u8>>, convex: bool, sig: (i32, i32), n: usize, flip: u8, now: Vec<u8>, first: Vec<u8>, count: Vec<u8>, seen: Vec<(i32, i32)>, word: Vec<u8>, only: Vec<u8>, nodes: u64, joins: u64, found: Vec<Vec<Vec<u8>>> }
type Ant = (i32, i32, usize);
fn go(a: Ant, right: u8) -> Ant { let d = (a.2 + 3 + 2 * right as usize) & 3; (a.0 + DX[d], a.1 + DY[d], d) }
impl S {
    fn step(&mut self, a: Ant, right: u8) -> Option<(Ant, bool)> {
        let k = at(a.0, a.1); let col = 1 + (right ^ 1 ^ self.flip); // 1 white, 2 black
        if self.now[k] != 0 && self.now[k] != col { return None; }
        let new = self.now[k] == 0; if new { self.first[k] = col; self.seen.push((a.0, a.1)); }
        self.now[k] = 3 - col; self.count[k] += 1; Some((go(a, right), new))
    }
    fn back(&mut self, a: Ant, right: u8, new: bool) {
        let k = at(a.0, a.1); self.count[k] -= 1;
        if new { self.now[k] = 0; self.seen.pop(); } else { self.now[k] = 1 + (right ^ 1 ^ self.flip); }
    }
    fn search(&mut self, a: Ant, old: u64) { // old: phases of wall B on which the ant already was one step ago
        self.nodes += 1; let len = self.bt.len(); let mut on = 0u64;
        let turn = if self.convex { 1 } else { 3 }; // heading on wall A to heading on wall B: left or right
        for i in 0..len { if (self.b.track[i].2 + 4 - turn) & 3 == a.2 { on |= 1 << i; if old >> i & 1 == 0 { self.join(a, i); } } }
        if self.used + self.word.len() >= self.n { return; }
        for right in [1, 0] {
            if !self.only.is_empty() && self.only[self.word.len()] != right { continue; }
            if let Some((b, new)) = self.step(a, right) {
                let mut next = 0; for i in 0..len { if on >> i & 1 == 1 && self.bt[i] == right { next |= 1 << ((i + 1) % len); } }
                self.word.push(right); self.search(b, next); self.word.pop(); self.back(a, right, new);
            }
        }
    }
    fn join(&mut self, a: Ant, i: usize) {
        self.joins += 1; let (mut b, mut j, mut done, mut ok) = (a, i, vec![], true); let len = self.bt.len(); let s = if self.convex { -1 } else { 1 };
        while b.1 * s < FAR + 24 - 10 * self.lap { // a little less far on every lap: the ends of the lap before are not regular
            match self.step(b, self.bt[j]) { None => { ok = false; break; } Some((c, new)) => { done.push((b, self.bt[j], new)); b = c; } } j = (j + 1) % len; }
        if ok && self.lap + 1 < self.m {
            let w = std::mem::take(&mut self.word); self.used += w.len(); self.words.push(w); self.lap += 1;
            self.start();
            self.lap -= 1; self.word = self.words.pop().unwrap(); self.used -= self.word.len();
        } else if ok {
            let (sx, sy) = self.sig; let good = self.seen.iter().rev().all(|&(x, y)| {
                if x > FAR || y * s > FAR { return true; } // the far ends, where the runs were started and stopped
                let (mut n, mut p, mut q) = (0u32, x + sx, y + sy); while q <= HM - 60 && p.abs() < HM { n += self.count[at(p, q)] as u32; p += sx; q += sy; }
                n % 2 == self.first[at(x, y)] as u32 - 1 });
            if good { let mut w = self.words.clone(); w.push(self.word.clone()); self.found.push(w); }
        }
        while let Some((b, r, new)) = done.pop() { self.back(b, r, new); }
    }
}
impl S {
    /// Run in along wall A and leave it at every possible turn.
    fn start(&mut self) {
        let (l, len) = (self.lap, self.a.track.len()); let t = (l * self.a.w.t) % self.a.w.s; let h = l * self.a.w.h; let mut done = vec![];
        let mut p: Ant = ((FAR + 20) / self.a.w.s * self.a.w.s + t, h, self.a.w.d0); let mut f = 0;
        let (from, to) = if l == 0 { (0, 1 - self.a.w.s) } else { (REACH, -REACH) }; // the pose at the start of a period lies in this range
        loop {
            let base = p.0 - if f == 0 { 0 } else { done_x(&self.a, f) };
            if base < to { break; }
            if base <= from {
                let before = self.found.len();
                if self.only.is_empty() { for i in 0..self.bt.len() { let q = if self.convex { 1 } else { 3 }; if (self.b.track[i].2 + 4 - q) & 3 == p.2 { self.join(p, i); } } } // T empty
                let r = self.a.w.word[f];
                if (self.only.is_empty() || self.only[0] != r) && self.used < self.n { if let Some((q, new)) = self.step(p, 1 - r) { self.word.push(1 - r); self.search(q, 0); self.word.pop(); self.back(p, 1 - r, new); } }
                if l == 0 { for w in &self.found[before..] { println!("leaves wall A before turn {f} of its word: {:?} turns {}", w.iter().map(|x| x.len()).collect::<Vec<_>>(), w.iter().map(|x| x.iter().map(|&t| if t == 1 { 'R' } else { 'L' }).collect::<String>()).collect::<Vec<_>>().join(" | ")); } }
            }
            let r = self.a.w.word[f]; let k = at(p.0, p.1); let old = self.now[k];
            // Far from the corner the squares are not regular, because laps start there. They are set as the wall needs them.
            if p.0 > FAR + 4 && old != 0 { self.now[k] = 1 + (r ^ 1 ^ self.flip); }
            let Some((q, new)) = self.step(p, r) else { break }; done.push((p, r, new, old)); p = q; f = (f + 1) % len;
        }
        while let Some((b, r, new, old)) = done.pop() { self.back(b, r, new); self.now[at(b.0, b.1)] = old; }
    }
}
/// Column of the pose f relative to the start of its period.
fn done_x(a: &Side, f: usize) -> i32 { { let mut p: Ant = (0, 0, a.w.d0); for &r in &a.w.word[..f] { p = go(p, r); } p.0 } }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let convex = a[3] == "convex"; let only: Vec<u8> = a.get(6).map_or(vec![], |t| t.bytes().map(|c| (c == b'R') as u8).collect());
    let (s1, s2) = (Side::new(&a[1]), Side::new(&a[2])); assert!(s1.w.flip == s2.w.flip); let flip = s1.w.flip as u8; let z = (M * M) as usize;
    // Turns in the words of side.rs are real turns of this (possibly mirrored) world: 1 right, 0 left.
    let m: i32 = a[5].parse().unwrap(); let sig = (m * if convex { -s2.w.h } else { s2.w.h }, m * s1.w.h); let (bt, n) = (s2.w.word.clone(), if only.is_empty() { a[4].parse().unwrap() } else { only.len() });
    let mut s = S { a: s1, b: s2, m, lap: 0, used: 0, words: vec![], bt, convex, sig, n, flip, now: vec![0; z], first: vec![0; z], count: vec![0; z], seen: vec![], word: vec![], only, nodes: 0, joins: 0, found: vec![] };
    s.start();
    println!("SUMMARY {} {} {} up to {} turns, m = {m}: {} nodes, {} joins, {} corners", a[1], a[2], a[3], s.n, s.nodes, s.joins, s.found.len());
}
