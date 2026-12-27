// All corners that repeat every lap (m = 1), by turn word: no board, no window.
// convex:  eastbound wall A = ... B B B, outgoing southbound wall = any fixed row of pieces B, X_0 .. X_kmax.
// concave: eastbound wall A = ... P P P (P = B or X_k, given), outgoing northbound wall = B B B ... (control)
// usage: cornerwords convex|concave N [a=B kmax=3 tail=LINE prune=2 threads=5 secs=1e9 show=20]
//
// The lap before is this lap moved back by sigma = (1,1) (convex) or (-1,1) (concave). So a square q has been visited, before this lap, by
// what this lap does at q + sigma, q + 2 sigma, ...; the farthest first. Hence: on every line along sigma, the turns of one lap, taken from
// the outermost square inwards (and in time order on one square), must alternate and start with R. (tail=c: with L on the line c, that is
// one endless black line outside.) A "clash" is a place on a line where this fails. Later visits can only mend a clash by
// falling between its two squares or on its outer square.
// Pruning (n = turns left, v = line of the ant; v changes by 1 per turn): a turn mends at most one clash. The outgoing wall, if it
// starts on line e, only touches lines >= e - OFF. So for the true e: the clashes on lines < e - OFF must all be visited before the end.
// If the lowest of them is c, that takes (v - c) + (e - c) turns at least, and at least as many turns as there are such clashes.
// If for no e reachable this fits into n, the branch is dead.
// Second rule (convex, tried when n is 6, 10, 14, 18 or 22): for every end (xe, ye) within n turns, the outgoing wall only touches squares with
// xe - 1 <= x <= xe + 3 and y <= ye + 1. A clash whose gap has no such square must be visited by the ant before the end: there are at most n of these,
// and |here - gap| + |gap - end| <= n for each. If no end is left, the branch is dead.
use std::sync::{atomic::*, Mutex};
use std::time::Instant;
const DX: [i32; 4] = [0, 1, 0, -1]; const DY: [i32; 4] = [1, 0, -1, 0];
const H: i32 = 128; const W: usize = 256; const LO: i32 = -86; // lines below LO + 20 are the far end of wall A, which is cut off
#[derive(Clone)]
struct S { convex: bool, off: i32, cnt: Vec<u8>, first: Vec<bool>, mask: Vec<[u64; 4]>, clash: Vec<i8>, tail: i32, total: i32 }
fn hi(m: &[u64; 4], below: usize) -> Option<usize> { // greatest set bit < below
    let mut w = below >> 6; let mut v = if w < 4 { m[w] & ((1u64 << (below & 63)) - 1) } else { 0 }; if w >= 4 { w = 3; v = m[3]; }
    loop { if v != 0 { return Some(w * 64 + 63 - v.leading_zeros() as usize); } if w == 0 { return None; } w -= 1; v = m[w]; } }
fn lo(m: &[u64; 4], above: usize) -> Option<usize> { // least set bit > above
    let a = above + 1; let mut w = a >> 6; if w >= 4 { return None; } let mut v = m[w] & (!0u64 << (a & 63));
    loop { if v != 0 { return Some(w * 64 + v.trailing_zeros() as usize); } w += 1; if w == 4 { return None; } v = m[w]; } }
impl S {
    fn line(&self, x: i32, y: i32) -> i32 { if self.convex { x - y } else { x + y } }
    fn key(&self, x: i32, y: i32) -> (usize, usize) { ((self.line(x, y) + H) as usize, (if self.convex { x } else { y } + H) as usize) } // line, how far out
    fn last(&self, i: usize) -> bool { self.first[i] ^ (self.cnt[i] & 1 == 0) } // true = R
    fn g(&self, l: usize, o: Option<usize>, i: Option<usize>) -> i32 { match (o, i) { (_, None) => 0,
        (None, Some(i)) => (self.first[l * W + i] == (l as i32 - H == self.tail)) as i32, (Some(o), Some(i)) => (self.last(l * W + o) == self.first[l * W + i]) as i32 } }
    fn around(&self, l: usize, s: usize) -> i32 { let o = lo(&self.mask[l], s); let i = hi(&self.mask[l], s); if self.cnt[l * W + s] == 0 { self.g(l, o, i) } else { self.g(l, o, Some(s)) + self.g(l, Some(s), i) } }
    fn turn(&self, l: usize, s: usize) -> Option<bool> { let i = l * W + s; if self.cnt[i] == 0 { None } else { Some(!self.last(i)) } } // forced turn
    fn add(&mut self, l: usize, s: usize, t: bool) { let b = self.around(l, s); let i = l * W + s; if self.cnt[i] == 0 { self.first[i] = t; self.mask[l][s >> 6] |= 1 << (s & 63); } self.cnt[i] += 1; let d = self.around(l, s) - b; self.clash[l] += d as i8; self.total += d; }
    fn del(&mut self, l: usize, s: usize) { let b = self.around(l, s); let i = l * W + s; self.cnt[i] -= 1; if self.cnt[i] == 0 { self.mask[l][s >> 6] &= !(1 << (s & 63)); } let d = self.around(l, s) - b; self.clash[l] += d as i8; self.total += d; }
    fn word(&mut self, w: &[bool], p: (i32, i32, usize), log: &mut Vec<(usize, usize)>) -> Option<(i32, i32, usize)> { let (mut x, mut y, mut d) = p;
        for &t in w { let (l, s) = self.key(x, y); if let Some(f) = self.turn(l, s) { if f != t { return None; } } self.add(l, s, t); log.push((l, s)); d = (d + if t { 1 } else { 3 }) & 3; x += DX[d]; y += DY[d]; } Some((x, y, d)) }
    fn undo(&mut self, log: &mut Vec<(usize, usize)>, n: usize) { while log.len() > n { let (l, s) = log.pop().unwrap(); self.del(l, s); } }
    fn total_near(&self) -> i32 { (LO + 20..H).map(|c| self.clash[(c + H) as usize] as i32).sum() }
    fn low(&self) -> i32 { (LO + 20..H).find(|c| self.clash[(c + H) as usize] != 0).unwrap_or(H) }
}
fn xk(k: usize) -> Vec<bool> { format!("RRRRL{}RRRR{}LLLL{}RLLRRRRLLRLRRRRLLLLRLLRLRRL", "RRLL".repeat(k), "LLRR".repeat(k), "RRLL".repeat(k)).chars().map(|c| c == 'R').collect() }
struct Ctx { ps: Vec<(String, Vec<bool>)>, nb: usize, prune: bool, prune2: bool, found: Mutex<Vec<String>>, nfound: AtomicU64, show: usize, stop: AtomicBool, t0: Instant, secs: f64 }
fn close(c: &Ctx, s: &mut S, p: (i32, i32, usize), top: i32, word: &str, row: &mut Vec<usize>, log: &mut Vec<(usize, usize)>) {
    // lines below (start of the next piece) - off are final
    let v = s.line(p.0, p.1); if s.low() < v - s.off { return; }
    if v - s.off > top { // from here on only wall squares, and every row of pieces is a wall
        c.nfound.fetch_add(1, Ordering::Relaxed); let mut f = c.found.lock().unwrap(); if f.len() < c.show { let r: Vec<&str> = row.iter().map(|&i| &c.ps[i].0[..]).collect(); let l = format!("CORNER turns={} word={} row={}", word.len(), if word.is_empty() { "-" } else { word }, r.join(" ")); f.push(l); } return; }
    for i in 0..c.nb { let n = log.len(); let w = &c.ps[i].1; if let Some(q) = s.word(w, p, log) { row.push(i); close(c, s, q, top, word, row, log); row.pop(); } s.undo(log, n); }
}
fn alive(s: &S, v: i32, n: i32) -> bool {
    let c = s.low(); if c == H { return true; }
    // e <= c + off: no clash has to be visited
    if v - (c + s.off) <= n { return true; }
    // else e >= c + off + 1
    let mut k = 0; let mut e = c + s.off + 1; k += s.clash[(c + H) as usize] as i32;
    loop { if (v - c) + (e - c) > n || k > n { return false; } if (v - c) + (e - c) <= n && k <= n { return true; } e += 1; k += s.clash[(e - s.off - 1 + H) as usize] as i32; }
}
fn alive2(s: &S, x: i32, y: i32, n: i32) -> bool {
    let mut cl: [(i32, i32, i32); 64] = [(0, 0, 0); 64]; let mut k = 0; // line, least x, greatest x of the gap
    let mut left = s.total_near(); let mut c = LO + 20; while left > 0 && c < H { let l = (c + H) as usize; let mut z = s.clash[l] as i32; left -= z;
        let mut o: Option<usize> = None; let mut i = hi(&s.mask[l], 255);
        while z > 0 { let Some(j) = i else { break }; if s.g(l, o, Some(j)) == 1 { if k == 64 { return true; } cl[k] = (c, j as i32 - H + 1, o.map_or(120, |o| o as i32 - H)); k += 1; z -= 1; } o = i; i = hi(&s.mask[l], j); }
        c += 1; }
    let cl = &cl[..k];
    // least distance from (px, py) to the squares (q, q - c), lo <= q <= hi
    let dist = |px: i32, py: i32, g: &(i32, i32, i32)| -> i32 { let (a, b) = (px.min(py + g.0), px.max(py + g.0)); if g.2 < a { a + b - 2 * g.2 } else if g.1 > b { 2 * g.1 - a - b } else { b - a } };
    for dx in -n..=n { let r = n - dx.abs(); for dy in -r..=r { let (xe, ye) = (x + dx, y + dy); let mut m = 0;
        if cl.iter().all(|g| { let (p, q) = (g.1.max(xe - 1), g.2.min(xe + 3)); if p <= q && p - g.0 <= ye + 1 { return true; } m += 1; m <= n && dist(x, y, g) + dist(xe, ye, g) <= n }) { return true; } } }
    false
}
struct Run<'a> { c: &'a Ctx, s: S, n: i32, word: String, log: Vec<(usize, usize)>, nodes: u64, split: i32, jobs: Vec<String>, a: usize, enddir: usize }
impl<'a> Run<'a> {
    fn go(&mut self, x: i32, y: i32, d: usize, top: i32) {
        self.nodes += 1; let used = self.word.len() as i32;
        if used == self.split { self.jobs.push(self.word.clone()); return; }
        if self.nodes & 0xfffff == 0 && self.c.t0.elapsed().as_secs_f64() > self.c.secs { self.c.stop.store(true, Ordering::Relaxed); }
        if self.c.stop.load(Ordering::Relaxed) { return; }
        // the same corner, one piece of wall A later
        let aw = &self.c.ps[self.a].1; if used as usize == aw.len() && aw.iter().zip(self.word.bytes()).all(|(a, b)| *a == (b == b'R')) { return; }
        if d == self.enddir && self.split < 0 { let mut log = std::mem::take(&mut self.log); let w = self.word.clone(); let n = log.len(); let t2 = top.max(self.s.line(x, y) + 5); close(self.c, &mut self.s, (x, y, d), t2, &w, &mut vec![], &mut log); debug_assert!(log.len() == n); self.log = log; }
        let left = self.n - used; if left == 0 { return; }
        if self.c.prune && !alive(&self.s, self.s.line(x, y), left) { return; }
        if self.c.prune2 && matches!(left, 6 | 10 | 14 | 18 | 22) && !alive2(&self.s, x, y, left) { return; }
        let (l, s) = self.s.key(x, y); let f = self.s.turn(l, s);
        for t in [true, false] { if f.map_or(true, |z| z == t) { self.s.add(l, s, t); self.word.push(if t { 'R' } else { 'L' });
            let e = (d + if t { 1 } else { 3 }) & 3; self.go(x + DX[e], y + DY[e], e, top.max(l as i32 - H)); self.word.pop(); self.s.del(l, s); } }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let o = |k: &str| a.iter().find_map(|z| z.strip_prefix(&format!("{k}=")).map(|q| q.to_string()));
    let num = |k: &str, v: f64| o(k).map_or(v, |q| q.parse().unwrap());
    let convex = a[1] == "convex"; let n: i32 = a[2].parse().unwrap(); assert!(n <= 60); let kmax = num("kmax", 3.) as usize;
    let mut ps = vec![("B".to_string(), "LRRL".chars().map(|c| c == 'R').collect::<Vec<_>>())]; for k in 0..=kmax { ps.push((format!("X{k}"), xk(k))); }
    let an = o("a").unwrap_or("B".into()); let ai = ps.iter().position(|p| p.0 == an).unwrap(); assert!(!convex || ai == 0);
    let nb = if convex { ps.len() } else { 1 };
    let c = Ctx { ps, nb, prune: num("prune", 2.) > 0., prune2: convex && num("prune", 2.) > 1., found: Mutex::new(vec![]), nfound: AtomicU64::new(0), show: num("show", 20.) as usize, stop: AtomicBool::new(false), t0: Instant::now(), secs: num("secs", 1e9) };
    let mut s = S { convex, off: if convex { 2 } else { 4 }, cnt: vec![0; W * W], first: vec![false; W * W], mask: vec![[0; 4]; W], clash: vec![0; W], tail: num("tail", 999.) as i32, total: 0 };
    // wall A up to x = 0
    let aw = c.ps[ai].1.clone(); let wd = if ai == 0 { 2 } else { 4 + 2 * ai as i32 }; let mut log = vec![]; let k = 80 / wd; let mut p = (-k * wd, 0, 1usize);
    for _ in 0..k { p = s.word(&aw, p, &mut log).expect("wall A"); } assert!(p == (0, 0, 1)); 
    for l in LO + 20..-6 { assert!(s.clash[(l + H) as usize] == 0, "wall A clashes with itself on line {l}"); }
    let enddir = if convex { 2 } else { 0 };
    let split = 12.min(n / 2); let mk = |s: S, sp: i32| Run { c: &c, s, n, word: String::new(), log: vec![], nodes: 0, split: sp, jobs: vec![], a: ai, enddir };
    // words shorter than the split, then the jobs
    let mut r = mk(s.clone(), split); r.go(0, 0, 1, 0); let jobs = r.jobs; let mut nodes = r.nodes;
    let mut r = Run { n: split, ..mk(s.clone(), -1) }; if n > split && split > 0 { r.n = split - 1; let sv = r.c.prune; let _ = sv; r.word.clear(); r.go(0, 0, 1, 0); nodes += r.nodes; } 
    let next = AtomicUsize::new(0); let tot = AtomicU64::new(nodes);
    std::thread::scope(|sc| for _ in 0..num("threads", 5.) as usize { sc.spawn(|| { let mut r = mk(s.clone(), -1); loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= jobs.len() { break; }
        let (mut x, mut y, mut d, mut top) = (0, 0, 1usize, 0); let mut lg = vec![];
        for b in jobs[i].bytes() { let t = b == b'R'; let (l, q) = r.s.key(x, y); r.s.add(l, q, t); lg.push((l, q)); top = top.max(l as i32 - H); d = (d + if t { 1 } else { 3 }) & 3; x += DX[d]; y += DY[d]; }
        r.word = jobs[i].clone(); r.go(x, y, d, top); r.word.clear(); while let Some((l, q)) = lg.pop() { r.s.del(l, q); } }
        tot.fetch_add(r.nodes, Ordering::Relaxed); }); });
    let mut f = c.found.into_inner().unwrap(); f.sort_by_key(|l| (l.len(), l.clone())); for l in &f { println!("{l}"); }
    println!("SUMMARY {} | nodes={} corners={} secs={:.1} finished={}", a[1..].join(" "), tot.load(Ordering::Relaxed), c.nfound.load(Ordering::Relaxed), c.t0.elapsed().as_secs_f64(), !c.stop.load(Ordering::Relaxed));
}
