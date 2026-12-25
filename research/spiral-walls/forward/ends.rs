// Ends at which the ant turns round, for the two bands that it pushes up by running to and fro (see band.py).
//   ./ends BAND SIDE N       BAND 1 or 2, SIDE left or right
//   ./ends 0 left N          control: the wall V with a concave corner; the known corner has 27 steps
//
// One turn is: the regular run in, a word T of at most N steps, the regular run out. The next turn has to be the same, one row
// higher and dx columns further along (dx is odd, because of the ant's parity). Then every square is white or black
// according to how often the earlier turns have visited it, so a word T can be tested without knowing the board. T is
// searched step by step: the ant's turn is free on squares that it has not seen in this turn, and forced on the others.
// T begins with the first step that differs from the run in. Exact states, no hashing, no other limit than N and |dx| < 12.
const W: i32 = 400;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
type Ant = (i32, i32, usize);
const BANDS: [[(&str, Ant, bool); 2]; 2] = [ // rows from the top, a start of the ant, white behind it?; west run, then east run
    [("XXX.X..", (1, -1, 2), false), ("XXX..X.", (0, -5, 1), false)],
    [("X.XXX..", (1, -3, 2), false), ("XXXX...", (0, -4, 0), true)]];
const RISE: [[i32; 2]; 2] = [[1, 0], [0, 1]];
fn at(x: i32, y: i32) -> usize { ((y + 100) * W + x + W / 2) as usize }
/// The run over the clean band: positions and turns from a far column to column `stop`.
fn clean(rows: &str, start: Ant, cut: bool, west: bool, from: i32, stop: i32) -> Vec<(Ant, u8)> {
    let mut cell = vec![0u8; (W * 200) as usize];
    let (mut x, mut y, mut d) = start;
    while if west { x < from } else { x > from } { x += if west { 2 } else { -2 }; }
    for (r, c) in rows.bytes().enumerate() { for q in -W / 2..W / 2 { if c == b'X' && !(cut && q < x - 1) { cell[at(q, -(r as i32))] = 1; } } }
    let mut out = vec![];
    while if west { x > stop } else { x < stop } {
        let k = at(x, y); let right = cell[k] ^ 1; cell[k] ^= 1;
        out.push(((x, y, d), right));
        d = (d + 3 + 2 * right as usize) & 3; x += DX[d]; y += DY[d];
        assert!(out.len() < 20000);
    }
    out
}
struct S { corner: bool, left: bool, n: usize, now: Vec<u8>, first: Vec<u8>, count: Vec<u8>, seen: Vec<(i32, i32)>, start: usize, word: Vec<u8>, leave: Vec<(Ant, Vec<u8>)>, nodes: u64, joins: u64, found: Vec<(i32, Vec<u8>, String)>, tag: String }
impl S {
    fn step(&mut self, a: Ant, right: u8) -> Option<(Ant, bool)> {
        let k = at(a.0, a.1);
        if self.now[k] != 0 && self.now[k] != 2 - right { return None; }
        let new = self.now[k] == 0;
        if new { self.first[k] = 2 - right; self.seen.push((a.0, a.1)); }
        self.now[k] = 1 + right; self.count[k] += 1;            // 1 white, 2 black; a right turn leaves black
        let d = (a.2 + 3 + 2 * right as usize) & 3;
        Some(((a.0 + DX[d], a.1 + DY[d], d), new))
    }
    fn back(&mut self, a: Ant, right: u8, new: bool) {
        let k = at(a.0, a.1);
        self.count[k] -= 1;
        if new { self.now[k] = 0; self.seen.pop(); } else { self.now[k] = 2 - right; }
    }
    /// `old`: the last step was already a step of the run out, so this path has been joined before.
    fn search(&mut self, a: Ant, old: bool) {
        self.nodes += 1;
        let mut turn = 2;                                       // the turn of the run out, if the ant is on it here
        for i in 0..self.leave.len() { let l = &self.leave[i].0; if l.2 == a.2 && (self.corner || l.1 == a.1 && (l.0 - a.0) % 2 == 0) {
            if !old { self.join(a, i); }
            if !self.corner { turn = self.leave[i].1[0]; }
        } }
        // every second step is vertical, so going k rows takes at least 2k-1 steps
        let k = if self.corner { 0 } else { self.leave.iter().map(|l| (l.0 .1 - a.1).abs()).min().unwrap() };
        if self.word.len() as i32 + (2 * k - 1).max(1) > self.n as i32 { return; }
        for right in [1, 0] { if let Some((b, new)) = self.step(a, right) {
            self.word.push(right); self.search(b, right == turn); self.word.pop(); self.back(a, right, new);
        } }
    }
    fn join(&mut self, a: Ant, i: usize) {
        self.joins += 1;
        let word = self.leave[i].1.clone();
        let far = 34;
        let mut done = vec![]; let mut b = a; let mut ok = true; let mut j = 0;
        while if self.corner { b.1 < far + 8 } else if self.left { b.0 < far + 8 } else { b.0 > -far - 8 } {
            match self.step(b, word[j % word.len()]) { None => { ok = false; break; } Some((c, new)) => { done.push((b, word[j % word.len()], new)); b = c; } }
            j += 1;
        }
        let top = if ok { self.seen.iter().map(|c| c.1).max().unwrap() } else { 0 };
        if ok { let rise = if self.corner { 2 } else { 1 };
            for dx in if self.corner { vec![2] } else { (-11..=11).step_by(2).collect() } {
            let good = self.seen[self.start..].iter().chain(&self.seen[..self.start]).all(|&(x, y)| {
                if if self.left { x > far - 14 } else { x < 14 - far } { return true; }
                if self.corner && y > far - 14 { return true; }
                let (mut n, mut p, mut q) = (0u32, x + dx, y + rise);
                while q <= top {
                    if !self.corner && if self.left { p > far } else { p < -far } { return true; } // too far to know: not a reason to reject
                    n += self.count[at(p, q)] as u32; p += dx; q += rise;
                }
                n % 2 == self.first[at(x, y)] as u32 - 1
            });
            if good { self.found.push((dx, self.word.clone(), self.tag.clone())); }
        } }
        while let Some((b, r, new)) = done.pop() { self.back(b, r, new); }
    }
}
fn main() {
    let arg: Vec<String> = std::env::args().skip(1).collect();
    let (band, left, n) = (arg[0].parse::<usize>().unwrap(), arg[1] == "left", arg[2].parse::<usize>().unwrap());
    let cells = (W * 200) as usize;
    let mut s = S { corner: band == 0, left, n, now: vec![0; cells], first: vec![0; cells], count: vec![0; cells], seen: vec![], start: 0, word: vec![], leave: vec![], nodes: 0, joins: 0, found: vec![], tag: String::new() };
    if band == 0 {
        let v: Vec<u8> = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR".bytes().map(|b| (b == b'R') as u8).collect();
        let round = |mut a: Ant| { let mut o = vec![]; for &r in &v { o.push((a, r)); let d = (a.2 + 3 + 2 * r as usize) & 3; a = (a.0 + DX[d], a.1 + DY[d], d); } (o, a) };
        let d0 = (0..4).find(|&d| round((0, 0, d)).1 == (-4, 0, d)).unwrap();
        for k in (1..16).rev() { for (a, r) in round((4 * k, 0, d0)).0 { s.step(a, r).unwrap(); } }
        s.leave = (0..32).map(|i| { let a = round((0, 0, (d0 + 1) % 4)).0[i].0; (a, (0..32).map(|j| v[(i + j) % 32]).collect()) }).collect();
        for (f, (a, r)) in round((0, 0, d0)).0.into_iter().enumerate() {
            s.tag = format!("{f}");
            s.start = s.seen.len();
            if let Some((b, new)) = s.step(a, 1 - r) { s.word.push(1 - r); s.search(b, false); s.word.pop(); s.back(a, 1 - r, new); }
            s.step(a, r).unwrap();
        }
        return report(&arg, n, &s);
    }
    let band = band - 1;
    let (west, east) = (&BANDS[band][0], &BANDS[band][1]);
    let (come, leave, up) = if left { (west, east, RISE[band][0]) } else { (east, west, RISE[band][1]) };
    // (one row up is one column to the side, or the parity of the ant would be wrong)
    // the run in, up to 60 columns before the end, and one period of the run out
    let far = if left { 60 } else { -60 };
    let run = clean(come.0, come.1, come.2, left, far * 2, -2 * far);
    let from = run.iter().position(|a| a.0 .0 == far).unwrap();
    let long = if left { 20 } else { 4 };
    let zero = run.iter().position(|a| a.0 .0 == 0).unwrap();
    assert!((zero..zero + 200).all(|i| run[i].1 == run[i + long].1));
    let o = clean(leave.0, leave.1, leave.2, !left, -far, 2 * far);
    let long_out = 24 - long; let m = o.len() / 2;
    assert!((m..m + 60).all(|i| o[i].1 == o[i + long_out].1));
    let phases = (0..long_out).map(|i| { let a = o[m + i].0; ((a.0 + up, a.1 + up, a.2), (0..long_out).map(|j| o[m + i + j].1).collect()) }).collect();
    s.leave = phases;
    for i in from..zero { s.step(run[i].0, run[i].1).unwrap(); }
    for f in 0..long {
        let (a, r) = run[zero + f];
        s.tag = format!("{f}");
        s.start = s.seen.len();
        if let Some((b, new)) = s.step(a, 1 - r) { s.word.push(1 - r); s.search(b, false); s.word.pop(); s.back(a, 1 - r, new); }
        s.step(a, r).unwrap();
    }
    report(&arg, n, &s);
}
fn report(arg: &[String], n: usize, s: &S) {
    println!("# band {} {} end, words of up to {n} steps: {} nodes, {} times on the run out, {} ends", arg[0], arg[1], s.nodes, s.joins, s.found.len());
    for (dx, w, tag) in &s.found { println!("dx {dx}, leaves the run in at phase {tag}, {} steps {}", w.len(), w.iter().map(|&t| if t == 1 { 'R' } else { 'L' }).collect::<String>()); }
}
