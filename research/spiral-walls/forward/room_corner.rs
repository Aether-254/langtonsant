// One convex corner between two half-infinite walls, filled at random.
//   ./room_corner WALL SECONDS SEED [LAPS] [WALL2]
//
// The ant comes along the upper wall going west, has to get around the corner and run down the left wall going south, where
// the wall is WALL2 (default: the same). Then it is put back to the beginning of the upper wall, one lap further out, as
// three other corners would do. The program counts how many laps the corner survives. Corners that survive LAPS laps in the
// short room are run again for 80 laps in a long room, and printed.
// Walls that the ant follows to the east are reflected; the reflected ant turns left on white.
include!("wall.rs");
const MANY: i32 = 80;
struct Room { n: i32, off: i32, cell: Vec<u8>, log: Vec<(u32, u8)>, turns: Vec<u8> }
impl Room {
    fn new(len: i32) -> Room { let off = 70 + len / 4; let n = len + 80 + off; Room { n, off, cell: vec![0; (n * n) as usize], log: vec![], turns: vec![] } }
    fn at(&self, x: i32, y: i32) -> usize { ((self.off - y) * self.n + x + self.off) as usize }
    fn fill(&mut self, a: &Wall, b: &Wall, p: i32, q: i32) {
        // region x >= 0, y <= 0; above the diagonal the upper wall, below it the left one
        for y in -(self.n - self.off - 1)..=0 { for x in 0..self.n - self.off {
            let i = self.at(x, y);
            self.cell[i] = if -y <= x { -y < STACK && a.colour(x - p, y) } else { x < STACK && b.colour(y - q, -x) } as u8;
        } }
        self.log.clear();
    }
    fn set(&mut self, i: usize, v: u8) { self.log.push((i as u32, self.cell[i])); self.cell[i] = v; }
    fn undo(&mut self) { while let Some((i, v)) = self.log.pop() { self.cell[i as usize] = v; } }
    /// Laps survived, and the number of steps from one lap to the next around the corner.
    fn laps(&mut self, a: &Wall, b: &Wall, p: i32, len: i32, laps: i32, slow: usize) -> (i32, Vec<Vec<u8>>) {
        let mut words = vec![];
        for lap in 0..laps {
            let l = len - 16 * lap;
            // the start of a period at a column near l
            let c = p + lap * a.t; let (mut x, mut y, mut d) = (l - (l - c).rem_euclid(a.s), lap * a.h, a.d0);
            let force = a.word.len() * (8 / a.s as usize + 1);
            self.turns.clear();
            let n = b.word.len();
            let limit = (l as usize / a.s as usize + 2) * a.word.len() + (l as usize / b.s as usize + 2) * n + slow;
            let mut done = false;
            for i in 0..limit {
                let k = self.at(x, y);
                let mut c = self.cell[k];
                if i < force { c = a.word[i % a.word.len()] ^ if a.flip { 0 } else { 1 }; }
                let right = (c == 0) != a.flip;
                self.set(k, c ^ 1);
                self.turns.push(right as u8);
                d = (d + if right { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d];
                if y > (60 + lap * a.h).min(self.off - 2) || x < -(60 + lap * b.h).min(self.off - 2) || x > l + 60 || y < -l - 60 { return (lap, words); }
                if y < -l && x < 12 && i > 4 * n {
                    // down the left wall with the right turns?
                    let e = self.turns.len();
                    let w = &self.turns[e - n..];
                    if w == &self.turns[e - 2 * n..e - n] && w == &self.turns[e - 3 * n..e - 2 * n] && (0..n).any(|r| (0..n).all(|i| w[i] == b.word[(i + r) % n])) { done = true; break; }
                    if y < -l - 30 { return (lap, words); }
                }
            }
            if !done { return (lap, words); }
            // the turns between the last whole period of the upper wall and the first of the left one
            let (na, e) = (a.word.len(), self.turns.len());
            let i = (0..e - na).find(|&i| self.turns[i] != self.turns[i + na]).unwrap_or(0);
            let j = (n..e).rev().find(|&j| self.turns[j] != self.turns[j - n]).unwrap_or(e);
            words.push(self.turns[i.min(j)..j.max(i)].to_vec());
        }
        (laps, words)
    }
}
fn main() {
    let arg: Vec<String> = std::env::args().skip(1).collect();
    let (seconds, mut rng, laps) = (arg[1].parse::<u64>().unwrap_or(0), arg[2].parse::<u64>().unwrap() * 0x9E3779B97F4A7C15 + 1, arg.get(3).map_or(5, |a| a.parse().unwrap()));
    let a = Wall::new(&arg[0]); let b = Wall::new(arg.get(4).unwrap_or(&arg[0]));
    assert!(a.flip == b.flip);
    let mut next = move || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
    println!("# {} ({} steps, {} squares, shift {:?}{}) then {}", arg[0], a.word.len(), a.s, (a.t, a.h), if a.flip { ", reflected" } else { "" }, arg.get(4).unwrap_or(&arg[0]));
    let short = 60 + 16 * laps;
    let mut rooms = vec![];
    for p in 0..a.s { for q in 0..b.s { if (p + q) % 2 == 1 { let mut r = Room::new(short); r.fill(&a, &b, p, q); rooms.push((p, q, r)); } } }
    let mut long = vec![];
    for &(p, q, _) in &rooms { let mut r = Room::new(60 + 16 * MANY); r.fill(&a, &b, p, q); long.push((p, q, r)); }
    let clock = std::time::Instant::now();
    let mut hist = vec![0u64; laps as usize + 1];
    let mut found: HashMap<Vec<Vec<u8>>, u64> = HashMap::new();
    let mut trials = 0u64;
    let (mut best, mut sum) = (0, vec![0u64; MANY as usize / 10 + 1]);
    // ./room_corner WALL load SEED LAPS WALL2 FILE: a corner from a file (black squares "x y ..." in a 50 x 50 box)
    if let Some(f) = arg.get(5) {
        let n: Vec<i32> = std::fs::read_to_string(f).unwrap().split_whitespace().map(|a| a.parse().unwrap()).collect();
        for (p, q, big) in long.iter_mut() { for ox in -6..=6 { for oy in -6..=6 { 
            for x in 0..50 { for y in 0..50 { let i = big.at(x + ox, -y + oy); big.set(i, 0); } }
            for c in n.chunks(2) { let i = big.at(c[0] + ox, c[1] + oy); big.set(i, 1); }
            let (l, w) = big.laps(&a, &b, *p, 60 + 16 * MANY, MANY, 20000);
            big.undo();
            if l > 3 { println!("p={p} q={q} offset {ox} {oy}: {l} laps, turns {:?}", w[l as usize - 3..].iter().map(|w| w.len()).collect::<Vec<_>>()); }
        } } }
        return;
    }
    while trials % 1024 != 0 || clock.elapsed().as_secs() < seconds {
        trials += 1;
        let k = next() as usize % rooms.len();
        let (p, q, room) = &mut rooms[k];
        let size = 2 + (next() % 11) as i32;
        let density = [6, 16, 32, 32][(next() % 4) as usize];   // of 64: flips of the bare corner
        let out = (next() % 3) as i32;
        let mut flips = vec![];
        for y in -size + 1..=out { for x in -out..size { if (next() >> 20) % 64 < density { let i = room.at(x, y); let v = room.cell[i] ^ 1; room.set(i, v); flips.push((x, y)); } } }
        let (l, _) = room.laps(&a, &b, *p, short, laps, 1500);
        room.undo();
        hist[l as usize] += 1;
        if l > best { best = l; }
        if l == laps {
            let (_, _, big) = &mut long[k];
            for &(x, y) in &flips { let i = big.at(x, y); let v = big.cell[i] ^ 1; big.set(i, v); }
            let (l, w) = big.laps(&a, &b, *p, 60 + 16 * MANY, MANY, 20000);
            big.undo();
            best = best.max(l);
            sum[(l / 10) as usize] += 1;
            if l < MANY { continue; }
            let Some(m) = (1..=20).find(|&m| (40..MANY as usize - m).all(|i| w[i] == w[i + m])) else {
                println!("{l} laps without repeating: p={p} q={q} flips {flips:?}, turns {:?}", w.iter().map(|w| w.len()).collect::<Vec<_>>());
                continue;
            };
            let mut t = w[40..40 + m].to_vec();
            let r = (0..m).min_by_key(|&r| { let mut u = t.clone(); u.rotate_left(r); u }).unwrap();
            t.rotate_left(r);
            let c = found.entry(t.clone()).or_default();
            *c += 1;
            if *c == 1 {
                println!("corner repeats after {m} laps, turns {:?} | p={p} q={q} flips {flips:?}", t.iter().map(|w| w.len()).collect::<Vec<_>>());
                for w in &t { println!("   {}", w.iter().map(|&t| if t == 1 { 'R' } else { 'L' }).collect::<String>()); }
            }
        }
    }
    println!("# {trials} trials in {seconds} s; laps survived 0..{laps}: {hist:?}");
    println!("# long room (0-9, 10-19, ... laps, {MANY} is the limit): {sum:?}; most laps {best}; different repeating corners: {}", found.len());
}
