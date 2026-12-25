// All one-lap walls with at most N steps per period, found from the turn word alone (no size limit on the wall).
//   ./words N        prints every turn word whose wall is rebuilt, moved outwards, by every lap
//
// Outside is up. The ant's top row is row 0. The wall grows, so some cell of row 0 is new for the ant. It is white, so the ant
// turns right there. It cannot be entered from above, nor going west (a right turn would leave through the top). If it is
// entered going east, the cell before it was entered going north and was white too. So there is always a moment when the
// ant enters row 0 going north and turns right. The period is started there. Steps are horizontal and vertical by turns, and
// the ant ends an even number of columns away in the same row, so the number of steps per period is a multiple of 4.
use std::collections::BTreeMap;
const W: usize = 256;
const H: usize = 128;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
struct S { n: usize, d0: usize, cell: Vec<u8>, word: Vec<u8>, first: Vec<(usize, u8)>, fc: Vec<u8>, count: Vec<u8>, nodes: u64, closed: u64, runs: u64,
    found: BTreeMap<(usize, String, bool), Vec<(i32, i32)>> }
fn at(x: i32, y: i32) -> usize { (-y) as usize * W + (x + 128) as usize }

/// Is word^infinity, moving by (s,0) per period, consistent? If so: class cell (x mod |s|, y) -> (first colour, visits per lap).
fn run(word: &[u8], d0: usize, s: i32) -> Option<BTreeMap<(i32, i32), (u8, u32)>> {
    let mut pos = vec![];
    let (mut x, mut y, mut d) = (0, 0, d0);
    for &t in word { pos.push((x, y)); d = (d + if t == 1 { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d]; }
    debug_assert!((x, y, d) == (s, 0, d0));
    // every visit to the class: period offset first, then time inside the period
    let m = s.abs();
    let mut v: BTreeMap<(i32, i32), Vec<(i32, usize, u8)>> = BTreeMap::new();
    for (i, &(x, y)) in pos.iter().enumerate() {
        let r = x.rem_euclid(m); let k = (x - r) / s;          // cell = representative + k*s, so it is met in period -k
        v.entry((r, y)).or_default().push((-k, i, word[i]));
    }
    let mut out = BTreeMap::new();
    for (c, mut l) in v {
        l.sort();
        if l.windows(2).any(|w| w[0].2 == w[1].2) { return None; }
        out.insert(c, (l[0].2 ^ 1, l.len() as u32));           // turn right (1) = white (0)
    }
    Some(out)
}
/// Shifts (t,h), h>=1, after which the lap finds exactly the board that the laps before it have made on a white plane.
fn shifts(v: &BTreeMap<(i32, i32), (u8, u32)>, s: i32) -> Vec<(i32, i32)> {
    let (m, low) = (s.abs(), v.keys().map(|c| c.1).min().unwrap());
    let mut r = vec![];
    for h in 1..=(1 - low) { for t in 0..m { if (t + h) % 2 != 0 { continue; }
        if v.iter().all(|(&(x, y), &(col, _))| {
            let (mut sum, mut yy, mut xx) = (0, y + h, x + t);
            while yy <= 0 { sum += v.get(&(xx.rem_euclid(m), yy)).map_or(0, |c| c.1); yy += h; xx += t; }
            sum % 2 == col as u32 }) { r.push((t, h)); }
    } }
    r
}
/// The same tests without lists. None: not consistent. Some(false): consistent, but no shift can work.
fn quick(q: &S, s: i32) -> Option<bool> {
    let m = s.abs();
    let same_row = |a: usize, b: i32| b >= 0 && a / W == b as usize / W;
    // the visits to a cell in one period are followed by those to the next copy of the cell that the path meets
    for &(a, _) in &q.first {
        let mut b = a as i32 - s;
        while same_row(a, b) && (b - a as i32).abs() <= 60 {
            if q.cell[b as usize] != 0 { if q.fc[b as usize] != q.cell[a] { return None; } break; }
            b -= s;
        }
    }
    // first colour and number of visits for every class
    let mut v = [[(0u8, 0u8); 64]; 32];
    let mut low = 0;
    for &(a, _) in &q.first {
        let (x, y) = ((a % W) as i32 - 128, a / W);
        low = low.max(y);
        let e = &mut v[y][x.rem_euclid(m) as usize];
        e.1 += q.count[a];
        let mut b = a as i32 + s; let mut newest = true;
        while same_row(a, b) && (b - a as i32).abs() <= 60 { if q.cell[b as usize] != 0 { newest = false; break; } b += s; }
        if newest { e.0 = q.fc[a]; }
    }
    if v[0].iter().any(|e| e.0 == 2) { return Some(false); }
    Some((1..=low as i32 + 1).any(|h| (0..m).any(|t| (t + h) % 2 == 0 && (0..=low).all(|y| (0..m as usize).all(|x| {
        let e = v[y][x];
        if e.1 == 0 { return true; }
        let (mut n, mut yy, mut xx) = (0, y as i32 - h, x as i32 + t);
        while yy >= 0 { n += v[yy as usize][(xx % m) as usize].1; yy -= h; xx += t; }
        n % 2 == e.0 - 1
    })))))
}
fn canon(w: &[u8]) -> Option<String> {
    let n = w.len();
    let mut best: Option<Vec<u8>> = None;
    for r in 0..n { let c: Vec<u8> = (0..n).map(|i| w[(r + i) % n]).collect();
        if r > 0 && c == w { return None; }                    // a repeated shorter word
        if best.as_ref().map_or(true, |b| c > *b) { best = Some(c); } }
    Some(best.unwrap().iter().map(|&t| if t == 1 { 'R' } else { 'L' }).collect())
}
fn dfs(q: &mut S, x: i32, y: i32, d: usize) {
    q.nodes += 1;
    let i = q.word.len();
    if i % 4 == 0 && i > 2 && y == 0 && x != 0 && d == q.d0 {
        q.closed += 1;
        if quick(q, x) == Some(true) { if let Some(c) = canon(&q.word) {
            let v = run(&q.word, q.d0, x).expect("the two tests must agree");
            q.runs += 1;
            let r = shifts(&v, x);
            if !r.is_empty() { q.found.insert((i, c, x < 0), std::iter::once((x, 0)).chain(r).collect()); }
        } }
    }
    let left = (q.n - i) as i32;
    if left == 0 { return; }
    // Every second step is vertical, so the way back to row 0 takes at least 2|y|-1 steps.
    if -2 * y > left + 1 { return; }
    let a = at(x, y);
    let c = q.cell[a];
    for t in [1u8, 0] {
        if c == 1 && t == 0 || c == 2 && t == 1 || i == 0 && t == 0 { continue; }
        let nd = (d + if t == 1 { 1 } else { 3 }) % 4;
        let (nx, ny) = (x + DX[nd], y + DY[nd]);
        if ny > 0 { continue; }
        q.cell[a] = if t == 1 { 2 } else { 1 };
        q.word.push(t);
        q.count[a] += 1;
        if c == 0 { q.fc[a] = if t == 1 { 1 } else { 2 }; q.first.push((a, q.fc[a])); }
        dfs(q, nx, ny, nd);
        if c == 0 { q.first.pop(); }
        q.word.pop();
        q.count[a] -= 1;
        q.cell[a] = c;
    }
}
fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(n <= 60);
    let mut found = BTreeMap::new();
    for d0 in [0] {
        let mut q = S { n, d0, cell: vec![0; W * H], word: vec![], first: vec![], fc: vec![0; W * H], count: vec![0; W * H], nodes: 0, closed: 0, runs: 0, found: BTreeMap::new() };
        dfs(&mut q, 0, 0, d0);
        println!("# {} nodes, {} returns to row 0, {} candidate runs that passed the shift test", q.nodes, q.closed, q.runs);
        found.append(&mut q.found);
    }
    println!("# {} walls with at most {} steps per period", found.len(), n);
    for ((k, w, west), r) in found {
        println!("{} steps, {} squares {}, shifts (along,rows) {:?}, {}", k, r[0].0.abs(), if west { "west (wall left)" } else { "east (wall right)" }, &r[1..], w);
    }
}
