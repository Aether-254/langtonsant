// Closed rooms: a rectangle whose four sides are pieces of a wall, with random corners, and the ant running around it.
//   ./rooms WALL SECONDS SEED [CAP]        random rooms
//   ./rooms WALL load FILE [CAP]           boards from a file with lines "id x y heading x1 y1 x2 y2 ..."
// Every run ends in the highway (the last 2080 turns have period 104 and move by (+-2,+-2)), or is unresolved at CAP steps.
// It counts corners: how often the ant changed from a run along one side (three periods of the wall's turn word) to a run
// along the next side. `any` counts the same for every turn word of the list in wall.rs, so other walls would be seen too.
include!("wall.rs");
const N: i32 = 3000;
struct Sim { cell: Vec<u8>, log: Vec<u32>, turns: Vec<u8> }
fn at(x: i32, y: i32) -> usize { ((N / 2 - y) * N + x + N / 2) as usize }
struct End { why: &'static str, steps: usize, corners: Vec<u32>, last: String }
fn go(sim: &mut Sim, walls: &[(String, Vec<u8>)], flip: bool, x0: i32, y0: i32, d0: usize, cap: usize, look: usize) -> End {
    sim.turns.clear();
    let (mut x, mut y, mut d) = (x0, y0, d0);
    let mut why = "cap";
    let f = flip as u8;
    'run: while sim.turns.len() < cap {
        for _ in 0..2600 {
            let k = at(x, y);
            let c = sim.cell[k];
            sim.cell[k] = c ^ 1; sim.log.push(k as u32);
            let right = c ^ f ^ 1;
            sim.turns.push(right);
            d = (d + 3 + 2 * right as usize) & 3; x += DX[d]; y += DY[d];
            if x.abs() > N / 2 - 3 || y.abs() > N / 2 - 3 { why = "left the board"; break 'run; }
        }
        let t = &sim.turns; let n = t.len();
        if t[n - 2080..] == t[n - 2184..n - 104] {
            let (mut a, mut b, mut e) = (0, 0, 0);
            for &r in &t[n - 104..] { e = (e + 3 + 2 * r as usize) & 3; a += DX[e]; b += DY[e]; }
            if a.abs() == 2 && b.abs() == 2 { why = "highway"; break; }
        }
    }
    let mut end = End { why, steps: sim.turns.len(), corners: vec![], last: String::new() };
    if end.steps < look { return end; }
    // read the turns again and look for runs along the sides
    let mut path = vec![(x0, y0)];
    (x, y, d) = (x0, y0, d0);
    let mut same = [0usize; 256]; // how long the turns have had period q
    let mut on = vec![(9usize, 0u32, 0u32); walls.len()]; // direction of the last run, corners in a row, most
    let mut periods: Vec<usize> = walls.iter().map(|w| w.1.len()).collect(); periods.sort(); periods.dedup();
    for i in 0..sim.turns.len() {
        d = (d + 3 + 2 * sim.turns[i] as usize) & 3; x += DX[d]; y += DY[d];
        path.push((x, y));
        for &q in &periods { if i >= q && sim.turns[i] == sim.turns[i - q] { same[q] += 1; } else { same[q] = 0; } }
        if i % 8 != 0 { continue; }
        for (j, w) in walls.iter().enumerate() {
            let q = w.1.len();
            if same[q] < 2 * q { continue; }
            let o = path[i + 1 - q]; let v = (x - o.0, y - o.1);
            let dir = if v.1 == 0 && v.0 < 0 { 0 } else if v.0 == 0 && v.1 < 0 { 1 } else if v.1 == 0 && v.0 > 0 { 2 } else if v.0 == 0 && v.1 > 0 { 3 } else { continue };
            if on[j].0 == dir { continue; }
            let t = &sim.turns[i + 1 - q..];
            if !(0..q).any(|r| (0..q).all(|k| t[k] == w.1[(k + r) % q])) { continue; }
            on[j].1 = if (on[j].0 + 1) % 4 == dir { on[j].1 + 1 } else { 0 };
            on[j].0 = dir; on[j].2 = on[j].2.max(on[j].1);
            end.last = w.0.clone();
        }
    }
    end.corners = on.iter().map(|o| o.2).collect();
    end
}
fn main() {
    let arg: Vec<String> = std::env::args().skip(1).collect();
    let a = Wall::new(&arg[0]);
    let cap: usize = arg.get(3).map_or(300_000, |c| c.parse().unwrap());
    let walls: Vec<(String, Vec<u8>)> = WALLS.iter().filter(|w| w.4 == a.flip).map(|w| (w.0.to_string(), Wall::new(w.0).word)).collect();
    let me = walls.iter().position(|w| w.0 == arg[0]).unwrap();
    let mut sim = Sim { cell: vec![0; (N * N) as usize], log: vec![], turns: vec![] };
    if arg[1] == "load" {
        for l in std::fs::read_to_string(&arg[2]).unwrap().lines() {
            let mut w = l.split(|c: char| c.is_whitespace() || c == ',').filter(|w| !w.is_empty()); let id = w.next().unwrap();
            let n: Vec<i32> = w.map(|v| v.parse().unwrap()).collect();
            sim.cell.fill(0); sim.log.clear();
            for c in n[3..].chunks(2) { sim.cell[at(c[0], c[1])] = 1; }
            let e = go(&mut sim, &walls, a.flip, n[0], n[1], n[2] as usize, cap, 0);
            println!("{id}: {} after {} steps; corners in a row {:?}; last run {}", e.why, e.steps, walls.iter().map(|w| &w.0).zip(&e.corners).collect::<Vec<_>>(), e.last);
        }
        return;
    }
    let (seconds, mut rng) = (arg[1].parse::<u64>().unwrap(), arg[2].parse::<u64>().unwrap() * 0x9E3779B97F4A7C15 + 1);
    let mut next = move || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
    let clock = std::time::Instant::now();
    let (mut trials, mut ends, mut hist, mut other) = (0u64, BTreeMap::<&str, u64>::new(), BTreeMap::<u32, u64>::new(), BTreeMap::<(String, u32), u64>::new());
    let mut best = 0;
    while trials % 64 != 0 || clock.elapsed().as_secs() < seconds {
        trials += 1;
        for i in sim.log.drain(..) { sim.cell[i as usize] = 0; }
        let (w, e) = (30 + (next() % 60) as i32, 30 + (next() % 60) as i32);
        // phases of the four sides; the ant's parity must fit
        let mut p = [0i32; 4];
        for i in 0..4 { loop { p[i] = (next() % a.s as u64) as i32;
            let (x, y, d) = place(i, p[i], 0, w, e, a.d0); let (x0, y0, d0) = place(0, p[0], 0, w, e, a.d0);
            if (x + y + d as i32 - x0 - y0 - d0 as i32).rem_euclid(2) == 0 { break; } } }
        for x in 0..=w { for y in -e..=0 {
            let side = [-y, x, y + e, w - x];
            let i = (0..4).min_by_key(|&i| side[i]).unwrap();
            let u = [x, y, -x, -y][i];
            if side[i] < STACK && a.colour(u - p[i], -side[i]) { let k = at(x, y); sim.cell[k] = 1; sim.log.push(k as u32); }
        } }
        for (cx, cy) in [(0, 0), (0, -e), (w, -e), (w, 0)] {
            let size = 1 + (next() % 7) as i32; let density = [0, 6, 16, 32][(next() % 4) as usize];
            for x in -size..=size { for y in -size..=size { if (next() >> 20) % 64 < density { let k = at(cx + x, cy + y); sim.cell[k] ^= 1; sim.log.push(k as u32); } } }
        }
        let (x, y, d) = place(0, p[0], (w - 8) / a.s * a.s, w, e, a.d0);
        let r = go(&mut sim, &walls, a.flip, x, y, d, cap, if trials <= 4000 { 0 } else { 20000 });
        if r.corners.is_empty() { *ends.entry(r.why).or_default() += 1; continue; }
        *ends.entry(r.why).or_default() += 1;
        *hist.entry(r.corners[me]).or_default() += 1;
        for (j, &c) in r.corners.iter().enumerate() { if j != me && c >= 4 { *other.entry((walls[j].0.clone(), c)).or_default() += 1; } }
        if r.corners[me] > best || r.why != "highway" {
            best = best.max(r.corners[me]);
            println!("trial {trials}: {} after {} steps, corners in a row {:?}, last run {}, room {w} x {e}, phases {p:?}", r.why, r.steps, r.corners, r.last);
        }
    }
    println!("# {}: {trials} rooms in {seconds} s, cap {cap}: {ends:?}", arg[0]);
    println!("# corners in a row along this wall (the first 4000 rooms, later only runs of 20000 steps or more): {hist:?}");
    println!("# four or more corners in a row along other walls: {other:?}");
}
/// Where a lap starts on side i (0 top, 1 left, 2 bottom, 3 right), u squares along the side.
fn place(i: usize, p: i32, u: i32, w: i32, e: i32, d0: usize) -> (i32, i32, usize) {
    let u = u + p;
    [(u, 0, d0), (0, u, (d0 + 3) % 4), (-u, -e, (d0 + 2) % 4), (w, -u, (d0 + 1) % 4)][i]
}
