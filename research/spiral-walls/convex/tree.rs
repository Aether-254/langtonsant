// Forward tree search for convex corners. Two clean half-infinite walls A, B meet in a corner. The squares near the corner
// (and deep inside) are unknown: they get a colour only when the ant reads them, and then both colours are tried. So every
// filling of the unknown squares is covered, as long as the ant reads at most BUDGET of them. After every lap the ant is put
// back on wall A, one lap further out. Any repeat length m, any trail, any joints or data on the walls near the corner.
// usage: tree A B depth budget [gain=0 extra=600 w=24 out=0 rnd=0 laps=40 cut=0 tail=64 show=15 secs=1e9 dens=50 seed=1 pa=-1 pb=-1]
//   depth: squares closer than this to the corner along the walls are unknown (or two numbers a,b for wall A, wall B);  out: also this many rows outside
//   gain:  more budget for every lap survived;  extra: turns a lap may need more than the straight runs
//   cut:   the clean corner is cut off: the squares closer to its tip than this (rows + columns) are white
//   c0, c1: cost of reading an unknown square that has the colour of the clean corner, or the other colour (default 1, 1)
//   rnd:   after the budget is used up, this many more unknown squares get one random colour each (sampling), dens % of
//          them other than in the clean corner;  guide="x,y x,y": squares to be flipped in the clean corner
include!("../forward/wall.rs");
use std::time::Instant;
const N: i32 = 512; const HN: i32 = 256;
fn at(x: i32, y: i32) -> usize { ((y + HN) * N + x + HN) as usize }
include!("side.rs");
#[derive(Clone, Copy)] struct St { i: usize, d: usize, n: i32, steps: u32, run: u32, j: usize, p2: i32, cost: i32, rnd: i32 }
struct Frame { cell: usize, jl: usize, st: St, last: bool }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let opt = |k: &str, v: f64| a.iter().find_map(|z| z.strip_prefix(&format!("{k}=")).map(|q| q.parse::<f64>().unwrap())).unwrap_or(v);
    let (mut s1, mut s2) = (Side::new(&a[1]), Side::new(&a[2])); assert!(s1.w.flip == s2.w.flip);
    let (d1, d2) = a[3].split_once(',').unwrap_or((&a[3], &a[3])); let (dep, dep2): (i32, i32) = (d1.parse().unwrap(), d2.parse().unwrap()); let budget: i32 = a[4].parse().unwrap();
    let (gain, extra, w, out, rnd, laps, show) = (opt("gain", 0.) as i32, opt("extra", 600.) as u32, opt("w", 24.) as i32, opt("out", 0.) as i32, opt("rnd", 0.) as i32, opt("laps", 40.) as i32, opt("show", 15.) as i32);
    let (secs, mut rng, pa, pb) = (opt("secs", 1e9), (opt("seed", 1.) as u64).wrapping_mul(0x9E3779B97F4A7C15) | 1, opt("pa", -1.) as i32, opt("pb", -1.) as i32);
    let (c0, c1, dens) = (opt("c0", 1.) as i32, opt("c1", 1.) as i32, opt("dens", 50.) as u64);
    let guide: std::collections::HashSet<(i32, i32)> = a.iter().find_map(|z| z.strip_prefix("guide=")).map_or(Default::default(), |q| q.split(' ').map(|z| { let z = z.split_once(',').unwrap(); (z.0.parse().unwrap(), z.1.parse().unwrap()) }).collect());
    let cut = opt("cut", 0.) as i32;
    let flip = s1.w.flip as usize; let (h1, h2) = (s1.w.h, s2.w.h); let t0 = Instant::now();
    let di: [isize; 4] = [N as isize, 1, -N as isize, -1];
    let tail = opt("tail", 64.) as i32;
    let cap = extra + (w as usize * s1.track.len() / s1.w.s as usize + (w + tail) as usize * s2.track.len() / s2.w.s as usize) as u32;
    let need = (2 * s2.track.len()).max(16) as u32;
    let (mut hist, mut fails, mut steps, mut cands, mut timeout) = (vec![0u64; laps as usize + 1], [0u64; 6], 0u64, 0u64, false);
    let mut words: HashMap<Vec<u32>, u64> = HashMap::new();
    for p1 in 0..s1.w.s { for p2 in 0..s2.w.s {
        if pa >= 0 && pa != p1 || pb >= 0 && pb != p2 { continue; }
        s1.p = p1;
        // parity of x + y + heading: pose of A is (p1, 0, d0); pose of B in the world is (0, p2, d0 - 1)
        if (p1 + s1.w.d0 as i32 - p2 - s2.w.d0 as i32 + 1).rem_euclid(2) != 0 { continue; }
        let startx = |s1: &Side, n: i32| { let c = -n * h2 + w; c + (s1.p + n * s1.w.t - c).rem_euclid(s1.w.s) };
        let mut g = vec![3u8; (N * N) as usize]; let mut def = vec![0u8; (N * N) as usize];
        for y in -HN + 2..HN - 2 { for x in -HN + 2..HN - 2 { // o1, o2: rows outside of the last lap of wall A and wall B
            let (o1, o2) = (y, -x);
            let near = o1 > -dep2 && o2 > -dep && o1 <= out && o2 <= out;
            let clean = if o1 > 0 || o2 > 0 || o1 + o2 > -cut && -o1 < cut && -o2 < cut { 0 } else if o1 >= o2 { s1.ideal(0, x, y) as u8 } else { s2.ideal(0, y - p2, -x) as u8 };
            def[at(x, y)] = clean ^ guide.contains(&(x, y)) as u8;
            g[at(x, y)] = if near || o1 <= -s1.k - h1 && o2 <= -s2.k - h2 { 2 } else { def[at(x, y)] }; } }
        let mut jr: Vec<u32> = vec![]; let mut fr: Vec<Frame> = vec![]; let mut len = vec![0u32; laps as usize + 1];
        for q in &s1.patch { g[at(startx(&s1, 0) + q.0, q.1)] ^= 1; }
        let mut st = St { i: at(startx(&s1, 0), 0), d: s1.w.d0, n: 0, steps: 0, run: 0, j: 0, p2, cost: 0, rnd: 0 };
        'main: loop {
            // run until this branch ends
            let kind = loop {
                let c = g[st.i];
                if c >= 2 {
                    if c == 3 { break 0; }
                    let left = budget + gain * st.n - st.cost;
                    let full = left < c0 || rnd > 0 && left < c1;
                    if left < c0 && st.rnd >= rnd { break 1; }
                    let (old, v) = (st, if full && st.rnd < rnd { st.rnd += 1; rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; (rng >> 33) % 100 < dens } else { st.cost += c0; false });
                    g[st.i] = def[st.i] ^ v as u8; fr.push(Frame { cell: st.i, jl: jr.len(), st: old, last: left < c1 }); continue;
                }
                g[st.i] = c ^ 1; jr.push((st.i as u32) << 2 | c as u32); steps += 1; st.steps += 1;
                st.d = (st.d + 1 + 2 * (c as usize ^ flip)) & 3; st.i = (st.i as isize + di[st.d]) as usize;
                if st.steps > cap { break 2; }
                let (x, y) = ((st.i as i32) % N - HN, (st.i as i32) / N - HN);
                if y > st.n * h1 + 40 || x < -st.n * h2 - 40 { break 0; } // far outside: a highway
                if y <= st.n * h1 - w {
                    if y < st.n * h1 - w - tail { break 3; }
                    // steady along wall B, with any phase of the wall: a corner may leave a joint that shifts the phase
                    let q = ((y - st.p2 - st.n * s2.w.t).rem_euclid(s2.w.s), -x - st.n * h2, (st.d + 1) & 3);
                    let nj = (st.j + 1) % s2.track.len();
                    if st.run > 0 && s2.track[nj] == q { st.j = nj; st.run += 1; }
                    else if (q.1, q.2) == (0, s2.w.d0) { st.j = 0; st.run = 1; st.p2 = (y - st.n * s2.w.t).rem_euclid(s2.w.s); } else { st.run = 0; }
                    if st.run > need { // the lap is complete
                        len[st.n as usize] = st.steps; st.n += 1; let n = st.n;
                        if n == laps { break 5; }
                        let sx = startx(&s1, n);
                        for yy in n * h1 - w - tail - 10..=y + 8 { for xx in -n * h2 - 1..=-n * h2 + s2.k + h2 { let i = at(xx, yy); let v = s2.ideal(n, yy - st.p2, -xx) as u8; if g[i] != v { jr.push((i as u32) << 2 | g[i] as u32); g[i] = v; } } }
                        for xx in sx - 12 - h2..=sx + 12 + s1.w.s { for yy in n * h1 - s1.k - h1..=n * h1 + 1 { let i = at(xx, yy); let v = s1.ideal(n, xx, yy) as u8; if g[i] != v { jr.push((i as u32) << 2 | g[i] as u32); g[i] = v; } } }
                        for q in &s1.patch { let i = at(sx + q.0, n * h1 + q.1); jr.push((i as u32) << 2 | g[i] as u32); g[i] ^= 1; }
                        st.i = at(sx, n * h1); st.d = s1.w.d0; st.steps = 0; st.run = 0;
                    }
                } else { st.run = 0; if x > w - st.n * h2 + 12 + s1.w.s { break 4; } }
            };
            fails[kind] += 1; hist[st.n as usize] += 1;
            if st.n >= show {
                let l: Vec<u32> = len[(st.n - 8).max(0) as usize..st.n as usize].to_vec(); let e = words.entry(l.clone()).or_insert(0); *e += 1;
                if st.n == laps { cands += 1; }
                if *e == 1 { println!("{} laps={} phases={},{} steps={:?} cost={} flip={}", if st.n == laps { "CANDIDATE" } else { "long" }, st.n, p1, p2, l, st.cost,
                    fr.iter().filter(|f| { let mut v = g[f.cell]; for e in &jr { if (e >> 2) as usize == f.cell { v = (e & 3) as u8; break; } } v != def[f.cell] }).map(|f| format!("{},{}", f.cell as i32 % N - HN, f.cell as i32 / N - HN)).collect::<Vec<_>>().join(" ")); }
            }
            // go back to the last square with an untried colour
            loop {
                let Some(f) = fr.last_mut() else { break 'main };
                while jr.len() > f.jl { let e = jr.pop().unwrap(); g[(e >> 2) as usize] = (e & 3) as u8; }
                if f.last { g[f.cell] = 2; fr.pop(); continue; }
                f.last = true; g[f.cell] = 1 ^ def[f.cell]; st = f.st; st.cost += c1; break;
            }
            if fails.iter().sum::<u64>() & 0xfff == 0 && t0.elapsed().as_secs_f64() > secs { timeout = true; break; }
        }
        if timeout { println!("TIME LIMIT in phases {p1},{p2}: not exhaustive"); break; }
    } if timeout { break; } }
    while hist.len() > 1 && *hist.last().unwrap() == 0 { hist.pop(); }
    println!("SUMMARY {} {} depth={dep},{dep2} budget={budget} {} | steps={steps} secs={:.0} ends: far-outside={} budget-used-up={} lap-too-long={} no-wall-B={} back-on-A={} survived={} | laps survived {:?}", a[1], a[2], a[5..].join(" "), t0.elapsed().as_secs_f64(), fails[0], fails[1], fails[2], fails[3], fails[4], cands, hist);
}
