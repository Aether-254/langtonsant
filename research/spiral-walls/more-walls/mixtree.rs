// Convex corners between walls made of any row of pieces (B and X_k), few flips from a clean corner.
// Every square near the corner gets its colour when the ant reads it for the first time, and both colours are tried.
// The corner moves outwards, so pieces far from it never matter again: only the pieces next to the corner are listed
// (all rows of them), the rest of both walls is made of the first piece of the family. Nothing is repaired between laps.
// usage: mixtree FAMILY depth flips [kmax=2 w=8 out=3 extra=1000 laps=40 show=8 secs=1e9 threads=5 gain=0 gainfrom=4 only=-1 cap=0 from=0 to=]
//   FAMILY: X (B and X_0..X_kmax) or V (control, mirrored)
use std::collections::{HashMap, HashSet};
use std::sync::{atomic::*, Mutex};
use std::time::Instant;
const N: i32 = 1024; const HN: i32 = 512;
const DX: [i32; 4] = [0, 1, 0, -1]; const DY: [i32; 4] = [1, 0, -1, 0];
fn at(x: i32, y: i32) -> usize { ((y + HN) * N + x + HN) as usize }
struct Piece { name: String, word: Vec<bool>, w: i32, odd: Vec<(i32, i32)> } // word: true = right turn; odd: squares that change
struct Fam { ps: Vec<Piece>, t: i32, h: i32, flip: bool }
fn piece(name: &str, s: &str, mir: bool) -> Piece {
    let word: Vec<bool> = s.chars().map(|c| (c == 'R') ^ mir).collect();
    let (mut x, mut y, mut d) = (0, 0, 1usize); let mut m: HashMap<(i32, i32), u32> = HashMap::new();
    for &r in &word { *m.entry((x, y)).or_insert(0) += 1; d = (d + if r { 1 } else { 3 }) & 3; x += DX[d]; y += DY[d]; }
    assert!(y == 0 && d == 1, "{name}: end {x},{y},{d}");
    Piece { name: name.into(), word, w: x, odd: m.into_iter().filter(|e| e.1 & 1 == 1).map(|e| e.0).collect() }
}
fn xk(k: usize) -> String { format!("RRRRL{}RRRR{}LLLL{}RLLRRRRLLRLRRRRLLLLRLLRLRRL", "RRLL".repeat(k), "LLRR".repeat(k), "RRLL".repeat(k)) }
type Row = Vec<(i32, usize)>; // start column on lap 0, piece
// squares that are black before lap 0, local coordinates (along the wall, outwards)
fn lay(f: &Fam, row: &Row, laps: i32) -> HashSet<(i32, i32)> {
    let mut b = HashSet::new();
    for m in 1..=laps { for &(p, i) in row { for &(u, v) in &f.ps[i].odd { let c = (p - m * f.t + u, -m * f.h + v); if !b.remove(&c) { b.insert(c); } } } }
    b
}
#[derive(Clone, Copy)] struct St { x: i32, y: i32, d: usize, n: i32, steps: u32, cost: i32 }
struct Frame { cell: usize, jl: usize, st: St, last: bool }
struct Combo { a: Row, b: Row, name: String }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let opt = |k: &str, v: f64| a.iter().find_map(|z| z.strip_prefix(&format!("{k}=")).map(|q| q.parse::<f64>().unwrap())).unwrap_or(v);
    let (dep, budget): (i32, i32) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let (kmax, ww, out, extra, laps, show) = (opt("kmax", 2.) as usize, opt("w", 8.) as i32, opt("out", 3.) as i32, opt("extra", 1000.) as u32, opt("laps", 40.) as i32, opt("show", 8.) as i32);
    let (secs, nth, gain, gfrom, only, cap) = (opt("secs", 1e9), opt("threads", 5.) as usize, opt("gain", 0.) as i32, opt("gainfrom", 4.) as i32, opt("only", -1.) as i64, opt("cap", 0.) as u64);
    let fam = if a[1] == "V" { Fam { ps: vec![piece("V", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", opt("mir", 0.) > 0.)], t: opt("t", 2.) as i32, h: 2, flip: opt("mir", 0.) > 0. } }
        else { let mut p = vec![piece("B", "LRRL", false)]; for k in 0..=kmax { p.push(piece(&format!("X{k}"), &xk(k), false)); } Fam { ps: p, t: -1, h: 1, flip: false } };
    let w0 = fam.ps[0].w; let lb0 = fam.ps[0].word.len() as u32; let far = 440;
    // self-test: straight walls of every pair of pieces for 20 laps
    for i in 0..fam.ps.len() { for j in 0..fam.ps.len() {
        let mut row: Row = vec![]; let mut p = -200; while p < 0 { row.push((p, 0)); p += w0; }
        for q in [i, j, i] { row.push((p, q)); p += fam.ps[q].w; } while p < 200 { row.push((p, 0)); p += w0; }
        let mut b = lay(&fam, &row, 60);
        for m in 0..20i32 { let s = 20 + m as usize * 2; let (mut x, mut y, mut d) = (row[s].0 + m * fam.t, m * fam.h, 1usize);
            for e in s..row.len() - 10 - 2 * m as usize { assert!((x, y, d) == (row[e].0 + m * fam.t, m * fam.h, 1), "self-test {i} {j} lap {m} piece {e}");
                for &r in &fam.ps[row[e].1].word { let blk = b.contains(&(x, y)); assert!((blk ^ fam.flip) != r, "self-test turn {i} {j} lap {m} piece {e}"); if blk { b.remove(&(x, y)); } else { b.insert((x, y)); } d = (d + if r { 1 } else { 3 }) & 3; x += DX[d]; y += DY[d]; } } }
    } }
    // rows next to the corner
    fn ext(f: &Fam, r: &mut Row, p: i32, end: i32, res: &mut Vec<Row>) { if p >= end { res.push(r.clone()); return; } for i in 0..f.ps.len() { r.push((p, i)); ext(f, r, p + f.ps[i].w, end, res); r.pop(); } }
    let side = |lo: i32, hi: i32, keep: &dyn Fn(i32, i32) -> bool| -> Vec<Row> { let mut seen = HashSet::new(); let mut o = vec![];
        for ph in 0..w0 { let mut res = vec![]; ext(&fam, &mut vec![], lo + ph, hi, &mut res);
            for r in res { let mut row: Row = vec![]; let mut p = r[0].0; while p > -far { p -= w0; row.push((p, 0)); } row.reverse(); row.extend(&r);
                let l = r.last().unwrap(); p = l.0 + fam.ps[l.1].w; while p < far { row.push((p, 0)); p += w0; }
                let mut c: Vec<_> = lay(&fam, &row, 24).into_iter().filter(|c| c.1 > -20 && keep(c.0, c.1)).collect(); c.sort();
                if seen.insert((ph, c)) { o.push(row); } } } o };
    let ra = side(-ww - 2, 4, &|u, v| v >= u); let rb = side(-10, ww, &|u, v| v > -u); // world of B: x = v, y = -u; it owns y < x
    let nm = |r: &Row, lo: i32, hi: i32| r.iter().filter(|e| e.0 + fam.ps[e.1].w > lo && e.0 < hi).map(|e| fam.ps[e.1].name.clone()).collect::<Vec<_>>().join(" ") + &format!(" @{}", r.iter().find(|e| e.0 + fam.ps[e.1].w > lo).unwrap().0);
    let mut combos = vec![];
    for x in &ra { for y in &rb { // parity of x + y + heading
        if (x[0].0 + 1 - (y[0].0) - 2).rem_euclid(2) != 0 { continue; }
        combos.push(Combo { a: x.clone(), b: y.clone(), name: format!("[{} | {}]", nm(x, -ww - 2, 4), nm(y, -10, ww)) }); } }
    eprintln!("self-test ok; rows A {}, rows B {}, pairs {}", ra.len(), rb.len(), combos.len());
    let next = AtomicUsize::new(opt("from", 0.) as usize); let t0 = Instant::now(); let tot = Mutex::new((vec![0u64; laps as usize + 1], [0u64; 6], 0u64, 0u64, 0u64)); // hist, ends, steps, capped, late
    let done = AtomicUsize::new(0);
    std::thread::scope(|sc| { for _ in 0..nth { sc.spawn(|| loop {
        let ci = next.fetch_add(1, Ordering::Relaxed); if ci >= combos.len().min(opt("to", 1e9) as usize) { break; } if only >= 0 && ci as i64 != only { continue; }
        if t0.elapsed().as_secs_f64() > secs { break; }
        let c = &combos[ci]; let (la, lb) = (lay(&fam, &c.a, 90), lay(&fam, &c.b, 90));
        let mut g = vec![0u8; (N * N) as usize]; let mut def = vec![0u8; (N * N) as usize];
        for y in -HN + 2..HN - 2 { for x in -HN + 2..HN - 2 { let i = at(x, y);
            def[i] = if y >= x { la.contains(&(x, y)) } else { lb.contains(&(-y, x)) } as u8;
            let near = x > -dep && y > -dep && x <= out && y <= out;
            g[i] = if near || x <= -5 && y <= -5 && x > -40 && y > -40 { 2 } else { def[i] }; } }
        let ia = c.a.iter().position(|e| e.0 >= -30).unwrap(); let jb = c.b.iter().position(|e| e.0 >= 30).unwrap();
        let start = |n: i32| -> (i32, i32) { (c.a[ia + n as usize].0 + n * fam.t, n * fam.h) };
        // on lap n the far run starts at piece jb + n of wall B (further out each time, so that a joint left on the wall never gets there)
        let goal = |n: i32| -> (i32, i32) { (n * fam.h, -(c.b[jb + n as usize].0 + n * fam.t)) };
        let mut jr: Vec<u32> = vec![]; let mut fr: Vec<Frame> = vec![]; let mut len = vec![0u32; laps as usize + 1];
        let (mut hist, mut fails, mut steps, mut nodes, mut capped) = (vec![0u64; laps as usize + 1], [0u64; 6], 0u64, 0u64, 0u64);
        let s = start(0); let mut st = St { x: s.0, y: s.1, d: 1, n: 0, steps: 0, cost: 0 }; let mut lines: HashSet<Vec<u32>> = HashSet::new();
        let mut gl = goal(0); let mut lim = s.0 - 12;
        'main: loop {
            let kind = loop {
                let i = at(st.x, st.y); let v = g[i];
                if v == 2 { let b = budget + if st.n >= gfrom { gain * (st.n - gfrom + 1) } else { 0 };
                    g[i] = def[i]; fr.push(Frame { cell: i, jl: jr.len(), st, last: st.cost + 1 > b }); continue; }
                g[i] = v ^ 1; jr.push((i as u32) << 2 | v as u32); steps += 1; st.steps += 1;
                st.d = (st.d + if (v == 0) ^ fam.flip { 1 } else { 3 }) & 3; st.x += DX[st.d]; st.y += DY[st.d];
                if st.steps > extra + 400 + st.n as u32 * lb0 { break 2; }
                if st.y > st.n * fam.h + 40 || st.x > st.n * fam.h + 40 { break 0; }
                if st.x < lim && st.y > lim { break 4; }
                if st.y < gl.1 - 14 { break 3; }
                if st.d == 2 && (st.x, st.y) == gl {
                    // the rest of wall B: must be exactly the row of pieces
                    let mut ok = true;
                    'far: for e in jb + st.n as usize..jb + 6 + (2 * laps - st.n) as usize { for &r in &fam.ps[c.b[e].1].word { let i = at(st.x, st.y); let v = g[i]; if v == 2 || ((v == 0) ^ fam.flip) != r { ok = false; break 'far; }
                        g[i] = v ^ 1; jr.push((i as u32) << 2 | v as u32); steps += 1; st.d = (st.d + if r { 1 } else { 3 }) & 3; st.x += DX[st.d]; st.y += DY[st.d]; } }
                    if !ok { break 3; }
                    len[st.n as usize] = st.steps; st.n += 1; if st.n == laps { break 5; }
                    let s = start(st.n); st.x = s.0; st.y = s.1; st.d = 1; st.steps = 0; gl = goal(st.n); lim = s.0 - 12;
                }
            };
            fails[kind] += 1; hist[st.n as usize] += 1; nodes += 1;
            if st.n >= show { let l = len[..st.n as usize].to_vec(); if lines.insert(l.clone()) && lines.len() < 200 {
                let fl: Vec<String> = fr.iter().filter(|f| { let mut v = g[f.cell]; for e in &jr { if (e >> 2) as usize == f.cell { v = (e & 3) as u8; break; } } v != def[f.cell] }).map(|f| format!("{},{}", f.cell as i32 % N - HN, f.cell as i32 / N - HN)).collect();
                println!("{} laps={} pair={ci} {} flips={} steps={:?}", if st.n == laps { "CANDIDATE" } else { "long" }, st.n, c.name, fl.join(" "), l); } }
            loop { let Some(f) = fr.last_mut() else { break 'main };
                while jr.len() > f.jl { let e = jr.pop().unwrap(); g[(e >> 2) as usize] = (e & 3) as u8; }
                if f.last { g[f.cell] = 2; fr.pop(); continue; }
                f.last = true; g[f.cell] = 1 ^ def[f.cell]; let n0 = st.n; st = f.st; st.cost += 1; if st.n != n0 { gl = goal(st.n); lim = start(st.n).0 - 12; } break; }
            if cap > 0 && nodes >= cap { capped = 1; break; }
            if nodes & 0xffff == 0 && t0.elapsed().as_secs_f64() > secs { capped = 1; break; }
        }
        if capped > 0 { println!("CUT pair={ci}"); }
        let mut t = tot.lock().unwrap(); for i in 0..hist.len() { t.0[i] += hist[i]; } for i in 0..6 { t.1[i] += fails[i]; } t.2 += steps; t.3 += capped;
        let k = done.fetch_add(1, Ordering::Relaxed) + 1; if k % 200 == 0 { eprintln!("{k}/{} {:.0}s {:?}", combos.len(), t0.elapsed().as_secs_f64(), t.0); }
    }); } });
    let mut t = tot.into_inner().unwrap(); while t.0.len() > 1 && *t.0.last().unwrap() == 0 { t.0.pop(); }
    println!("SUMMARY {} | pairs {} done {} cut short {} | steps={} secs={:.0} | ends: outside={} too-long={} lost-on-B={} back-on-A={} survived={} | laps {:?}", a[1..].join(" "), combos.len(), done.load(Ordering::Relaxed), t.3, t.2, t0.elapsed().as_secs_f64(), t.1[0], t.1[2], t.1[3], t.1[4], t.1[5], t.0);
}
