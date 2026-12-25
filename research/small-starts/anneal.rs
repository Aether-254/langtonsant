// anneal K seconds seed T patience out [core.txt]: simulated annealing over starts with at most K black squares.
// Energy: -ln(1 + wall windows seen before the highway). A hit is a run with 150 wall windows of 64 turns.
mod ant;
use ant::*;
use std::io::Write;
use std::time::Instant;
struct C { s: Vec<P>, f: f64, fresh: Vec<P>, prop: Vec<P>, best: f64, age: u32 }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let k: usize = a[1].parse().unwrap(); let secs: f64 = a[2].parse().unwrap(); let seed: u64 = a[3].parse().unwrap();
    let temp: f64 = a[4].parse().unwrap(); let pat: u32 = a[5].parse().unwrap();
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[6]).unwrap();
    let core: Vec<P> = if a.len() > 7 { let n: Vec<i32> = a[7].split(',').map(|x| x.parse().unwrap()).collect(); n.chunks(2).map(|c| (c[0], c[1])).collect() } else { vec![] };
    let nc = core.len();
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1); for _ in 0..20 { r.next(); }
    let mut la = Lanes::new();
    let mut ch: Vec<C> = (0..L).map(|_| C { s: core.clone(), f: -1.0, fresh: vec![], prop: core.clone(), best: 0.0, age: 0 }).collect();
    for l in 0..L { la.start(l, &ch[l].prop) }
    let t0 = Instant::now();
    let (mut runs, mut hits, mut restarts, mut long) = (0u64, 0u64, 0u64, 0u64);
    let mut hist = [0u64; 9]; let mut seen = std::collections::HashSet::new();
    while t0.elapsed().as_secs_f64() < secs { for _ in 0..200 {
        let o = la.block(40000, 150);
        for l in 0..L { if let Some(o) = o[l] {
            runs += 1;
            let c = &mut ch[l];
            let f = (1.0 + o.n32 as f64 + 3.0 * o.n64 as f64).ln();
            if o.fate == Fate::Long { long += 1 }
            if o.n64 >= 150 {
                let mut b: Vec<P> = c.prop.iter().cloned().filter(|&p| la.s[l].g[ix(p) as usize] & 2 != 0).collect(); b.sort();
                if seen.insert(b.clone()) { hits += 1; writeln!(out, "{} {:.1} {}", b.len(), t0.elapsed().as_secs_f64(), show(&b)).unwrap(); }
            }
            c.age += 1;
            if o.n64 >= 150 || c.age > pat {
                hist[((if o.n64 >= 150 { f } else { c.best }) as usize).min(8)] += 1; restarts += 1;
                *c = C { s: core.clone(), f: -1.0, fresh: vec![], prop: core.clone(), best: 0.0, age: 0 };
                la.start(l, &c.prop); continue;
            }
            if c.f < 0.0 || f >= c.f || r.unit() < ((f - c.f) / temp).exp() {
                c.f = f;
                c.s = c.prop.iter().cloned().enumerate().filter(|&(j, p)| j < nc || la.s[l].g[ix(p) as usize] & 2 != 0).map(|x| x.1).collect();
                let n = o.nf.min(2500); c.fresh.clear(); c.fresh.extend(la.s[l].fresh[1..n].iter().map(|&i| xy(i)));
                if f > c.best + 0.01 { c.best = f; c.age = 0 }
            }
            let mut p = c.s.clone(); let mut gone = vec![];
            let fill = p.len() < k;
            let m = if fill && r.below(4) > 0 { 0 } else { [1, 1, 1, 1, 1, 1, 2, 2, 2, 3][r.below(10)] };
            for _ in 0..m.min(p.len() - nc) { let j = nc + r.below(p.len() - nc); gone.push(p.swap_remove(j)); }
            let m = if fill && m == 0 { 1 } else { m };
            for _ in 0..m { if p.len() < k { loop {
                let q = if !gone.is_empty() && r.below(5) == 0 { let g = gone[r.below(gone.len())]; (g.0 + r.below(7) as i32 - 3, g.1 + r.below(7) as i32 - 3) }
                    else { c.fresh[(r.unit().powf(1.5) * c.fresh.len() as f64) as usize] };
                if q != (0, 0) && !p.contains(&q) { p.push(q); break; }
            } } }
            c.prop = p; la.start(l, &c.prop);
        } }
    } }
    println!("K {} T {} patience {} core {} seed {}: seconds {:.0} runs {} steps {:.3e} long {} restarts {} hits {} best-ln histogram {:?}", k, temp, pat, nc, seed, t0.elapsed().as_secs_f64(), runs, la.steps as f64, long, restarts, hits, hist);
}
