// walk kmax seconds seed boards.txt out: random walk on spiral starts with at most kmax squares (ant at origin facing north).
// Proposal: take 0..3 squares away and add 0..2 (squares read by the present walk, or near a removed one). Accept if the run
// is still a spiral (150 wall windows). Every accepted board is moved to the smallest board on its own past.
// The walk forgets its seed slowly; `kept` counts how many squares of the seed are still there.
mod ant;
use ant::*;
use std::collections::{BTreeMap, HashSet};
use std::io::Write;
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let kmax: usize = a[1].parse().unwrap(); let secs: f64 = a[2].parse().unwrap();
    let mut r = Rng(a[3].parse::<u64>().unwrap().wrapping_mul(0x9E3779B97F4A7C15) | 1); for _ in 0..20 { r.next(); }
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[5]).unwrap();
    let seeds: Vec<Vec<P>> = std::fs::read_to_string(&a[4]).unwrap().lines().map(|line| {
        let v: Vec<i32> = line.split(' ').last().unwrap().split(|c| c == ',' || c == '[' || c == ']').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        v.chunks(2).map(|c| (c[0], c[1])).collect() }).collect();
    const M: [(usize, usize); 9] = [(1, 0), (0, 1), (1, 1), (2, 1), (2, 0), (2, 2), (3, 2), (3, 1), (1, 1)];
    let wt = [12, 12, 45, 12, 3, 6, 3, 2, 5];
    let mut la = Lanes::new(); let mut s = Sim::new();
    let mut st = [[0u64; 2]; 9]; let mut found: HashSet<Vec<P>> = HashSet::new(); let mut by: BTreeMap<usize, u64> = BTreeMap::new(); let mut un = 0u64;
    struct C { seed: Vec<P>, s: Vec<P>, fresh: Vec<P>, prop: Vec<P>, mv: usize }
    let mut ch: Vec<C> = vec![];
    let list = |s: &mut Sim, b: &[P]| -> Vec<P> { s.run(b, 9000); let n = s.nf.min(1600); s.fresh[1..n].iter().map(|&i| xy(i)).collect() };
    for l in 0..L { let b = seeds[r.below(seeds.len())].clone(); let f = list(&mut s, &b); la.start(l, &b); ch.push(C { seed: b.clone(), s: b.clone(), fresh: f, prop: b, mv: 8 }); }
    let t0 = Instant::now(); let mut kept = [0u64; 20]; let mut acc = 0u64; let mut low = 99;
    while t0.elapsed().as_secs_f64() < secs { for _ in 0..200 {
        let o = la.block(40000, 150);
        for l in 0..L { if let Some(o) = o[l] {
            let c = &mut ch[l]; st[c.mv][0] += 1;
            if o.n64 >= 150 {
                let b: Vec<P> = c.prop.iter().cloned().filter(|&p| la.s[l].g[ix(p) as usize] & 2 != 0).collect();
                let q = back(&b, (0, 0), 0, 3000, b.len() + 40); let w = if q.0 < b.len() { norm(&q.2, q.3, q.4) } else { let mut b = b; b.sort(); b };
                st[c.mv][1] += 1; acc += 1;
                c.fresh = list(&mut s, &w); c.s = w.clone();
                kept[c.seed.iter().filter(|p| w.contains(p)).count().min(19)] += 1;
                if w.len() < low { low = w.len(); println!("  {:.0} s: {} squares {}", t0.elapsed().as_secs_f64(), low, show(&w)); }
                if found.insert(w.clone()) { *by.entry(w.len()).or_insert(0) += 1; writeln!(out, "{} walk {}", w.len(), show(&w)).unwrap(); if w.len() < 12 { println!("FOUND {} {}", w.len(), show(&w)); } }
            } else if o.fate != Fate::Highway { un += 1; }
            loop {
                let mut x = r.below(100); let mut m = 0; while x >= wt[m] { x -= wt[m]; m += 1; }
                let (rem, add) = M[m]; if c.s.len() + add > kmax + rem || c.s.len() < rem + 1 { continue; }
                let mut p = c.s.clone(); let mut gone = vec![];
                for _ in 0..rem { let j = r.below(p.len()); gone.push(p.swap_remove(j)); }
                for _ in 0..add { loop {
                    let q = if !gone.is_empty() && r.below(3) == 0 { let g = gone[r.below(gone.len())]; (g.0 + r.below(9) as i32 - 4, g.1 + r.below(9) as i32 - 4) } else { c.fresh[(r.unit().powf(1.3) * c.fresh.len() as f64) as usize] };
                    if !p.contains(&q) { p.push(q); break; } } }
                c.prop = p; c.mv = m; break;
            }
            la.start(l, &c.prop);
        } }
    } }
    println!("kmax {} seconds {:.0} runs {} accepted {} different boards by size {:?} not decided {} ", kmax, t0.elapsed().as_secs_f64(), st.iter().map(|x| x[0]).sum::<u64>(), acc, by, un);
    println!("  moves (away, added): runs, spirals: {}", (0..9).map(|m| format!("(-{},+{}): {}, {}", M[m].0, M[m].1, st[m][0], st[m][1])).collect::<Vec<_>>().join("; "));
    println!("  squares of the seed kept, count over accepted boards {:?}; at the end {:?}", kept, ch.iter().map(|c| (c.s.len(), c.seed.iter().filter(|p| c.s.contains(p)).count())).collect::<Vec<_>>());
}
