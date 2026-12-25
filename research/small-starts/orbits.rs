// orbits seconds seed kmax known.txt out [tail]: walk on the graph of spiral orbits.
// An orbit is stored as its smallest board (ant at the origin facing north). Moves:
//  A: flip one square in any state of the orbit between BACK steps before the start and FWD steps after it.
//     Such a flip only matters at the last visit r before it and the next visit s after it. First the past (from r) is
//     run back, and only if its smallest population is <= kmax the future (from s) is run.
//  B: take 1..3 squares of the smallest board away and add 0..2 squares that the changed ant or the old ant reads.
mod ant;
use ant::*;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::time::Instant;
const BACK: usize = 400; const FWD: usize = 6000;
/// Smallest population on the backward run (array version). Gives up above `giveup` or after max steps.
fn back_fast(g: &mut Vec<u8>, black: &[P], p: P, h: usize, max: usize, giveup: usize) -> (usize, Vec<P>) {
    let mut log: Vec<i32> = vec![];
    for &q in black { g[ix(q) as usize] = 1; }
    let (mut i, mut h, mut n) = (ix(p), h, black.len()); let mut best = (n, 0usize, i, h);
    for t in 1..=max {
        i -= D[h]; let c = &mut g[i as usize]; log.push(i);
        if *c == 1 { *c = 0; n -= 1; h = (h + 3) & 3 } else { *c = 1; n += 1; h = (h + 1) & 3 }
        if n < best.0 { best = (n, t, i, h) }
        if n > giveup.max(best.0 + 60) { break; }
        let (x, y) = xy(i); if x.abs().max(y.abs()) > W as i32 / 2 - 5 { break; }
    }
    for k in (best.1..log.len()).rev() { g[log[k] as usize] ^= 1; }
    let mut out: Vec<P> = vec![];
    for &i in log.iter() { if g[i as usize] == 1 { g[i as usize] = 0; out.push(xy(i)); } }
    for &q in black { if g[ix(q) as usize] == 1 { g[ix(q) as usize] = 0; out.push(q); } }
    assert_eq!(out.len(), best.0);
    (best.0, norm(&out, xy(best.2), best.3))
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let secs: f64 = a[1].parse().unwrap(); let mut r = Rng(a[2].parse::<u64>().unwrap().wrapping_mul(0x9E3779B97F4A7C15) | 1);
    // kmax > 0: fixed limit. kmax < 0: limit = smallest board so far + |kmax| (a descent)
    let kk: i32 = a[3].parse().unwrap(); let mut kmax = kk.max(0) as usize; let mut low = usize::MAX;
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[5]).unwrap();
    let nb: usize = a[6].parse().unwrap();
    let mut s = Sim::new(); let mut g = vec![0u8; W * W];
    let mut pool: HashMap<Vec<P>, (u32, usize)> = HashMap::new();   // board -> (times expanded, seed family)
    let mut dead: HashSet<Vec<P>> = HashSet::new();                 // boards already run that are not spirals
    for (n, l) in std::fs::read_to_string(&a[4]).unwrap().lines().enumerate() {
        let v: Vec<i32> = l.split(' ').skip(1).map(|x| x.parse().unwrap()).collect();
        let b: Vec<P> = v[3..].chunks(2).map(|c| (c[0], c[1])).collect();
        let (_, b) = back_fast(&mut g, &b, (v[0], v[1]), v[2] as usize, 20000, 200);
        pool.insert(b, (0, n));
    }
    let known: HashSet<Vec<P>> = pool.keys().cloned().collect();
    let t0 = Instant::now();
    let mut st = [[0u64; 3]; 9]; // per move: tried, passed the backward filter, spirals
    let mut expanded = 0; let mut unres = 0;
    let dd: [P; 4] = [(0, 1), (1, 0), (0, -1), (-1, 0)];
    for b in pool.keys() { low = low.min(b.len()); }
    while t0.elapsed().as_secs_f64() < secs {
        if kk < 0 { kmax = low + (-kk) as usize; }
        // choose: small boards first, few expansions first, random tie break
        let (b0, fam) = { let mut bk = None; let mut bs = f64::MAX;
            for (b, &(e, fam)) in &pool { let sc = b.len() as f64 + 1.5 * e as f64 + 2.0 * r.unit(); if sc < bs { bs = sc; bk = Some((b.clone(), fam)); } } bk.unwrap() };
        let e = pool.get_mut(&b0).unwrap(); e.0 += 1; let first = e.0 == 1; expanded += 1;
        let mut cand: Vec<(Vec<P>, usize)> = vec![];
        if first {
            // the walk from BACK steps before to FWD steps after
            let mut set: HashSet<P> = b0.iter().cloned().collect(); let (mut p, mut h) = ((0, 0), 0usize);
            for _ in 0..BACK { p = (p.0 - dd[h].0, p.1 - dd[h].1); if set.remove(&p) { h = (h + 3) & 3 } else { set.insert(p); h = (h + 1) & 3 } }
            let mut visits: HashSet<P> = HashSet::new();
            for t in 0..BACK + FWD {
                // state before step t; the last step visited q: flip q now (last visit = step t-1)
                let q = p; if set.remove(&q) { h = (h + 3) & 3 } else { set.insert(q); h = (h + 1) & 3 }
                p = (p.0 + dd[h].0, p.1 + dd[h].1); visits.insert(q);
                if set.len() > 400 { break; }
                let mut v: Vec<P> = set.iter().cloned().collect();
                if let Some(j) = v.iter().position(|&x| x == q) { v.swap_remove(j); } else { v.push(q); }
                st[0][0] += 1;
                let (m, nb) = back_fast(&mut g, &v, p, h, 4000, 120 + set.len());
                if m <= kmax { cand.push((nb, 0)); }
                if t == BACK { // squares never read before: one more black square, all places the ant reads
                    let _ = t;
                }
            }
        }
        // B moves
        s.run(&b0, 6000); let fr: Vec<P> = s.fresh_cells().skip(1).collect();
        let pick = |r: &mut Rng| fr[(r.unit().powf(1.3) * fr.len() as f64) as usize];
        for _ in 0..nb {
            let mv = 1 + r.below(8); let (rem, add) = [(1, 0), (2, 1), (1, 1), (0, 1), (3, 2), (2, 2), (3, 1), (2, 0)][mv - 1];
            if b0.len() + add - rem > kmax { continue; }
            let mut v = b0.clone(); let mut gone = vec![];
            for _ in 0..rem { let j = r.below(v.len()); gone.push(v.swap_remove(j)); }
            for _ in 0..add { let q = if !gone.is_empty() && r.below(3) == 0 { let g = gone[r.below(gone.len())]; (g.0 + r.below(9) as i32 - 4, g.1 + r.below(9) as i32 - 4) } else { pick(&mut r) };
                if !v.contains(&q) { v.push(q) } }
            v.sort(); st[mv][0] += 1; cand.push((v, mv));
        }
        for (v, mv) in cand {
            if dead.contains(&v) || pool.contains_key(&v) { continue; }
            st[mv][1] += 1;
            let f = s.run(&v, 60000);
            if f == Fate::Highway || s.score < 150 { if f != Fate::Highway { unres += 1; } dead.insert(v); continue; }
            // drop squares that are never read, then go to the smallest board of the orbit
            let v: Vec<P> = v.into_iter().filter(|&p| s.g[ix(p) as usize] & 2 != 0).collect();
            let (m, w) = back_fast(&mut g, &v, (0, 0), 0, 20000, 200);
            if m <= kmax && !pool.contains_key(&w) {
                st[mv][2] += 1;
                writeln!(out, "{} {} {} {}", m, mv, fam, show(&w)).unwrap();
                if m < 12 { println!("FOUND {} {}", m, show(&w)); }
                if m < low { low = m; println!("  {:.0} s: {} squares, {} spirals so far {}", t0.elapsed().as_secs_f64(), m, pool.len(), show(&w)); }
                pool.insert(w, (0, fam));
            }
        }
        if dead.len() > 5_000_000 { dead.clear(); }
    }
    let mut c = std::collections::BTreeMap::new(); for b in pool.keys() { let e = c.entry(b.len()).or_insert((0, 0)); e.0 += 1; if known.contains(b) { e.1 += 1 } }
    println!("seconds {:.0} kmax {} expanded {} unresolved {} orbits by smallest board (all, known) {:?}", t0.elapsed().as_secs_f64(), kmax, expanded, unres, c);
    for (j, n) in ["A one flip", "B -1", "B -2+1", "B -1+1", "B +1", "B -3+2", "B -2+2", "B -3+1", "B -2"].iter().enumerate() { println!("  {:10} tried {} run forward {} new spirals {}", n, st[j][0], st[j][1], st[j][2]); }
}
