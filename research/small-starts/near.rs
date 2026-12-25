// near r add periods seconds skip boards.txt out: for every board take away every set of r squares; with add = 1 also put one
// square on every place that the ant then reads before its highway is found and in `periods` more periods of the highway.
mod ant;
use ant::*;
use std::collections::HashSet;
use std::io::Write;
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let n = |i: usize| a[i].parse::<usize>().unwrap();
    let (r, add, per, secs, skip) = (n(1), n(2), n(3), n(4) as f64, n(5));
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[7]).unwrap();
    let mut s = Sim::new(); let mut la = Lanes::new(); let t0 = Instant::now();
    let mut seen: HashSet<Vec<P>> = HashSet::new();
    let (mut nb, mut bases, mut runs, mut hits, mut dup) = (0, 0u64, 0u64, 0u64, 0u64); let mut hist = std::collections::BTreeMap::new();
    let mut unres: Vec<Vec<P>> = vec![]; let mut orb: HashSet<Vec<P>> = HashSet::new();
    let mut good = |b: &[P], hits: &mut u64, out: &mut std::fs::File, s: &mut Sim| {
        *hits += 1; s.run(b, 40000);
        let b: Vec<P> = b.iter().cloned().filter(|&p| s.g[ix(p) as usize] & 2 != 0).collect();
        let q = back(&b, (0, 0), 0, 20000, 200); let w = norm(&q.2, q.3, q.4);
        if orb.insert(w.clone()) { *hist.entry(q.0).or_insert(0) += 1; writeln!(out, "{} near {}", q.0, show(&w)).unwrap(); if q.0 < 12 { println!("FOUND {} {}", q.0, show(&w)); } }
    };
    'all: for line in std::fs::read_to_string(&a[6]).unwrap().lines().skip(skip) {
        let v: Vec<i32> = line.split(' ').last().unwrap().split(|c| c == ',' || c == '[' || c == ']').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        let b0: Vec<P> = v.chunks(2).map(|c| (c[0], c[1])).collect();
        let mut queue: Vec<Vec<P>> = vec![];
        for m in 0u64..1 << b0.len() { if m.count_ones() as usize != r { continue; }
            let b: Vec<P> = b0.iter().enumerate().filter(|(j, _)| m >> j & 1 == 0).map(|x| *x.1).collect();
            bases += 1;
            let f = s.run(&b, 100000);
            if s.score >= 150 { let b = b.clone(); good(&b, &mut hits, &mut out, &mut s); s.run(&b, 40000); } else if f != Fate::Highway { unres.push(b.clone()); }
            if add == 0 { continue; }
            s.more(104 * per);
            // a base square that is never read may be dropped: then the board is a smaller one plus one square, still run
            for q in s.fresh_cells() { if !b.contains(&q) { let mut c = b.clone(); c.push(q); c.sort(); if seen.insert(c.clone()) { queue.push(c); } else { dup += 1; } } }
        }
        let mut cur: Vec<Option<Vec<P>>> = vec![None; L];
        loop {
            if t0.elapsed().as_secs_f64() > secs { println!("stopped by the time limit inside board {}", nb + skip); break 'all; }
            let mut busy = false;
            for l in 0..L { if cur[l].is_none() { if let Some(c) = queue.pop() { la.start(l, &c); cur[l] = Some(c); } else { la.start(l, &[]); } } busy |= cur[l].is_some(); }
            if !busy { break; }
            for _ in 0..50 { let o = la.block(100000, 150); let mut any = false;
                for l in 0..L { if let Some(o) = o[l] { any = true; if let Some(c) = cur[l].take() { runs += 1;
                    if o.n64 >= 150 { good(&c, &mut hits, &mut out, &mut s); } else if o.fate != Fate::Highway { unres.push(c); } } la.start(l, &[]); } }
                if any { break; } }
        }
        nb += 1;
    }
    println!("take away {} add {}: boards done {} (skip {}) sets taken away {} boards run {} (repeats left out {}) spirals {} distinct orbits by smallest board {:?} not decided in 100000 steps {} seconds {:.0}", r, add, nb, skip, bases, runs, dup, hits, hist, unres.len(), t0.elapsed().as_secs_f64());
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{}.unresolved", a[7])).unwrap(); for u in unres { writeln!(f, "{} u {}", u.len(), show(&u)).unwrap(); }
}
