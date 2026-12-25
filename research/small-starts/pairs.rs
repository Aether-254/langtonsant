// pairs periods seconds boards.txt out: for every board, add two squares in all ways: the first on any square q1 the ant reads
// before its highway is found (and in `periods` more periods), the second on any square q2 that the changed ant reads
// later than q1, up to the same limit. Boards with one square added are run too.
mod ant;
use ant::*;
use std::collections::HashSet;
use std::io::Write;
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let per: usize = a[1].parse().unwrap(); let secs: f64 = a[2].parse().unwrap();
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[4]).unwrap();
    let mut s = Sim::new(); let mut la = Lanes::new(); let mut open = vec![]; let t0 = Instant::now();
    for line in std::fs::read_to_string(&a[3]).unwrap().lines() {
        let v: Vec<i32> = line.split(' ').last().unwrap().split(|c| c == ',' || c == '[' || c == ']').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        let b0: Vec<P> = v.chunks(2).map(|c| (c[0], c[1])).collect();
        let (mut runs, mut hits) = (0u64, 0u64); let mut hist = std::collections::BTreeMap::new(); let mut orb: HashSet<Vec<P>> = HashSet::new();
        let f0 = s.run(&b0, 100000); s.more(104 * per); let q1s: Vec<P> = s.fresh_cells().filter(|q| !b0.contains(q)).collect(); let total = q1s.len();
        let mut next = 0; let mut queue: Vec<Vec<P>> = vec![]; let mut cur: Vec<Option<Vec<P>>> = vec![None; L]; for l in 0..L { la.start(l, &[]); }
        let mut stopped = false;
        loop {
            if t0.elapsed().as_secs_f64() > secs { stopped = true; break; }
            while queue.len() < L && next < total {
                let q1 = q1s[next]; next += 1; let mut b = b0.clone(); b.push(q1); queue.push(b.clone());
                s.run(&b, 100000); s.more(104 * per);
                let mut on = false; for q in s.fresh_cells() { if q == q1 { on = true; } else if on && !b.contains(&q) { let mut c = b.clone(); c.push(q); queue.push(c); } }
            }
            let mut busy = false;
            for l in 0..L { if cur[l].is_none() { if let Some(c) = queue.pop() { la.start(l, &c); cur[l] = Some(c); } } busy |= cur[l].is_some(); }
            if !busy { break; }
            for _ in 0..50 { let o = la.block(100000, 150); let mut any = false;
                for l in 0..L { if let Some(o) = o[l] { any = true; if let Some(c) = cur[l].take() { runs += 1;
                    if o.n64 >= 150 { hits += 1; let b: Vec<P> = c.iter().cloned().filter(|&p| la.s[l].g[ix(p) as usize] & 2 != 0).collect();
                        let q = back(&b, (0, 0), 0, 20000, 200); let w = norm(&q.2, q.3, q.4);
                        if orb.insert(w.clone()) { *hist.entry(q.0).or_insert(0) += 1; writeln!(out, "{} pairs {}", q.0, show(&w)).unwrap(); if q.0 < 12 { println!("FOUND {} {}", q.0, show(&w)); } } }
                    else if o.fate != Fate::Highway { open.push(c); } } la.start(l, &[]); } }
                if any { break; } }
        }
        println!("{} base {} ({:?}) first squares {} of {} {} boards run {} spirals {} by smallest board {:?} not decided in 100000 steps {} seconds {:.0} base squares {}", if stopped { "STOPPED" } else { "complete" }, b0.len(), f0, next, total, if stopped { "(not finished)" } else { "" }, runs, hits, hist, open.len(), t0.elapsed().as_secs_f64(), show(&b0));
        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{}.unresolved", a[4])).unwrap(); for u in open.drain(..) { let u: Vec<P> = u; writeln!(f, "{} u {}", u.len(), show(&u)).unwrap(); }
        if stopped { break; }
    }
}
