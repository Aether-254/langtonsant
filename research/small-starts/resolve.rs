// resolve maxsteps boards out: longer runs for boards that were not decided (use a big grid: LANTW=4096 at compile time, see README).
mod ant;
use ant::*;
use std::io::Write;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let cap: u64 = a[1].parse().unwrap();
    let mut out = std::fs::File::create(&a[3]).unwrap(); let mut s = Sim::new(); let (mut hw, mut sp, mut un, mut n) = (0, 0, 0, 0); let mut mx = 0;
    let mut seen = std::collections::HashSet::new();
    for line in std::fs::read_to_string(&a[2]).unwrap().lines() {
        let v: Vec<i32> = line.split(' ').last().unwrap().split(|c| c == ',' || c == '[' || c == ']').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        let b: Vec<P> = v.chunks(2).map(|c| (c[0], c[1])).collect(); if !seen.insert(b.clone()) { continue; } n += 1;
        let f = s.run(&b, cap);
        if f == Fate::Highway { hw += 1; mx = mx.max(s.steps); }
        else if s.score as u64 >= s.steps / 32 / 3 { sp += 1; writeln!(out, "{} spiral {} {} {}", b.len(), s.steps, s.score, show(&b)).unwrap(); }
        else { un += 1; writeln!(out, "{} open {:?} {} {} {}", b.len(), f, s.steps, s.score, show(&b)).unwrap(); }
    }
    println!("boards {} highway {} (latest found at step {}) spiral-like {} still open {}", n, hw, mx, sp, un);
}
