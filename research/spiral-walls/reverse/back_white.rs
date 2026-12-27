// Exact backward (constraint) search for m = 1 corners (with optional WHITE-TRAIL constraint!).
// Based on research/spiral-walls/corners/back.rs, extended to all 1-lap white-wake walls:
//   East: E4 (right), E48
//   West: V, W16, W24, L20a (line), L20b (three), W48b
//
// Usage: back_white A B convex|concave BACK HEIGHT STATECAP [white_trail=0|1]
// When white_trail=1, fin() enforces that every finalized sigma-line exits into a WHITE trail (w[k] == 0).
use std::{collections::{HashMap, VecDeque}, env};

const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
const N: usize = 64;

struct W { word: Vec<bool>, h: i32, r: i32, west: bool } // h = heading at word start minus travel heading

fn wall(n: &str) -> W {
    let (w, h, r, west) = match n {
        "V" | "V32" => ("RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR", 1, 2, true),
        "W16"       => ("RRRLRLRLLLLRLRLR", 1, 1, true),
        "W24" | "24"=> ("RRRLRRRRLLLLRLLLLRLLRRLR", 1, 1, true),
        "L20a"|"line"=>("RRRLRRRRLLLLRLLLLRLR", 1, 3, true),
        "L20b"|"three"=>("RRRLRLLLLRLLLLRRRRLR", 1, 1, true),
        "W48b"      => ("RRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRLR", 1, 1, true),
        "E4"|"B"|"right" => ("RRLL", 3, 1, false),
        "E48"       => ("RRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLLR", 3, 1, false),
        _ => panic!("unknown wall: {}", n),
    };
    W { word: w.bytes().map(|b| b == b'L').collect(), h, r, west }
}

#[derive(Clone, Copy, Default)]
struct Col { base: i32, kn: u32, a0: u32, cur: u32 }

#[derive(Clone)]
struct St { c: [Col; N], x: i32, y: i32, h: u8, fm: i32 }

struct P { b: i32, hh: i32, d: u32, chk: i32, a: i32, bb: i32, ix: i32, iy: i32, white_trail: bool }

#[derive(PartialEq, Debug)]
enum Ev { Ok(bool), Need, DieB, DieH, DieC }

fn fin(c: &Col, d: u32, white_trail: bool) -> bool {
    let mut w = [0u32; 8];
    for i in (0..32u32).rev() {
        let k = (i % d) as usize;
        if c.kn >> i & 1 == 1 {
            if c.a0 >> i & 1 != w[k] { return false; }
            w[k] = c.cur >> i & 1;
        }
    }
    if white_trail {
        for k in 0..d as usize {
            if w[k] != 0 { return false; }
        }
    }
    true
}

impl St {
    fn new(x: i32, y: i32, h: u8, p: &P) -> St {
        St { c: [Col::default(); N], x, y, h, fm: p.a * x + p.bb * y - 1 }
    }
    fn step(&mut self, p: &P, g: Option<bool>) -> Ev {
        let f = p.a * self.x + p.bb * self.y;
        if f < self.fm - p.b { return Ev::DieB; }
        while f > self.fm {
            let o = self.fm - p.b;
            if o > p.chk && !fin(&self.c[o.rem_euclid(N as i32) as usize], p.d, p.white_trail) {
                return Ev::DieC;
            }
            self.fm += 1;
            self.c[self.fm.rem_euclid(N as i32) as usize] = Col::default();
        }
        let q = p.ix * self.x + p.iy * self.y;
        let c = &mut self.c[f.rem_euclid(N as i32) as usize];
        if c.kn == 0 { c.base = q; }
        let mut i = q - c.base;
        if i < 0 {
            let top = 31 - c.kn.leading_zeros() as i32;
            if top - i >= p.hh { return Ev::DieH; }
            let s = (-i) as u32;
            c.kn <<= s; c.a0 <<= s; c.cur <<= s; c.base = q; i = 0;
        } else if i >= p.hh {
            return Ev::DieH;
        }
        let r = 1u32 << i;
        if c.kn & r == 0 {
            match g {
                None => return Ev::Need,
                Some(w) => { c.kn |= r; if w { c.a0 |= r; c.cur |= r; } }
            }
        }
        let v = c.cur & r != 0;
        c.cur ^= r;
        self.h = (self.h + if v { 3 } else { 1 }) & 3;
        self.x += DX[self.h as usize];
        self.y += DY[self.h as usize];
        Ev::Ok(v)
    }
    fn pack(&self, p: &P) -> Vec<u32> {
        let q = p.ix * self.x + p.iy * self.y;
        let mut v = vec![self.h as u32 | ((self.fm - p.a * self.x - p.bb * self.y + 4096) as u32) << 2];
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[f.rem_euclid(N as i32) as usize];
            if c.kn == 0 { v.extend([0, 0, 0, 0]); }
            else { v.extend([(c.base - q) as u32, c.kn, c.a0, c.cur]); }
        }
        v
    }
    fn key(&self, p: &P) -> u128 {
        let mut a = 0x9E3779B97F4A7C15u64;
        let mut b = 0xD6E8FEB86659FD93u64;
        for x in self.pack(p) {
            a = (a ^ x as u64).wrapping_mul(0xff51afd7ed558ccd); a ^= a >> 32;
            b = (b.rotate_left(23) ^ x as u64).wrapping_mul(0xc4ceb9fe1a85ec53); b ^= b >> 29;
        }
        (a as u128) << 64 | b as u128
    }
    fn full(&self, p: &P) -> Box<[u32]> {
        let mut v = vec![self.x as u32, self.y as u32, self.h as u32, self.fm as u32];
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[f.rem_euclid(N as i32) as usize];
            v.extend([c.base as u32, c.kn, c.a0, c.cur]);
        }
        v.into()
    }
    fn unfull(p: &P, v: &[u32]) -> St {
        let mut s = St { c: [Col::default(); N], x: v[0] as i32, y: v[1] as i32, h: v[2] as u8, fm: v[3] as i32 };
        let mut i = 4;
        for f in s.fm - p.b..=s.fm {
            s.c[f.rem_euclid(N as i32) as usize] = Col { base: v[i] as i32, kn: v[i+1], a0: v[i+2], cur: v[i+3] };
            i += 4;
        }
        s
    }
}

fn gcd(a: i32, b: i32) -> i32 { if b == 0 { a } else { gcd(b, a % b) } }

fn main() {
    let a: Vec<String> = env::args().collect();
    let (wa, wb) = (wall(&a[1]), wall(&a[2]));
    assert!(wa.west == wb.west, "chirality mismatch");
    let convex = a[3] == "convex";
    let (b, hh, cap): (i32, i32, usize) = (a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap());
    let white_trail = a.get(7).map_or(false, |s| s == "1" || s == "white");
    assert!(b < N as i32 - 1 && hh <= 32);

    let t1 = if wa.west { 3 } else { 1 };
    let t2 = if convex { 2 } else { 0 };
    let n2x = if wa.west == convex { -1 } else { 1 };
    let (sx, sy) = (wb.r * n2x, wa.r);
    let g = gcd(wa.r, wb.r);
    let (ex, ey) = (sx / g, sy / g);
    let mut fa = ey;
    let mut fb = -ex;
    if fa * DX[t1] + fb * DY[t1] < 0 { fa = -fa; fb = -fb; }
    assert!(fa * DX[t1] + fb * DY[t1] > 0 && fa * DX[t2] + fb * DY[t2] > 0);
    let (ix, iy) = if ey == 1 { (0, 1) } else if ex.abs() == 1 { (ex, 0) } else { panic!() };
    let mut p = P { b, hh, d: g as u32, chk: 0, a: fa, bb: fb, ix, iy, white_trail };

    let clean = |w: &W, t: usize, p: &mut P, tag: u8, goal: &mut HashMap<u128, (u8, usize)>, roots: &mut Vec<(St, usize)>| -> bool {
        let n = w.word.len();
        let mut s = St::new(0, 0, ((t as i32 + w.h).rem_euclid(4)) as u8, p);
        p.chk = s.fm + 80 + p.b;
        for i in 0..n * 60 {
            let e = match s.step(p, None) {
                Ev::Need => {
                    if i >= n * 50 {
                        goal.insert(s.key(p), (tag, i % n));
                        if tag == 0 && i < n * 51 { roots.push((s.clone(), i % n)); }
                    }
                    s.step(p, Some(w.word[i % n]))
                }
                e => e,
            };
            match e {
                Ev::Ok(r) if r == w.word[i % n] => {}
                e => { println!("wall {} does not fit window (B={}, H={}): {:?} at step {}", tag, p.b, p.hh, e, i); return false; }
            }
        }
        true
    };

    let mut goal = HashMap::new();
    let mut roots = vec![];
    let mut dum = vec![];
    if !clean(&wa, t1, &mut p, 0, &mut goal, &mut roots) || !clean(&wb, t2, &mut p, 1, &mut goal, &mut dum) {
        return;
    }
    p.chk = 0;
    for r in &mut roots { assert!(r.0.fm > 80); }

    let mut die = [0u64; 3];
    let go = |s: &mut St, g: bool, die: &mut [u64; 3], mut o: Option<&mut String>| -> bool {
        let mut g = Some(g);
        loop {
            match s.step(&p, g) {
                Ev::Ok(r) => { g = None; if let Some(o) = o.as_mut() { o.push(if r { 'L' } else { 'R' }); } }
                Ev::Need => return true,
                Ev::DieB => { die[0] += 1; return false; }
                Ev::DieH => { die[1] += 1; return false; }
                Ev::DieC => { die[2] += 1; return false; }
            }
        }
    };

    let mut id: HashMap<u128, u32> = HashMap::new();
    let mut par: Vec<(u32, bool)> = vec![];
    let mut q: VecDeque<(u32, Box<[u32]>)> = VecDeque::new();
    let mut hits: Vec<(u32, bool, usize)> = vec![];
    let nr = roots.len() as u32;
    let mut add = |u: &St, from: (u32, bool), q: &mut VecDeque<(u32, Box<[u32]>)>, par: &mut Vec<(u32, bool)>, id: &mut HashMap<u128, u32>| {
        let k = u.key(&p);
        match goal.get(&k) {
            Some(&(1, f)) => hits.push((from.0, from.1, f)),
            Some(_) => {}
            None => {
                let n = par.len() as u32;
                id.entry(k).or_insert_with(|| { par.push(from); q.push_back((n, u.full(&p))); n });
            }
        }
    };

    for (i, (s, ph)) in roots.iter().enumerate() {
        // Also check 0-turn transition (if clean A immediately lands in goal B)
        if let Some(&(1, f)) = goal.get(&s.key(&p)) {
            println!("  DIRECT 0-turn arrival at phase {} of A -> phase {} of B!", ph, f);
        }
        let mut u = s.clone();
        let g = !wa.word[*ph];
        if go(&mut u, g, &mut die, None) {
            add(&u, (u32::MAX - i as u32, g), &mut q, &mut par, &mut id);
        }
    }

    let mut full = true;
    while let Some((n, t)) = q.pop_front() {
        let t = St::unfull(&p, &t);
        for g in [false, true] {
            let mut u = t.clone();
            if go(&mut u, g, &mut die, None) {
                add(&u, (n, g), &mut q, &mut par, &mut id);
            }
        }
        if par.len() > cap { full = false; break; }
    }

    println!(
        "{} {} {} white={} B={} H={} sigma=({},{}) roots={} states={} queue={} {} cut(B,H,C)=({},{},{}) hits={}",
        a[1], a[2], a[3], white_trail as u8, b, hh, sx, sy, nr, par.len(), q.len(),
        if full { "EXHAUSTED" } else { "CAP" }, die[0], die[1], die[2], hits.len()
    );
    let mut out: Vec<(usize, String)> = vec![];
    for &(mut n, g, f) in &hits {
        let mut gs = vec![g];
        while n <= u32::MAX - nr {
            let (m, g) = par[n as usize];
            gs.push(g);
            n = m;
        }
        let r = (u32::MAX - n) as usize;
        gs.reverse();
        let mut s = roots[r].0.clone();
        let mut o = String::new();
        for g in gs { go(&mut s, g, &mut die, Some(&mut o)); }
        out.push((o.len(), format!("  phA={} -> phB={}, {} turns: {}", roots[r].1, f, o.len(), o)));
    }
    out.sort();
    out.dedup();
    for o in out.iter().take(12) { println!("{}", o.1); }
}
