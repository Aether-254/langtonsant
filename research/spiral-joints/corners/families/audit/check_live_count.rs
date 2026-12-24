use std::collections::{HashMap, HashSet};

const VS: &[u8] = b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const QS: &[u8] = b"LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR";
const CS: &[u8] = b"LLLLRRRRLRLLLLRLRRRRLLLLRLR";
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
const N: usize = 32;

#[derive(Clone, Copy, Default)]
struct Col { base: i32, kn: u32, a0: u32, cur: u32 }
#[derive(Clone)]
struct St { c: [Col; N], x: i32, y: i32, h: u8, fm: i32 }
#[derive(Clone, Copy)]
struct P { b: i32, hh: i32, d: u32, chk: i32 }
#[derive(PartialEq, Debug)]
enum Ev { Ok(u8), Need, DieB, DieH, DieC }

fn fin(c: &Col, d: u32) -> bool {
    let mut w = [0u32; 8];
    let mut i = 32i32;
    while i > 0 {
        i -= 1;
        let k = (i as u32 % d) as usize;
        if c.kn >> i & 1 == 1 {
            if c.a0 >> i & 1 != w[k] { return false; }
            w[k] = c.cur >> i & 1;
        }
    }
    true
}

impl St {
    fn step(&mut self, p: &P, g: Option<bool>) -> Ev {
        let f = self.y - self.x;
        if f < self.fm - p.b { return Ev::DieB; }
        if f > self.fm {
            let o = self.fm - p.b;
            if o > p.chk && !fin(&self.c[(o as usize) % N], p.d) { return Ev::DieC; }
            self.fm = f;
            self.c[(f as usize) % N] = Col { base: self.y, kn: 0, a0: 0, cur: 0 };
        }
        let c = &mut self.c[(f as usize) % N];
        if c.kn == 0 { c.base = self.y; }
        let mut i = self.y - c.base;
        if i < 0 {
            let top = 31 - c.kn.leading_zeros() as i32;
            if top - i >= p.hh { return Ev::DieH; }
            let s = (-i) as u32;
            c.kn <<= s; c.a0 <<= s; c.cur <<= s; c.base = self.y; i = 0;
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
        Ev::Ok(v as u8)
    }

    fn key(&self, p: &P) -> Vec<u64> {
        let mut v = Vec::with_capacity(1 + 2 * (p.b as usize + 1));
        v.push((self.fm - (self.y - self.x)) as u64 | (self.h as u64) << 8);
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[(f as usize) % N];
            if c.kn == 0 {
                v.push(1 << 63);
                v.push(0);
            } else {
                v.push(((c.base - self.y + 4096) as u64) << 32 | c.kn as u64);
                v.push((c.a0 as u64) << 32 | c.cur as u64);
            }
        }
        v
    }
}

fn count_known_live(b: i32) {
    let hh = 13;
    let base = 1000;
    let p = P { b, hh, d: 2, chk: base + 60 };
    let vv = |i: usize| VS[i % 32] == b'L';
    let mut goal: HashMap<Vec<u64>, (u8, u8)> = HashMap::new();
    let mut roots: HashMap<usize, St> = HashMap::new();
    for o in 0..2u8 {
        let mut s = St { c: [Col::default(); N], x: -base, y: 0, h: o, fm: base - 1 };
        let mut i = 0;
        while i < 32 * 60 {
            match s.step(&p, None) {
                Ev::Need => {
                    if i >= 32 * 40 {
                        goal.insert(s.key(&p), (o, (i % 32) as u8));
                        if o == 0 && i < 32 * 41 {
                            roots.insert(i % 32, s.clone());
                        }
                    }
                    assert_eq!(s.step(&p, Some(vv(i))), Ev::Ok(vv(i) as u8));
                }
                Ev::Ok(r) => assert_eq!(r, vv(i) as u8),
                e => panic!("V failed: {:?}", e),
            }
            i += 1;
        }
    }

    // Trace all known words: starting at ph=0 and ph=22, executing Q^j C V^10 for j=0..5
    let mut known_states: HashSet<Vec<u64>> = HashSet::new();
    let mut goal_hits: HashSet<(u8, u8)> = HashSet::new();
    for &ph in &[0usize, 22usize] {
        for j in 0..=5 {
            let mut word: Vec<bool> = Vec::new();
            for _ in 0..j {
                word.extend(QS.iter().map(|&c| c == b'L'));
            }
            word.extend(CS.iter().map(|&c| c == b'L'));
            for _ in 0..10 {
                word.extend(VS.iter().map(|&c| c == b'L'));
            }
            let mut s = roots[&ph].clone();
            let mut idx = 0;
            // First step is forced guess word[0] == !vv(ph)
            assert_eq!(word[0], !vv(ph));
            let mut first = true;
            loop {
                match s.step(&p, None) {
                    Ev::Need => {
                        if !first {
                            let k = s.key(&p);
                            if let Some(&(o, f)) = goal.get(&k) {
                                goal_hits.insert((o, f));
                                break;
                            }
                            known_states.insert(k);
                        }
                        first = false;
                        let g = word[idx];
                        idx += 1;
                        match s.step(&p, Some(g)) {
                            Ev::Ok(r) => assert_eq!(r, g as u8),
                            e => panic!("step err {:?}", e),
                        }
                    }
                    Ev::Ok(r) => {
                        assert_eq!(r, word[idx] as u8);
                        idx += 1;
                    }
                    e => panic!("loop err {:?}", e),
                }
            }
        }
    }
    println!("B={}: known families (Q^j C & V[0:22] Q^j C) produce EXACTLY {} live states, goal hits = {:?}", b, known_states.len(), goal_hits);
}

fn main() {
    for b in 3..=8 {
        count_known_live(b);
    }
}
