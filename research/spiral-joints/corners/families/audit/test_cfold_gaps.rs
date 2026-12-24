use std::collections::{HashMap, VecDeque};

const VS: &[u8] = b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const QS: &[u8] = b"LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR";
const CS: &[u8] = b"LLLLRRRRLRLLLLRLRRRRLLLLRLR";
const K303: &[u8] = b"RRRLRLLLLRRRRLRRRRLRLLRRRRLLRLRLRLRLRLRRLRRLLLLRRLLLLRRLRRRRLRRRRLLLLRLRRLLRLRRLLLLRRLLLLRRLRRRRLRLRRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR";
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

    fn hash(&self, p: &P) -> u64 {
        let mut h: u64 = 0x9E3779B97F4A7C15;
        let mut put = |v: u64| {
            h = (h ^ v).wrapping_mul(0xff51afd7ed558ccd);
            h ^= h >> 32;
            h = h.wrapping_mul(0xc4ceb9fe1a85ec53);
            h ^= h >> 29;
        };
        put((self.fm - (self.y - self.x)) as u64 | (self.h as u64) << 8);
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[(f as usize) % N];
            if c.kn == 0 { put(1 << 63); put(0); }
            else {
                put(((c.base - self.y + 4096) as u64) << 32 | c.kn as u64);
                put((c.a0 as u64) << 32 | c.cur as u64);
            }
        }
        h
    }

    fn check_invariants(&self, p: &P) {
        let f_ant = self.y - self.x;
        for f in self.fm - p.b..=self.fm {
            let c = &self.c[(f as usize) % N];
            assert_eq!(c.a0 & !c.kn, 0, "dirty a0 bit!");
            assert_eq!(c.cur & !c.kn, 0, "dirty cur bit!");
            if c.kn != 0 {
                let rel = c.base - self.y + 4096;
                assert!(rel > 0 && rel < 8192, "base-y out of safe range: {}", rel);
                if f != f_ant {
                    assert_eq!(c.kn & 1, 1, "off-ant diagonal has bit 0 == 0!");
                } else if c.kn & 1 == 0 {
                    assert_eq!(c.base, self.y, "on-ant diagonal bit 0 == 0 but base != y!");
                }
            }
        }
    }
}

fn build_goals_and_roots(p: &P) -> (HashMap<u64, (u8, u8)>, HashMap<usize, St>) {
    let base = 1000;
    let vv = |i: usize| VS[i % 32] == b'L';
    let mut goal = HashMap::new();
    let mut roots = HashMap::new();
    for o in 0..2u8 {
        let mut s = St { c: [Col::default(); N], x: -base, y: 0, h: o, fm: base - 1 };
        let mut i = 0;
        while i < 32 * 60 {
            match s.step(p, None) {
                Ev::Need => {
                    if i >= 32 * 40 {
                        goal.insert(s.hash(p), (o, (i % 32) as u8));
                        if o == 0 && i < 32 * 41 { roots.insert(i % 32, s.clone()); }
                    }
                    assert_eq!(s.step(p, Some(vv(i))), Ev::Ok(vv(i) as u8));
                }
                Ev::Ok(r) => assert_eq!(r, vv(i) as u8),
                e => panic!("V failed: {:?}", e),
            }
            i += 1;
        }
    }
    (goal, roots)
}

fn main() {
    println!("=== TEST 1: Demonstrate cfold.rs blindness to C + V^k + K303 + V^m + C at (B=13, H=17) ===");
    let p13 = P { b: 13, hh: 17, d: 2, chk: 1060 };
    let (goal13, roots13) = build_goals_and_roots(&p13);
    for &(k, m) in &[(0usize, 0usize), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (2, 0), (2, 2), (4, 4)] {
        let mut word = Vec::new();
        word.extend_from_slice(CS);
        for _ in 0..k { word.extend_from_slice(VS); }
        word.extend_from_slice(K303);
        for _ in 0..m { word.extend_from_slice(VS); }
        word.extend_from_slice(CS);
        for _ in 0..10 { word.extend_from_slice(VS); }

        let mut s = roots13[&0].clone();
        let mut idx = 0;
        let mut first = true;
        let mut hits = Vec::new();
        while idx < word.len() {
            match s.step(&p13, None) {
                Ev::Need => {
                    if !first {
                        if let Some(&(o, ph)) = goal13.get(&s.hash(&p13)) {
                            hits.push((idx, o, ph));
                        }
                    }
                    first = false;
                    let g = word[idx] == b'L';
                    idx += 1;
                    assert_eq!(s.step(&p13, Some(g)), Ev::Ok(g as u8));
                }
                Ev::Ok(r) => {
                    assert_eq!(r, (word[idx] == b'L') as u8);
                    idx += 1;
                }
                e => panic!("k={} m={} failed at idx={}: {:?}", k, m, idx, e),
            }
        }
        let corner_end = CS.len() + k * 32 + K303.len() + m * 32 + CS.len();
        let first_hit = hits[0];
        let premature = first_hit.0 < corner_end;
        println!(
            "  k={}, m={} (corner_len={}): first goal hit at step {} (o={}, ph={}) -> {}",
            k, m, corner_end, first_hit.0, first_hit.1, first_hit.2,
            if premature { "PREMATURELY ABSORBED BY cfold.rs (CORNER MISSED!)" } else { "reached end of corner before goal hit" }
        );
    }

    println!("\n=== TEST 2: Measure exact branch depths of Q^j C in cfold.rs (showing silent maxd drop!) ===");
    for b in 3..=7 {
        let p = P { b, hh: 13, d: 2, chk: 1060 };
        let (goal, roots) = build_goals_and_roots(&p);
        let mut depths = Vec::new();
        for j in 0..=2 {
            let mut word = Vec::new();
            for _ in 0..j { word.extend_from_slice(QS); }
            word.extend_from_slice(CS);
            for _ in 0..10 { word.extend_from_slice(VS); }
            let mut s = roots[&0].clone();
            let mut idx = 0;
            let mut branches = 0usize; // gs.len() in cfold.rs!
            let mut first = true;
            loop {
                match s.step(&p, None) {
                    Ev::Need => {
                        if !first {
                            if goal.contains_key(&s.hash(&p)) {
                                break;
                            }
                            branches += 1;
                        }
                        first = false;
                        let g = word[idx] == b'L';
                        idx += 1;
                        assert_eq!(s.step(&p, Some(g)), Ev::Ok(g as u8));
                    }
                    Ev::Ok(r) => {
                        assert_eq!(r, (word[idx] == b'L') as u8);
                        idx += 1;
                    }
                    e => panic!("err {:?}", e),
                }
            }
            depths.push(branches);
        }
        println!("  B={}: cfold.rs branch depth gs.len() for Q^0 C = {}, Q^1 C = {}, Q^2 C = {}", b, depths[0], depths[1], depths[2]);
    }

    println!("\n=== TEST 3: Verify canonicalization invariants on ALL reachable states of (B=4, H=6) ===");
    let p46 = P { b: 4, hh: 6, d: 2, chk: 1060 };
    let (goal46, roots46) = build_goals_and_roots(&p46);
    let vv = |i: usize| VS[i % 32] == b'L';
    let mut seen: HashMap<u64, ()> = HashMap::new();
    let mut q: VecDeque<St> = VecDeque::new();
    let mut empty_shift_count = 0u64;
    let mut checked = 0u64;

    let step_to_need = |s: &mut St, g: bool| -> bool {
        let mut g = Some(g);
        loop {
            match s.step(&p46, g) {
                Ev::Ok(_) => { g = None; }
                Ev::Need => return true,
                _ => return false,
            }
        }
    };

    for (&ph, rs) in &roots46 {
        let mut u = rs.clone();
        if step_to_need(&mut u, !vv(ph)) {
            u.check_invariants(&p46);
            checked += 1;
            let fa = u.y - u.x;
            let c = &u.c[(fa as usize) % N];
            if c.kn != 0 && (c.kn & 1) == 0 { empty_shift_count += 1; }
            let h = u.hash(&p46);
            if !goal46.contains_key(&h) && seen.insert(h, ()).is_none() {
                q.push_back(u);
            }
        }
    }
    while let Some(t) = q.pop_front() {
        for g in 0..2 {
            let mut u = t.clone();
            if step_to_need(&mut u, g == 1) {
                u.check_invariants(&p46);
                checked += 1;
                let fa = u.y - u.x;
                let c = &u.c[(fa as usize) % N];
                if c.kn != 0 && (c.kn & 1) == 0 { empty_shift_count += 1; }
                let h = u.hash(&p46);
                if !goal46.contains_key(&h) && seen.insert(h, ()).is_none() {
                    q.push_back(u);
                }
            }
        }
    }
    println!(
        "  (B=4, H=6): checked {} Ev::Need transitions ({} unique states): ALL invariants passed! (empty-shift-before-hash actually occurred {} times, disproving line 15 comment, yet stayed canonical)",
        checked, seen.len(), empty_shift_count
    );
}
