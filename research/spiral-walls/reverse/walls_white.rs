// Unified exact white-wake wall definitions (1-lap, 2-lap W32/W32, 3-lap 36/36/56)
// for repair_white.rs.
// Every wall runs WEST (-x) with outside to the NORTH (+y); East walls are x-reflected (flip=true).
use std::collections::{BTreeMap, HashMap};

const DX: [i32; 4] = [0, 1, 0, -1]; // 0=N, 1=E, 2=S, 3=W
const DY: [i32; 4] = [1, 0, -1, 0];
const STACK: i32 = 48;

#[derive(Clone)]
struct Wall {
    name: String,
    q: usize,
    s: i32,
    flip: bool,
    rises: Vec<i32>,
    h_cycle: i32,
    t_cycle: i32,
    y_in_cyc: Vec<i32>,
    x_in_cyc: Vec<i32>,
    words: Vec<Vec<u8>>,
    poses: Vec<(i32, i32, usize)>,
    tracks: Vec<Vec<(i32, i32, usize)>>,
    patches: Vec<Vec<(i32, i32)>>,
    tables: Vec<Vec<bool>>,
    k_depth: i32,
    wake_white: bool,
}

impl Wall {
    fn new(name: &str) -> Wall {
        match name {
            "V" | "V32" => Self::from_1lap("V", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, false),
            "W16" => Self::from_1lap("W16", "RRRRLRLRLLLLRLRL", 3, 1, false),
            "W24" => Self::from_1lap("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, false),
            "L20a" => Self::from_1lap("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3, false),
            "L20b" => Self::from_1lap("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1, false),
            "W48b" => Self::from_1lap("W48b", "RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL", 5, 1, false),
            "E4" | "B" => Self::from_1lap("E4", "LRRL", 1, 1, true),
            "E48" => Self::from_1lap("E48", "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 3, 1, true),
            "W32a" => Self::from_w32(false),
            "W32b" => Self::from_w32(true),
            "W36a" => Self::from_w36(0),
            "W36b" => Self::from_w36(1),
            "W36c" => Self::from_w36(2),
            _ => panic!("unknown wall: {}", name),
        }
    }

    fn from_1lap(name: &str, raw_word: &str, t_raw: i32, h: i32, flip: bool) -> Wall {
        let word_orig: Vec<u8> = raw_word.bytes().map(|b| (b == b'R') as u8).collect();
        for d0 in 0..4 {
            let (mut x, mut y, mut d, mut tr) = (0i32, 0i32, d0, vec![]);
            for &t in &word_orig {
                tr.push((x, y));
                d = (d + if t == 1 { 1 } else { 3 }) % 4;
                x += DX[d];
                y += DY[d];
            }
            if d != d0 || y != 0 || (x < 0) == flip { continue; }
            let i = (0..tr.len()).max_by_key(|&i| (tr[i].1, usize::MAX - i)).unwrap();
            let mut word = word_orig.clone();
            word.rotate_left(i);
            let mut d = d0;
            for j in 0..i { d = (d + if word_orig[j] == 1 { 1 } else { 3 }) % 4; }
            let (a, b, s) = (tr[i].0, tr[i].1, x.abs());
            let m = if flip { -1 } else { 1 };
            let mut seen = BTreeMap::new();
            for &(px, py) in &tr {
                *seen.entry(((m * (px - a)).rem_euclid(s), py - b)).or_default() += 1u32;
            }
            if flip {
                for v in word.iter_mut() { *v ^= 1; }
                d = (4 - d) % 4;
            }
            let t_cand = (m * t_raw).rem_euclid(s);
            let count_fn = |tx: i32, x0: i32, y0: i32| -> bool {
                if y0 > 0 { return false; }
                let (mut n, mut cx, mut cy) = (0u32, x0, y0);
                for _ in 0..STACK + 20 {
                    cx += tx; cy += h;
                    if cy > 0 { break; }
                    n += seen.get(&(cx.rem_euclid(s), cy)).copied().unwrap_or(0);
                }
                n % 2 == 1
            };
            let serves = |tx: i32| -> bool {
                let mut board = HashMap::new();
                let (mut cx, mut cy, mut cd) = (0i32, 0i32, d);
                for step in 0..word.len() * 25 {
                    let c = board.entry((cx, cy)).or_insert_with(|| count_fn(tx, cx, cy));
                    let want = (word[step % word.len()] == 1) == flip;
                    if *c != want {
                        if step < word.len() * 10 { *c = want; } else { return false; }
                    }
                    *c = !*c;
                    cd = (cd + if word[step % word.len()] == 1 { 1 } else { 3 }) % 4;
                    cx += DX[cd]; cy += DY[cd];
                }
                true
            };
            let t = if (t_cand + h) % 2 == 0 && serves(t_cand) {
                t_cand
            } else {
                (0..s).find(|&u| (u + h) % 2 == 0 && serves(u)).expect("1-lap wall does not repeat")
            };
            let table: Vec<bool> = (0..STACK * s).map(|idx| count_fn(t, idx % s, -(idx / s))).collect();
            let (mut tx, mut ty, mut td, mut track) = (0i32, 0i32, d, vec![]);
            for &turn in &word {
                track.push((tx.rem_euclid(s), ty, td));
                td = (td + if turn == 1 { 1 } else { 3 }) % 4;
                tx += DX[td]; ty += DY[td];
            }
            assert!(td == d && tx == -s && ty == 0);
            let k_depth = -track.iter().map(|z| z.1).min().unwrap() + 1;
            let wake_white = (k_depth + 2..STACK).all(|r| (0..s).all(|c| !table[(r * s + c) as usize]));
            let (mut board, mut patch) = (HashMap::new(), vec![]);
            let (mut cx, mut cy, mut cd) = (0i32, 0i32, d);
            for step in 0..word.len() * 25 {
                let turn = word[step % word.len()];
                let want = (turn == 1) == flip;
                let c = board.entry((cx, cy)).or_insert_with(|| count_fn(t, cx, cy));
                if *c != want {
                    assert!(step < word.len() * 8, "1-lap patch too far for {}", name);
                    patch.push((cx, cy));
                    *c = want;
                }
                *c = !*c;
                cd = (cd + if turn == 1 { 1 } else { 3 }) % 4;
                cx += DX[cd]; cy += DY[cd];
            }
            return Wall {
                name: name.to_string(), q: 1, s, flip, rises: vec![h], h_cycle: h, t_cycle: t,
                y_in_cyc: vec![0], x_in_cyc: vec![0], words: vec![word], poses: vec![(0, 0, d)],
                tracks: vec![track], patches: vec![patch], tables: vec![table], k_depth, wake_white,
            };
        }
        panic!("no valid direction for wall {}", name);
    }

    fn parse_tbl(s: i32, rows: &[&str]) -> Vec<bool> {
        let mut tbl = vec![false; (STACK * s) as usize];
        for (r, row) in rows.iter().enumerate() {
            for (c, ch) in row.bytes().enumerate() {
                if ch == b'X' { tbl[r * s as usize + c] = true; }
            }
        }
        tbl
    }

    fn make_track(s: i32, word: &[u8], p: (i32, i32, usize)) -> Vec<(i32, i32, usize)> {
        let (mut x, mut y, mut d) = p;
        let mut tr = vec![];
        for &t in word {
            tr.push((x.rem_euclid(s), y, d));
            d = (d + if t == 1 { 1 } else { 3 }) % 4;
            x += DX[d]; y += DY[d];
        }
        assert!(d == p.2 && x == p.0 - s && y == p.1);
        tr
    }

    fn from_w32(shifted: bool) -> Wall {
        let s = 4i32;
        let tbl0 = Self::parse_tbl(s, &["XX..", "..XX", "....", "..XX", "XX.."]);
        let tbl1 = Self::parse_tbl(s, &["XX..", "XX..", "X..X", "X..X"]);
        let w0: Vec<u8> = "RLLRRRRLLRRRRLLRLRRRRLLLLRLLLLRL".bytes().map(|b| (b == b'R') as u8).collect();
        let w1: Vec<u8> = "RRRRLLLLRLRRLLLLRRLLLLRRLRLRRRRL".bytes().map(|b| (b == b'R') as u8).collect();
        let p0 = (3, -2, 3);
        let p1 = (3, -1, 2);
        let tr0 = Self::make_track(s, &w0, p0);
        let tr1 = Self::make_track(s, &w1, p1);
        if !shifted {
            Wall {
                name: "W32a".to_string(), q: 2, s, flip: false,
                rises: vec![0, 1], h_cycle: 1, t_cycle: 3,
                y_in_cyc: vec![0, 0], x_in_cyc: vec![0, 0],
                words: vec![w0, w1], poses: vec![p0, p1],
                tracks: vec![tr0, tr1], patches: vec![vec![], vec![]],
                tables: vec![tbl0, tbl1], k_depth: 5, wake_white: true,
            }
        } else {
            Wall {
                name: "W32b".to_string(), q: 2, s, flip: false,
                rises: vec![1, 0], h_cycle: 1, t_cycle: 3,
                y_in_cyc: vec![0, 1], x_in_cyc: vec![0, 3],
                words: vec![w1, w0], poses: vec![p1, p0],
                tracks: vec![tr1, tr0], patches: vec![vec![], vec![]],
                tables: vec![tbl1, tbl0], k_depth: 5, wake_white: true,
            }
        }
    }

    fn from_w36(rot: usize) -> Wall {
        // 36/36/56 East white-wake 3-lap wall in mirrored coords (flip=true), extracted and verified:
        // ph0 -> ph1 (+0 rows, +0 east), ph1 -> ph2 (+0 rows, +0 east), ph2 -> ph0 (+1 row, +3 east)!
        let s = 4i32;
        let tbls = [
            Self::parse_tbl(s, &["X..X", "..XX", "X..X", "X..X", "X..X", "..XX"]),
            Self::parse_tbl(s, &["X..X", "XXXX", "X..X", "XX..", "XXXX", "XX.."]),
            Self::parse_tbl(s, &[".XX.", "XX..", "XX..", "XX..", ".XX.", "XX.."]),
        ];
        let ws: [Vec<u8>; 3] = [
            "RRLRRRRLLLLRLRRLLLLRRLLLLRRLRLRRLLLL".bytes().map(|b| (b == b'R') as u8).collect(),
            "LLLRLLRRRRLLRLRLLRRRRLLRRRRLLRLRRRRL".bytes().map(|b| (b == b'R') as u8).collect(),
            "RRRRLLLLRLLRRRRLLRLLLLRRRRLRLLLLRRRRLRRLLLLRRLRRRRLLLLRL".bytes().map(|b| (b == b'R') as u8).collect(),
        ];
        let ps = [(1, -2, 1), (1, -2, 1), (1, -3, 2)];
        let trs = [Self::make_track(s, &ws[0], ps[0]), Self::make_track(s, &ws[1], ps[1]), Self::make_track(s, &ws[2], ps[2])];
        let pats = [
            vec![(0, 0), (0, -1), (-1, -1)],
            vec![(0, 1), (-1, 1), (-2, 0), (-2, 1)],
            vec![],
        ];
        let rs = [0i32, 0, 1];
        let dx_step = [0i32, 0, 3];
        let mut rises = vec![];
        let mut y_in = vec![0i32];
        let mut x_in = vec![0i32];
        let mut words = vec![];
        let mut poses = vec![];
        let mut tracks = vec![];
        let mut patches = vec![];
        let mut tables = vec![];
        for k in 0..3 {
            let i = (rot + k) % 3;
            rises.push(rs[i]);
            words.push(ws[i].clone());
            poses.push(ps[i]);
            tracks.push(trs[i].clone());
            patches.push(pats[i].clone());
            tables.push(tbls[i].clone());
            if k < 2 {
                y_in.push(y_in[k] + rs[i]);
                x_in.push((x_in[k] + dx_step[i]).rem_euclid(s));
            }
        }
        Wall {
            name: format!("W36{}", ["a", "b", "c"][rot]),
            q: 3, s, flip: true, rises, h_cycle: 1, t_cycle: 3,
            y_in_cyc: y_in, x_in_cyc: x_in, words, poses, tracks, patches, tables,
            k_depth: 6, wake_white: true,
        }
    }

    #[inline]
    fn ph(&self, lap: i32) -> usize { lap.rem_euclid(self.q as i32) as usize }
    #[inline]
    fn cyc(&self, lap: i32) -> i32 { lap.div_euclid(self.q as i32) }
    #[inline]
    fn y_base(&self, lap: i32) -> i32 { self.cyc(lap) * self.h_cycle + self.y_in_cyc[self.ph(lap)] }
    #[inline]
    fn x_base(&self, lap: i32) -> i32 { self.cyc(lap) * self.t_cycle + self.x_in_cyc[self.ph(lap)] }

    #[inline]
    fn ideal(&self, lap: i32, p_off: i32, x: i32, y: i32) -> bool {
        let ph = self.ph(lap);
        let mut rx = x - p_off - self.x_base(lap);
        let mut ry = y - self.y_base(lap);
        if ry > 0 { return false; }
        if self.wake_white && -ry >= STACK { return false; }
        while -ry >= STACK - 8 { rx += self.t_cycle; ry += self.h_cycle; }
        self.tables[ph][(-ry * self.s + rx.rem_euclid(self.s)) as usize]
    }

    fn parity0(&self, p_off: i32) -> i32 {
        let p = self.poses[0];
        (p_off + p.0 + p.1 + p.2 as i32).rem_euclid(2)
    }

    fn self_test(&self) {
        let mut board: HashMap<(i32, i32), bool> = HashMap::new();
        let read = |b: &mut HashMap<(i32, i32), bool>, x: i32, y: i32| -> bool {
            *b.entry((x, y)).or_insert_with(|| self.ideal(0, 0, x, y))
        };
        for lap in 0..9 {
            let ph = self.ph(lap);
            let yb = self.y_base(lap);
            let xb = self.x_base(lap);
            let p = self.poses[ph];
            let sb = 180 - 8 * lap;
            let sx = sb + (xb + p.0 - sb).rem_euclid(self.s);
            let sy = yb + p.1;
            for &(dx, dy) in &self.patches[ph] {
                let v = read(&mut board, sx + dx, sy + dy);
                board.insert((sx + dx, sy + dy), !v);
            }
            let (mut x, mut y, mut d) = (sx, sy, p.2);
            let w = &self.words[ph];
            let mut step = 0usize;
            while x > -150 + 6 * lap {
                let c = read(&mut board, x, y);
                let turn_r = c == self.flip;
                let exp_r = w[step % w.len()] == 1;
                if x >= -50 && x <= 50 {
                    assert_eq!(turn_r, exp_r, "self_test failed for {} lap {} step {} at ({},{})", self.name, lap, step, x, y);
                }
                board.insert((x, y), !c);
                d = (d + if turn_r { 1 } else { 3 }) & 3;
                x += DX[d]; y += DY[d];
                step += 1;
                assert!(step < 100000, "self_test runaway for {}", self.name);
            }
            let yb1 = self.y_base(lap + 1);
            for yy in yb1 - 10..=yb1 + 2 {
                for xx in -36..=36 {
                    let got = read(&mut board, xx, yy);
                    let exp = self.ideal(lap + 1, 0, xx, yy);
                    assert_eq!(got, exp, "self_test board mismatch for {} after lap {} at ({},{})", self.name, lap, xx, yy);
                }
            }
        }
    }
}
