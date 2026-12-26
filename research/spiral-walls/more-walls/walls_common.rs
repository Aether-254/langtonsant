// Unified exact wall definitions (1-lap and 2-lap, west and reflected-east)
// shared by tree2.rs, repair2.rs, and words2.rs.
// Every wall runs WEST (-x) with outside to the NORTH (+y).
// East walls (E4, E40, E52, E64, E76, X1B, X0B, X1X0) are x-reflected (x -> -x)
// and turn-swapped (R <-> L) with flip = true, which is an exact isomorphism
// of Langton's ant when both walls of a corner are east walls.
use std::collections::{BTreeMap, HashMap};

const DX: [i32; 4] = [0, 1, 0, -1]; // 0=N, 1=E, 2=S, 3=W
const DY: [i32; 4] = [1, 0, -1, 0];
const STACK: i32 = 48;

#[derive(Clone)]
struct Wall {
    name: String,
    q: usize,                                  // laps per wall cycle (1 or 2)
    s: i32,                                    // spatial period along wall (columns)
    flip: bool,                                // true if mirrored East wall (white turns L, black turns R)
    rises: Vec<i32>,                           // vertical rise after each lap phase 0..q-1
    h_cycle: i32,                              // total vertical rise over q laps
    t_cycle: i32,                              // east (+x) shift over q laps (mod s)
    y_in_cyc: Vec<i32>,                        // cumulative vertical rise before phase ph
    x_in_cyc: Vec<i32>,                        // cumulative east shift before phase ph (0 for W32a, [0,3] for W32b)
    words: Vec<Vec<u8>>,                       // turn word per phase (1=R, 0=L in this world's turns!)
    poses: Vec<(i32, i32, usize)>,             // (x0 mod s, y0 rel to y_base, d0) per phase
    tracks: Vec<Vec<(i32, i32, usize)>>,       // (x mod s, y rel to y_base, d) for every step of word[ph]
    patches: Vec<Vec<(i32, i32)>>,             // mid-wall start patches relative to (sx, y_base + pose.1)
    tables: Vec<Vec<bool>>,                    // tables[ph][(-y_rel * s + x mod s)] for y_rel in -(STACK-1)..=0
    k_depth: i32,                              // max depth below top row touched by ant
    wake_white: bool,                          // true if board is white below k_depth
}

fn make_xk(k: usize) -> String {
    let mut s = String::from("RRRRL");
    for _ in 0..k { s.push_str("RRLL"); }
    s.push_str("RRRR");
    for _ in 0..k { s.push_str("LLRR"); }
    s.push_str("LLLL");
    for _ in 0..k { s.push_str("RRLL"); }
    s.push_str("RLLRRRRLLRLRRRRLLLLRLLRLRRL");
    s
}

impl Wall {
    fn new(name: &str) -> Wall {
        match name {
            "V" | "V32" => Self::from_1lap("V", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, false),
            "W16" => Self::from_1lap("W16", "RRRRLRLRLLLLRLRL", 3, 1, false),
            "W24" => Self::from_1lap("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, false),
            "E4" | "B" => Self::from_1lap("E4", "LRRL", 1, 1, true),
            "E40" | "X0" => Self::from_1lap("E40", &make_xk(0), 5, 1, true),
            "E52" | "X1" => Self::from_1lap("E52", &make_xk(1), 7, 1, true),
            "E64" | "X2" => Self::from_1lap("E64", &make_xk(2), 9, 1, true),
            "E76" | "X3" => Self::from_1lap("E76", &make_xk(3), 11, 1, true),
            "X1B" | "E56" => {
                let mut w = make_xk(1); w.push_str("LRRL");
                Self::from_1lap("X1B", &w, 9, 1, true)
            }
            "X0B" | "E44" => {
                let mut w = make_xk(0); w.push_str("LRRL");
                Self::from_1lap("X0B", &w, 7, 1, true)
            }
            "X1X0" => {
                let mut w = make_xk(1); w.push_str(&make_xk(0));
                Self::from_1lap("X1X0", &w, 13, 1, true)
            }
            "X1BB" => {
                let mut w = make_xk(1); w.push_str("LRRLLRRL");
                Self::from_1lap("X1BB", &w, 11, 1, true)
            }
            "W32a" => Self::from_w32(false),
            "W32b" => Self::from_w32(true),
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
            if d != d0 || y != 0 || (x < 0) == flip {
                continue;
            }
            // Start period in top row (max y, earliest index)
            let i = (0..tr.len()).max_by_key(|&i| (tr[i].1, usize::MAX - i)).unwrap();
            let mut word = word_orig.clone();
            word.rotate_left(i);
            let mut d = d0;
            for j in 0..i {
                d = (d + if word_orig[j] == 1 { 1 } else { 3 }) % 4;
            }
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
                    cx += tx;
                    cy += h;
                    if cy > 0 { break; }
                    n += seen.get(&(cx.rem_euclid(s), cy)).copied().unwrap_or(0);
                }
                n % 2 == 1
            };
            // Verify t_cand serves the word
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
                    cx += DX[cd];
                    cy += DY[cd];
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
                tx += DX[td];
                ty += DY[td];
            }
            assert!(td == d && tx == -s && ty == 0);
            let k_depth = -track.iter().map(|z| z.1).min().unwrap() + 1;
            let wake_white = (k_depth + 2..STACK).all(|r| (0..s).all(|c| !table[(r * s + c) as usize]));
            // Compute mid-wall patch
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
                cx += DX[cd];
                cy += DY[cd];
            }
            return Wall {
                name: name.to_string(),
                q: 1,
                s,
                flip,
                rises: vec![h],
                h_cycle: h,
                t_cycle: t,
                y_in_cyc: vec![0],
                x_in_cyc: vec![0],
                words: vec![word],
                poses: vec![(0, 0, d)],
                tracks: vec![track],
                patches: vec![patch],
                tables: vec![table],
                k_depth,
                wake_white,
            };
        }
        panic!("no valid direction for wall {}", name);
    }

    fn from_w32(shifted: bool) -> Wall {
        // Verified by extract_walls.py:
        // Lap 0: board0 = XX../..XX/..../..XX/XX.. (top=0), pose=(3,-2,3), rot0=RLLRRRRLLRRRRLLRLRRRRLLLLRLLLLRL, rise=0
        // Lap 1: board1 = XX../XX../X..X/X..X      (top=0), pose=(3,-1,2), rot1=RRRRLLLLRLRRLLLLRRLLLLRRLRLRRRRL, rise=+1
        // After lap 1 -> board0 shifted by (+3 east, +1 north)! Both patches empty!
        let s = 4i32;
        let parse_tbl = |rows: &[&str]| -> Vec<bool> {
            let mut tbl = vec![false; (STACK * s) as usize];
            for (r, row) in rows.iter().enumerate() {
                for (c, ch) in row.bytes().enumerate() {
                    if ch == b'X' { tbl[r * s as usize + c] = true; }
                }
            }
            tbl
        };
        let tbl0 = parse_tbl(&["XX..", "..XX", "....", "..XX", "XX.."]);
        let tbl1 = parse_tbl(&["XX..", "XX..", "X..X", "X..X"]);
        let w0: Vec<u8> = "RLLRRRRLLRRRRLLRLRRRRLLLLRLLLLRL".bytes().map(|b| (b == b'R') as u8).collect();
        let w1: Vec<u8> = "RRRRLLLLRLRRLLLLRRLLLLRRLRLRRRRL".bytes().map(|b| (b == b'R') as u8).collect();
        let make_track = |word: &[u8], p: (i32, i32, usize)| -> Vec<(i32, i32, usize)> {
            let (mut x, mut y, mut d) = p;
            let mut tr = vec![];
            for &t in word {
                tr.push((x.rem_euclid(s), y, d));
                d = (d + if t == 1 { 1 } else { 3 }) % 4;
                x += DX[d];
                y += DY[d];
            }
            assert!(d == p.2 && x == p.0 - s && y == p.1);
            tr
        };
        let p0 = (3, -2, 3);
        let p1 = (3, -1, 2);
        let tr0 = make_track(&w0, p0);
        let tr1 = make_track(&w1, p1);
        if !shifted {
            Wall {
                name: "W32a".to_string(),
                q: 2, s, flip: false,
                rises: vec![0, 1], h_cycle: 1, t_cycle: 3,
                y_in_cyc: vec![0, 0], x_in_cyc: vec![0, 0],
                words: vec![w0, w1], poses: vec![p0, p1],
                tracks: vec![tr0, tr1], patches: vec![vec![], vec![]],
                tables: vec![tbl0, tbl1], k_depth: 5, wake_white: true,
            }
        } else {
            // Starts at lap 1 (board1 at y=0, x=0):
            // lap 0 of W32b uses board1 (y_base=0, x_base=0), rises +1 and shifts +3 to board0!
            // lap 1 of W32b uses board0 (y_base=1, x_base=3), rises +0 to board1 (y_base=1, x_base=3)!
            Wall {
                name: "W32b".to_string(),
                q: 2, s, flip: false,
                rises: vec![1, 0], h_cycle: 1, t_cycle: 3,
                y_in_cyc: vec![0, 1], x_in_cyc: vec![0, 3],
                words: vec![w1, w0], poses: vec![p1, p0],
                tracks: vec![tr1, tr0], patches: vec![vec![], vec![]],
                tables: vec![tbl1, tbl0], k_depth: 5, wake_white: true,
            }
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

    /// Exact colour of clean infinite wall BEFORE lap `lap`, with phase offset `p_off`, at `(x, y)`.
    #[inline]
    fn ideal(&self, lap: i32, p_off: i32, x: i32, y: i32) -> bool {
        let ph = self.ph(lap);
        let mut rx = x - p_off - self.x_base(lap);
        let mut ry = y - self.y_base(lap);
        if ry > 0 { return false; }
        if self.wake_white && -ry >= STACK { return false; }
        while -ry >= STACK - 8 {
            rx += self.t_cycle;
            ry += self.h_cycle;
        }
        self.tables[ph][(-ry * self.s + rx.rem_euclid(self.s)) as usize]
    }

    /// Checkerboard parity (x + y + d) mod 2 for pose of lap 0 with phase offset p_off.
    fn parity0(&self, p_off: i32) -> i32 {
        let p = self.poses[0];
        (p_off + p.0 + p.1 + p.2 as i32).rem_euclid(2)
    }

    /// Run an internal 10-lap sanity check on a finite strip!
    fn self_test(&self) {
        let mut board: HashMap<(i32, i32), bool> = HashMap::new();
        let read = |b: &mut HashMap<(i32, i32), bool>, x: i32, y: i32| -> bool {
            *b.entry((x, y)).or_insert_with(|| self.ideal(0, 0, x, y))
        };
        for lap in 0..8 {
            let ph = self.ph(lap);
            let yb = self.y_base(lap);
            let xb = self.x_base(lap);
            let p = self.poses[ph];
            let sb = 140 - 8 * lap;
            let sx = sb + (xb + p.0 - sb).rem_euclid(self.s);
            let sy = yb + p.1;
            for &(dx, dy) in &self.patches[ph] {
                let v = read(&mut board, sx + dx, sy + dy);
                board.insert((sx + dx, sy + dy), !v);
            }
            let (mut x, mut y, mut d) = (sx, sy, p.2);
            let w = &self.words[ph];
            let mut step = 0usize;
            while x > -120 + 6 * lap { // each lap stops a little earlier, before the end of the lap below
                let c = read(&mut board, x, y);
                let turn_r = c == self.flip;
                let exp_r = w[step % w.len()] == 1;
                if x >= -60 && x <= 60 {
                    assert_eq!(turn_r, exp_r, "self_test failed for {} lap {} step {} at ({},{})", self.name, lap, step, x, y);
                }
                board.insert((x, y), !c);
                d = (d + if turn_r { 1 } else { 3 }) & 3;
                x += DX[d];
                y += DY[d];
                step += 1;
                assert!(step < 100000, "self_test runaway for {}", self.name);
            }
            // Verify interior matches ideal(lap + 1, 0, x, y)
            let yb1 = self.y_base(lap + 1);
            for yy in yb1 - 8..=yb1 + 2 {
                for xx in -40..=40 {
                    let got = read(&mut board, xx, yy);
                    let exp = self.ideal(lap + 1, 0, xx, yy);
                    assert_eq!(got, exp, "self_test board mismatch for {} after lap {} at ({},{})", self.name, lap, xx, yy);
                }
            }
        }
    }
}
