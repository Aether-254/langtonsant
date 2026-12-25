// The known walls, as the board that infinitely many laps would leave. Included by room_corner.rs and rooms.rs.
use std::collections::{BTreeMap, HashMap};
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
const STACK: i32 = 40;
struct Wall { word: Vec<u8>, d0: usize, s: i32, t: i32, h: i32, seen: BTreeMap<(i32, i32), u32>, flip: bool, table: Vec<bool> }
const WALLS: [(&str, &str, i32, i32, bool); 9] = [ // name, turn word, shift per lap (along, rows), reflected?
    ("V32", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, false),
    ("W16", "RRRRLRLRLLLLRLRL", 3, 1, false),
    ("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, false),
    ("W48", "RRRRLRRRRLLLLRLRRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRL", -1, 4, false),
    ("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3, false),
    ("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1, false),
    ("E4", "RRLL", 1, 1, true),
    ("E40", "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL", 5, 1, true),
    ("E48", "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 3, 1, true)];
impl Wall {
    fn new(name: &str) -> Wall {
        let w = WALLS.iter().find(|w| w.0 == name).expect("unknown wall");
        let word: Vec<u8> = w.1.bytes().map(|b| (b == b'R') as u8).collect();
        for d0 in 0..4 {
            let (mut x, mut y, mut d, mut tr) = (0, 0, d0, vec![]);
            for &t in &word { tr.push((x, y)); d = (d + if t == 1 { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d]; }
            if d != d0 || y != 0 || (x < 0) == w.4 { continue; }
            // start the period in the top row
            let i = (0..tr.len()).max_by_key(|&i| (tr[i].1, usize::MAX - i)).unwrap();
            let mut word = word.clone(); word.rotate_left(i);
            let mut d = d0; for j in 0..i { let t = w.1.as_bytes()[j] == b'R'; d = (d + if t { 1 } else { 3 }) % 4; }
            let (a, b, s) = (tr[i].0, tr[i].1, x.abs());
            let m = if w.4 { -1 } else { 1 };
            let mut seen = BTreeMap::new();
            for &(x, y) in &tr { *seen.entry(((m * (x - a)).rem_euclid(s), y - b)).or_default() += 1; }
            let (mut t, h) = (m * w.2, w.3);
            if w.4 { for x in word.iter_mut() { *x ^= 1; } d = (4 - d) % 4; }
            let mut wall = Wall { word, d0: d, s, t, h, seen, flip: w.4, table: vec![] };
            // the shift along the wall is found again: the wall must serve its own turn word
            let ok: Vec<i32> = (0..s).filter(|&u| { wall.t = u; (u + h) % 2 == 0 && wall.serves() }).collect();
            assert!(!ok.is_empty(), "wall does not repeat");
            if !ok.contains(&t.rem_euclid(s)) { t = ok[0]; }
            wall.t = t.rem_euclid(s);
            wall.table = (0..STACK * s).map(|i| wall.count(i % s, -(i / s))).collect();
            return wall;
        }
        panic!("no direction");
    }
    /// The wall that all earlier laps have left, for a lap that starts at (0,0) going to -x.
    fn colour(&self, x: i32, y: i32) -> bool { y <= 0 && self.table[(-y * self.s + x.rem_euclid(self.s)) as usize] }
    fn count(&self, x: i32, y: i32) -> bool {
        let (mut n, mut a, mut b) = (0, x, y);
        for _ in 0..STACK { a += self.t; b += self.h; if b > 0 { break; } n += self.seen.get(&(a.rem_euclid(self.s), b)).copied().unwrap_or(0); }
        n % 2 == 1
    }
    fn serves(&self) -> bool {
        let mut board = HashMap::new();
        let (mut x, mut y, mut d) = (0, 0, self.d0);
        for i in 0..self.word.len() * 30 {
            let c = board.entry((x, y)).or_insert_with(|| self.count(x, y));
            let want = self.word[i % self.word.len()] == if self.flip { 1 } else { 0 }; // black?
            if *c != want { if i < self.word.len() * 12 { *c = want; } else { return false; } }
            *c = !*c;
            d = (d + self.word[i % self.word.len()] as usize * 2 + 3) % 4; x += DX[d]; y += DY[d];
        }
        true
    }
}
