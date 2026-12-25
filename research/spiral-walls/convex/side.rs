// One wall with the poses of a steady lap. Included by tree.rs.
struct Side { w: Wall, p: i32, track: Vec<(i32, i32, usize)>, k: i32, patch: Vec<(i32, i32)> }
impl Side {
    fn new(name: &str) -> Side {
        let w = Wall::new(name);
        let (mut x, mut y, mut d, mut track) = (0i32, 0i32, w.d0, vec![]);
        for &t in &w.word {
            track.push((x.rem_euclid(w.s), y, d));
            d = (d + if t == 1 { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d]; }
        assert!(d == w.d0 && x == -w.s && y == 0);
        let k = -track.iter().map(|t| t.1).min().unwrap() + 1;
        // A lap that starts in the middle of a clean wall needs the squares that its earlier part would have flipped.
        let (mut board, mut patch) = (HashMap::new(), vec![]); let (mut x, mut y, mut d) = (0i32, 0i32, w.d0);
        for i in 0..w.word.len() * 30 {
            let t = w.word[i % w.word.len()]; let want = (t == 1) == w.flip;
            let c = board.entry((x, y)).or_insert(w.colour(x, y));
            if *c != want { assert!(i < w.word.len() * 8, "wall is not steady"); patch.push((x, y)); *c = want; }
            *c = !*c; d = (d + if t == 1 { 1 } else { 3 }) % 4; x += DX[d]; y += DY[d];
        }
        Side { w, p: 0, track, k, patch }
    }
    fn ideal(&self, n: i32, x: i32, y: i32) -> bool { // far below the surface the pattern repeats from lap to lap
        let (mut x, mut y) = (x - self.p - n * self.w.t, y - n * self.w.h); while y < -30 { x += self.w.t; y += self.w.h; } self.w.colour(x, y) }
}
