use std::collections::HashSet;
use std::time::Instant;

const V_STR: &str = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const DIRS: [(i32, i32); 4] = [(1, 0), (0, -1), (-1, 0), (0, 1)]; // 0:+x, 1:-y, 2:-x, 3:+y

// Grid offset so all coordinates fit in [0, GRID_W) x [0, GRID_H)
const OX: i32 = 256;
const OY: i32 = 256;
const GSIZE: usize = 512;

struct Grid {
    // visits[idx]: 0 = unvisited, else bit0 = req (0=R, 1=L), bits 1.. = visit count
    count: Vec<u16>,
    req: Vec<u8>,
    // Track visited cells per diagonal f = y - x (f shifted by OF)
    // f in [-512, 511] -> index f + 512
    diag_cells: Vec<Vec<(i32, i32)>>,
}

const OF: i32 = 512;
const NUM_DIAGS: usize = 1024;

impl Grid {
    fn new() -> Self {
        Grid {
            count: vec![0; GSIZE * GSIZE],
            req: vec![0; GSIZE * GSIZE],
            diag_cells: vec![Vec::new(); NUM_DIAGS],
        }
    }

    #[inline]
    fn idx(x: i32, y: i32) -> usize {
        ((x + OX) as usize) * GSIZE + ((y + OY) as usize)
    }

    #[inline]
    fn push_visit(&mut self, x: i32, y: i32, turn_l: u8) -> bool {
        let i = Self::idx(x, y);
        let c = self.count[i];
        if c == 0 {
            self.req[i] = turn_l;
            self.count[i] = 1;
            let fi = (y - x + OF) as usize;
            self.diag_cells[fi].push((x, y));
            true
        } else {
            let expected = (self.req[i] + (c as u8)) & 1;
            if turn_l != expected {
                return false;
            }
            self.count[i] = c + 1;
            true
        }
    }

    #[inline]
    fn pop_visit(&mut self, x: i32, y: i32) {
        let i = Self::idx(x, y);
        let c = self.count[i];
        debug_assert!(c > 0);
        if c == 1 {
            self.count[i] = 0;
            let fi = (y - x + OF) as usize;
            let popped = self.diag_cells[fi].pop();
            debug_assert_eq!(popped, Some((x, y)));
        } else {
            self.count[i] = c - 1;
        }
    }

    #[inline]
    fn forced_turn(&self, x: i32, y: i32) -> Option<u8> {
        let i = Self::idx(x, y);
        let c = self.count[i];
        if c == 0 {
            None
        } else {
            Some((self.req[i] + (c as u8)) & 1)
        }
    }

    // Check if all visited cells on diagonal f satisfy req(u) == XOR_{m>=1} flip(u + m*(2,2))
    #[inline]
    fn diag_satisfied(&self, f: i32) -> bool {
        let fi = (f + OF) as usize;
        let cells = &self.diag_cells[fi];
        if cells.is_empty() {
            return true;
        }
        // Check each cell in cells
        for &(x, y) in cells {
            let i = Self::idx(x, y);
            let r = self.req[i];
            let mut acc = 0u8;
            for &(cx, cy) in cells {
                if cx > x && ((cx - x) & 1) == 0 {
                    let ci = Self::idx(cx, cy);
                    acc ^= (self.count[ci] as u8) & 1;
                }
            }
            if acc != r {
                return false;
            }
        }
        true
    }

    // Return list of unsatisfied cells on diagonal f
    #[inline]
    fn check_pruning(&self, f_lo: i32, f_hi: i32, ax: i32, ay: i32, rem: i32) -> bool {
        let f_cur = ay - ax;
        for f in f_lo..=f_hi {
            let fi = (f + OF) as usize;
            let cells = &self.diag_cells[fi];
            if cells.is_empty() {
                continue;
            }
            for &(x, y) in cells {
                let i = Self::idx(x, y);
                let r = self.req[i];
                let mut acc = 0u8;
                for &(cx, cy) in cells {
                    if cx > x && ((cx - x) & 1) == 0 {
                        let ci = Self::idx(cx, cy);
                        acc ^= (self.count[ci] as u8) & 1;
                    }
                }
                if acc != r {
                    // This cell (x, y) MUST have some future visit at (x + 2m, y + 2m), m >= 1.
                    // Either during remaining `rem` steps of T (visits at Manhattan dist <= rem - 1),
                    // or during V_out starting at (x_end, y_end) reachable in <= rem steps.
                    // Check V_out possibility first: needs f_end <= f + 3 AND x_end >= x - 2.
                    // Since f_end >= f_cur - rem and x_end <= ax + rem:
                    let vout_possible = (f_cur - f - 3 <= rem) && (x - 2 - ax <= rem);
                    if !vout_possible {
                        // Must be fixed directly by T in remaining `rem` steps (dist <= rem - 1)
                        // Min Manhattan distance from (ax, ay) to {(x+2m, y+2m) : m >= 1}:
                        // Let u = (x+2, y+2). Along ray u + 2k*(1,1) (k >= 0),
                        // Manhattan dist = |ax - (x+2) - 2k| + |ay - (y+2) - 2k|.
                        // Minimized when 2k is closest to the interval [min(ax-x-2, ay-y-2), max(ax-x-2, ay-y-2)].
                        let dx = ax - (x + 2);
                        let dy = ay - (y + 2);
                        let min_d = if dx <= 0 && dy <= 0 {
                            -dx - dy
                        } else {
                            // If at least one > 0, optimal 2k >= 0 can hit within 1 of [min, max]?
                            // Actually |dx - 2k| + |dy - 2k| >= |dx - dy| always, and
                            // if max(dx, dy) == 1 and min <= 0, k=0 gives |dx|+|dy|, k=1 gives |dx-2|+|dy-2|.
                            // Safe lower bound: always |dx - dy| = |f_cur - f|, and if max(dx, dy) < 0 it's -dx-dy.
                            (dx - dy).abs()
                        };
                        if min_d > rem - 1 {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }
}

struct Searcher {
    v_turns: [u8; 32],
    v_out_dirs: [usize; 32],
    grid: Grid,
    f_check_lo: i32,
    f_active_lo: i32,
    f_active_hi: i32,
    cur_t: Vec<u8>,
    cur_p: usize,
    max_len: usize,
    nodes: u64,
    found: HashSet<(usize, Vec<u8>, usize)>, // (p, T, q)
    found_canonical: HashSet<String>,
}

impl Searcher {
    fn try_finish_vout(&mut self, x: i32, y: i32, d: usize) {
        for q in 0..32 {
            if self.v_out_dirs[q] != d {
                continue;
            }
            // Simulate 8 full copies of V starting from phase q (256 steps)
            let mut cx = x;
            let mut cy = y;
            let mut cd = d;
            let mut pushed = Vec::with_capacity(256);
            let mut ok = true;
            let mut f_max = self.f_active_hi;
            let mut f_min = self.f_active_lo;
            for step in 0..256 {
                let t = self.v_turns[(q + step) & 31];
                if !self.grid.push_visit(cx, cy, t) {
                    ok = false;
                    break;
                }
                pushed.push((cx, cy));
                let f = cy - cx;
                if f > f_max { f_max = f; }
                if f < f_min { f_min = f; }
                cd = if t == 0 { (cd + 1) & 3 } else { (cd + 3) & 3 };
                cx += DIRS[cd].0;
                cy += DIRS[cd].1;
            }
            if ok {
                // Check all diagonals from f_check_lo up to f_max - 16
                let check_hi = f_max - 16;
                for f in self.f_check_lo.min(f_min)..=check_hi {
                    if !self.grid.diag_satisfied(f) {
                        ok = false;
                        break;
                    }
                }
            }
            // Pop all pushed V_out visits
            for &(px, py) in pushed.iter().rev() {
                self.grid.pop_visit(px, py);
            }
            if ok {
                // Record solution!
                // Canonicalize word: V[0:p] + T + V[q:32], strip leading V and trailing V
                let mut w = String::new();
                for i in 0..self.cur_p {
                    w.push(if self.v_turns[i] == 0 { 'R' } else { 'L' });
                }
                for &t in &self.cur_t {
                    w.push(if t == 0 { 'R' } else { 'L' });
                }
                if q > 0 {
                    for i in q..32 {
                        w.push(if self.v_turns[i] == 0 { 'R' } else { 'L' });
                    }
                }
                // Strip leading V and trailing V
                while w.starts_with(V_STR) {
                    w = w[32..].to_string();
                }
                while w.ends_with(V_STR) {
                    w.truncate(w.len() - 32);
                }
                if self.found_canonical.insert(w.clone()) {
                    let t_str: String = self.cur_t.iter().map(|&t| if t == 0 { 'R' } else { 'L' }).collect();
                    println!(
                        "FOUND! p={:2}, len_T={:2}, q={:2}, T=\"{}\" -> canonical W (len={}) = {}",
                        self.cur_p,
                        self.cur_t.len(),
                        q,
                        t_str,
                        w.len(),
                        w
                    );
                }
                self.found.insert((self.cur_p, self.cur_t.clone(), q));
            }
        }
    }

    fn dfs(&mut self, x: i32, y: i32, d: usize, depth: usize) {
        self.nodes += 1;
        // Check if we can enter V_out right now
        self.try_finish_vout(x, y, d);

        let rem = (self.max_len - depth) as i32;
        if rem == 0 {
            return;
        }

        // Pruning check
        if !self.grid.check_pruning(self.f_check_lo, self.f_active_hi, x, y, rem) {
            return;
        }

        let old_lo = self.f_active_lo;
        let old_hi = self.f_active_hi;
        let f = y - x;
        if f < self.f_active_lo { self.f_active_lo = f; }
        if f > self.f_active_hi { self.f_active_hi = f; }

        if let Some(forced) = self.grid.forced_turn(x, y) {
            // If depth == 0, we require T[0] != V[p] so each corner is only generated at its first divergence
            if depth == 0 && forced == self.v_turns[self.cur_p] {
                self.f_active_lo = old_lo;
                self.f_active_hi = old_hi;
                return;
            }
            let ok = self.grid.push_visit(x, y, forced);
            debug_assert!(ok);
            self.cur_t.push(forced);
            let nd = if forced == 0 { (d + 1) & 3 } else { (d + 3) & 3 };
            self.dfs(x + DIRS[nd].0, y + DIRS[nd].1, nd, depth + 1);
            self.cur_t.pop();
            self.grid.pop_visit(x, y);
        } else {
            // Branch on R (0) and L (1)
            for t in 0..=1u8 {
                if depth == 0 && t == self.v_turns[self.cur_p] {
                    continue;
                }
                let ok = self.grid.push_visit(x, y, t);
                debug_assert!(ok);
                self.cur_t.push(t);
                let nd = if t == 0 { (d + 1) & 3 } else { (d + 3) & 3 };
                self.dfs(x + DIRS[nd].0, y + DIRS[nd].1, nd, depth + 1);
                self.cur_t.pop();
                self.grid.pop_visit(x, y);
            }
        }

        self.f_active_lo = old_lo;
        self.f_active_hi = old_hi;
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let max_len: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(32);

    let mut v_turns = [0u8; 32];
    for (i, b) in V_STR.bytes().enumerate() {
        v_turns[i] = if b == b'R' { 0 } else { 1 };
    }

    let mut v_out_dirs = [0usize; 32];
    let mut d = 0usize; // outgoing V starts with +x
    for i in 0..32 {
        v_out_dirs[i] = d;
        d = if v_turns[i] == 0 { (d + 1) & 3 } else { (d + 3) & 3 };
    }

    let t0 = Instant::now();
    let mut searcher = Searcher {
        v_turns,
        v_out_dirs,
        grid: Grid::new(),
        f_check_lo: -40,
        f_active_lo: -40,
        f_active_hi: 0,
        cur_t: Vec::new(),
        cur_p: 0,
        max_len,
        nodes: 0,
        found: HashSet::new(),
        found_canonical: HashSet::new(),
    };

    // Pre-populate incoming V wall: 20 copies of V ending at (0,0), dir=+y (3)
    // Wait: 20 copies of V move (-80, 0), so start at (80, 0) -> end at (0, 0)
    // f goes from -80 up to -1. Diagonals <= -60 have boundary artifact, so check from f_check_lo = -50!
    // Wait: max_len could backtrack at most max_len + 3, so use 30 copies of V (start at (120, 0), f_check_lo = -80).
    let n_in = 30;
    let mut x = 4 * n_in;
    let mut y = 0;
    let mut dir = 3usize;
    for _ in 0..n_in {
        for i in 0..32 {
            let t = v_turns[i];
            assert!(searcher.grid.push_visit(x, y, t));
            dir = if t == 0 { (dir + 1) & 3 } else { (dir + 3) & 3 };
            x += DIRS[dir].0;
            y += DIRS[dir].1;
        }
    }
    assert_eq!((x, y, dir), (0, 0, 3));
    searcher.f_check_lo = -80;
    searcher.f_active_lo = -80;
    searcher.f_active_hi = 0;

    // Loop over all 32 incoming phases p in 0..31
    for p in 0..32 {
        searcher.cur_p = p;
        // Start DFS at current (x, y, dir)
        let f_cur = y - x;
        let old_hi = searcher.f_active_hi;
        if f_cur > searcher.f_active_hi {
            searcher.f_active_hi = f_cur;
        }
        searcher.dfs(x, y, dir, 0);
        searcher.f_active_hi = old_hi;

        // Advance one step along incoming V
        let t = v_turns[p];
        assert!(searcher.grid.push_visit(x, y, t));
        dir = if t == 0 { (dir + 1) & 3 } else { (dir + 3) & 3 };
        x += DIRS[dir].0;
        y += DIRS[dir].1;
    }

    println!(
        "Done max_len={}: nodes={}, unique canonical corners={}, elapsed={:.3}s",
        max_len,
        searcher.nodes,
        searcher.found_canonical.len(),
        t0.elapsed().as_secs_f64()
    );
}
