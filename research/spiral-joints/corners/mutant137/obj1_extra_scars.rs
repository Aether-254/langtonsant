use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

const GRID_S: usize = 4096;
const ORIGIN_X: isize = 2048;
const ORIGIN_Y: isize = 2048;
const DX: [isize; 4] = [0, 1, 0, -1];
const DY: [isize; 4] = [1, 0, -1, 0];
const V_STR: &str = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";

#[derive(Clone)]
struct Sim {
    grid: Vec<u8>,
    x: isize,
    y: isize,
    dir: usize,
    steps: usize,
}

impl Sim {
    fn from_file(path: &str) -> Self {
        let raw = fs::read_to_string(path).expect("failed to read board");
        let mut lines = raw.lines();
        let hdr: Vec<isize> = lines
            .next()
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        let (ant_row, ant_col, ant_dir) = (hdr[0], hdr[1], hdr[2] as usize);
        let mut grid = vec![0u8; GRID_S * GRID_S];
        for (r, line) in lines.enumerate() {
            for (c, ch) in line.bytes().enumerate() {
                if ch == b'X' {
                    let gx = (ORIGIN_X + c as isize) as usize;
                    let gy = (ORIGIN_Y - r as isize) as usize;
                    grid[gy * GRID_S + gx] = 1;
                }
            }
        }
        Self {
            grid,
            x: ant_col,
            y: -ant_row,
            dir: ant_dir,
            steps: 0,
        }
    }

    #[inline]
    fn idx(x: isize, y: isize) -> usize {
        ((ORIGIN_Y + y) as usize) * GRID_S + ((ORIGIN_X + x) as usize)
    }

    fn flip(&mut self, coords: &[(isize, isize)]) {
        for &(x, y) in coords {
            let i = Self::idx(x, y);
            self.grid[i] ^= 1;
        }
    }

    fn step_n(&mut self, n: usize, mut rec: Option<(&mut Vec<u8>, &mut Vec<(i16, i16)>)>) {
        for _ in 0..n {
            let i = ((ORIGIN_Y + self.y) as usize) * GRID_S + ((ORIGIN_X + self.x) as usize);
            let cell = self.grid[i];
            if let Some((ref mut w, ref mut pos)) = rec {
                w.push(cell);
                pos.push((self.x as i16, self.y as i16));
            }
            self.grid[i] = cell ^ 1;
            if cell == 0 {
                self.dir = (self.dir + 1) & 3;
            } else {
                self.dir = (self.dir + 3) & 3;
            }
            self.x += DX[self.dir];
            self.y += DY[self.dir];
            self.steps += 1;
        }
    }
}

struct Worker {
    sim: Sim,
    w: Vec<u8>,
    pos: Vec<(i16, i16)>,
    dirty: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum StopKind {
    Highway,
    Edge,
    MaxSteps,
}

impl Worker {
    fn new(base: &Sim) -> Self {
        Self {
            sim: base.clone(),
            w: Vec::with_capacity(4_000_000),
            pos: Vec::with_capacity(4_000_000),
            dirty: Vec::with_capacity(4_000_000),
        }
    }

    fn reset(&mut self, base: &Sim, flips: &[(isize, isize)]) {
        for &idx in &self.dirty {
            self.sim.grid[idx] = base.grid[idx];
        }
        self.dirty.clear();
        self.sim.x = base.x;
        self.sim.y = base.y;
        self.sim.dir = base.dir;
        self.sim.steps = base.steps;

        for &(fx, fy) in flips {
            let idx = Sim::idx(fx, fy);
            self.sim.grid[idx] ^= 1;
            self.dirty.push(idx);
        }
        self.w.clear();
        self.pos.clear();
    }

    fn run_up_to(&mut self, target_steps: usize) -> StopKind {
        while self.w.len() < target_steps {
            let chunk = 5000.min(target_steps - self.w.len());
            for _ in 0..chunk {
                let gx = (ORIGIN_X + self.sim.x) as usize;
                let gy = (ORIGIN_Y + self.sim.y) as usize;
                let idx = gy * GRID_S + gx;
                let cell = self.sim.grid[idx];
                self.w.push(cell);
                self.pos.push((self.sim.x as i16, self.sim.y as i16));
                self.dirty.push(idx);
                self.sim.grid[idx] = cell ^ 1;
                if cell == 0 {
                    self.sim.dir = (self.sim.dir + 1) & 3;
                } else {
                    self.sim.dir = (self.sim.dir + 3) & 3;
                }
                self.sim.x += DX[self.sim.dir];
                self.sim.y += DY[self.sim.dir];
                self.sim.steps += 1;
            }
            let n = self.w.len();
            if n >= 3224 && self.w[n - 3224..n - 104] == self.w[n - 3120..] {
                return StopKind::Highway;
            }
            if self.sim.x.abs() > 1950 || self.sim.y.abs() > 1950 {
                if n >= 1500 && self.w[n - 1500..n - 104] == self.w[n - 1396..] {
                    return StopKind::Highway;
                }
                return StopKind::Edge;
            }
        }
        StopKind::MaxSteps
    }
}

#[derive(Debug, Clone)]
struct Seg {
    start: usize,
    vc: usize,
    word: Vec<u8>,
}

fn parse_segs(w: &[u8], v: &[u8]) -> Vec<Seg> {
    let mut v3 = Vec::with_capacity(96);
    v3.extend_from_slice(v);
    v3.extend_from_slice(v);
    v3.extend_from_slice(v);
    let mut runs = Vec::new();
    let mut i = 0;
    while i + 96 <= w.len() {
        if w[i..i + 96] == v3[..] {
            let mut j = i + 96;
            while j + 32 <= w.len() && &w[j..j + 32] == v {
                j += 32;
            }
            runs.push((i, (j - i) / 32));
            i = j;
        } else {
            i += 1;
        }
    }
    let mut out = Vec::new();
    for k in 0..runs.len().saturating_sub(1) {
        let (s, vc) = runs[k];
        let (sn, _) = runs[k + 1];
        out.push(Seg {
            start: s,
            vc,
            word: w[s + 32 * vc..sn].to_vec(),
        });
    }
    out
}

fn main() {
    let davi = "../davi";
    let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();

    // First search for ANY 4-cell or 5-cell scar types on a very long growing wall of T_2888 Object 1 (e.g. vc~135 Westward wall)
    // so scars never hit any corner and we see ALL possible scar types!
    let mut sim = Sim::from_file(&format!("{}/T_2888.txt", davi));
    sim.step_n(200_000, None);
    sim.flip(&[(255, -237), (257, -237), (258, -234)]);
    sim.step_n(285_826, None);
    sim.flip(&[(297, -240), (297, -236), (298, -236)]);
    sim.step_n(150_000, None);

    let mut ref_wk = Worker::new(&sim);
    ref_wk.reset(&sim, &[]);
    ref_wk.run_up_to(600_000);
    let ref_segs = parse_segs(&ref_wk.w, &v);
    let base_words: HashSet<Vec<u8>> = ref_segs.iter().take(16).map(|s| s.word.clone()).collect();
    let word_137 = ref_segs.iter().find(|s| s.word.len() == 137).unwrap().word.clone();

    let r137 = (1..ref_segs.len() - 2).find(|&r| ref_segs[r].word == word_137).unwrap();

    // Sample 40,000 4-cell flips on incoming wall (r137) and 40,000 4-cell flips on leaving wall (r137+1)
    for &(side_name, seg_idx) in &[("in", r137), ("out", r137 + 1)] {
        let tseg = &ref_segs[seg_idx];
        let mid_v = tseg.vc / 2;
        let c0 = tseg.start + 32 * mid_v;
        let dv_x = (ref_wk.pos[c0 + 32].0 - ref_wk.pos[c0].0) as isize;
        let dv_y = (ref_wk.pos[c0 + 32].1 - ref_wk.pos[c0].1) as isize;

        let mut cells: Vec<(isize, isize)> = ref_wk.pos[c0 - 32..c0 + 64]
            .iter()
            .map(|&(x, y)| (x as isize, y as isize))
            .collect();
        cells.sort();
        cells.dedup();

        let mut samples: Vec<Vec<(isize, isize)>> = Vec::with_capacity(40_000);
        let mut rng = 0x123456789ABCDEF0u64 ^ (seg_idx as u64 * 99991);
        while samples.len() < 40_000 {
            let mut f = Vec::with_capacity(4);
            while f.len() < 4 {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                let p = cells[(rng as usize) % cells.len()];
                if !f.contains(&p) {
                    f.push(p);
                }
            }
            f.sort();
            samples.push(f);
        }

        let nx = AtomicUsize::new(0);
        let found = Mutex::new(BTreeMap::<Vec<usize>, (usize, Vec<(isize, isize)>)>::new());
        std::thread::scope(|sc| {
            for _ in 0..2 {
                sc.spawn(|| {
                    let mut wk = Worker::new(&sim);
                    loop {
                        let i = nx.fetch_add(1, Relaxed);
                        if i >= samples.len() {
                            break;
                        }
                        let fl = &samples[i];
                        wk.reset(&sim, fl);
                        if wk.run_up_to(320_000) != StopKind::MaxSteps {
                            continue;
                        }
                        let sg = parse_segs(&wk.w, &v);
                        let odd: Vec<&Seg> = sg.iter().filter(|s| !base_words.contains(&s.word)).collect();
                        if odd.len() >= 10
                            && odd.last().unwrap().start > 240_000
                            && odd.iter().rev().take(4).all(|s| s.word.len() < 700)
                        {
                            let tail: Vec<usize> = odd.iter().rev().take(4).rev().map(|s| s.word.len()).collect();
                            let mut g = found.lock().unwrap();
                            let e = g.entry(tail).or_insert_with(|| (0, fl.clone()));
                            e.0 += 1;
                        }
                    }
                });
            }
        });
        let found = found.into_inner().unwrap();
        println!("Side '{}' 40,000 4-cell flip scar types found: {}", side_name, found.len());
        for (tail, (cnt, ex)) in &found {
            println!("  tail={:?} count={} ex={:?}", tail, cnt, ex);
            // Run collision across shifts -8..=6 for each distinct 4-cell scar type!
            let shifts: Vec<isize> = (-8..=6).collect();
            for d in shifts {
                let sfl: Vec<(isize, isize)> = ex.iter().map(|&(x, y)| (x + dv_x * d, y + dv_y * d)).collect();
                let mut wk = Worker::new(&sim);
                wk.reset(&sim, &sfl);
                let sk = wk.run_up_to(4_000_000);
                if sk != StopKind::Highway {
                    println!("  *** NON-HIGHWAY on 4-cell scar! side={} tail={:?} d={} sk={:?} flips={:?}", side_name, tail, d, sk, sfl);
                }
            }
        }
    }
}
