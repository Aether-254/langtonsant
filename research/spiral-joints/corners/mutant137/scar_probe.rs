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

impl Worker {
    fn new(base: &Sim) -> Self {
        Self {
            sim: base.clone(),
            w: Vec::with_capacity(300_000),
            pos: Vec::with_capacity(300_000),
            dirty: Vec::with_capacity(300_000),
        }
    }

    fn run_trial(&mut self, base: &Sim, flips: &[(isize, isize)], max_steps: usize) -> bool {
        // Restore only dirty cells instead of copying 16 MB!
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

        while self.w.len() < max_steps {
            let chunk = 4000.min(max_steps - self.w.len());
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
                return true; // highway
            }
            if self.sim.x.abs() > 1900 || self.sim.y.abs() > 1900 {
                return n >= 1500 && self.w[n - 1500..n - 104] == self.w[n - 1396..];
            }
        }
        false
    }
}

#[derive(Debug, Clone)]
struct Seg {
    start: usize,
    vc: usize,
    word: Vec<u8>,
    dir: (i16, i16),
    w_start: (i16, i16),
}

fn parse_segs(w: &[u8], pos: &[(i16, i16)], v: &[u8], min_v: usize) -> Vec<Seg> {
    let mut vmin = Vec::with_capacity(32 * min_v);
    for _ in 0..min_v {
        vmin.extend_from_slice(v);
    }
    let mut runs = Vec::new();
    let mut i = 0;
    while i + vmin.len() <= w.len() {
        if w[i..i + vmin.len()] == vmin[..] {
            let mut j = i + vmin.len();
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
        let ws = s + 32 * vc;
        let p0 = pos[s];
        let p1 = pos[s + 32];
        out.push(Seg {
            start: s,
            vc,
            word: w[ws..sn].to_vec(),
            dir: ((p1.0 - p0.0) / 4, (p1.1 - p0.1) / 4),
            w_start: pos[ws],
        });
    }
    out
}

fn probe_long_wall_scars(davi: &str) {
    println!("=== Probing scar creation & footprint on a long growing wall (Object 2's V~51 wall) ===");
    let mut sim = Sim::from_file(&format!("{}/L_594.txt", davi));
    sim.step_n(200_000, None);
    sim.flip(&[(-40, 40), (-41, 41), (-30, 42)]);
    sim.step_n(100_000, None);

    let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();
    let mut w0 = Vec::new();
    let mut p0 = Vec::new();
    let mut s_ref = sim.clone();
    s_ref.step_n(300_000, Some((&mut w0, &mut p0)));
    let segs = parse_segs(&w0, &p0, &v, 3);

    let target = segs.iter().find(|s| s.vc >= 40 && s.dir == (0, -1)).unwrap();
    let mid_step = target.start + 32 * (target.vc / 2);
    let mut cells: Vec<(isize, isize)> = p0[mid_step - 32..mid_step + 64]
        .iter()
        .map(|&(x, y)| (x as isize, y as isize))
        .collect();
    cells.sort();
    cells.dedup();

    let base_words: HashSet<Vec<u8>> = segs.iter().take(15).map(|s| s.word.clone()).collect();
    let mut combos = Vec::new();
    for i in 0..cells.len() {
        for j in i + 1..cells.len() {
            for k in j + 1..cells.len() {
                combos.push([cells[i], cells[j], cells[k]]);
            }
        }
    }
    println!("Testing {} 3-cell combos on long dir=(0,-1) wall (vc={})...", combos.len(), target.vc);

    let next_i = AtomicUsize::new(0);
    let scar_types = Mutex::new(BTreeMap::<Vec<usize>, (usize, Vec<(isize, isize)>, Vec<(usize, usize, usize)>)>::new());

    std::thread::scope(|sc| {
        for _ in 0..2 {
            sc.spawn(|| {
                let mut wk = Worker::new(&sim);
                loop {
                    let idx = next_i.fetch_add(1, Relaxed);
                    if idx >= combos.len() {
                        break;
                    }
                    let f = &combos[idx];
                    if wk.run_trial(&sim, f, 200_000) {
                        continue;
                    }
                    let sg = parse_segs(&wk.w, &wk.pos, &v, 3);
                    let mut odd = Vec::new();
                    for k in 0..sg.len().saturating_sub(1) {
                        if !base_words.contains(&sg[k].word) {
                            odd.push((sg[k].vc, sg[k].word.len(), sg[k + 1].vc));
                        }
                    }
                    if odd.len() >= 8 && odd.iter().rev().take(6).all(|x| x.1 < 400) {
                        let tail_lens: Vec<usize> = odd.iter().rev().take(6).rev().map(|x| x.1).collect();
                        let mut m = scar_types.lock().unwrap();
                        let entry = m.entry(tail_lens).or_insert_with(|| (0, f.to_vec(), odd));
                        entry.0 += 1;
                    }
                }
            });
        }
    });

    let scar_types = scar_types.into_inner().unwrap();
    println!("Found {} distinct persistent scar tail patterns on dir=(0,-1) wall:", scar_types.len());
    for (pat, (cnt, ex_flips, odd_seq)) in &scar_types {
        println!("  count={:4} tail_pat={:?} flips={:?}", cnt, pat, ex_flips);
        println!("    lap-by-lap (V_before, scar_len, V_after): {:?}", &odd_seq[..odd_seq.len().min(10)]);
    }

    // NOW test Object 2's V=5 incoming wall (both parities: before 476 and before 556)!
    println!("\n=== Exhaustive 1/2/3-cell flip test on Object 2's V=5 incoming wall ===");
    let v5_segs: Vec<&Seg> = segs.iter().filter(|s| s.vc == 5).collect();
    for parity_idx in 0..2 {
        let s5 = v5_segs[parity_idx];
        println!(
            "Parity {}: V=5 seg at start={}, next joint len={}, wall start pos={:?}, joint start pos={:?}",
            parity_idx, s5.start, s5.word.len(), p0[s5.start], s5.w_start
        );
        let adv = s5.start - 200;
        let mut s_base = sim.clone();
        s_base.step_n(adv, None);

        let mut wall_cells: Vec<(isize, isize)> = p0[s5.start..s5.start + 160]
            .iter()
            .map(|&(x, y)| (x as isize, y as isize))
            .collect();
        wall_cells.sort();
        wall_cells.dedup();
        println!("  Unique cells visited in the 5-V (160-step) wall: {}", wall_cells.len());

        let mut all_flips: Vec<Vec<(isize, isize)>> = Vec::new();
        for i in 0..wall_cells.len() {
            all_flips.push(vec![wall_cells[i]]);
            for j in i + 1..wall_cells.len() {
                all_flips.push(vec![wall_cells[i], wall_cells[j]]);
                for k in j + 1..wall_cells.len() {
                    all_flips.push(vec![wall_cells[i], wall_cells[j], wall_cells[k]]);
                }
            }
        }
        println!("  Testing all {} 1/2/3-cell flips in V=5 wall...", all_flips.len());

        let next_f = AtomicUsize::new(0);
        let stats = Mutex::new((
            0usize, // hw
            0usize, // unchanged_no_scar
            0usize, // has_88_152_ever
            BTreeMap::<String, (usize, Vec<(isize, isize)>, Vec<(usize, usize)>)>::new(),
        ));

        std::thread::scope(|sc| {
            for _ in 0..2 {
                sc.spawn(|| {
                    let mut wk = Worker::new(&s_base);
                    loop {
                        let idx = next_f.fetch_add(1, Relaxed);
                        if idx >= all_flips.len() {
                            break;
                        }
                        let fl = &all_flips[idx];
                        let hw = wk.run_trial(&s_base, fl, 300_000);
                        let sg1 = parse_segs(&wk.w, &wk.pos, &v, 1);
                        let has_88_152 = sg1.windows(8).any(|win| {
                            let has88 = win.iter().any(|x| x.word.len() == 88);
                            let has152 = win.iter().any(|x| x.word.len() == 152);
                            has88 && has152
                        });

                        if hw {
                            let mut st = stats.lock().unwrap();
                            st.0 += 1;
                            if has_88_152 {
                                st.2 += 1;
                                let non303_1: Vec<(usize, usize)> = sg1
                                    .iter()
                                    .filter(|x| x.word.len() != 303 && x.word.len() > 0)
                                    .map(|x| (x.vc, x.word.len()))
                                    .collect();
                                let e = st
                                    .3
                                    .entry("HW_WITH_88_152".to_string())
                                    .or_insert_with(|| (0, fl.clone(), non303_1));
                                e.0 += 1;
                            }
                            continue;
                        }

                        let sg3 = parse_segs(&wk.w, &wk.pos, &v, 3);
                        let non303: Vec<(usize, usize)> = sg3
                            .iter()
                            .filter(|x| x.word.len() != 303)
                            .map(|x| (x.vc, x.word.len()))
                            .collect();
                        let tail_non303: Vec<usize> = non303.iter().rev().take(6).rev().map(|x| x.1).collect();
                        let mut st = stats.lock().unwrap();
                        if has_88_152 {
                            st.2 += 1;
                        }
                        let is_obj2 = tail_non303 == vec![476, 556, 476, 556, 476, 556]
                            || tail_non303 == vec![556, 476, 556, 476, 556, 476];
                        if is_obj2 && !has_88_152 {
                            st.1 += 1;
                            let first2: Vec<(usize, usize)> = non303.iter().take(3).cloned().collect();
                            let key = format!("SAME_OBJ2(first3={:?})", first2);
                            let e = st.3.entry(key).or_insert_with(|| (0, fl.clone(), non303));
                            e.0 += 1;
                        } else if is_obj2 && has_88_152 {
                            let non303_1: Vec<(usize, usize)> = sg1
                                .iter()
                                .filter(|x| x.word.len() != 303 && x.word.len() > 0)
                                .map(|x| (x.vc, x.word.len()))
                                .collect();
                            let key = format!("OBJ2_AFTER_88_152(sg1_head={:?})", &non303_1[..non303_1.len().min(6)]);
                            let e = st.3.entry(key).or_insert_with(|| (0, fl.clone(), non303_1));
                            e.0 += 1;
                        } else {
                            let key = format!("NEW_NON_HW(n3={}, tail={:?})", sg3.len(), tail_non303);
                            let e = st.3.entry(key).or_insert_with(|| (0, fl.clone(), non303));
                            e.0 += 1;
                        }
                    }
                });
            }
        });

        let (hw_cnt, unchanged_cnt, has88_cnt, outcomes) = stats.into_inner().unwrap();
        println!(
            "  Summary parity {}: total={} highway={} same_obj2_no_88_152={} has_88_152_ever={} distinct_non_hw_buckets={}",
            parity_idx, all_flips.len(), hw_cnt, unchanged_cnt, has88_cnt, outcomes.len()
        );
        for (k, (cnt, ex, seq)) in outcomes.iter().take(20) {
            println!("    bucket [{}] x{} ex_flips={:?} seq={:?}", k, cnt, ex, &seq[..seq.len().min(10)]);
        }
    }
}

fn main() {
    let davi = "../davi";
    probe_long_wall_scars(davi);
}
