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
    dir: (i16, i16),
    w_start: (i16, i16),
}

fn parse_segs(w: &[u8], pos: &[(i16, i16)], v: &[u8]) -> Vec<Seg> {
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

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct JointDesc {
    dv: isize,
    word: Vec<u8>,
    dir_in: (i16, i16),
    dir_out: (i16, i16),
    along_drift: Option<i16>,
}

fn canon_cycle(mut cyc: Vec<JointDesc>) -> Vec<JointDesc> {
    let mut best = cyc.clone();
    for _ in 0..cyc.len() {
        cyc.rotate_left(1);
        if cyc < best {
            best = cyc.clone();
        }
    }
    best
}

fn detect_settled_spiral(segs: &[Seg]) -> Option<Vec<JointDesc>> {
    let n = segs.len().saturating_sub(1);
    for p in 1..=40 {
        if n < 3 * p + 2 {
            break;
        }
        let ok = (n - 3 * p..n - 2 * p).all(|i| {
            segs[i].word == segs[i + p].word
                && segs[i + p].word == segs[i + 2 * p].word
                && segs[i].dir == segs[i + p].dir
                && segs[i + p].dir == segs[i + 2 * p].dir
                && segs[i + 2 * p].vc + segs[i].vc == 2 * segs[i + p].vc
        });
        if ok {
            let mut cyc = Vec::with_capacity(p);
            for i in (n - p)..n {
                let d_in = segs[i].dir;
                let d_out = segs[i + 1].dir;
                let along = if d_in == d_out {
                    let dx = segs[i].w_start.0 - segs[i - p].w_start.0;
                    let dy = segs[i].w_start.1 - segs[i - p].w_start.1;
                    Some(dx * d_in.0 + dy * d_in.1)
                } else {
                    None
                };
                cyc.push(JointDesc {
                    dv: segs[i].vc as isize - segs[i - p].vc as isize,
                    word: segs[i].word.clone(),
                    dir_in: d_in,
                    dir_out: d_out,
                    along_drift: along,
                });
            }
            if cyc.iter().any(|x| x.dv > 0) {
                return Some(canon_cycle(cyc));
            }
        }
    }
    None
}

fn format_cycle(cyc: &[JointDesc]) -> String {
    cyc.iter()
        .map(|j| {
            let kind = if let Some(dr) = j.along_drift {
                format!("J(drift={})", dr)
            } else {
                let cr = j.dir_in.0 * j.dir_out.1 - j.dir_in.1 * j.dir_out.0;
                if cr > 0 {
                    "X".to_string()
                } else {
                    "C".to_string()
                }
            };
            format!("dV={:+}:{}:len={}", j.dv, kind, j.word.len())
        })
        .collect::<Vec<_>>()
        .join(" | ")
}

fn toggle_flips(acc: &mut Vec<(isize, isize)>, add: &[(isize, isize)]) {
    for &p in add {
        if let Some(pos) = acc.iter().position(|&x| x == p) {
            acc.remove(pos);
        } else {
            acc.push(p);
        }
    }
}

fn main() {
    let davi = "../davi";
    let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();

    let mut base_sim = Sim::from_file(&format!("{}/T_2888.txt", davi));
    base_sim.step_n(200_000, None);
    base_sim.flip(&[(255, -237), (257, -237), (258, -234)]);
    base_sim.step_n(285_826, None);
    base_sim.flip(&[(297, -240), (297, -236), (298, -236)]);
    base_sim.step_n(150_000, None);

    let base_cycle = {
        let mut wk = Worker::new(&base_sim);
        wk.reset(&base_sim, &[]);
        wk.run_up_to(600_000);
        let segs = parse_segs(&wk.w, &wk.pos, &v);
        detect_settled_spiral(&segs).unwrap()
    };
    let base_words: HashSet<Vec<u8>> = base_cycle.iter().map(|j| j.word.clone()).collect();
    let word_137 = base_cycle.iter().find(|j| j.word.len() == 137).unwrap().word.clone();

    let mut cur_sim = base_sim.clone();
    let mut single_counts: BTreeMap<(&str, usize, bool, String), usize> = BTreeMap::new();
    let mut double_counts: BTreeMap<(&str, usize, bool, String), usize> = BTreeMap::new();
    let mut non_hw_examples: Vec<String> = Vec::new();
    let mut collision_signatures: BTreeMap<(&str, Vec<usize>), usize> = BTreeMap::new();

    for parity in 0..2 {
        let mut ref_wk = Worker::new(&cur_sim);
        ref_wk.reset(&cur_sim, &[]);
        ref_wk.run_up_to(600_000);
        let ref_segs = parse_segs(&ref_wk.w, &ref_wk.pos, &v);
        let r137 = (1..ref_segs.len() - 2).find(|&r| ref_segs[r].word == word_137).unwrap();
        let lap_steps = ref_segs[r137 + 8].start - ref_segs[r137].start;

        for &(side_name, seg_idx) in &[("in", r137), ("out", r137 + 1)] {
            let tseg = &ref_segs[seg_idx];
            let wall_vc = tseg.vc;
            let mid_v = wall_vc / 2;
            let c0 = tseg.start + 32 * mid_v;
            let dv_x = (ref_wk.pos[c0 + 32].0 - ref_wk.pos[c0].0) as isize;
            let dv_y = (ref_wk.pos[c0 + 32].1 - ref_wk.pos[c0].1) as isize;

            let mut cells: Vec<(isize, isize)> = ref_wk.pos[c0 - 32..c0 + 64]
                .iter()
                .map(|&(x, y)| (x as isize, y as isize))
                .collect();
            cells.sort();
            cells.dedup();

            let mut combos: Vec<Vec<(isize, isize)>> = Vec::new();
            for i in 0..cells.len() {
                combos.push(vec![cells[i]]);
                for j in i + 1..cells.len() {
                    combos.push(vec![cells[i], cells[j]]);
                    for k in j + 1..cells.len() {
                        combos.push(vec![cells[i], cells[j], cells[k]]);
                    }
                }
            }

            // Check ALL non-highway survivors at 320,000 steps WITHOUT requiring period-2 word equality!
            let next_c = AtomicUsize::new(0);
            let all_surv = Mutex::new(Vec::<(String, Vec<usize>, Vec<(isize, isize)>)>::new());
            std::thread::scope(|sc| {
                for _ in 0..2 {
                    sc.spawn(|| {
                        let mut wk = Worker::new(&cur_sim);
                        loop {
                            let idx = next_c.fetch_add(1, Relaxed);
                            if idx >= combos.len() {
                                break;
                            }
                            let fl = &combos[idx];
                            wk.reset(&cur_sim, fl);
                            if wk.run_up_to(320_000) != StopKind::MaxSteps {
                                continue;
                            }
                            let sg = parse_segs(&wk.w, &wk.pos, &v);
                            let odd: Vec<&Seg> = sg.iter().filter(|s| !base_words.contains(&s.word)).collect();
                            if odd.is_empty() || odd.last().unwrap().start < 150_000 {
                                // healed back to base spiral immediately!
                                continue;
                            }
                            let lens: Vec<usize> = odd.iter().map(|s| s.word.len()).collect();
                            let kind = if odd.len() >= 6 && odd.iter().rev().take(4).all(|s| s.word.len() < 700) {
                                "SCAR_CANDIDATE".to_string()
                            } else {
                                "CHAOS_AT_320K".to_string()
                            };
                            all_surv.lock().unwrap().push((kind, lens, fl.clone()));
                        }
                    });
                }
            });
            let mut surv = all_surv.into_inner().unwrap();
            surv.sort();
            let scar_writers: Vec<(Vec<usize>, Vec<(isize, isize)>)> = surv
                .iter()
                .filter(|x| x.0 == "SCAR_CANDIDATE")
                .map(|x| (x.1.clone(), x.2.clone()))
                .collect();
            let chaos_cnt = surv.iter().filter(|x| x.0 == "CHAOS_AT_320K").count();
            println!(
                "[parity={} side={}] relaxed 320k check: scar_candidates={} (all lens: {:?}), chaos_at_320k={}",
                parity,
                side_name,
                scar_writers.len(),
                scar_writers.iter().map(|x| &x.0[x.0.len().saturating_sub(4)..]).collect::<Vec<_>>(),
                chaos_cnt
            );

            // 1) Run ALL 8 individual scar writers across all shifts!
            let shift_range = if side_name == "in" { -11..=10 } else { -11..=11 };
            let mut single_jobs: Vec<(usize, isize, Vec<(isize, isize)>)> = Vec::new();
            for (wi, (_, fl)) in scar_writers.iter().enumerate() {
                for d in shift_range.clone() {
                    let sfl: Vec<(isize, isize)> = fl.iter().map(|&(x, y)| (x + dv_x * d, y + dv_y * d)).collect();
                    single_jobs.push((wi, d, sfl));
                }
            }

            // 2) Also build double-scar jobs (two scars planted on the same wall at spacing sep in 3..=10 V's, using writers 0, 1, 2)
            // Keep track of unique writer representantes (first of each creation sig)
            let mut rep_writers: Vec<Vec<(isize, isize)>> = Vec::new();
            let mut seen_sigs = HashSet::new();
            for (sig, fl) in &scar_writers {
                if seen_sigs.insert(sig.clone()) {
                    rep_writers.push(fl.clone());
                }
            }
            let mut double_jobs: Vec<((usize, isize, usize, isize), Vec<(isize, isize)>)> = Vec::new();
            for (i, fl1) in rep_writers.iter().enumerate() {
                for (j, fl2) in rep_writers.iter().enumerate() {
                    for sep in [3isize, 4, 5, 6, 8, 10] {
                        for center_shift in [-4isize, 0, 3] {
                            let d1 = center_shift - sep / 2;
                            let d2 = d1 + sep;
                            if d1 < -10 || d2 > 9 {
                                continue;
                            }
                            let mut f = Vec::new();
                            let s1: Vec<(isize, isize)> = fl1.iter().map(|&(x, y)| (x + dv_x * d1, y + dv_y * d1)).collect();
                            let s2: Vec<(isize, isize)> = fl2.iter().map(|&(x, y)| (x + dv_x * d2, y + dv_y * d2)).collect();
                            toggle_flips(&mut f, &s1);
                            toggle_flips(&mut f, &s2);
                            double_jobs.push(((i, d1, j, d2), f));
                        }
                    }
                }
            }

            // Execute single_jobs
            let run_batch = |jobs_flips: Vec<Vec<(isize, isize)>>| -> Vec<(String, bool, Vec<usize>, String, usize)> {
                let nx = AtomicUsize::new(0);
                let out = Mutex::new(Vec::new());
                std::thread::scope(|sc| {
                    for _ in 0..2 {
                        sc.spawn(|| {
                            let mut wk = Worker::new(&cur_sim);
                            loop {
                                let k = nx.fetch_add(1, Relaxed);
                                if k >= jobs_flips.len() {
                                    break;
                                }
                                let fl = &jobs_flips[k];
                                wk.reset(&cur_sim, fl);
                                let mut sk = wk.run_up_to(3_500_000);
                                let mut segs = parse_segs(&wk.w, &wk.pos, &v);
                                let mut settled = if sk == StopKind::Highway { None } else { detect_settled_spiral(&segs) };
                                if sk == StopKind::MaxSteps && settled.is_none() {
                                    sk = wk.run_up_to(8_000_000);
                                    segs = parse_segs(&wk.w, &wk.pos, &v);
                                    settled = if sk == StopKind::Highway { None } else { detect_settled_spiral(&segs) };
                                }

                                let mut persisted = 0usize;
                                let mut min_gap = 999usize;
                                let mut post_merge_words = Vec::new();
                                let mut colliding = false;
                                for idx in 0..segs.len() {
                                    let wc = &segs[idx].word;
                                    if !base_words.contains(wc) {
                                        let slen = wc.len();
                                        if slen > 900 {
                                            colliding = true;
                                        }
                                        if !colliding {
                                            let gap = if side_name == "in" {
                                                if idx + 1 < segs.len() && segs[idx + 1].word == word_137 {
                                                    Some(segs[idx + 1].vc)
                                                } else {
                                                    None
                                                }
                                            } else if idx > 0 && segs[idx - 1].word == word_137 {
                                                Some(segs[idx].vc)
                                            } else {
                                                None
                                            };
                                            if let Some(g) = gap {
                                                min_gap = min_gap.min(g);
                                                if slen == 88 || slen == 152 {
                                                    persisted += 1;
                                                }
                                            } else if slen != 88 && slen != 152 {
                                                colliding = true;
                                                post_merge_words.push(slen);
                                            }
                                        } else if post_merge_words.len() < 4 {
                                            post_merge_words.push(slen);
                                        }
                                    }
                                }
                                let reached = persisted >= 4 && min_gap <= 4;
                                let (cls, desc) = match sk {
                                    StopKind::Highway => ("highway".to_string(), "period-104 highway".to_string()),
                                    StopKind::Edge => ("other".to_string(), "edge".to_string()),
                                    StopKind::MaxSteps => {
                                        if let Some(ref cyc) = settled {
                                            if *cyc == base_cycle {
                                                ("object unchanged and scar gone".to_string(), format_cycle(cyc))
                                            } else if cyc.iter().any(|j| j.along_drift.is_some()) {
                                                ("scar moved or re-emitted".to_string(), format_cycle(cyc))
                                            } else {
                                                ("object changed".to_string(), format_cycle(cyc))
                                            }
                                        } else {
                                            ("other".to_string(), "unsettled".to_string())
                                        }
                                    }
                                };
                                out.lock().unwrap().push((k, (cls, reached, post_merge_words, desc, wk.w.len())));
                            }
                        });
                    }
                });
                let mut vout = out.into_inner().unwrap();
                vout.sort_by_key(|x| x.0);
                vout.into_iter().map(|x| x.1).collect()
            };

            let s_flips: Vec<Vec<(isize, isize)>> = single_jobs.iter().map(|x| x.2.clone()).collect();
            let s_res = run_batch(s_flips);
            for ((wi, d, fl), (cls, reached, pmw, desc, steps)) in single_jobs.into_iter().zip(s_res) {
                *single_counts.entry((side_name, parity, reached, cls.clone())).or_default() += 1;
                if reached {
                    *collision_signatures.entry((side_name, pmw)).or_default() += 1;
                }
                if cls != "highway" {
                    non_hw_examples.push(format!(
                        "SINGLE side={} par={} wi={} d={} reached={} cls={} flips={:?} steps={} desc={}",
                        side_name, parity, wi, d, reached, cls, fl, steps, desc
                    ));
                }
            }

            let d_flips: Vec<Vec<(isize, isize)>> = double_jobs.iter().map(|x| x.1.clone()).collect();
            let d_res = run_batch(d_flips);
            for ((meta, fl), (cls, reached, _, desc, steps)) in double_jobs.into_iter().zip(d_res) {
                *double_counts.entry((side_name, parity, reached, cls.clone())).or_default() += 1;
                if cls != "highway" {
                    non_hw_examples.push(format!(
                        "DOUBLE side={} par={} meta={:?} reached={} cls={} flips={:?} steps={} desc={}",
                        side_name, parity, meta, reached, cls, fl, steps, desc
                    ));
                }
            }
        }

        if parity == 0 {
            cur_sim.step_n(lap_steps, None);
        }
    }

    println!("\n=== ALL 8 WRITERS SINGLE-SCAR SUMMARY ===");
    for (k, c) in &single_counts {
        println!("  {:?} -> {}", k, c);
    }
    println!("\n=== DISTINCT COLLISION SIGNATURES (first non-base word lengths right when scar hits 137-corner) ===");
    for ((side, sig), c) in &collision_signatures {
        println!("  side={:<3} count={:3} collision_words={:?}", side, c, sig);
    }
    println!("\n=== DOUBLE-SCAR SUMMARY ===");
    for (k, c) in &double_counts {
        println!("  {:?} -> {}", k, c);
    }
    println!("\n=== NON-HIGHWAY EXAMPLES ({}) ===", non_hw_examples.len());
    for ex in &non_hw_examples {
        println!("  {}", ex);
    }
}
