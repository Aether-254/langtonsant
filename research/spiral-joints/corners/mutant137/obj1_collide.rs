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

// Canonical periodic spiral description: (dv_per_period, word, dir_before, dir_after)
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct JointDesc {
    dv: isize,
    word: Vec<u8>,
    dir_in: (i16, i16),
    dir_out: (i16, i16),
    along_drift: Option<i16>, // Some(drift) if colinear joint/scar, None if corner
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
    // Ignore final potentially incomplete segment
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

#[derive(Debug, Clone)]
struct TrialReport {
    side: &'static str, // "in" or "out"
    parity: usize,
    writer_id: usize,
    writer_sig: Vec<usize>,
    shift_v: isize,
    init_dist_v: isize, // initial V distance from scar center to 137-corner
    flips: Vec<(isize, isize)>,
    scar_persisted_laps: usize, // number of settled <=200-len scar laps observed BEFORE collision
    min_gap_v: usize,           // minimum V-count between scar and 137-corner before collision/merge
    reached_object: bool,       // scar persisted >=4 laps AND min_gap_v <= 4
    last_scar_word_before_hit: usize,
    last_gap_and_len_trace: Vec<(usize, usize)>, // last up to 6 (gap_v, scar_len) right before collision
    outcome_class: String,
    settled_desc: String,
    steps_run: usize,
}

fn main() {
    let davi = "../davi";
    let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();

    // Build Object 1 and advance to +150,000 steps after second flip (cleanly settled!)
    let mut base_sim = Sim::from_file(&format!("{}/T_2888.txt", davi));
    base_sim.step_n(200_000, None);
    base_sim.flip(&[(255, -237), (257, -237), (258, -234)]);
    base_sim.step_n(285_826, None);
    base_sim.flip(&[(297, -240), (297, -236), (298, -236)]);
    base_sim.step_n(150_000, None);

    // Get baseline cycle description of Object 1
    let base_cycle = {
        let mut wk = Worker::new(&base_sim);
        wk.reset(&base_sim, &[]);
        let sk = wk.run_up_to(600_000);
        assert_eq!(sk, StopKind::MaxSteps);
        let segs = parse_segs(&wk.w, &wk.pos, &v);
        detect_settled_spiral(&segs).expect("Object 1 baseline must be regular")
    };
    println!("Object 1 baseline cycle (p={}): {}", base_cycle.len(), format_cycle(&base_cycle));
    let base_words: HashSet<Vec<u8>> = base_cycle.iter().map(|j| j.word.clone()).collect();
    let word_137 = base_cycle
        .iter()
        .find(|j| j.word.len() == 137)
        .unwrap()
        .word
        .clone();

    let mut all_reports: Vec<TrialReport> = Vec::new();
    let mut cur_sim = base_sim.clone();

    for parity in 0..2 {
        println!("\n==================== LAP PARITY {} (abs_step = {}) ====================", parity, cur_sim.steps);
        // Run reference trajectory from cur_sim for 600,000 steps to locate the first full lap's incoming & leaving walls
        let mut ref_wk = Worker::new(&cur_sim);
        ref_wk.reset(&cur_sim, &[]);
        ref_wk.run_up_to(600_000);
        let ref_segs = parse_segs(&ref_wk.w, &ref_wk.pos, &v);

        // Find the first occurrence of word_137 at index r >= 1 so both incoming (r) and leaving (r+1) are complete!
        let r137 = (1..ref_segs.len() - 2)
            .find(|&r| ref_segs[r].word == word_137)
            .expect("must find 137-corner");
        let lap_steps = ref_segs[r137 + 8].start - ref_segs[r137].start;
        println!(
            "Found 137-corner at ref_seg {}: incoming wall vc={} dir={:?} start={}, leaving wall vc={} dir={:?} start={}, 1-lap steps={}",
            r137,
            ref_segs[r137].vc,
            ref_segs[r137].dir,
            ref_segs[r137].start,
            ref_segs[r137 + 1].vc,
            ref_segs[r137 + 1].dir,
            ref_segs[r137 + 1].start,
            lap_steps
        );

        for &(side_name, seg_idx) in &[("in", r137), ("out", r137 + 1)] {
            let tseg = &ref_segs[seg_idx];
            let wall_vc = tseg.vc; // 28 for "in", 30 for "out"
            let mid_v = wall_vc / 2; // 14 for "in", 15 for "out"
            let c0 = tseg.start + 32 * mid_v;
            let dv_x = (ref_wk.pos[c0 + 32].0 - ref_wk.pos[c0].0) as isize;
            let dv_y = (ref_wk.pos[c0 + 32].1 - ref_wk.pos[c0].1) as isize;
            println!(
                "\n--- Side '{}' (vc={}, mid_v={}, dv=({},{})) ---",
                side_name, wall_vc, mid_v, dv_x, dv_y
            );

            // Extract unique cells in 3-V window [c0 - 32 .. c0 + 64]
            let mut cells: Vec<(isize, isize)> = ref_wk.pos[c0 - 32..c0 + 64]
                .iter()
                .map(|&(x, y)| (x as isize, y as isize))
                .collect();
            cells.sort();
            cells.dedup();

            // Generate all 1, 2, 3-cell combos in this 3-V window to find ALL scar writers!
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

            // Probe for writers over 320,000 steps (~15 laps; mid_v=14 takes ~28 laps to hit 137-corner, so it has ~6+ settled laps before collision!)
            let next_c = AtomicUsize::new(0);
            let writers_found = Mutex::new(Vec::<(Vec<usize>, Vec<(isize, isize)>, (i16, i16))>::new());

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
                            let odd: Vec<&Seg> = sg
                                .iter()
                                .filter(|s| !base_words.contains(&s.word))
                                .collect();
                            // Must persist up to end of 320k window (>= 10 appearances) and last 4 appearances must be short stable scar words (< 300)
                            if odd.len() >= 10
                                && odd.last().unwrap().start > 240_000
                                && odd.iter().rev().take(4).all(|s| s.word.len() < 300)
                            {
                                // Check periodic alternation in last 4 odd words: w[-4]==w[-2] && w[-3]==w[-1]
                                let m = odd.len();
                                if odd[m - 4].word == odd[m - 2].word && odd[m - 3].word == odd[m - 1].word {
                                    let sig: Vec<usize> = odd.iter().map(|s| s.word.len()).collect();
                                    let scar_pos = odd[m - 1].w_start;
                                    writers_found.lock().unwrap().push((sig, fl.clone(), scar_pos));
                                }
                            }
                        }
                    });
                }
            });

            let mut writers_found = writers_found.into_inner().unwrap();
            writers_found.sort();
            println!(
                "  Tested {} 1/2/3-cell combos in 3-V window -> {} valid periodic scar writers!",
                combos.len(),
                writers_found.len()
            );

            // Group writers by (creation_sig, settled_pair, pos_mod_4) so we keep distinct representatives covering every scar kind & alignment!
            let mut distinct_writers: BTreeMap<(Vec<usize>, i16, i16), (usize, Vec<(isize, isize)>)> = BTreeMap::new();
            for (sig, fl, spos) in &writers_found {
                let m = sig.len();
                // Key: full creation+settled signature up to 12 laps, plus scar w_start mod 4!
                let key_sig = sig[..m.min(12)].to_vec();
                let mx = spos.0.rem_euclid(4);
                let my = spos.1.rem_euclid(4);
                let e = distinct_writers
                    .entry((key_sig, mx, my))
                    .or_insert_with(|| (0, fl.clone()));
                e.0 += 1;
            }
            println!("  Distinct writer families (by transient+phase+pos_mod4): {}", distinct_writers.len());
            let writer_list: Vec<((Vec<usize>, i16, i16), usize, Vec<(isize, isize)>)> = distinct_writers
                .into_iter()
                .map(|(k, (cnt, fl))| (k, cnt, fl))
                .collect();
            for (wi, ((ksig, mx, my), cnt, fl)) in writer_list.iter().enumerate() {
                println!(
                    "    Writer #{}: count={} pos_mod4=({},{}) flips={:?} sig={:?}",
                    wi, cnt, mx, my, fl, ksig
                );
            }

            // Now build collision jobs for ALL distinct writer families across ALL valid V-shifts along the wall!
            // On "in" (vc=28, mid_v=14, 137-corner at end vc=28):
            //   shift d in -11..=10 -> scar placed around v_idx = 14 + d in 3..=24 -> initial dist to 137-corner = 25 down to 4 V's!
            // On "out" (vc=30, mid_v=15, 137-corner at start vc=0):
            //   shift d in -11..=11 -> scar placed around v_idx = 15 + d in 4..=26 -> initial dist from 137-corner = 4 up to 26 V's!
            let shift_range = if side_name == "in" { -11..=10 } else { -11..=11 };
            let mut jobs: Vec<(usize, Vec<usize>, isize, isize, Vec<(isize, isize)>)> = Vec::new();
            for (wi, ((ksig, _, _), _, fl)) in writer_list.iter().enumerate() {
                for d in shift_range.clone() {
                    let shifted_flips: Vec<(isize, isize)> = fl
                        .iter()
                        .map(|&(x, y)| (x + dv_x * d, y + dv_y * d))
                        .collect();
                    let init_dist_v = if side_name == "in" {
                        (wall_vc as isize) - (mid_v as isize + d)
                    } else {
                        mid_v as isize + d
                    };
                    jobs.push((wi, ksig.clone(), d, init_dist_v, shifted_flips));
                }
            }
            println!("  Running {} collision jobs on side '{}' parity {}...", jobs.len(), side_name, parity);

            let next_j = AtomicUsize::new(0);
            let job_results = Mutex::new(Vec::<(usize, TrialReport)>::new());

            std::thread::scope(|sc| {
                for _ in 0..2 {
                    sc.spawn(|| {
                        let mut wk = Worker::new(&cur_sim);
                        loop {
                            let j_idx = next_j.fetch_add(1, Relaxed);
                            if j_idx >= jobs.len() {
                                break;
                            }
                            let (wi, ref ksig, d, init_dist_v, ref sflips) = jobs[j_idx];
                            wk.reset(&cur_sim, sflips);
                            let mut sk = wk.run_up_to(3_500_000);
                            let mut segs = parse_segs(&wk.w, &wk.pos, &v);
                            let mut settled = if sk == StopKind::Highway {
                                None
                            } else {
                                detect_settled_spiral(&segs)
                            };
                            if sk == StopKind::MaxSteps && settled.is_none() {
                                // Extend to 8,000,000 steps if not yet settled!
                                sk = wk.run_up_to(8_000_000);
                                segs = parse_segs(&wk.w, &wk.pos, &v);
                                settled = if sk == StopKind::Highway {
                                    None
                                } else {
                                    detect_settled_spiral(&segs)
                                };
                            }

                            // Analyze pre-collision scar persistence & gap to 137-corner!
                            let mut persisted_88_152_laps = 0usize;
                            let mut min_gap_v = 999usize;
                            let mut last_scar_len = 0usize;
                            let mut trace_gap_len: Vec<(usize, usize)> = Vec::new();
                            let mut collision_started = false;

                            for idx in 0..segs.len() {
                                let w_cur = &segs[idx].word;
                                if !base_words.contains(w_cur) {
                                    let slen = w_cur.len();
                                    if slen > 900 {
                                        collision_started = true;
                                    }
                                    if !collision_started {
                                        // Check gap in V's between this scar word and the adjacent 137-step corner!
                                        let gap = if side_name == "in" {
                                            // On incoming wall: [V_before, scar] -> [V_gap, 137-corner]
                                            if idx + 1 < segs.len() && segs[idx + 1].word == word_137 {
                                                Some(segs[idx + 1].vc)
                                            } else {
                                                None
                                            }
                                        } else {
                                            // On leaving wall: [V_in, 137-corner] -> [V_gap, scar]
                                            if idx > 0 && segs[idx - 1].word == word_137 {
                                                Some(segs[idx].vc)
                                            } else {
                                                None
                                            }
                                        };
                                        if let Some(g) = gap {
                                            min_gap_v = min_gap_v.min(g);
                                            if slen == 88 || slen == 152 {
                                                persisted_88_152_laps += 1;
                                            }
                                            last_scar_len = slen;
                                            trace_gap_len.push((g, slen));
                                        } else if slen != 88 && slen != 152 {
                                            // Right at collision when gap < 3 V, V*3 merges scar + 137-corner into one combined non-base token!
                                            collision_started = true;
                                        }
                                    }
                                }
                            }

                            let reached = persisted_88_152_laps >= 4 && min_gap_v <= 4;
                            let tail_start = trace_gap_len.len().saturating_sub(6);
                            let last_trace = trace_gap_len[tail_start..].to_vec();

                            let (oclass, sdesc) = match sk {
                                StopKind::Highway => ("highway".to_string(), "period-104 highway".to_string()),
                                StopKind::Edge => ("other (hit grid edge)".to_string(), "edge".to_string()),
                                StopKind::MaxSteps => {
                                    if let Some(ref cyc) = settled {
                                        let has_scar_or_joint = cyc.iter().any(|j| j.along_drift.is_some());
                                        if *cyc == base_cycle {
                                            ("object unchanged and scar gone".to_string(), format_cycle(cyc))
                                        } else if has_scar_or_joint {
                                            ("scar moved or re-emitted".to_string(), format_cycle(cyc))
                                        } else {
                                            ("object changed".to_string(), format_cycle(cyc))
                                        }
                                    } else {
                                        ("other".to_string(), "unsettled after 8M steps".to_string())
                                    }
                                }
                            };

                            job_results.lock().unwrap().push((
                                j_idx,
                                TrialReport {
                                    side: side_name,
                                    parity,
                                    writer_id: wi,
                                    writer_sig: ksig.clone(),
                                    shift_v: d,
                                    init_dist_v,
                                    flips: sflips.clone(),
                                    scar_persisted_laps: persisted_88_152_laps,
                                    min_gap_v,
                                    reached_object: reached,
                                    last_scar_word_before_hit: last_scar_len,
                                    last_gap_and_len_trace: last_trace,
                                    outcome_class: oclass,
                                    settled_desc: sdesc,
                                    steps_run: wk.w.len(),
                                },
                            ));
                        }
                    });
                }
            });

            let mut res = job_results.into_inner().unwrap();
            res.sort_by_key(|x| x.0);
            for (_, rep) in res {
                all_reports.push(rep);
            }
        }

        // Advance cur_sim by exactly 1 full lap for parity 1!
        if parity == 0 {
            cur_sim.step_n(lap_steps, None);
        }
    }

    // Print comprehensive summary!
    println!("\n======================================================================");
    println!("OVERALL OBJECT 1 COLLISION EXPERIMENT SUMMARY (total runs = {})", all_reports.len());
    println!("======================================================================");

    let mut by_group: BTreeMap<(&str, usize, bool, String), usize> = BTreeMap::new();
    let mut overall_reached_classes: BTreeMap<String, usize> = BTreeMap::new();
    let mut overall_all_classes: BTreeMap<String, usize> = BTreeMap::new();
    let mut arrival_phase_counts: BTreeMap<(&str, usize, usize), usize> = BTreeMap::new();

    for r in &all_reports {
        *by_group
            .entry((r.side, r.parity, r.reached_object, r.outcome_class.clone()))
            .or_default() += 1;
        *overall_all_classes.entry(r.outcome_class.clone()).or_default() += 1;
        if r.reached_object {
            *overall_reached_classes.entry(r.outcome_class.clone()).or_default() += 1;
            *arrival_phase_counts
                .entry((r.side, r.parity, r.last_scar_word_before_hit))
                .or_default() += 1;
        }
    }

    println!("\n1) All runs by (side, parity, reached_object, class):");
    for ((side, par, reached, cls), cnt) in &by_group {
        println!(
            "  side={:<3} parity={} reached_137={:<5} class={:<32} count={}",
            side, par, reached, cls, cnt
        );
    }

    println!("\n2) Arrival scar phase right before hitting 137-corner (among reached_object=true):");
    for ((side, par, last_w), cnt) in &arrival_phase_counts {
        println!(
            "  side={:<3} parity={} last_settled_scar_word_at_min_gap={} -> {} runs",
            side, par, last_w, cnt
        );
    }

    println!("\n3) Totals across ALL {} planted runs:", all_reports.len());
    for (cls, cnt) in &overall_all_classes {
        println!("  {:<34}: {}", cls, cnt);
    }

    let total_reached: usize = overall_reached_classes.values().sum();
    println!("\n4) Totals across the {} runs where confirmed persistent scar REALLY REACHED Object 1:", total_reached);
    for (cls, cnt) in &overall_reached_classes {
        println!("  {:<34}: {}", cls, cnt);
    }

    println!("\n5) Details of ALL non-highway runs (whether reached_object=true or false):");
    for r in all_reports.iter().filter(|r| r.outcome_class != "highway") {
        println!(
            "  NON-HW: side={} par={} writer#{} shift_v={:+} init_dist_v={} persisted_88_152_laps={} min_gap_v={} reached={} trace={:?} class=[{}] steps={} flips={:?}\n    cycle: {}",
            r.side,
            r.parity,
            r.writer_id,
            r.shift_v,
            r.init_dist_v,
            r.scar_persisted_laps,
            r.min_gap_v,
            r.reached_object,
            r.last_gap_and_len_trace,
            r.outcome_class,
            r.steps_run,
            r.flips,
            r.settled_desc
        );
    }

    println!("\n6) Details of runs where reached_object == false (to understand why):");
    for r in all_reports.iter().filter(|r| !r.reached_object).take(25) {
        println!(
            "  NOT-REACHED: side={} par={} writer#{} shift_v={:+} init_dist_v={} persisted_laps={} min_gap={} trace={:?} -> {}",
            r.side, r.parity, r.writer_id, r.shift_v, r.init_dist_v, r.scar_persisted_laps, r.min_gap_v, r.last_gap_and_len_trace, r.outcome_class
        );
    }
}
