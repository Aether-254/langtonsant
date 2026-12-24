use std::fs;

const GRID_S: usize = 4096;
const ORIGIN_X: isize = 2048;
const ORIGIN_Y: isize = 2048;
// Directions: 0 = up (0, +1), 1 = right (+1, 0), 2 = down (0, -1), 3 = left (-1, 0)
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
        let gx = (ORIGIN_X + x) as usize;
        let gy = (ORIGIN_Y + y) as usize;
        assert!(gx < GRID_S && gy < GRID_S, "Out of bounds: ({}, {})", x, y);
        gy * GRID_S + gx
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
                // 0 = 'R' (white), 1 = 'L' (black)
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

#[derive(Debug, Clone)]
struct WallSeg {
    start_idx: usize, // index in recorded w
    v_count: usize,
    word_after: Vec<u8>,
    wall_start_pos: (i16, i16),
    wall_dir: (i16, i16),
    word_start_pos: (i16, i16),
    word_end_pos: (i16, i16),
}

fn parse_segments(w: &[u8], pos: &[(i16, i16)], v: &[u8]) -> Vec<WallSeg> {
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

    let mut segs = Vec::new();
    for k in 0..runs.len().saturating_sub(1) {
        let (s, vc) = runs[k];
        let (s_next, _) = runs[k + 1];
        let ws = s + 32 * vc;
        let p0 = pos[s];
        let p1 = pos[s + 32];
        let dir = ((p1.0 - p0.0) / 4, (p1.1 - p0.1) / 4);
        segs.push(WallSeg {
            start_idx: s,
            v_count: vc,
            word_after: w[ws..s_next].to_vec(),
            wall_start_pos: p0,
            wall_dir: dir,
            word_start_pos: pos[ws],
            word_end_pos: pos[s_next],
        });
    }
    segs
}

fn word_str(w: &[u8]) -> String {
    w.iter().map(|&b| if b == 1 { 'L' } else { 'R' }).collect()
}

fn inspect_object1(davi_dir: &str) {
    println!("================ OBJECT 1 (T_2888 -> 137-step concave corner) ================");
    let path = format!("{}/T_2888.txt", davi_dir);

    // First check baseline T_2888 briefly
    {
        let mut s0 = Sim::from_file(&path);
        s0.step_n(200_000, None);
        let mut w = Vec::with_capacity(600_000);
        let mut pos = Vec::with_capacity(600_000);
        s0.step_n(600_000, Some((&mut w, &mut pos)));
        let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();
        let segs = parse_segments(&w, &pos, &v);
        println!("Baseline T_2888 after 200k: first 16 segments (V_count, word_len, dir):");
        for (idx, sg) in segs.iter().take(16).enumerate() {
            println!(
                "  seg {:2}: V={:3} word_len={:3} dir=({:2},{:2}) word_start={:?}",
                idx, sg.v_count, sg.word_after.len(), sg.wall_dir.0, sg.wall_dir.1, sg.word_start_pos
            );
        }
    }

    // Now Object 1 construction
    let mut sim = Sim::from_file(&path);
    sim.step_n(200_000, None);
    sim.flip(&[(255, -237), (257, -237), (258, -234)]);
    sim.step_n(285_826, None);
    sim.flip(&[(297, -240), (297, -236), (298, -236)]);
    println!("After second flip: total steps = {}, ant at ({}, {}) dir={}", sim.steps, sim.x, sim.y, sim.dir);

    // Record 5,000,000 further steps!
    let run_steps = 5_000_000;
    let mut w = Vec::with_capacity(run_steps);
    let mut pos = Vec::with_capacity(run_steps);
    sim.step_n(run_steps, Some((&mut w, &mut pos)));
    let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();
    let segs = parse_segments(&w, &pos, &v);
    println!("Total segments parsed over {} steps: {}", run_steps, segs.len());

    // Check highway tail
    let hw = w[run_steps - 3120..run_steps - 104] == w[run_steps - 3016..];
    println!("Highway tail check: {}", hw);

    // Find period p at the end
    let n = segs.len();
    let mut period = 0;
    for p in 1..=30 {
        if (n - 4 * p..n - 2 * p).all(|i| {
            segs[i].word_after == segs[i + p].word_after && segs[i].wall_dir == segs[i + p].wall_dir
        }) {
            period = p;
            break;
        }
    }
    println!("Detected segment period p = {}", period);

    // Find earliest index from which period p holds strictly for word_after!
    let mut settle_seg = 0;
    for i in (0..n - period).rev() {
        if segs[i].word_after != segs[i + period].word_after {
            settle_seg = i + 1;
            break;
        }
    }
    let settle_step_rel = segs[settle_seg].start_idx;
    println!(
        "Settled into strict periodic word cycle at seg {} (rel step {}, abs step {}), verified for {} further steps ({} full laps)!",
        settle_seg,
        settle_step_rel,
        485_826 + settle_step_rel,
        run_steps - settle_step_rel,
        (n - settle_seg) / period
    );

    println!("\nFirst 20 segments right after second flip:");
    for i in 0..20.min(n) {
        println!(
            "  seg {:3} (rel_step {:7}): V={:3} len={:4} dir=({:2},{:2}) w_start={:?} -> w_end={:?}",
            i, segs[i].start_idx, segs[i].v_count, segs[i].word_after.len(),
            segs[i].wall_dir.0, segs[i].wall_dir.1, segs[i].word_start_pos, segs[i].word_end_pos
        );
    }

    println!("\nDetailed structure of 3 consecutive laps after settling (starting at seg {}):", settle_seg + period);
    let base = settle_seg + period;
    for lap in 0..3 {
        println!("  --- Lap +{} ---", lap);
        for k in 0..period {
            let idx = base + lap * period + k;
            let sg = &segs[idx];
            let sg_prev = &segs[idx - period];
            let next_dir = segs[idx + 1].wall_dir;
            let cross = sg.wall_dir.0 * next_dir.1 - sg.wall_dir.1 * next_dir.0;
            // Note: ant turns clockwise or counterclockwise around spiral; cross<0 is right turn, cross>0 is left turn
            let dv = sg.v_count as isize - sg_prev.v_count as isize;
            let dpos = (
                sg.word_start_pos.0 - sg_prev.word_start_pos.0,
                sg.word_start_pos.1 - sg_prev.word_start_pos.1,
            );
            println!(
                "    k={}: V={:3} (dV={:+2}) word_len={:3} dir=({:2},{:2})->({:2},{:2}) cross={:+2} w_start={:?} (shift={:?})",
                k, sg.v_count, dv, sg.word_after.len(),
                sg.wall_dir.0, sg.wall_dir.1, next_dir.0, next_dir.1, cross,
                sg.word_start_pos, dpos
            );
        }
    }

    println!("\nLast 2 laps near +5,000,000 steps:");
    let end_base = n - 2 * period;
    for lap in 0..2 {
        println!("  --- End Lap {} ---", lap);
        for k in 0..period {
            let idx = end_base + lap * period + k;
            let sg = &segs[idx];
            let sg_prev = &segs[idx - period];
            let dv = sg.v_count as isize - sg_prev.v_count as isize;
            let dpos = (
                sg.word_start_pos.0 - sg_prev.word_start_pos.0,
                sg.word_start_pos.1 - sg_prev.word_start_pos.1,
            );
            println!(
                "    k={}: rel_step={:7} V={:3} (dV={:+2}) word_len={:3} dir=({:2},{:2}) w_start={:?} (shift={:?})",
                k, sg.start_idx, sg.v_count, dv, sg.word_after.len(),
                sg.wall_dir.0, sg.wall_dir.1, sg.word_start_pos, dpos
            );
        }
    }

    for k in 0..period {
        let sg = &segs[end_base + k];
        if sg.word_after.len() == 137 {
            println!("\n137-step corner word: {}", word_str(&sg.word_after));
        }
    }
}

fn inspect_object2(davi_dir: &str) {
    println!("\n================ OBJECT 2 (L_594 -> 476/556 moving step) ================");
    let path = format!("{}/L_594.txt", davi_dir);

    // Baseline L_594
    {
        let mut s0 = Sim::from_file(&path);
        s0.step_n(200_000, None);
        let mut w = Vec::with_capacity(600_000);
        let mut pos = Vec::with_capacity(600_000);
        s0.step_n(600_000, Some((&mut w, &mut pos)));
        let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();
        let segs = parse_segments(&w, &pos, &v);
        println!("Baseline L_594 after 200k: first 16 segments:");
        for (idx, sg) in segs.iter().take(16).enumerate() {
            println!(
                "  seg {:2}: V={:3} word_len={:3} dir=({:2},{:2}) word_start={:?}",
                idx, sg.v_count, sg.word_after.len(), sg.wall_dir.0, sg.wall_dir.1, sg.word_start_pos
            );
        }
    }

    // Object 2 construction
    let mut sim = Sim::from_file(&path);
    sim.step_n(200_000, None);
    sim.flip(&[(-40, 40), (-41, 41), (-30, 42)]);
    println!("After flip at 200k: ant at ({}, {}) dir={}", sim.x, sim.y, sim.dir);

    // Record 5,000,000 further steps!
    let run_steps = 5_000_000;
    let mut w = Vec::with_capacity(run_steps);
    let mut pos = Vec::with_capacity(run_steps);
    sim.step_n(run_steps, Some((&mut w, &mut pos)));
    let v: Vec<u8> = V_STR.bytes().map(|c| (c == b'L') as u8).collect();
    let segs = parse_segments(&w, &pos, &v);
    println!("Total segments parsed over {} steps: {}", run_steps, segs.len());

    let hw = w[run_steps - 3120..run_steps - 104] == w[run_steps - 3016..];
    println!("Highway tail check: {}", hw);

    let n = segs.len();
    let mut period = 0;
    for p in 1..=30 {
        if (n - 4 * p..n - 2 * p).all(|i| {
            segs[i].word_after == segs[i + p].word_after && segs[i].wall_dir == segs[i + p].wall_dir
        }) {
            period = p;
            break;
        }
    }
    println!("Detected segment period p = {} (note: 2-lap cycle if alternating 476/556!)", period);

    let mut settle_seg = 0;
    for i in (0..n - period).rev() {
        if segs[i].word_after != segs[i + period].word_after {
            settle_seg = i + 1;
            break;
        }
    }
    let settle_step_rel = segs[settle_seg].start_idx;
    println!(
        "Settled into strict periodic word cycle at seg {} (rel step {}, abs step {}), verified for {} further steps ({} full cycles of p={})!",
        settle_seg,
        settle_step_rel,
        200_000 + settle_step_rel,
        run_steps - settle_step_rel,
        (n - settle_seg) / period,
        period
    );

    println!("\nFirst 24 segments right after flip at 200k:");
    for i in 0..24.min(n) {
        println!(
            "  seg {:3} (rel_step {:7}): V={:3} len={:4} dir=({:2},{:2}) w_start={:?} -> w_end={:?}",
            i, segs[i].start_idx, segs[i].v_count, segs[i].word_after.len(),
            segs[i].wall_dir.0, segs[i].wall_dir.1, segs[i].word_start_pos, segs[i].word_end_pos
        );
    }

    println!("\nDetailed structure of 2 full cycles (p={}) after settling:", period);
    let base = settle_seg + period;
    for cyc in 0..2 {
        println!("  --- Cycle +{} ---", cyc);
        for k in 0..period {
            let idx = base + cyc * period + k;
            let sg = &segs[idx];
            // Also compare with 1 lap ago (period/2 if alternating!)
            let lap_len = period / 2;
            let sg_prev_lap = &segs[idx - lap_len];
            let sg_prev_cyc = &segs[idx - period];
            let next_dir = segs[idx + 1].wall_dir;
            let cross = sg.wall_dir.0 * next_dir.1 - sg.wall_dir.1 * next_dir.0;
            let dv_cyc = sg.v_count as isize - sg_prev_cyc.v_count as isize;
            let dpos_lap = (
                sg.word_start_pos.0 - sg_prev_lap.word_start_pos.0,
                sg.word_start_pos.1 - sg_prev_lap.word_start_pos.1,
            );
            let along_lap = dpos_lap.0 * sg.wall_dir.0 + dpos_lap.1 * sg.wall_dir.1;
            println!(
                "    k={:2}: V={:3} (dV/2laps={:+2}) word_len={:3} dir=({:2},{:2})->({:2},{:2}) cross={:+2} w_start={:?} (1-lap shift={:?}, along_dir={:+2})",
                k, sg.v_count, dv_cyc, sg.word_after.len(),
                sg.wall_dir.0, sg.wall_dir.1, next_dir.0, next_dir.1, cross,
                sg.word_start_pos, dpos_lap, along_lap
            );
        }
    }

    println!("\nLast cycle near +5,000,000 steps:");
    let end_base = n - period;
    let lap_len = period / 2;
    for k in 0..period {
        let idx = end_base + k;
        let sg = &segs[idx];
        let sg_prev_lap = &segs[idx - lap_len];
        let sg_prev_cyc = &segs[idx - period];
        let dv_cyc = sg.v_count as isize - sg_prev_cyc.v_count as isize;
        let dpos_lap = (
            sg.word_start_pos.0 - sg_prev_lap.word_start_pos.0,
            sg.word_start_pos.1 - sg_prev_lap.word_start_pos.1,
        );
        let along_lap = dpos_lap.0 * sg.wall_dir.0 + dpos_lap.1 * sg.wall_dir.1;
        println!(
            "    k={:2}: rel_step={:7} V={:3} (dV/2laps={:+2}) word_len={:3} dir=({:2},{:2}) w_start={:?} (1-lap shift={:?}, along_dir={:+2})",
            k, sg.start_idx, sg.v_count, dv_cyc, sg.word_after.len(),
            sg.wall_dir.0, sg.wall_dir.1, sg.word_start_pos, dpos_lap, along_lap
        );
    }

    for k in 0..period {
        let sg = &segs[end_base + k];
        if sg.word_after.len() == 476 || sg.word_after.len() == 556 {
            println!("\nJoint len {}: {}", sg.word_after.len(), word_str(&sg.word_after));
        }
    }
}

fn main() {
    let davi = "../davi";
    inspect_object1(davi);
    inspect_object2(davi);
}
