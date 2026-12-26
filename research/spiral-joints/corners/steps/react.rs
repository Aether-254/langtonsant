// Reaction table of defects with concave corners on V walls (local model).
// Single-threaded, low RAM (~15 MB), fast O(touched) grid reset.
// Usage: react MODE [ARGS...]
//   MODE: control | single_out | single_in | pairs | same_wall | replay ...
use std::{collections::BTreeMap, env, fs, time::Instant};

const VS: &str = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const S: i32 = 2600;
const O: i32 = S / 2;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];

const CORNERS_FILE: &str = "corners_parsed.txt";
const MULTI_LAP_DIR: &str = "../multi_lap";

fn parse_word(s: &str) -> Vec<u8> {
    s.bytes().map(|c| (c == b'L') as u8).collect()
}
fn fmt_word(w: &[u8]) -> String {
    w.iter().map(|&c| if c == 1 { 'L' } else { 'R' }).collect()
}
fn walk(w: &[u8], mut h: usize) -> (i32, i32, usize) {
    let (mut x, mut y) = (0i32, 0i32);
    for &c in w {
        h = (h + if c == 1 { 3 } else { 1 }) & 3;
        x += DX[h];
        y += DY[h];
    }
    (x, y, h)
}
#[inline]
fn at(x: i32, y: i32) -> usize {
    ((y + O) * S + (x + O)) as usize
}

#[derive(Clone)]
struct Defect {
    name: &'static str,
    w: [Vec<u8>; 2],
    off: [i32; 2],
    vx: i32, // shift in incoming-wall x per lap (-2 for m, 0 for j/jj, +2 for steps)
    dx: [i32; 2],
    dy: [i32; 2],
}

impl Defect {
    fn new(name: &'static str, w0: &str, w1: &str, off: [i32; 2], vx: i32) -> Self {
        let a = parse_word(w0);
        let b = parse_word(w1);
        let d0 = walk(&a, 0);
        let d1 = walk(&b, 0);
        assert_eq!(d0.2, 0, "defect {} w0 heading", name);
        assert_eq!(d1.2, 0, "defect {} w1 heading", name);
        assert_eq!(d0.1, d1.1, "defect {} dy mismatch", name);
        Defect {
            name,
            w: [a, b],
            off,
            vx,
            dx: [d0.0, d1.0],
            dy: [d0.1, d1.1],
        }
    }
}

#[derive(Clone)]
struct Corner {
    name: String,
    period: usize,
    off: Vec<i32>,
    w: Vec<Vec<u8>>,
    dx: Vec<i32>,
    dy: Vec<i32>,
}

fn load_corners() -> Vec<Corner> {
    let txt = fs::read_to_string(CORNERS_FILE).expect("read corners_parsed.txt");
    let mut out = Vec::new();
    for line in txt.lines() {
        let q: Vec<&str> = line.split_whitespace().collect();
        if q.len() < 4 {
            continue;
        }
        let name = q[0].to_string();
        let period: usize = q[1].parse().unwrap();
        let off: Vec<i32> = q[2].split(',').map(|s| s.parse().unwrap()).collect();
        let w: Vec<Vec<u8>> = q[3..3 + period].iter().map(|s| parse_word(s)).collect();
        let mut dx = Vec::with_capacity(period);
        let mut dy = Vec::with_capacity(period);
        for ww in &w {
            let (x, y, h) = walk(ww, 0);
            assert_eq!(h, 1, "corner {} heading", name);
            dx.push(x);
            dy.push(y);
        }
        for i in 1..period {
            assert_eq!(off[i] + dx[i], off[0] + dx[0], "corner {} ex", name);
            assert_eq!((dy[i] - dy[0]).rem_euclid(4), 0, "corner {} dy mod 4", name);
        }
        out.push(Corner { name, period, off, w, dx, dy });
    }
    out
}

fn load_defects() -> Vec<Defect> {
    let rd = |f: &str| -> (String, String) {
        let s = fs::read_to_string(format!("{}/{}", MULTI_LAP_DIR, f)).unwrap();
        let v: Vec<&str> = s.split_whitespace().collect();
        (v[0].to_string(), v[1].to_string())
    };
    let j0 = "RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR";
    let j1 = "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR";
    let jj0 = format!("{}{}", j0, j0);
    let jj1 = format!("{}{}", j1, j1);
    let (m0, m1) = rd("mover_words.txt");
    let (s96_0, s96_1) = rd("step_words3.txt");
    let (s182_0, s182_1) = rd("step_words4.txt");
    let (s468_0, s468_1) = rd("step_words2.txt");
    let (s476_0, s476_1) = rd("step_words.txt");
    let u7_0 = "RRRLRLLLLRRRRLRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR";
    let u7_1 = "RRRLRLLLLRRRRLRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR";
    vec![
        Defect::new("j", j0, j1, [0, 2], 0),          // 0
        Defect::new("jj", &jj0, &jj1, [0, 2], 0),     // 1
        Defect::new("m", &m0, &m1, [0, 4], -2),       // 2
        Defect::new("s96", &s96_0, &s96_1, [0, 0], 2),// 3
        Defect::new("u7", u7_0, u7_1, [0, 0], 2),     // 4
        Defect::new("s182", &s182_0, &s182_1, [0, 0], 2), // 5
        Defect::new("s468", &s468_0, &s468_1, [0, 0], 2), // 6
        Defect::new("s476", &s476_0, &s476_1, [0, 0], 2), // 7
    ]
}

#[derive(Clone, Debug)]
struct Pc {
    h: u64,
    len: usize,
    net: i32, // (R - L) mod 4: 0 = straight defect, 1 = concave corner, 3 = convex
    x: i32,
    y: i32,
    ex: i32,
    ey: i32,
    at: usize,
}

struct Sim {
    g: Vec<u8>,
    now: Vec<u8>,
    touched_g: Vec<usize>,
    touched_now: Vec<usize>,
    w: Vec<u8>,
    p: Vec<(i16, i16)>,
    v: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    Alive,
    Highway,
    Limit,
    Edge,
    BadPaint,
    NoFit,
    StartCut,
}

struct RunResult {
    status: Status,
    lap: usize,
    pcs: Vec<Vec<Pc>>,
    last_words: Vec<Vec<u8>>, // full turn words of last 4 laps (only if requested)
}

#[derive(Clone, Copy)]
struct Placed {
    def_idx: usize,
    phase: usize,
    gap: i32, // V periods from previous/next object on lap 0
}

impl Sim {
    fn new() -> Self {
        let n = (S * S) as usize;
        Sim {
            g: vec![0; n],
            now: vec![2; n],
            touched_g: Vec::with_capacity(65536),
            touched_now: Vec::with_capacity(65536),
            w: Vec::with_capacity(65536),
            p: Vec::with_capacity(65536),
            v: parse_word(VS),
        }
    }

    fn reset(&mut self) {
        for &i in &self.touched_g {
            self.g[i] = 0;
        }
        self.touched_g.clear();
        for &i in &self.touched_now {
            self.now[i] = 2;
        }
        self.touched_now.clear();
    }

    fn pieces(&self) -> Vec<Pc> {
        let w = &self.w;
        let v = &self.v[..];
        let is_v = |i: usize| i + 32 <= w.len() && &w[i..i + 32] == v;
        let mut r = Vec::new();
        let (mut i, mut last) = (0usize, 0usize);
        while i + 96 <= w.len() {
            if is_v(i) && is_v(i + 32) && is_v(i + 64) {
                if i > last {
                    let q = &w[last..i];
                    let mut h = 0xcbf29ce484222325u64;
                    let mut net = 0i32;
                    for &z in q {
                        h = (h ^ (z as u64 + 1)).wrapping_mul(0x100000001b3);
                        net += if z == 1 { -1 } else { 1 };
                    }
                    let a = self.p[last];
                    let e = self.p[i];
                    r.push(Pc {
                        h,
                        len: q.len(),
                        net: net.rem_euclid(4),
                        x: a.0 as i32,
                        y: a.1 as i32,
                        ex: e.0 as i32,
                        ey: e.1 as i32,
                        at: last,
                    });
                }
                while is_v(i) {
                    i += 32;
                }
                last = i;
            } else {
                i += 1;
            }
        }
        r
    }

    // Run a layout: in_defs (ordered upstream -> closest to corner), corner, out_defs (closest to corner -> downstream)
    // Extra buried black squares (optional, for repo control).
    fn run_corner(
        &mut self,
        defects: &[Defect],
        in_defs: &[Placed],
        corner: &Corner,
        ph_c: usize,
        out_defs: &[Placed],
        buried: &[(i32, i32)],
        kp: usize,
        laps: usize,
        keep_words: bool,
    ) -> RunResult {
        self.reset();

        // Compute total incoming dy
        let mut dy_in = 0i32;
        for d in in_defs {
            dy_in += defects[d.def_idx].dy[0];
        }

        // Compute c_in for each incoming defect (building backward from corner on lap 0)
        let kc0 = ph_c % corner.period;
        let mut c_in = vec![0i32; in_defs.len()];
        let mut x_next_start = corner.off[kc0];
        for idx in (0..in_defs.len()).rev() {
            let p = in_defs[idx];
            let d = &defects[p.def_idx];
            let t0 = p.phase % 2;
            // end of this defect on lap 0 is x_next_start + 4 * p.gap
            let start0 = x_next_start + 4 * p.gap - d.dx[t0];
            c_in[idx] = start0 - d.off[t0];
            x_next_start = start0;
        }

        // Compute cy_out for each outgoing defect (building forward from corner on lap 0)
        let mut cy_out = vec![0i32; out_defs.len()];
        let mut y_prev_end = dy_in + corner.dy[kc0];
        for idx in 0..out_defs.len() {
            let p = out_defs[idx];
            let d = &defects[p.def_idx];
            let t0 = p.phase % 2;
            // start of this defect on lap 0 is y_prev_end + 4 * p.gap
            let start0 = y_prev_end + 4 * p.gap;
            cy_out[idx] = start0 + d.off[t0];
            // on outgoing wall, dy_out = -dx_in
            y_prev_end = start0 - d.dx[t0];
        }

        // Choose xs0 aligned with x_next_start (start of first piece on lap 0)
        let xs_target = (8 * laps as i32 + 120).max(x_next_start + 120);
        let xs0 = x_next_start + 4 * ((xs_target - x_next_start).div_euclid(4) + 1);
        let ys_stop0 = (8 * laps as i32 + 160).max(y_prev_end + 140);
        let ys_paint0 = ys_stop0 + 120;

        if xs0 > O - 40 || ys_paint0 > O - 40 {
            return RunResult { status: Status::NoFit, lap: 0, pcs: vec![], last_words: vec![] };
        }

        // Paint kp laps
        let mut w_lap: Vec<u8> = Vec::with_capacity(8192);
        for m in 0..kp {
            let mi = m as i32;
            let xs = xs0 - 6 * mi;
            let mut x = xs;
            let mut y = 2 * mi;
            w_lap.clear();

            for (idx, p) in in_defs.iter().enumerate() {
                let d = &defects[p.def_idx];
                let t = (m + p.phase) % 2;
                let a = c_in[idx] + d.vx * mi + d.off[t];
                if (x - a).rem_euclid(4) != 0 || x < a {
                    return RunResult { status: Status::NoFit, lap: m, pcs: vec![], last_words: vec![] };
                }
                for _ in 0..(x - a) / 4 {
                    w_lap.extend_from_slice(&self.v);
                }
                w_lap.extend_from_slice(&d.w[t]);
                x = a + d.dx[t];
                y += d.dy[t];
            }

            let kc = (m + ph_c) % corner.period;
            let ac = 2 * mi + corner.off[kc];
            if (x - ac).rem_euclid(4) != 0 || x < ac {
                return RunResult { status: Status::NoFit, lap: m, pcs: vec![], last_words: vec![] };
            }
            for _ in 0..(x - ac) / 4 {
                w_lap.extend_from_slice(&self.v);
            }
            w_lap.extend_from_slice(&corner.w[kc]);
            // After corner, heading is 1 (+x), ant moves +y
            let mut cur_y = y + corner.dy[kc];

            for (idx, p) in out_defs.iter().enumerate() {
                let d = &defects[p.def_idx];
                let t = (m + p.phase) % 2;
                let b = cy_out[idx] - d.vx * mi - d.off[t];
                if (b - cur_y).rem_euclid(4) != 0 || b < cur_y {
                    return RunResult { status: Status::NoFit, lap: m, pcs: vec![], last_words: vec![] };
                }
                for _ in 0..(b - cur_y) / 4 {
                    w_lap.extend_from_slice(&self.v);
                }
                w_lap.extend_from_slice(&d.w[t]);
                cur_y = b - d.dx[t];
            }

            let need_y = ys_paint0 - 6 * mi;
            let n_tail = if need_y > cur_y { (need_y - cur_y) / 4 + 4 } else { 4 };
            for _ in 0..n_tail {
                w_lap.extend_from_slice(&self.v);
            }

            // Walk and paint
            let (mut px, mut py, mut h) = (xs, 2 * mi, 0usize);
            for &z in &w_lap {
                if px.abs() >= O - 10 || py.abs() >= O - 10 {
                    return RunResult { status: Status::NoFit, lap: m, pcs: vec![], last_words: vec![] };
                }
                let i = at(px, py);
                if self.now[i] == 2 {
                    self.g[i] = z;
                    self.touched_g.push(i);
                    self.touched_now.push(i);
                } else if self.now[i] != z {
                    return RunResult { status: Status::BadPaint, lap: m, pcs: vec![], last_words: vec![] };
                }
                self.now[i] = z ^ 1;
                h = (h + if z == 1 { 3 } else { 1 }) & 3;
                px += DX[h];
                py += DY[h];
            }
        }

        // Apply optional buried squares (for control)
        for &(bx, by) in buried {
            let i = at(bx, by);
            if self.g[i] == 0 {
                self.touched_g.push(i);
            }
            self.g[i] ^= 1;
        }

        // Simulate `laps` laps
        let mut all_pcs = Vec::with_capacity(laps);
        let mut last_words = Vec::new();
        for m in 0..laps {
            let mi = m as i32;
            let (mut x, mut y, mut h) = (xs0 - 6 * mi, 2 * mi, 0usize);
            let stop_y = ys_stop0 - 6 * mi;
            self.w.clear();
            self.p.clear();
            let mut n = 0usize;
            let mut done = false;

            while !done {
                let i = at(x, y);
                let c = if n < 96 { self.v[n & 31] } else { self.g[i] };
                if self.now[i] == 2 {
                    self.touched_g.push(i);
                    self.touched_now.push(i);
                    self.now[i] = 3; // mark as touched_g recorded
                }
                self.g[i] = c ^ 1;
                self.w.push(c);
                self.p.push((x as i16, y as i16));
                h = (h + if c == 1 { 3 } else { 1 }) & 3;
                x += DX[h];
                y += DY[h];
                n += 1;

                if x.abs() >= O - 8 || y.abs() >= O - 8 {
                    let st = if n > 1500 && self.w[n - 1144..n - 104] == self.w[n - 1040..] {
                        Status::Highway
                    } else {
                        Status::Edge
                    };
                    return RunResult { status: st, lap: m, pcs: all_pcs, last_words };
                }

                if y >= stop_y && n >= 96 {
                    // Check last 64 turns match a clean V*2 shift (same as repair.rs)
                    let tail = &self.w[n - 64..n];
                    if (0..32).any(|s| (0..64).all(|q| tail[q] == self.v[(q + s) & 31])) {
                        done = true;
                    }
                }
                if n & 511 == 0 {
                    if n > 1500 && self.w[n - 1144..n - 104] == self.w[n - 1040..] {
                        return RunResult { status: Status::Highway, lap: m, pcs: all_pcs, last_words };
                    }
                    if n > 80000 {
                        return RunResult { status: Status::Limit, lap: m, pcs: all_pcs, last_words };
                    }
                }
            }

            let pcs = self.pieces();
            // Verify clean V*3 start (first 96 turns forced, so pcs should not start at 0)
            if self.w.len() < 96 || &self.w[0..32] != &self.v[..] {
                return RunResult { status: Status::StartCut, lap: m, pcs: all_pcs, last_words };
            }
            if keep_words && m + 4 >= laps {
                last_words.push(self.w.clone());
            }
            all_pcs.push(pcs);
        }

        RunResult { status: Status::Alive, lap: laps, pcs: all_pcs, last_words }
    }

    // Standalone straight-wall defect control (h0=0 incoming or h0=1 outgoing)
    fn test_defect_alone(&mut self, d: &Defect, h0: usize, kp: usize, laps: usize) -> bool {
        self.reset();
        let to_xy = |u: i32, v: i32| if h0 == 0 { (u, v) } else { (v, -u) };
        let u0 = 600i32;
        for m in 0..kp {
            let mi = m as i32;
            let t = m % 2;
            let us = u0 - 6 * mi;
            let vs = 2 * mi;
            let a = d.vx * mi + d.off[t];
            if (us - a).rem_euclid(4) != 0 || us < a {
                return false;
            }
            let mut w = Vec::new();
            for _ in 0..(us - a) / 4 {
                w.extend_from_slice(&self.v);
            }
            w.extend_from_slice(&d.w[t]);
            let u_after = a + d.dx[t];
            let n_tail = (u_after - (-600 + 6 * mi)) / 4 + 4;
            for _ in 0..n_tail {
                w.extend_from_slice(&self.v);
            }
            let (mut x, mut y) = to_xy(us, vs);
            let mut h = h0;
            for &z in &w {
                let i = at(x, y);
                if self.now[i] == 2 {
                    self.g[i] = z;
                    self.touched_g.push(i);
                    self.touched_now.push(i);
                } else if self.now[i] != z {
                    return false;
                }
                self.now[i] = z ^ 1;
                h = (h + if z == 1 { 3 } else { 1 }) & 3;
                x += DX[h];
                y += DY[h];
            }
        }
        let mut lens = Vec::new();
        for m in 0..laps {
            let mi = m as i32;
            let us = u0 - 6 * mi;
            let vs = 2 * mi;
            let (mut x, mut y) = to_xy(us, vs);
            let mut h = h0;
            self.w.clear();
            self.p.clear();
            let stop_u = -480 + 6 * mi;
            let mut n = 0usize;
            loop {
                let cur_u = if h0 == 0 { x } else { -y };
                if cur_u < stop_u && n >= 96 {
                    let tail = &self.w[n - 64..n];
                    if (0..32).any(|s| (0..64).all(|q| tail[q] == self.v[(q + s) & 31])) {
                        break;
                    }
                }
                let i = at(x, y);
                let c = if n < 96 { self.v[n & 31] } else { self.g[i] };
                if self.now[i] == 2 {
                    self.touched_g.push(i);
                    self.touched_now.push(i);
                    self.now[i] = 3;
                }
                self.g[i] = c ^ 1;
                self.w.push(c);
                self.p.push((x as i16, y as i16));
                h = (h + if c == 1 { 3 } else { 1 }) & 3;
                x += DX[h];
                y += DY[h];
                n += 1;
                if n > 60000 || x.abs() >= O - 8 || y.abs() >= O - 8 {
                    return false;
                }
            }
            let pcs = self.pieces();
            if pcs.len() != 1 || pcs[0].len != d.w[m % 2].len() {
                return false;
            }
            lens.push(pcs[0].len);
        }
        lens.len() == laps
    }
}

fn describe_survivor(
    tag: &str,
    c: &Corner,
    ph_c: usize,
    in_defs: &[Placed],
    out_defs: &[Placed],
    defects: &[Defect],
    sim: &mut Sim,
) {
    // Re-run for 95 laps with keep_words=true!
    let r = sim.run_corner(defects, in_defs, c, ph_c, out_defs, &[], 14, 95, true);
    let in_s: Vec<String> = in_defs.iter().map(|p| format!("{}p{}g{}", defects[p.def_idx].name, p.phase, p.gap)).collect();
    let out_s: Vec<String> = out_defs.iter().map(|p| format!("{}p{}g{}", defects[p.def_idx].name, p.phase, p.gap)).collect();
    let last4: Vec<Vec<(usize, i32, i32, i32)>> = r.pcs.iter().rev().take(4).rev().map(|v| {
        v.iter().map(|p| (p.len, p.net, p.x, p.y)).collect()
    }).collect();
    println!(
        "SURVIVOR {} | {} ph_c={} in=[{}] out=[{}] | long95={:?} lap={} | last4={:?}",
        tag, c.name, ph_c, in_s.join(","), out_s.join(","), r.status, r.lap, last4
    );
    if r.status == Status::Alive {
        for (k, lw) in r.last_words.iter().enumerate() {
            let m = 95 - r.last_words.len() + k;
            let pcs = &r.pcs[m];
            let mut pstr = Vec::new();
            for p in pcs {
                let word = fmt_word(&lw[p.at..p.at + p.len]);
                pstr.push(format!("len={} net={} ({},{})->({},{}) {}", p.len, p.net, p.x, p.y, p.ex, p.ey, word));
            }
            println!("  lap {}: {}", m, pstr.join(" | "));
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("control");
    let corners = load_corners();
    let defects = load_defects();
    let mut sim = Sim::new();
    let t0 = Instant::now();

    if mode == "control" {
        println!("=== CONTROL 1: All {} defects alone (45 laps, incoming & outgoing) ===", defects.len());
        for d in &defects {
            let ok_in = sim.test_defect_alone(d, 0, 14, 45);
            let ok_out = sim.test_defect_alone(d, 1, 14, 45);
            println!("  {:5}: in={} out={}", d.name, ok_in, ok_out);
        }

        println!("=== CONTROL 2: All {} concave corners alone (45 laps) across kp=12,14,16,18 ===", corners.len());
        for &kp in &[12usize, 14, 16, 18] {
            let mut ok = 0usize;
            let mut fails = Vec::new();
            for c in &corners {
                let r = sim.run_corner(&defects, &[], c, 0, &[], &[], kp, 45, false);
                let good = r.status == Status::Alive && (0..45).all(|m| {
                    // check total piece length or exact match against lap m % period (after lap 0)
                    r.pcs[m].len() == r.pcs[m % c.period].len()
                        && r.pcs[m].iter().zip(&r.pcs[m % c.period]).all(|(a, b)| a.h == b.h && a.len == b.len)
                });
                if good {
                    ok += 1;
                } else {
                    fails.push((c.name.clone(), r.status, r.lap));
                }
            }
            println!("  kp={}: {}/{} OK (fails: {:?})", kp, ok, corners.len(), &fails[..fails.len().min(5)]);
        }

        println!("=== CONTROL 3: Known repo reactions ===");
        // 3a: two111_151 phase 0 + outgoing j (G=5) + buried (27, 30) -> 167/247 (from buried/README.md)
        if let Some(c) = corners.iter().find(|c| c.name == "two111_151") {
            let out_j = [Placed { def_idx: 0, phase: 0, gap: 5 }];
            let r_with = sim.run_corner(&defects, &[], c, 0, &out_j, &[(27, 30)], 9, 80, false);
            let r_without = sim.run_corner(&defects, &[], c, 0, &out_j, &[], 9, 80, false);
            let r_sq_only = sim.run_corner(&defects, &[], c, 0, &[], &[(27, 30)], 9, 80, false);
            let last_lens: Vec<Vec<usize>> = r_with.pcs.iter().rev().take(4).rev().map(|v| v.iter().map(|p| p.len).collect()).collect();
            println!("  buried two111_151+out_j+(27,30): status={:?} lap={} last4_lens={:?}", r_with.status, r_with.lap, last_lens);
            println!("  buried two111_151+out_j (no sq): status={:?} lap={}", r_without.status, r_without.lap);
            println!("  buried two111_151+(27,30) only : status={:?} lap={}", r_sq_only.status, r_sq_only.lap);
        }
        // 3b: VQjC4 + incoming j (G=5) + buried (20, 31) -> 209/289
        if let Some(c) = corners.iter().find(|c| c.name == "VQjC4") {
            let in_j = [Placed { def_idx: 0, phase: 0, gap: 5 }];
            let r_with = sim.run_corner(&defects, &in_j, c, 0, &[], &[(20, 31)], 9, 80, false);
            let r_without = sim.run_corner(&defects, &in_j, c, 0, &[], &[], 9, 80, false);
            let last_lens: Vec<Vec<usize>> = r_with.pcs.iter().rev().take(4).rev().map(|v| v.iter().map(|p| p.len).collect()).collect();
            println!("  buried VQjC4+in_j+(20,31)      : status={:?} lap={} last4_lens={:?}", r_with.status, r_with.lap, last_lens);
            println!("  buried VQjC4+in_j (no sq)      : status={:?} lap={}", r_without.status, r_without.lap);
        }
        // 3c: m + c27 (QjC0) and m + c49 (VQjC0) matching corners/multi_lap/results_collide.txt
        for cname in &["QjC0", "VQjC0"] {
            if let Some(c) = corners.iter().find(|c| c.name == *cname) {
                for pm in 0..2 {
                    for g in [16, 17] {
                        let r = sim.run_corner(&defects, &[Placed { def_idx: 2, phase: pm, gap: g }], c, 0, &[], &[], 12, 60, false);
                        let last_len: Vec<usize> = r.pcs.last().map(|v| v.iter().map(|p| p.len).collect()).unwrap_or_default();
                        println!("  collide m{} g={} + {:5}: {:?} lap {} last_pcs={:?}", pm, g, cname, r.status, r.lap, last_len);
                    }
                }
            }
        }
        println!("Control done in {:.2}s", t0.elapsed().as_secs_f64());
        return;
    }

    if mode == "single_out" {
        // Test all 362 concave corners against outgoing defects: s96 (3), u7 (4), s182 (5), s468 (6), s476 (7), j (0), jj (1)
        let def_ids: Vec<usize> = if args.len() > 2 {
            args[2..].iter().map(|s| s.parse().unwrap()).collect()
        } else {
            vec![3, 4, 5, 6, 7, 0, 1]
        };
        let kp = 14usize;
        let laps = 52usize;
        for &di in &def_ids {
            let d = &defects[di];
            let gaps: Vec<i32> = if d.vx == 2 { vec![18, 19] } else { vec![10] };
            let mut stats: BTreeMap<String, usize> = BTreeMap::new();
            let mut max_dead_lap = 0usize;
            let mut survivors = 0usize;
            let t1 = Instant::now();
            for c in &corners {
                for ph_c in 0..c.period {
                    for ph_d in 0..2 {
                        for &g in &gaps {
                            let out_d = [Placed { def_idx: di, phase: ph_d, gap: g }];
                            let r = sim.run_corner(&defects, &[], c, ph_c, &out_d, &[], kp, laps, false);
                            let key = format!("{:?}", r.status);
                            *stats.entry(key).or_default() += 1;
                            if r.status == Status::Alive {
                                survivors += 1;
                                describe_survivor("SINGLE_OUT", c, ph_c, &[], &out_d, &defects, &mut sim);
                            } else if r.status != Status::NoFit && r.status != Status::BadPaint {
                                if r.lap > max_dead_lap {
                                    max_dead_lap = r.lap;
                                }
                                if r.lap >= 36 || r.status == Status::Limit || r.status == Status::Edge || r.status == Status::StartCut {
                                    println!("  UNUSUAL out {} {} ph_c={} ph_d={} g={} -> {:?} lap {}", d.name, c.name, ph_c, ph_d, g, r.status, r.lap);
                                }
                            }
                        }
                    }
                }
            }
            println!(
                "SUMMARY single_out {:4}: survivors={} max_dead_lap={} stats={:?} ({:.2}s)",
                d.name, survivors, max_dead_lap, stats, t1.elapsed().as_secs_f64()
            );
        }
        return;
    }

    if mode == "single_in" {
        // Test all 362 concave corners against incoming defects: m (2), j (0), jj (1)
        let def_ids: Vec<usize> = if args.len() > 2 {
            args[2..].iter().map(|s| s.parse().unwrap()).collect()
        } else {
            vec![2, 0, 1]
        };
        let kp = 14usize;
        let laps = 52usize;
        for &di in &def_ids {
            let d = &defects[di];
            let gaps: Vec<i32> = if d.vx == -2 { vec![18, 19] } else { vec![10] };
            let mut stats: BTreeMap<String, usize> = BTreeMap::new();
            let mut max_dead_lap = 0usize;
            let mut survivors = 0usize;
            let t1 = Instant::now();
            for c in &corners {
                for ph_c in 0..c.period {
                    for ph_d in 0..2 {
                        for &g in &gaps {
                            let in_d = [Placed { def_idx: di, phase: ph_d, gap: g }];
                            let r = sim.run_corner(&defects, &in_d, c, ph_c, &[], &[], kp, laps, false);
                            let key = format!("{:?}", r.status);
                            *stats.entry(key).or_default() += 1;
                            if r.status == Status::Alive {
                                survivors += 1;
                                describe_survivor("SINGLE_IN", c, ph_c, &in_d, &[], &defects, &mut sim);
                            } else if r.status != Status::NoFit && r.status != Status::BadPaint {
                                if r.lap > max_dead_lap {
                                    max_dead_lap = r.lap;
                                }
                                if r.lap >= 36 || r.status == Status::Limit || r.status == Status::Edge || r.status == Status::StartCut {
                                    println!("  UNUSUAL in  {} {} ph_c={} ph_d={} g={} -> {:?} lap {}", d.name, c.name, ph_c, ph_d, g, r.status, r.lap);
                                }
                            }
                        }
                    }
                }
            }
            println!(
                "SUMMARY single_in  {:4}: survivors={} max_dead_lap={} stats={:?} ({:.2}s)",
                d.name, survivors, max_dead_lap, stats, t1.elapsed().as_secs_f64()
            );
        }
        return;
    }

    if mode == "pairs" {
        // Simultaneous arrival pairs (in_def, out_def) across all 362 corners.
        // Args: in_id out_id [delta_min delta_max] [kp] [laps]
        let in_id: usize = args[2].parse().unwrap();
        let out_id: usize = args[3].parse().unwrap();
        let d_min: i32 = args.get(4).map_or(-6, |s| s.parse().unwrap());
        let d_max: i32 = args.get(5).map_or(6, |s| s.parse().unwrap());
        let kp: usize = args.get(6).map_or(14, |s| s.parse().unwrap());
        let laps: usize = args.get(7).map_or(52, |s| s.parse().unwrap());

        let da = &defects[in_id];
        let db = &defects[out_id];
        let mut stats: BTreeMap<String, usize> = BTreeMap::new();
        let mut survivors = 0usize;
        let mut max_dead_lap = 0usize;
        let mut total = 0usize;

        // Choose base gaps so nominal arrival is around lap 22-24, leaving >=4 V at lap kp-1 even for d_min=-6
        // If speed=4 (vx=+-2): g=24 arrives ~lap 24; g in [24+d_min, 24+d_max] has min g = 18 -> at lap 13, gap=5 >= 4!
        // If speed=2 (vx=0): g=12 arrives ~lap 24; g in [12+d_min/2, 12+d_max/2]
        let t1 = Instant::now();
        for c in &corners {
            for ph_c in 0..c.period {
                for ph_a in 0..2 {
                    for ph_b in 0..2 {
                        let pairs_g: Vec<(i32, i32)> = match (da.vx, db.vx) {
                            (-2, 2) => (d_min..=d_max).map(|d| (26, 26 + d)).collect(),
                            (0, 2) => (d_min..=d_max).map(|d| (13, 26 + d)).collect(),
                            (-2, 0) => (d_min..=d_max).map(|d| (26 + d, 13)).collect(),
                            (0, 0) => {
                                let lo = d_min / 2;
                                let hi = d_max / 2;
                                (lo..=hi).map(|d| (13, 13 + d)).collect()
                            }
                            _ => unreachable!(),
                        };
                        for (ga, gb) in pairs_g {
                            total += 1;
                            let in_d = [Placed { def_idx: in_id, phase: ph_a, gap: ga }];
                            let out_d = [Placed { def_idx: out_id, phase: ph_b, gap: gb }];
                            let r = sim.run_corner(&defects, &in_d, c, ph_c, &out_d, &[], kp, laps, false);
                            *stats.entry(format!("{:?}", r.status)).or_default() += 1;
                            if r.status == Status::Alive {
                                survivors += 1;
                                describe_survivor("PAIR", c, ph_c, &in_d, &out_d, &defects, &mut sim);
                            } else if r.status != Status::NoFit && r.status != Status::BadPaint {
                                if r.lap > max_dead_lap {
                                    max_dead_lap = r.lap;
                                }
                                if r.lap >= 42 || r.status == Status::Limit || r.status == Status::Edge || r.status == Status::StartCut {
                                    println!(
                                        "  UNUSUAL pair ({},{}) {} ph_c={} pa={} pb={} g=({},{}) -> {:?} lap {}",
                                        da.name, db.name, c.name, ph_c, ph_a, ph_b, ga, gb, r.status, r.lap
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        println!(
            "SUMMARY pairs ({},{}) d={}..{}: total={} survivors={} max_dead_lap={} stats={:?} ({:.2}s)",
            da.name, db.name, d_min, d_max, total, survivors, max_dead_lap, stats, t1.elapsed().as_secs_f64()
        );
        return;
    }

    if mode == "same_wall" {
        // Two defects on the same wall approaching the corner:
        // side="in": (m, j) before C; side="out": (j, s96) or (j, u7) after C
        let side = args[2].as_str();
        let d1: usize = args[3].parse().unwrap();
        let d2: usize = args[4].parse().unwrap();
        let kp: usize = args.get(5).map_or(14, |s| s.parse().unwrap());
        let laps: usize = args.get(6).map_or(56, |s| s.parse().unwrap());
        let mut stats: BTreeMap<String, usize> = BTreeMap::new();
        let mut survivors = 0usize;
        let mut total = 0usize;
        let t1 = Instant::now();
        for c in &corners {
            for ph_c in 0..c.period {
                for p1 in 0..2 {
                    for p2 in 0..2 {
                        if side == "in" {
                            // d1 (m, speed +2) upstream of d2 (j, speed 0), then C (speed -2).
                            // d2 reaches C in ~2*g2 laps (g2=12 -> lap 24).
                            // d1 catches d2 at closing speed 2 (0.5 V/lap), so gap g1 between d1 and d2 closes in ~2*g1 laps!
                            // Simultaneous triple meeting when g1 ~ g2! Sweep g1 in 9..=16 (with g2=12)
                            for g1 in 9..=16 {
                                total += 1;
                                let in_d = [
                                    Placed { def_idx: d1, phase: p1, gap: g1 },
                                    Placed { def_idx: d2, phase: p2, gap: 12 },
                                ];
                                let r = sim.run_corner(&defects, &in_d, c, ph_c, &[], &[], kp, laps, false);
                                *stats.entry(format!("{:?}", r.status)).or_default() += 1;
                                if r.status == Status::Alive {
                                    survivors += 1;
                                    describe_survivor("SAME_IN", c, ph_c, &in_d, &[], &defects, &mut sim);
                                }
                            }
                        } else {
                            // C (speed +2), then d1 (j, speed 0), then d2 (step, speed -2).
                            // C catches d1 in ~2*g1 laps (g1=12 -> lap 24).
                            // d2 catches d1 in ~2*g2 laps! Sweep g2 in 9..=16 (with g1=12).
                            for g2 in 9..=16 {
                                total += 1;
                                let out_d = [
                                    Placed { def_idx: d1, phase: p1, gap: 12 },
                                    Placed { def_idx: d2, phase: p2, gap: g2 },
                                ];
                                let r = sim.run_corner(&defects, &[], c, ph_c, &out_d, &[], kp, laps, false);
                                *stats.entry(format!("{:?}", r.status)).or_default() += 1;
                                if r.status == Status::Alive {
                                    survivors += 1;
                                    describe_survivor("SAME_OUT", c, ph_c, &[], &out_d, &defects, &mut sim);
                                }
                            }
                        }
                    }
                }
            }
        }
        println!(
            "SUMMARY same_wall {} ({},{}): total={} survivors={} stats={:?} ({:.2}s)",
            side, defects[d1].name, defects[d2].name, total, survivors, stats, t1.elapsed().as_secs_f64()
        );
    }
}
