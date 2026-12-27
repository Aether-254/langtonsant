// Guided-repair concave/convex corner search with DIRECT TRAIL MEASUREMENT and white-trail mode!
// Supports ALL known white-wake walls (E4, E48, W36a/b/c = 36/36/56, V, W16, W24, L20a, L20b, W48b, W32a/b).
// Max 2 CPU threads!
// Usage: repair_white A B convex|concave seconds threads seed [most=14 out=0 box=14 laps=32 long=64 extra=1200 w=28 want_white=0]
include!("walls_white.rs");
use std::collections::HashSet;
use std::sync::{Arc, Mutex, atomic::{AtomicU64, Ordering::Relaxed}};
use std::time::Instant;

const N: i32 = 800;
const HN: i32 = 400;
#[inline]
fn at(x: i32, y: i32) -> usize { ((y + HN) * N + x + HN) as usize }

struct Rng(u64);
impl Rng {
    #[inline]
    fn u(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 16
    }
    #[inline]
    fn b(&mut self, k: usize) -> usize { (self.u() % k as u64) as usize }
}

struct Sim {
    wa: Wall,
    wb: Wall,
    convex: bool,
    w_dist: i32,
    tail: i32,
    cap: u32,
    out_lim: i32,
    box_d: i32,
    g: Vec<u8>,
    seen: Vec<u32>,
    ep: u32,
    log: Vec<(u32, u8)>,
    p1: i32,
    p2: i32,
}

struct RunRes {
    dead: bool,
    laps: i32,
    time: u64,
    last_flip_lap: i32,
    fresh: Vec<(i32, i32, u64, i32)>,
    lens: Vec<u32>,
    sigs: Vec<(u64, i32, i32)>,
    trail_score: i32, // black squares counted in deep settled region behind corner
    trail_per_m: Option<(usize, i32, i32)>, // (period_m, band0_blacks, band1_blacks)
}

impl Sim {
    fn new(wa: Wall, wb: Wall, convex: bool, w_dist: i32, tail: i32, extra: u32, out_lim: i32, box_d: i32) -> Sim {
        let max_a = wa.words.iter().map(|z| z.len()).max().unwrap() as f64 / wa.s as f64;
        let max_b = wb.words.iter().map(|z| z.len()).max().unwrap() as f64 / wb.s as f64;
        let cap = extra + ((w_dist as f64 + 16.0) * max_a + (w_dist as f64 + tail as f64 + 16.0) * max_b) as u32;
        let sz = (N * N) as usize;
        Sim {
            wa, wb, convex, w_dist, tail, cap, out_lim, box_d,
            g: vec![0; sz], seen: vec![0; sz], ep: 0,
            log: Vec::with_capacity(65536), p1: 0, p2: 0,
        }
    }

    fn init_phase(&mut self, p1: i32, p2: i32) {
        self.p1 = p1;
        self.p2 = p2;
        for y in -HN + 2..HN - 2 {
            for x in -HN + 2..HN - 2 {
                let o1 = y;
                let o2 = if self.convex { -x } else { x };
                let is_out = if self.convex { o1 > 0 || o2 > 0 } else { o1 > 0 && o2 > 0 };
                let c = if is_out {
                    0u8
                } else if !self.convex && o2 > 0 {
                    self.wa.ideal(0, p1, x, y) as u8
                } else if !self.convex && o1 > 0 {
                    self.wb.ideal(0, p2, -y, x) as u8
                } else if o1 >= o2 {
                    self.wa.ideal(0, p1, x, y) as u8
                } else if self.convex {
                    self.wb.ideal(0, p2, y, -x) as u8
                } else {
                    self.wb.ideal(0, p2, -y, x) as u8
                };
                self.g[at(x, y)] = c;
            }
        }
    }

    #[inline]
    fn in_box(&self, x: i32, y: i32) -> bool {
        let o1 = y;
        let o2 = if self.convex { -x } else { x };
        if self.convex {
            (o1 > -self.box_d && o2 > -self.box_d && o1 <= self.out_lim && o2 <= self.out_lim)
                || (o1 <= -self.wa.k_depth - 2 && o2 <= -self.wb.k_depth - 2 && o1 > -self.box_d - 6 && o2 > -self.box_d - 6)
        } else {
            x > -self.box_d && x < self.box_d && y > -self.box_d && y < self.box_d && !(o1 > self.out_lim && o2 > self.out_lim)
        }
    }

    fn startx(&self, n: i32) -> i32 {
        let sg = if self.convex { -1 } else { 1 };
        let ph = self.wa.ph(n);
        let cx = sg * self.wb.y_base(n);
        let c = cx + self.w_dist;
        let target = self.p1 + self.wa.x_base(n) + self.wa.poses[ph].0;
        c + (target - c).rem_euclid(self.wa.s)
    }

    fn undo(&mut self) {
        while let Some((i, v)) = self.log.pop() {
            self.g[i as usize] = v;
        }
    }

    /// Directly count black squares in the settled deep trail behind the corner (for white-wake walls!).
    fn measure_trail(&self, laps_done: i32, per: Option<usize>) -> (i32, Option<(usize, i32, i32)>) {
        if self.convex || laps_done < 24 { return (-1, None); }
        let h1_end = self.wa.y_base(laps_done);
        let h2_end = self.wb.y_base(laps_done);
        let margin_a = self.wa.k_depth + 4;
        let margin_b = self.wb.k_depth + 4;
        // Measure around mid-run (well past initial box_d, and well behind BOTH walls at laps_done!)
        let mut score = 0i32;
        let y_lo = (h1_end / 3).max(self.box_d + 2);
        let y_hi = (2 * h1_end / 3).min(h1_end - margin_a).max(y_lo);
        let x_hi = h2_end - margin_b;
        for yy in y_lo..y_hi {
            let x_est = if h1_end > 0 { (yy * h2_end) / h1_end } else { 0 };
            for xx in (x_est - 28).max(-HN + 10)..=(x_est + 28).min(x_hi) {
                if self.g[at(xx, yy)] != 0 { score += 1; }
            }
        }
        let per_res = if let Some(m) = per {
            let m_i = m as i32;
            let sy = self.wa.y_base(laps_done) - self.wa.y_base(laps_done - m_i);
            // Place two consecutive bands near the middle of the run so BOTH walls are >= 20 rows away!
            let y_mid = (h1_end / 2).max(self.box_d + 2 + sy);
            if sy > 0 && y_mid + sy <= h1_end - margin_a && y_mid - sy >= self.box_d + 2 {
                let mut counts = [0i32; 2];
                for band in 0..2 {
                    let y_bot = y_mid + (band - 1) * sy;
                    let y_top = y_bot + sy;
                    let x_est = if h1_end > 0 { ((y_bot + y_top) / 2 * h2_end) / h1_end } else { 0 };
                    let mut cnt = 0i32;
                    for yy in y_bot..y_top {
                        for xx in (x_est - 32).max(-HN + 10)..=(x_est + 32).min(h2_end - margin_b) {
                            if self.g[at(xx, yy)] != 0 { cnt += 1; }
                        }
                    }
                    counts[band as usize] = cnt;
                }
                Some((m, counts[0], counts[1]))
            } else {
                None
            }
        } else {
            None
        };
        (score, per_res)
    }

    fn run(&mut self, flips: &[(i32, i32)], max_laps: i32, record_sigs: bool) -> RunRes {
        self.ep += 1;
        if self.ep == u32::MAX - 2 {
            for z in self.seen.iter_mut() { *z = 0; }
            self.ep = 1;
        }
        let ep = self.ep;
        self.log.clear();
        let mut flip_set: Vec<usize> = Vec::with_capacity(flips.len());
        for &(x, y) in flips {
            let i = at(x, y);
            let old = self.g[i];
            self.log.push((i as u32, old));
            self.g[i] = old ^ 1;
            flip_set.push(i);
        }

        let sg = if self.convex { -1 } else { 1 };
        let flip_w = self.wa.flip as usize;
        let di: [isize; 4] = [N as isize, 1, -N as isize, -1];
        let mut res = RunRes {
            dead: false, laps: 0, time: 0, last_flip_lap: -1,
            fresh: Vec::with_capacity(256), lens: Vec::with_capacity(max_laps as usize),
            sigs: Vec::new(), trail_score: -1, trail_per_m: None,
        };

        let mut p2_cur = self.p2;
        for n in 0..max_laps {
            let sx = self.startx(n);
            let pha = self.wa.ph(n);
            let h1 = self.wa.y_base(n);
            let h2 = self.wb.y_base(n);
            let cx = sg * h2;
            let sy = h1 + self.wa.poses[pha].1;
            if n > 0 {
                for xx in sx - 14 - self.wb.h_cycle..=sx + 14 + self.wa.s {
                    for yy in h1 - self.wa.k_depth - 4..=h1 + 2 {
                        let i = at(xx, yy);
                        let v = self.wa.ideal(n, self.p1, xx, yy) as u8;
                        if self.g[i] != v { self.log.push((i as u32, self.g[i])); self.g[i] = v; }
                    }
                }
            }
            for &(dx, dy) in &self.wa.patches[pha] {
                let i = at(sx + dx, sy + dy);
                let old = self.g[i];
                self.log.push((i as u32, old));
                self.g[i] = old ^ 1;
            }

            let mut idx = at(sx, sy);
            let mut d = self.wa.poses[pha].2;
            let mut steps = 0u32;
            let mut run = 0u32;
            let mut j = 0usize;
            let phb = self.wb.ph(n);
            let trb = &self.wb.tracks[phb];
            let need = (2 * trb.len()).max(20) as u32;
            let mut corner_h = 0xcbf29ce484222325u64;
            let mut done = false;

            loop {
                let c = self.g[idx];
                let x = (idx as i32) % N - HN;
                let y = (idx as i32) / N - HN;
                if self.seen[idx] < ep {
                    self.seen[idx] = ep;
                    if self.in_box(x, y) {
                        res.fresh.push((x, y, res.time + steps as u64, n));
                    }
                    if flip_set.contains(&idx) {
                        res.last_flip_lap = n;
                    }
                }
                self.log.push((idx as u32, c));
                self.g[idx] = c ^ 1;
                if record_sigs && (x - cx).abs() <= 22 && (y - h1).abs() <= 22 {
                    corner_h = (corner_h ^ (c as u64 + 1)).wrapping_mul(0x100000001b3);
                }
                d = (d + 1 + 2 * (c as usize ^ flip_w)) & 3;
                idx = (idx as isize + di[d]) as usize;
                steps += 1;

                let nx = (idx as i32) % N - HN;
                let ny = (idx as i32) / N - HN;
                if nx.abs() > HN - 12 || ny.abs() > HN - 12 || steps > self.cap {
                    res.dead = true; break;
                }
                let o1_n = ny - h1;
                let o2_n = (if self.convex { -nx } else { nx }) - h2;
                if self.convex {
                    if o1_n > 44 || o2_n > 44 { res.dead = true; break; }
                } else {
                    if (o1_n > 44 && o2_n > 44) || (o1_n < -44 && o2_n < -44) { res.dead = true; break; }
                }
                let on_b_zone = if self.convex { ny <= h1 - self.w_dist } else { ny >= h1 + self.w_dist };
                if on_b_zone {
                    let too_far = if self.convex { ny < h1 - self.w_dist - self.tail } else { ny > h1 + self.w_dist + self.tail };
                    if too_far { res.dead = true; break; }
                    let xb = if self.convex { ny } else { -ny };
                    let yb = if self.convex { -nx } else { nx };
                    let db = if self.convex { (d + 1) & 3 } else { (d + 3) & 3 };
                    let q = ((xb - p2_cur - self.wb.x_base(n)).rem_euclid(self.wb.s), yb - h2, db);
                    let nj = (j + 1) % trb.len();
                    if run > 0 && trb[nj] == q {
                        j = nj; run += 1;
                    } else if (q.1, q.2) == (self.wb.poses[phb].1, self.wb.poses[phb].2) {
                        j = 0; run = 1;
                        p2_cur = (xb - self.wb.x_base(n) - self.wb.poses[phb].0).rem_euclid(self.wb.s);
                    } else {
                        run = 0;
                    }
                    if run > need {
                        let h1n = self.wa.y_base(n + 1);
                        let h2n = self.wb.y_base(n + 1);
                        if self.convex {
                            for yy in h1n - self.w_dist - self.tail - 12..=ny + 8 {
                                for xx in -h2n - 2..=-h2n + self.wb.k_depth + 4 {
                                    let i = at(xx, yy);
                                    let v = self.wb.ideal(n + 1, p2_cur, yy, -xx) as u8;
                                    if self.g[i] != v { self.log.push((i as u32, self.g[i])); self.g[i] = v; }
                                }
                            }
                        } else {
                            for yy in ny - 8..=h1n + self.w_dist + self.tail + 12 {
                                for xx in h2n - self.wb.k_depth - 4..=h2n + 2 {
                                    let i = at(xx, yy);
                                    let v = self.wb.ideal(n + 1, p2_cur, -yy, xx) as u8;
                                    if self.g[i] != v { self.log.push((i as u32, self.g[i])); self.g[i] = v; }
                                }
                            }
                        }
                        done = true; break;
                    }
                } else {
                    run = 0;
                    if nx > cx + self.w_dist + 16 + self.wa.s { res.dead = true; break; }
                }
            }

            res.time += steps as u64;
            if !done { break; }
            res.laps += 1;
            res.lens.push(steps);
            if record_sigs {
                res.sigs.push((corner_h, p2_cur, steps as i32));
            }
        }
        if !res.dead {
            let per = if record_sigs { find_period(&res.sigs) } else { None };
            let (ts, pm) = self.measure_trail(res.laps, per);
            res.trail_score = ts;
            res.trail_per_m = pm;
        }
        self.undo();
        res
    }
}

fn find_period(sigs: &[(u64, i32, i32)]) -> Option<usize> {
    let n = sigs.len();
    if n < 24 { return None; }
    for p in 1..=16usize {
        if n >= 2 * p + 12 && (n - p - 12..n).all(|i| sigs[i].0 == sigs[i - p].0 && sigs[i].1 == sigs[i - p].1) {
            return Some(p);
        }
    }
    None
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 7 {
        eprintln!("Usage: repair_white A B convex|concave seconds threads seed [most=14 out=0 box=14 laps=32 long=64 extra=1200 w=28 want_white=0]");
        std::process::exit(1);
    }
    let opt = |k: &str, v: f64| a.iter().find_map(|z| z.strip_prefix(&format!("{k}=")).map(|q| q.parse::<f64>().unwrap())).unwrap_or(v);
    let wa = Wall::new(&a[1]);
    let wb = Wall::new(&a[2]);
    assert!(wa.flip == wb.flip, "Opposite chirality!");
    wa.self_test();
    wb.self_test();

    let convex = match a[3].as_str() { "convex" => true, "concave" => false, _ => panic!("convex|concave") };
    let secs: f64 = a[4].parse().unwrap();
    let threads: usize = (a[5].parse::<usize>().unwrap()).min(2); // enforce max 2 CPU threads!
    let seed: u64 = a[6].parse().unwrap();
    let most = opt("most", 14.) as usize;
    let out_lim = opt("out", 0.) as i32;
    let box_d = opt("box", 14.) as i32;
    let short_laps = opt("laps", 32.) as i32;
    let long_laps = opt("long", 64.) as i32;
    let extra = opt("extra", 1200.) as u32;
    let w_dist = opt("w", 28.) as i32;
    let tail = opt("tail", 64.) as i32;
    let want_white = opt("want_white", 0.) as i32 != 0;

    let mut pairs = vec![];
    for p1 in 0..wa.s {
        for p2 in 0..wb.s {
            if wa.parity0(p1) == (wb.parity0(p2) + 1) % 2 {
                pairs.push((p1, p2));
            }
        }
    }

    let t0 = Instant::now();
    let total_runs = Arc::new(AtomicU64::new(0));
    let total_climbs = Arc::new(AtomicU64::new(0));
    // (best_laps, best_free, survived_long, seen_set, min_trail_score, white_hits)
    let global_best = Arc::new(Mutex::new((0i32, 0i32, 0u64, HashSet::<(usize, u64)>::new(), i32::MAX, 0u64)));

    std::thread::scope(|sc| {
        for tid in 0..threads {
            let (wa, wb, pairs, total_runs, total_climbs, global_best) =
                (&wa, &wb, &pairs, &total_runs, &total_climbs, &global_best);
            let kind_str = &a[3];
            sc.spawn(move || {
                let mut rng = Rng((seed * 1009 + tid as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15) | 1);
                let mut sim = Sim::new(wa.clone(), wb.clone(), convex, w_dist, tail, extra, out_lim, box_d);
                let mut sim_long = Sim::new(wa.clone(), wb.clone(), convex, w_dist + 8, tail + 16, extra + 800, out_lim, box_d);
                let mut cur_pair = usize::MAX;
                let mut l_runs = 0u64;
                let mut l_climbs = 0u64;
                let mut l_best_laps = 0i32;
                let mut l_best_free = 0i32;

                while t0.elapsed().as_secs_f64() < secs {
                    let pi = rng.b(pairs.len());
                    let (p1, p2) = pairs[pi];
                    if pi != cur_pair { sim.init_phase(p1, p2); cur_pair = pi; }
                    let clean_res = sim.run(&[], 4, false);
                    let clean_fresh = clean_res.fresh;

                    for _ in 0..40 {
                        if t0.elapsed().as_secs_f64() >= secs { break; }
                        let mut f: Vec<(i32, i32)> = Vec::new();
                        let mode = rng.b(6);
                        if mode <= 1 && !clean_fresh.is_empty() {
                            let k = 1 + rng.b(4);
                            for _ in 0..k {
                                let q = clean_fresh[rng.b(clean_fresh.len())];
                                if !f.contains(&(q.0, q.1)) { f.push((q.0, q.1)); }
                            }
                        } else if mode == 2 {
                            // 0 flips start
                        } else if mode <= 4 {
                            let k = 1 + rng.b(6);
                            for _ in 0..k {
                                let (x, y) = if convex {
                                    ((rng.b((box_d + out_lim) as usize) as i32) - out_lim, (rng.b((box_d + out_lim) as usize) as i32) - box_d + 1)
                                } else {
                                    ((rng.b((2 * box_d - 1) as usize) as i32) - box_d + 1, (rng.b((2 * box_d - 1) as usize) as i32) - box_d + 1)
                                };
                                if sim.in_box(x, y) && !f.contains(&(x, y)) { f.push((x, y)); }
                            }
                        } else {
                            let bw = 2 + rng.b(6) as i32;
                            let bh = 2 + rng.b(6) as i32;
                            let x0 = (rng.b(15) as i32) - 7 - bw / 2;
                            let y0 = (rng.b(15) as i32) - 7 - bh / 2;
                            let dn = [20, 35, 50][rng.b(3)];
                            for dx in 0..bw {
                                for dy in 0..bh {
                                    let (x, y) = (x0 + dx, y0 + dy);
                                    if f.len() < most && sim.in_box(x, y) && rng.b(100) < dn { f.push((x, y)); }
                                }
                            }
                        }

                        let mut r = sim.run(&f, short_laps, false);
                        l_runs += 1;
                        let mut stale = 0;

                        // In want_white mode, if alive with trail_score > 0, mutate (1 or 2 flips) to try to reduce trail_score!
                        while (r.dead || (want_white && r.trail_score > 0)) && stale < 44 {
                            let fl = r.fresh.len();
                            if fl == 0 { break; }
                            let mut f2 = f.clone();
                            let n_mut = if !r.dead && want_white && rng.b(3) == 0 { 2 } else { 1 };
                            for _ in 0..n_mut {
                                if !f2.is_empty() && (f2.len() >= most || rng.b(4) == 0) {
                                    let k = rng.b(f2.len());
                                    f2.remove(k);
                                }
                                if f2.len() < most {
                                    let q = if r.dead && rng.b(2) == 0 {
                                        let bx = 1 + rng.b(5);
                                        let back = 1 + rng.b((1 << bx).min(fl));
                                        r.fresh[fl.saturating_sub(back)]
                                    } else {
                                        r.fresh[rng.b(fl)]
                                    };
                                    if let Some(pos) = f2.iter().position(|&z| z == (q.0, q.1)) {
                                        f2.remove(pos);
                                    } else {
                                        f2.push((q.0, q.1));
                                    }
                                }
                            }
                            if f2 == f { stale += 1; continue; }
                            let r2 = sim.run(&f2, short_laps, false);
                            l_runs += 1;

                            let accept = if !r.dead && want_white {
                                // Already alive: prefer smaller trail_score, or sideways with prob 1/3, or occasional restart
                                !r2.dead && (r2.trail_score < r.trail_score || (r2.trail_score == r.trail_score && rng.b(3) == 0))
                            } else {
                                !r2.dead
                                    || r2.laps > r.laps
                                    || (r2.laps == r.laps && (r2.time > r.time + 30 || rng.b(3) == 0))
                                    || (r2.laps + 1 == r.laps && r.laps <= 3 && rng.b(6) == 0)
                            };
                            if accept {
                                let improved = (!r2.dead && r.dead)
                                    || (!r2.dead && !r.dead && r2.trail_score < r.trail_score)
                                    || (r2.dead && r2.laps > r.laps);
                                f = f2;
                                r = r2;
                                if improved { stale = 0; } else { stale += 1; }
                            } else {
                                stale += 1;
                            }
                        }

                        l_climbs += 1;
                        let free = r.laps - r.last_flip_lap.max(0);
                        if r.laps > l_best_laps { l_best_laps = r.laps; }
                        if free > l_best_free { l_best_free = free; }

                        if !r.dead {
                            sim_long.init_phase(p1, p2);
                            let rl = sim_long.run(&f, long_laps, true);
                            let fl_free = rl.laps - rl.last_flip_lap.max(0);
                            let per = if !rl.dead { find_period(&rl.sigs) } else { None };
                            if rl.laps > l_best_laps { l_best_laps = rl.laps; }
                            if fl_free > l_best_free { l_best_free = fl_free; }
                            let mut gb = global_best.lock().unwrap();
                            if rl.laps > gb.0 { gb.0 = rl.laps; }
                            if fl_free > gb.1 { gb.1 = fl_free; }
                            if !rl.dead {
                                gb.2 += 1;
                                if rl.trail_score >= 0 && rl.trail_score < gb.4 { gb.4 = rl.trail_score; }
                                let is_white = match rl.trail_per_m {
                                    Some((_, b0, b1)) => b0 == 0 && b1 == 0,
                                    None => rl.trail_score == 0,
                                };
                                if is_white { gb.5 += 1; }
                                let sig_key = rl.sigs.last().map_or(0, |z| z.0);
                                let p_num = per.unwrap_or(0);
                                if gb.3.insert((p_num, sig_key)) && (gb.3.len() <= 25 || is_white || p_num >= 2) {
                                    let fstr: Vec<String> = f.iter().map(|z| format!("{},{}", z.0, z.1)).collect();
                                    let tag = if is_white { " *** WHITE TRAIL FOUND! ***" } else { "" };
                                    println!("FOUND {} {} {} per={:?} trail_band={:?} score={} laps={} free={} ph={},{} flip={}{}",
                                        wa.name, wb.name, kind_str, per, rl.trail_per_m, rl.trail_score,
                                        rl.laps, fl_free, p1, p2, fstr.join(" "), tag);
                                }
                            }
                        }
                    }
                }
                total_runs.fetch_add(l_runs, Relaxed);
                total_climbs.fetch_add(l_climbs, Relaxed);
                let mut gb = global_best.lock().unwrap();
                if l_best_laps > gb.0 { gb.0 = l_best_laps; }
                if l_best_free > gb.1 { gb.1 = l_best_free; }
            });
        }
    });

    let gb = global_best.lock().unwrap();
    println!("SUMMARY {} {} {} secs={:.1} climbs={} runs={} best_laps={} best_free={} surv={} uniq={} min_trail_score={} white_hits={}",
        wa.name, wb.name, a[3], t0.elapsed().as_secs_f64(),
        total_climbs.load(Relaxed), total_runs.load(Relaxed), gb.0, gb.1, gb.2, gb.3.len(),
        if gb.4 == i32::MAX { -1 } else { gb.4 }, gb.5);
}
