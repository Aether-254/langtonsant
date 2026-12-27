// Annealing/escape variant of repair_white.rs specifically designed to escape non-white concave attractors
// (like E4->E4 m=1 T=1 or E48->E4 m=1 T=4) and hunt for higher-period (m>=2, m=4) or white-trail (T=0) corners!
// Usage: repair_anneal A B concave seconds threads seed [most=22 box=18 laps=32 long=64]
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
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 16
    }
    #[inline]
    fn b(&mut self, k: usize) -> usize { (self.u() % k as u64) as usize }
}

struct Sim {
    wa: Wall, wb: Wall, w_dist: i32, tail: i32, cap: u32, box_d: i32,
    g: Vec<u8>, seen: Vec<u32>, ep: u32, log: Vec<(u32, u8)>, p1: i32, p2: i32,
}

struct RunRes {
    dead: bool, laps: i32, time: u64, last_flip_lap: i32,
    fresh: Vec<(i32, i32, u64, i32)>, sigs: Vec<(u64, i32, i32)>,
    trail_score: i32, trail_per_m: Option<(usize, i32, i32)>,
}

impl Sim {
    fn new(wa: Wall, wb: Wall, w_dist: i32, tail: i32, extra: u32, box_d: i32) -> Sim {
        let max_a = wa.words.iter().map(|z| z.len()).max().unwrap() as f64 / wa.s as f64;
        let max_b = wb.words.iter().map(|z| z.len()).max().unwrap() as f64 / wb.s as f64;
        let cap = extra + ((w_dist as f64 + 16.0) * max_a + (w_dist as f64 + tail as f64 + 16.0) * max_b) as u32;
        Sim {
            wa, wb, w_dist, tail, cap, box_d,
            g: vec![0; (N * N) as usize], seen: vec![0; (N * N) as usize], ep: 0,
            log: Vec::with_capacity(65536), p1: 0, p2: 0,
        }
    }
    fn init_phase(&mut self, p1: i32, p2: i32) {
        self.p1 = p1; self.p2 = p2;
        for y in -HN + 2..HN - 2 {
            for x in -HN + 2..HN - 2 {
                let (o1, o2) = (y, x);
                let c = if o1 > 0 && o2 > 0 { 0u8 }
                    else if o2 > 0 { self.wa.ideal(0, p1, x, y) as u8 }
                    else if o1 > 0 { self.wb.ideal(0, p2, -y, x) as u8 }
                    else if o1 >= o2 { self.wa.ideal(0, p1, x, y) as u8 }
                    else { self.wb.ideal(0, p2, -y, x) as u8 };
                self.g[at(x, y)] = c;
            }
        }
    }
    #[inline]
    fn in_box(&self, x: i32, y: i32) -> bool {
        x > -self.box_d && x < self.box_d && y > -self.box_d && y < self.box_d && !(y > 0 && x > 0)
    }
    fn startx(&self, n: i32) -> i32 {
        let ph = self.wa.ph(n);
        let c = self.wb.y_base(n) + self.w_dist;
        let target = self.p1 + self.wa.x_base(n) + self.wa.poses[ph].0;
        c + (target - c).rem_euclid(self.wa.s)
    }
    fn undo(&mut self) { while let Some((i, v)) = self.log.pop() { self.g[i as usize] = v; } }
    fn measure_trail(&self, laps_done: i32, per: Option<usize>) -> (i32, Option<(usize, i32, i32)>) {
        if laps_done < 24 { return (-1, None); }
        let h1_end = self.wa.y_base(laps_done);
        let h2_end = self.wb.y_base(laps_done);
        let margin_a = self.wa.k_depth + 4;
        let margin_b = self.wb.k_depth + 4;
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
            let sy = self.wa.y_base(laps_done) - self.wa.y_base(laps_done - m as i32);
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
            } else { None }
        } else { None };
        (score, per_res)
    }
    fn run(&mut self, flips: &[(i32, i32)], max_laps: i32, record_sigs: bool) -> RunRes {
        self.ep += 1;
        if self.ep == u32::MAX - 2 { for z in self.seen.iter_mut() { *z = 0; } self.ep = 1; }
        let ep = self.ep;
        self.log.clear();
        let mut flip_set: Vec<usize> = Vec::with_capacity(flips.len());
        for &(x, y) in flips {
            let i = at(x, y); let old = self.g[i];
            self.log.push((i as u32, old)); self.g[i] = old ^ 1; flip_set.push(i);
        }
        let flip_w = self.wa.flip as usize;
        let di: [isize; 4] = [N as isize, 1, -N as isize, -1];
        let mut res = RunRes {
            dead: false, laps: 0, time: 0, last_flip_lap: -1,
            fresh: Vec::with_capacity(256), sigs: Vec::new(), trail_score: -1, trail_per_m: None,
        };
        let mut p2_cur = self.p2;
        for n in 0..max_laps {
            let sx = self.startx(n);
            let pha = self.wa.ph(n);
            let h1 = self.wa.y_base(n);
            let h2 = self.wb.y_base(n);
            let sy = h1 + self.wa.poses[pha].1;
            if n > 0 {
                for xx in sx - 14 - self.wb.h_cycle..=sx + 14 + self.wa.s {
                    for yy in h1 - self.wa.k_depth - 4..=h1 + 2 {
                        let i = at(xx, yy); let v = self.wa.ideal(n, self.p1, xx, yy) as u8;
                        if self.g[i] != v { self.log.push((i as u32, self.g[i])); self.g[i] = v; }
                    }
                }
            }
            for &(dx, dy) in &self.wa.patches[pha] {
                let i = at(sx + dx, sy + dy); let old = self.g[i];
                self.log.push((i as u32, old)); self.g[i] = old ^ 1;
            }
            let mut idx = at(sx, sy); let mut d = self.wa.poses[pha].2;
            let mut steps = 0u32; let mut run = 0u32; let mut j = 0usize;
            let phb = self.wb.ph(n); let trb = &self.wb.tracks[phb];
            let need = (2 * trb.len()).max(20) as u32;
            let mut corner_h = 0xcbf29ce484222325u64;
            let mut done = false;
            loop {
                let c = self.g[idx];
                let x = (idx as i32) % N - HN; let y = (idx as i32) / N - HN;
                if self.seen[idx] < ep {
                    self.seen[idx] = ep;
                    if self.in_box(x, y) { res.fresh.push((x, y, res.time + steps as u64, n)); }
                    if flip_set.contains(&idx) { res.last_flip_lap = n; }
                }
                self.log.push((idx as u32, c)); self.g[idx] = c ^ 1;
                if record_sigs && (x - h2).abs() <= 22 && (y - h1).abs() <= 22 {
                    corner_h = (corner_h ^ (c as u64 + 1)).wrapping_mul(0x100000001b3);
                }
                d = (d + 1 + 2 * (c as usize ^ flip_w)) & 3;
                idx = (idx as isize + di[d]) as usize;
                steps += 1;
                let nx = (idx as i32) % N - HN; let ny = (idx as i32) / N - HN;
                if nx.abs() > HN - 12 || ny.abs() > HN - 12 || steps > self.cap { res.dead = true; break; }
                let (o1_n, o2_n) = (ny - h1, nx - h2);
                if (o1_n > 44 && o2_n > 44) || (o1_n < -44 && o2_n < -44) { res.dead = true; break; }
                if ny >= h1 + self.w_dist {
                    if ny > h1 + self.w_dist + self.tail { res.dead = true; break; }
                    let (xb, yb, db) = (-ny, nx, (d + 3) & 3);
                    let q = ((xb - p2_cur - self.wb.x_base(n)).rem_euclid(self.wb.s), yb - h2, db);
                    let nj = (j + 1) % trb.len();
                    if run > 0 && trb[nj] == q { j = nj; run += 1; }
                    else if (q.1, q.2) == (self.wb.poses[phb].1, self.wb.poses[phb].2) {
                        j = 0; run = 1;
                        p2_cur = (xb - self.wb.x_base(n) - self.wb.poses[phb].0).rem_euclid(self.wb.s);
                    } else { run = 0; }
                    if run > need {
                        let (h1n, h2n) = (self.wa.y_base(n + 1), self.wb.y_base(n + 1));
                        for yy in ny - 8..=h1n + self.w_dist + self.tail + 12 {
                            for xx in h2n - self.wb.k_depth - 4..=h2n + 2 {
                                let i = at(xx, yy); let v = self.wb.ideal(n + 1, p2_cur, -yy, xx) as u8;
                                if self.g[i] != v { self.log.push((i as u32, self.g[i])); self.g[i] = v; }
                            }
                        }
                        done = true; break;
                    }
                } else {
                    run = 0;
                    if nx > h2 + self.w_dist + 16 + self.wa.s { res.dead = true; break; }
                }
            }
            res.time += steps as u64;
            if !done { break; }
            res.laps += 1;
            if record_sigs { res.sigs.push((corner_h, p2_cur, steps as i32)); }
        }
        if !res.dead {
            let per = if record_sigs { find_period(&res.sigs) } else { None };
            let (ts, pm) = self.measure_trail(res.laps, per);
            res.trail_score = ts; res.trail_per_m = pm;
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
    let opt = |k: &str, v: f64| a.iter().find_map(|z| z.strip_prefix(&format!("{k}=")).map(|q| q.parse::<f64>().unwrap())).unwrap_or(v);
    let wa = Wall::new(&a[1]);
    let wb = Wall::new(&a[2]);
    assert!(wa.flip == wb.flip);
    wa.self_test(); wb.self_test();
    let secs: f64 = a[4].parse().unwrap();
    let threads: usize = (a[5].parse::<usize>().unwrap()).min(2);
    let seed: u64 = a[6].parse().unwrap();
    let most = opt("most", 22.) as usize;
    let box_d = opt("box", 18.) as i32;
    let short_laps = opt("laps", 32.) as i32;
    let long_laps = opt("long", 64.) as i32;

    let mut pairs = vec![];
    for p1 in 0..wa.s { for p2 in 0..wb.s { if wa.parity0(p1) == (wb.parity0(p2) + 1) % 2 { pairs.push((p1, p2)); } } }

    let t0 = Instant::now();
    let total_runs = Arc::new(AtomicU64::new(0));
    let global_best = Arc::new(Mutex::new((0i32, 0u64, HashSet::<(usize, u64)>::new(), i32::MAX, 0u64, 0u64))); // best_laps, surv, uniq, min_ts, white_hits, per_gt1

    std::thread::scope(|sc| {
        for tid in 0..threads {
            let (wa, wb, pairs, total_runs, global_best) = (&wa, &wb, &pairs, &total_runs, &global_best);
            sc.spawn(move || {
                let mut rng = Rng((seed * 1009 + tid as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15) | 1);
                let mut sim = Sim::new(wa.clone(), wb.clone(), 28, 64, 1400, box_d);
                let mut sim_long = Sim::new(wa.clone(), wb.clone(), 36, 80, 2200, box_d);
                let mut cur_pair = usize::MAX;
                let mut l_runs = 0u64;

                while t0.elapsed().as_secs_f64() < secs {
                    let pi = rng.b(pairs.len());
                    let (p1, p2) = pairs[pi];
                    if pi != cur_pair { sim.init_phase(p1, p2); cur_pair = pi; }

                    for _ in 0..30 {
                        if t0.elapsed().as_secs_f64() >= secs { break; }
                        // Dense random structured seeds (patches of 4..18 flips!) to escape trivial m=1 attractors!
                        let mut f: Vec<(i32, i32)> = Vec::new();
                        let bw = 3 + rng.b(7) as i32;
                        let bh = 3 + rng.b(7) as i32;
                        let x0 = (rng.b(17) as i32) - 8 - bw / 2;
                        let y0 = (rng.b(17) as i32) - 8 - bh / 2;
                        let dn = [25, 40, 55, 70][rng.b(4)];
                        for dx in 0..bw {
                            for dy in 0..bh {
                                let (x, y) = (x0 + dx, y0 + dy);
                                if f.len() < most && sim.in_box(x, y) && rng.b(100) < dn { f.push((x, y)); }
                            }
                        }

                        let mut r = sim.run(&f, short_laps, false);
                        l_runs += 1;
                        let mut stale = 0;

                        // Simulated annealing: accept uphill trail moves with prob 1/8, AND allow 1..3 flips when stuck in non-white!
                        while (r.dead || r.trail_score > 0) && stale < 50 {
                            let fl = r.fresh.len();
                            if fl == 0 { break; }
                            let mut f2 = f.clone();
                            let n_mut = if !r.dead { 1 + rng.b(3) } else { 1 };
                            for _ in 0..n_mut {
                                if !f2.is_empty() && (f2.len() >= most || rng.b(3) == 0) {
                                    let k = rng.b(f2.len()); f2.remove(k);
                                }
                                if f2.len() < most {
                                    let q = if r.dead && rng.b(2) == 0 {
                                        let bx = 1 + rng.b(5);
                                        let back = 1 + rng.b((1 << bx).min(fl));
                                        r.fresh[fl.saturating_sub(back)]
                                    } else {
                                        r.fresh[rng.b(fl)]
                                    };
                                    if let Some(pos) = f2.iter().position(|&z| z == (q.0, q.1)) { f2.remove(pos); }
                                    else { f2.push((q.0, q.1)); }
                                }
                            }
                            if f2 == f { stale += 1; continue; }
                            let r2 = sim.run(&f2, short_laps, false);
                            l_runs += 1;
                            let accept = if !r.dead {
                                !r2.dead && (r2.trail_score < r.trail_score || (r2.trail_score == r.trail_score && rng.b(2) == 0) || rng.b(8) == 0)
                            } else {
                                !r2.dead || r2.laps > r.laps || (r2.laps == r.laps && (r2.time > r.time + 20 || rng.b(3) == 0))
                            };
                            if accept {
                                let imp = (!r2.dead && r.dead) || (!r2.dead && !r.dead && r2.trail_score < r.trail_score) || (r2.dead && r2.laps > r.laps);
                                f = f2; r = r2;
                                if imp { stale = 0; } else { stale += 1; }
                                if !r.dead {
                                    // Check long run on ANY interesting new surviving basin!
                                    sim_long.init_phase(p1, p2);
                                    let rl = sim_long.run(&f, long_laps, true);
                                    if !rl.dead {
                                        let per = find_period(&rl.sigs);
                                        let p_num = per.unwrap_or(0);
                                        let sig_key = rl.sigs.last().map_or(0, |z| z.0);
                                        let is_white = match rl.trail_per_m { Some((_, b0, b1)) => b0 == 0 && b1 == 0, None => rl.trail_score == 0 };
                                        let mut gb = global_best.lock().unwrap();
                                        if rl.laps > gb.0 { gb.0 = rl.laps; }
                                        gb.1 += 1;
                                        if rl.trail_score >= 0 && rl.trail_score < gb.3 { gb.3 = rl.trail_score; }
                                        if is_white { gb.4 += 1; }
                                        if p_num >= 2 { gb.5 += 1; }
                                        if gb.2.insert((p_num, sig_key)) && (gb.2.len() <= 20 || is_white || p_num >= 2) {
                                            let fstr: Vec<String> = f.iter().map(|z| format!("{},{}", z.0, z.1)).collect();
                                            let tag = if is_white { " *** WHITE TRAIL FOUND! ***" } else { "" };
                                            println!("ANNEAL_FOUND {} {} per={:?} trail_band={:?} score={} ph={},{} flip={}{}",
                                                wa.name, wb.name, per, rl.trail_per_m, rl.trail_score, p1, p2, fstr.join(" "), tag);
                                        }
                                    }
                                }
                            } else { stale += 1; }
                        }
                        if r.dead {
                            let mut gb = global_best.lock().unwrap();
                            if r.laps > gb.0 { gb.0 = r.laps; }
                        }
                    }
                }
                total_runs.fetch_add(l_runs, Relaxed);
            });
        }
    });
    let gb = global_best.lock().unwrap();
    println!("ANNEAL_SUMMARY {} {} secs={:.1} runs={} best_laps={} surv={} uniq={} min_score={} per_gt1={} white_hits={}",
        wa.name, wb.name, t0.elapsed().as_secs_f64(), total_runs.load(Relaxed), gb.0, gb.1, gb.2.len(),
        if gb.3 == i32::MAX { -1 } else { gb.3 }, gb.5, gb.4);
}
