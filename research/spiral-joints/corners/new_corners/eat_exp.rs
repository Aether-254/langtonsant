use std::{
    collections::{BTreeMap, HashSet},
    env,
    fs::{self, File},
    io::{BufWriter, Write},
    sync::{
        atomic::{AtomicUsize, Ordering::*},
        Mutex,
    },
    time::Instant,
};

const S: usize = 3072;
const OR: isize = 1400;
const OC: isize = 1400;
// Board convention: 0=up(r-1), 1=right(c+1), 2=down(r+1), 3=left(c-1)
const D: [isize; 4] = [-(S as isize), 1, S as isize, -1];
const VS: &str = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";

#[inline]
fn at_rc(r: isize, c: isize) -> usize {
    ((r + OR) * (S as isize) + (c + OC)) as usize
}

#[inline]
fn rc_of(idx: usize) -> (isize, isize) {
    ((idx / S) as isize - OR, (idx % S) as isize - OC)
}

fn sw(w: &[u8]) -> String {
    w.iter().map(|&c| if c == 1 { 'L' } else { 'R' }).collect()
}

#[derive(Clone)]
struct St {
    g: Vec<u8>,
    p: usize,
    h: usize,
}

impl St {
    #[inline]
    fn go(&mut self, n: usize, out: &mut Vec<u8>) {
        for _ in 0..n {
            let c = self.g[self.p];
            out.push(c);
            self.g[self.p] = c ^ 1;
            self.h = if c == 1 { (self.h + 3) & 3 } else { (self.h + 1) & 3 };
            self.p = (self.p as isize + D[self.h]) as usize;
        }
    }
}

// Token: (V count >= 3, following fixed word, start step index in w)
type Tok = (usize, Vec<u8>, usize);

fn tokens(w: &[u8], v: &[u8]) -> Vec<Tok> {
    let mut v3 = Vec::with_capacity(96);
    v3.extend_from_slice(v);
    v3.extend_from_slice(v);
    v3.extend_from_slice(v);
    let mut r = Vec::new();
    let mut i = 0;
    while i + 96 <= w.len() {
        if w[i] == v3[0] && w[i..i + 96] == v3[..] {
            let mut j = i + 96;
            while j + 32 <= w.len() && &w[j..j + 32] == v {
                j += 32;
            }
            r.push((i, j));
            i = j;
        } else {
            i += 1;
        }
    }
    (0..r.len().saturating_sub(1))
        .map(|k| ((r[k].1 - r[k].0) / 32, w[r[k].1..r[k + 1].0].to_vec(), r[k].0))
        .collect()
}

// Joint/corner signature: (delta_V per period, word, drift along wall or None=corner)
type J = (isize, Vec<u8>, Option<isize>);
// Detailed corner descriptor: (delta_V, last_V_count, kind 'X'/'C'/'J', word)
type CornerInfo = (isize, usize, char, Vec<u8>);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Res {
    Highway,
    Edge,
    Reg(Vec<J>),
    Transient(Vec<J>),
    Other,
}

fn canon(mut x: Vec<J>) -> Vec<J> {
    let mut b = x.clone();
    for _ in 0..x.len() {
        x.rotate_left(1);
        if x < b {
            b = x.clone();
        }
    }
    b
}

fn classify_tokens(t: &[Tok], q: &[u32]) -> (Res, Vec<CornerInfo>) {
    let n = t.len().saturating_sub(1); // ignore potentially incomplete last token
    for p in 1..=100 {
        if n < 3 * p + 1 {
            break;
        }
        let ok = (n - 3 * p..n - 2 * p).all(|i| {
            t[i].1 == t[i + p].1
                && t[i + p].1 == t[i + 2 * p].1
                && t[i + 2 * p].0 + t[i].0 == 2 * t[i + p].0
        });
        if ok {
            let dir = |i: usize| -> (isize, isize) {
                let a = rc_of(q[t[i].2] as usize);
                let b = rc_of(q[t[i].2 + 32] as usize);
                ((b.0 - a.0) / 4, (b.1 - a.1) / 4)
            };
            let end_pos = |i: usize| -> (isize, isize) { rc_of(q[t[i].2 + 32 * t[i].0] as usize) };
            let r: Vec<J> = (n - 1 - p..n - 1)
                .map(|i| {
                    let d = dir(i);
                    let (a, b) = (end_pos(i), end_pos(i - p));
                    let dr = if dir(i + 1) == d {
                        Some((a.0 - b.0) * d.0 + (a.1 - b.1) * d.1)
                    } else {
                        None
                    };
                    (t[i].0 as isize - t[i - p].0 as isize, t[i].1.clone(), dr)
                })
                .collect();
            if r.iter().any(|x| x.0 != 0) {
                // Compute turn chirality for readable corner description
                let tr = |i: usize| -> isize {
                    let (a, b) = (dir(i), dir(i + 1));
                    a.0 * b.1 - a.1 * b.0
                };
                let rng = n - 1 - p..n - 1;
                let s: isize = rng.clone().map(tr).sum::<isize>().signum();
                let cinfo: Vec<CornerInfo> = rng
                    .map(|i| {
                        let c = tr(i);
                        let kind = if c == 0 {
                            'J'
                        } else if c == s {
                            'X'
                        } else {
                            'C'
                        };
                        (
                            t[i].0 as isize - t[i - p].0 as isize,
                            t[i].0,
                            kind,
                            t[i].1.clone(),
                        )
                    })
                    .collect();
                let cj = canon(r);
                if cj.iter().any(|x| x.0 < 0) {
                    return (Res::Transient(cj), cinfo);
                } else {
                    return (Res::Reg(cj), cinfo);
                }
            }
        }
    }
    (Res::Other, vec![])
}

fn show_corners(c: &[CornerInfo]) -> String {
    c.iter()
        .map(|x| {
            let dv = if x.0 != 0 {
                format!("({:+})", x.0)
            } else {
                String::new()
            };
            format!("{}{}{}{}", x.1, dv, x.2, x.3.len())
        })
        .collect::<Vec<_>>()
        .join(" ")
}

struct Worker {
    g: St,
    w: Vec<u8>,
    q: Vec<u32>,
    flips: Vec<usize>,
}

impl Worker {
    fn new(b: &St) -> Self {
        Self {
            g: b.clone(),
            w: Vec::with_capacity(2_600_000),
            q: Vec::with_capacity(2_600_000),
            flips: Vec::new(),
        }
    }

    #[inline]
    fn reset(&mut self, b: &St, f: &[usize]) {
        for &x in &self.q {
            self.g.g[x as usize] = b.g[x as usize];
        }
        for &x in &self.flips {
            self.g.g[x] = b.g[x];
        }
        self.flips.clear();
        self.flips.extend_from_slice(f);
        for &x in f {
            self.g.g[x] ^= 1;
        }
        self.g.p = b.p;
        self.g.h = b.h;
        self.w.clear();
        self.q.clear();
    }

    fn is_highway(&self) -> bool {
        let n = self.w.len();
        if n < 5200 {
            return false;
        }
        if self.w[n - 5200..n - 104] != self.w[n - 5096..] {
            return false;
        }
        let a = rc_of(self.q[n - 105] as usize);
        let b = rc_of(self.q[n - 1] as usize);
        (b.0 - a.0).abs() == 2 && (b.1 - a.1).abs() == 2
    }

    fn run_until(&mut self, max_steps: usize) -> Option<Res> {
        while self.w.len() < max_steps {
            let chunk = 5000.min(max_steps - self.w.len());
            for _ in 0..chunk {
                self.q.push(self.g.p as u32);
                let c = self.g.g[self.g.p];
                self.w.push(c);
                self.g.g[self.g.p] = c ^ 1;
                self.g.h = if c == 1 {
                    (self.g.h + 3) & 3
                } else {
                    (self.g.h + 1) & 3
                };
                self.g.p = (self.g.p as isize + D[self.g.h]) as usize;
            }
            if self.is_highway() {
                return Some(Res::Highway);
            }
            let r = self.g.p / S;
            let c = self.g.p % S;
            if r < 140 || r > S - 140 || c < 140 || c > S - 140 {
                let n = self.w.len();
                if n >= 1500 && self.w[n - 1500..n - 104] == self.w[n - 1396..] {
                    return Some(Res::Highway);
                }
                return Some(Res::Edge);
            }
        }
        None
    }

    fn run_classified(&mut self, b: &St, f: &[usize], v: &[u8], m1: usize, m2: usize) -> (Res, Vec<CornerInfo>, Vec<Tok>) {
        self.reset(b, f);
        if let Some(early) = self.run_until(m1) {
            let t = tokens(&self.w, v);
            return (early, vec![], t);
        }
        let t = tokens(&self.w, v);
        let (r, ci) = classify_tokens(&t, &self.q);
        match r {
            Res::Reg(_) => (r, ci, t),
            Res::Transient(_) | Res::Other if m2 > m1 => {
                if let Some(early) = self.run_until(m2) {
                    let t2 = tokens(&self.w, v);
                    return (early, vec![], t2);
                }
                let t2 = tokens(&self.w, v);
                let (r2, ci2) = classify_tokens(&t2, &self.q);
                (r2, ci2, t2)
            }
            _ => (r, ci, t),
        }
    }
}

fn combos(c: &[usize], k: usize) -> Vec<Vec<usize>> {
    let mut r = Vec::new();
    for i in 0..c.len() {
        r.push(vec![c[i]]);
        if k > 1 {
            for j in i + 1..c.len() {
                r.push(vec![c[i], c[j]]);
                if k > 2 {
                    for l in j + 1..c.len() {
                        r.push(vec![c[i], c[j], c[l]]);
                    }
                }
            }
        }
    }
    r
}

fn par2<T: Sync, R: Send>(b: &St, js: &[T], f: impl Fn(&mut Worker, &T) -> R + Sync) -> Vec<R> {
    let nx = AtomicUsize::new(0);
    let o = Mutex::new(Vec::with_capacity(js.len()));
    std::thread::scope(|sc| {
        for _ in 0..2 {
            sc.spawn(|| {
                let mut w = Worker::new(b);
                let mut local = Vec::new();
                loop {
                    let i = nx.fetch_add(1, Relaxed);
                    if i >= js.len() {
                        break;
                    }
                    let r = f(&mut w, &js[i]);
                    local.push((i, r));
                }
                o.lock().unwrap().extend(local);
            });
        }
    });
    let mut o = o.into_inner().unwrap();
    o.sort_by_key(|x| x.0);
    o.into_iter().map(|x| x.1).collect()
}

fn load_board(path: &str) -> (St, usize) {
    let txt = fs::read_to_string(path).unwrap();
    let mut li = txt.lines();
    let h: Vec<isize> = li
        .next()
        .unwrap()
        .split_whitespace()
        .map(|x| x.parse().unwrap())
        .collect();
    let mut b = St {
        g: vec![0; S * S],
        p: at_rc(h[0], h[1]),
        h: h[2] as usize,
    };
    let mut blk = 0usize;
    for (r, l) in li.enumerate() {
        for (c, ch) in l.bytes().enumerate() {
            if ch == b'X' {
                b.g[at_rc(r as isize, c as isize)] = 1;
                blk += 1;
            }
        }
    }
    (b, blk)
}

#[derive(Clone, Debug)]
struct ScarMetrics {
    scar_laps: usize,
    init_v: usize,
    min_v: usize,
    conc_seen_before: usize,
    tail_sig: Vec<usize>,
}

fn analyze_scar_run(
    t: &[Tok],
    bw: &HashSet<Vec<u8>>,
    conc_word: &[u8],
    is_incoming: bool, // true: convex -> conc; false: conc -> convex
) -> ScarMetrics {
    let mut scar_laps = 0usize;
    let mut init_v = 999usize;
    let mut min_v = 999usize;
    let mut conc_seen_before = 0usize;
    let mut sig = Vec::new();
    let mut chaos = false;

    for i in 0..t.len() {
        if t[i].1 == conc_word && !chaos {
            conc_seen_before += 1;
        }
        if !bw.contains(&t[i].1) {
            let n = t[i].1.len();
            if n > 1000 {
                if !chaos {
                    sig.push(n / 1000 * 1000);
                }
                chaos = true;
                continue;
            }
            if chaos {
                continue;
            }
            let dist = if is_incoming {
                t.get(i + 1)
                    .map_or(999, |x| if x.1 == conc_word { x.0 } else { 999 })
            } else if i > 0 && t[i - 1].1 == conc_word {
                t[i].0
            } else {
                999
            };
            if dist < 999 {
                scar_laps += 1;
                if init_v == 999 {
                    init_v = dist;
                }
                if dist < min_v {
                    min_v = dist;
                }
            }
            sig.push(n);
        }
    }
    let k = sig.len().saturating_sub(6);
    ScarMetrics {
        scar_laps,
        init_v,
        min_v,
        conc_seen_before,
        tail_sig: sig[k..].to_vec(),
    }
}

fn canon_writer_mod_dv(flips: &[usize], c0_pos: usize, dv: isize) -> Vec<usize> {
    let (r0, c0) = rc_of(c0_pos);
    let (dr, dc) = {
        let p2 = rc_of((c0_pos as isize + dv) as usize);
        ((p2.0 - r0) / 4, (p2.1 - c0) / 4) // unit vector along wall
    };
    // Project each flip onto wall direction relative to (r0, c0)
    let min_proj = flips
        .iter()
        .map(|&idx| {
            let (r, c) = rc_of(idx);
            (r - r0) * dr + (c - c0) * dc
        })
        .min()
        .unwrap();
    // Shift by integer multiples of 4 (= 1 V) so min_proj is in [0, 4)
    let shift_v = min_proj.div_euclid(4);
    let mut res: Vec<usize> = flips
        .iter()
        .map(|&idx| (idx as isize - shift_v * dv) as usize)
        .collect();
    res.sort();
    res
}

fn xor_shifted(writers: &[Vec<usize>], placements: &[(usize, isize)], dv: isize) -> Vec<usize> {
    let mut f = Vec::new();
    for &(wi, d) in placements {
        for &c in &writers[wi] {
            let nc = (c as isize + dv * d) as usize;
            if let Some(pos) = f.iter().position(|&x| x == nc) {
                f.remove(pos);
            } else {
                f.push(nc);
            }
        }
    }
    f.sort();
    f
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 6 {
        eprintln!("Usage: eat_exp <board_txt> <conc_len> <warm_steps> <log_path> <mode:writers|full|full3>");
        std::process::exit(1);
    }
    let board_path = &args[1];
    let conc_len: usize = args[2].parse().unwrap();
    let warm_steps: usize = args[3].parse().unwrap();
    let log_path = &args[4];
    let mode = args[5].as_str();

    let t_start = Instant::now();
    let (mut b, init_black) = load_board(board_path);
    let v: Vec<u8> = VS.bytes().map(|c| (c == b'L') as u8).collect();
    let mut w_warm = Vec::with_capacity(warm_steps + 50000);
    b.go(warm_steps, &mut w_warm);
    let mut t0 = warm_steps;

    println!(
        "=== BOARD {} (black={}) conc_len={} warm={} mode={} ===",
        board_path, init_black, conc_len, warm_steps, mode
    );

    let mut non_hw_log = BufWriter::new(File::create(log_path).unwrap());
    writeln!(
        non_hw_log,
        "# board={} conc_len={} coord_convention=(row,col) 0-indexed board file (r+ down, c+ right)",
        board_path, conc_len
    )
    .unwrap();

    // Grand totals across both parities & both walls
    let mut grand_counts: BTreeMap<(usize, String), usize> = BTreeMap::new();
    let mut grand_reached: BTreeMap<(usize, String), usize> = BTreeMap::new();
    let mut grand_not_reached: BTreeMap<(usize, String), usize> = BTreeMap::new();

    for parity in 0..2 {
        let mut z = Worker::new(&b);
        let (base_res, base_ci, base_tk) = z.run_classified(&b, &[], &v, 800_000, 800_000);
        let Res::Reg(ref bj) = base_res else {
            panic!("Control failed at t0={}: {:?}", t0, base_res);
        };
        let p = bj.len();
        let bw: HashSet<Vec<u8>> = bj.iter().map(|x| x.1.clone()).collect();
        let conc_word = base_ci
            .iter()
            .find(|x| x.2 == 'C' && x.3.len() == conc_len)
            .expect("Concave corner not found in control")
            .3
            .clone();
        let tq = z.q.clone();

        println!(
            "\n== PARITY {} t0={} p={} control=[{}] elapsed={:.2}s ==",
            parity,
            t0,
            p,
            show_corners(&base_ci),
            t_start.elapsed().as_secs_f64()
        );

        // Locate the two constant-length walls adjacent to conc_word
        for r in 1..=p {
            let n = base_tk[r].0;
            if base_tk[r + p].0 != n || base_tk[r + 2 * p].0 != n {
                continue;
            }
            let is_in = base_tk[r].1 == conc_word;
            let is_out = base_tk[r - 1].1 == conc_word;
            if !is_in && !is_out {
                continue;
            }
            let side_name = if is_in { "IN(X->C)" } else { "OUT(C->X)" };
            let before_len = base_tk[r - 1].1.len();
            let after_len = base_tk[r].1.len();
            let c0 = base_tk[r].2 + 32 * (n / 2);
            let dv = tq[c0 + 32] as isize - tq[c0] as isize;
            let c0_pos = tq[c0] as usize;

            let mut cells: Vec<usize> = tq[c0 - 32..c0 + 64].iter().map(|&x| x as usize).collect();
            cells.sort();
            cells.dedup();
            let js = combos(&cells, 3);

            // Writer search: 160,000 steps (~14 laps on B27_w30)
            #[derive(Debug)]
            enum WSearch {
                Highway,
                Healed,
                Chaos(usize), // max word len in last 3
                Writer(Vec<usize>, Vec<Vec<u8>>, Vec<usize>), // (len_seq, last_2_words, flips)
            }

            let ws = par2(&b, &js, |wk, q| {
                wk.reset(&b, q);
                if let Some(_) = wk.run_until(160_000) {
                    return WSearch::Highway;
                }
                let toks = tokens(&wk.w, &v);
                let extra: Vec<(usize, &Vec<u8>)> = toks
                    .iter()
                    .filter(|tok| !bw.contains(&tok.1))
                    .map(|tok| (tok.2, &tok.1))
                    .collect();
                if extra.is_empty() || extra.last().unwrap().0 < 120_000 {
                    return WSearch::Healed;
                }
                if extra.len() < 4 {
                    return WSearch::Chaos(extra.iter().map(|x| x.1.len()).max().unwrap_or(0));
                }
                let max_last3 = extra.iter().rev().take(3).map(|x| x.1.len()).max().unwrap();
                if max_last3 > 1000 {
                    return WSearch::Chaos(max_last3);
                }
                let lens: Vec<usize> = extra.iter().map(|x| x.1.len()).collect();
                let tail2: Vec<Vec<u8>> = extra
                    .iter()
                    .rev()
                    .take(2)
                    .map(|x| x.1.clone())
                    .collect();
                WSearch::Writer(lens, tail2, q.clone())
            });

            let mut n_hw = 0usize;
            let mut n_healed = 0usize;
            let mut n_chaos = 0usize;
            let mut n_raw_writers = 0usize;
            let mut by_seq: BTreeMap<Vec<usize>, Vec<usize>> = BTreeMap::new();
            let mut by_canon: BTreeMap<Vec<usize>, (Vec<usize>, Vec<Vec<u8>>)> = BTreeMap::new();
            let mut chaos_all: Vec<Vec<usize>> = Vec::new();

            for (idx, res) in ws.into_iter().enumerate() {
                match res {
                    WSearch::Highway => n_hw += 1,
                    WSearch::Healed => n_healed += 1,
                    WSearch::Chaos(_ml) => {
                        n_chaos += 1;
                        chaos_all.push(js[idx].clone());
                    }
                    WSearch::Writer(lens, tail2, q) => {
                        n_raw_writers += 1;
                        by_seq.entry(lens.clone()).or_insert_with(|| q.clone());
                        let cq = canon_writer_mod_dv(&q, c0_pos, dv);
                        by_canon.entry(cq).or_insert((lens, tail2));
                    }
                }
            }

            // Verify whether any chaos@160k case settles into a non-highway or late scar
            let mut chaos_hw = 0usize;
            let mut chaos_nonhw = Vec::new();
            if !chaos_all.is_empty() {
                let cres = par2(&b, &chaos_all, |wk, q| {
                    let (r, ci, _toks) = wk.run_classified(&b, q, &v, 2_500_000, 5_000_000);
                    (r, ci, wk.w.len())
                });
                for (q, (r, ci, st)) in chaos_all.iter().zip(cres) {
                    if r == Res::Highway {
                        chaos_hw += 1;
                    } else {
                        chaos_nonhw.push((
                            r,
                            show_corners(&ci),
                            st,
                            q.iter().map(|&x| rc_of(x)).collect::<Vec<_>>(),
                        ));
                    }
                }
            }

            println!(
                "--- wall r={} {} V={} ({}->{}) win_cells={} combos(1..3)={} | hw={} healed={} chaos={} (resolved hw={} nonhw={}) raw_writers={} distinct_mod_dv={} distinct_seq={} [{:.2}s]",
                r,
                side_name,
                n,
                before_len,
                after_len,
                cells.len(),
                js.len(),
                n_hw,
                n_healed,
                n_chaos,
                chaos_hw,
                chaos_nonhw.len(),
                n_raw_writers,
                by_canon.len(),
                by_seq.len(),
                t_start.elapsed().as_secs_f64()
            );
            for (cr, cci, cst, crc) in &chaos_nonhw {
                println!(
                    "    *** CHAOS@160k NON-HIGHWAY: {:?} steps={} flips={:?} corners=[{}]",
                    cr, cst, crc, cci
                );
                writeln!(
                    non_hw_log,
                    "CLASS=chaos160k_{:?} REACHED=check parity={} t0={} wall={} scars=0 desc=chaos160k steps={} flips={:?} corners=[{}]",
                    cr, parity, t0, side_name, cst, crc, cci
                )
                .unwrap();
            }

            // Collect canonical writers (deduplicated mod dv)
            let writers: Vec<(Vec<usize>, Vec<usize>)> = by_canon
                .into_iter()
                .map(|(cq, (lens, _tail2))| (cq, lens))
                .collect();
            for (wi, (cq, lens)) in writers.iter().enumerate() {
                println!(
                    "    writer[{}] flips(rc)={:?} len_seq({} laps)={:?}",
                    wi,
                    cq.iter().map(|&x| rc_of(x)).collect::<Vec<_>>(),
                    lens.len(),
                    &lens[..lens.len().min(12)]
                );
            }
            if mode == "writers" || writers.is_empty() {
                continue;
            }

            let w_flips: Vec<Vec<usize>> = writers.iter().map(|x| x.0.clone()).collect();
            let nw = w_flips.len();

            // Build collision jobs: (num_scars, desc, placements)
            let mut jobs: Vec<(usize, String, Vec<(usize, isize)>)> = Vec::new();
            let hw = (n as isize / 2) - 4; // for n=30: -11..=11 (distances 4..=26 V from corner)
            // 1) Single scars at all positions -hw..=hw for EVERY distinct writer mod dv
            for i in 0..nw {
                for d in -hw..=hw {
                    jobs.push((1, format!("w{}@{}", i, d), vec![(i, d)]));
                }
            }
            // 2) Pairs of scars at spacings s = 0..=12 V (all ordered writer pairs, up to 12 writers)
            let nw_pair = nw.min(12);
            for i in 0..nw_pair {
                for j in 0..nw_pair {
                    for s in 0..=12isize {
                        if s == 0 && i >= j {
                            continue;
                        }
                        let d1 = -(s / 2);
                        let d2 = s - (s / 2);
                        jobs.push((
                            2,
                            format!("w{}@{}+w{}@{}(sp={})", i, d1, j, d2, s),
                            vec![(i, d1), (j, d2)],
                        ));
                    }
                }
            }
            // 3) Optional triples if mode == "full3"
            if mode == "full3" {
                let nw3 = nw.min(4);
                for i in 0..nw3 {
                    for j in 0..nw3 {
                        for k in 0..nw3 {
                            for &d1 in &[1isize, 2, 3, 4, 6] {
                                for &d2 in &[1isize, 2, 3, 4, 6] {
                                    jobs.push((
                                        3,
                                        format!("w{}@{}+w{}@0+w{}@{}", i, -d1, j, k, d2),
                                        vec![(i, -d1), (j, 0), (k, d2)],
                                    ));
                                }
                            }
                        }
                    }
                }
            }

            let m1 = 2_500_000usize;
            let m2 = 6_000_000usize;
            let results = par2(&b, &jobs, |wk, (_ns, _desc, pl)| {
                let f = xor_shifted(&w_flips, pl, dv);
                if f.is_empty() {
                    return (
                        Res::Other,
                        vec![],
                        ScarMetrics {
                            scar_laps: 0,
                            init_v: 999,
                            min_v: 999,
                            conc_seen_before: 0,
                            tail_sig: vec![],
                        },
                        f,
                        0usize,
                    );
                }
                let (res, ci, toks) = wk.run_classified(&b, &f, &v, m1, m2);
                let met = analyze_scar_run(&toks, &bw, &conc_word, is_in);
                (res, ci, met, f, wk.w.len())
            });

            let mut cl_all: BTreeMap<(usize, String), usize> = BTreeMap::new();
            let mut cl_reach: BTreeMap<(usize, String), usize> = BTreeMap::new();
            let mut cl_noreach: BTreeMap<(usize, String), usize> = BTreeMap::new();
            let mut hw_sigs: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
            let mut non_hw_summary: BTreeMap<String, (usize, usize, String)> = BTreeMap::new();

            for ((ns, desc, _pl), (res, ci, met, f, steps_run)) in jobs.iter().zip(results) {
                let reached = met.min_v <= 4 && met.scar_laps >= 1;
                let cls_name = match &res {
                    Res::Highway => "highway",
                    Res::Reg(j) if j == bj => "original_spiral_absorbed",
                    Res::Reg(_) => "new_regular_spiral",
                    Res::Transient(_) => "transient_unsettled",
                    Res::Other => "other",
                    Res::Edge => "edge",
                };
                *cl_all.entry((*ns, cls_name.to_string())).or_default() += 1;
                *grand_counts.entry((*ns, cls_name.to_string())).or_default() += 1;
                if reached {
                    *cl_reach.entry((*ns, cls_name.to_string())).or_default() += 1;
                    *grand_reached.entry((*ns, cls_name.to_string())).or_default() += 1;
                    if res == Res::Highway {
                        *hw_sigs.entry(met.tail_sig.clone()).or_default() += 1;
                    }
                } else {
                    *cl_noreach.entry((*ns, cls_name.to_string())).or_default() += 1;
                    *grand_not_reached.entry((*ns, cls_name.to_string())).or_default() += 1;
                }

                if res != Res::Highway {
                    let f_rc: Vec<(isize, isize)> = f.iter().map(|&x| rc_of(x)).collect();
                    let ci_str = show_corners(&ci);
                    let new_words: Vec<String> = ci
                        .iter()
                        .filter(|x| !bw.contains(&x.3))
                        .map(|x| format!("{}{}={}", x.2, x.3.len(), sw(&x.3)))
                        .collect();
                    writeln!(
                        non_hw_log,
                        "CLASS={} REACHED={} parity={} t0={} wall={} scars={} desc={} scar_laps={} init_v={} min_v={} conc_before={} steps={} flips={:?} corners=[{}] new_words=[{}]",
                        cls_name,
                        reached,
                        parity,
                        t0,
                        side_name,
                        ns,
                        desc,
                        met.scar_laps,
                        met.init_v,
                        met.min_v,
                        met.conc_seen_before,
                        steps_run,
                        f_rc,
                        ci_str,
                        new_words.join(";")
                    )
                    .unwrap();
                    let key = format!("{}(reached={}) [{}]", cls_name, reached, ci_str);
                    let entry = non_hw_summary.entry(key).or_insert((
                        0,
                        met.min_v,
                        format!(
                            "t0={} {} {} scar_laps={} init_v={} min_v={} flips={:?}",
                            t0, side_name, desc, met.scar_laps, met.init_v, met.min_v, f_rc
                        ),
                    ));
                    entry.0 += 1;
                }
            }
            non_hw_log.flush().unwrap();

            println!(
                "    SWEEP DONE jobs={} [{:.2}s]",
                jobs.len(),
                t_start.elapsed().as_secs_f64()
            );
            for ((ns, cls), cnt) in &cl_all {
                let rc = cl_reach.get(&(*ns, cls.clone())).copied().unwrap_or(0);
                let nrc = cl_noreach.get(&(*ns, cls.clone())).copied().unwrap_or(0);
                println!(
                    "      scars={} {:<26} total={:<5} reached_corner={:<5} not_reached={:<5}",
                    ns, cls, cnt, rc, nrc
                );
            }
            println!(
                "      distinct highway-at-corner signatures: {} (top 6: {:?})",
                hw_sigs.len(),
                hw_sigs.iter().take(6).collect::<Vec<_>>()
            );
            if !non_hw_summary.is_empty() {
                println!("      *** NON-HIGHWAY RESULTS ***");
                for (k, (cnt, _mv, ex)) in &non_hw_summary {
                    println!("        {}x {} | ex: {}", cnt, k, ex);
                }
            }
        }

        // Advance exactly 1 lap for the other parity
        let lap_steps = base_tk[1 + p].2 - base_tk[1].2;
        b.go(lap_steps, &mut w_warm);
        t0 += lap_steps;
    }

    println!("\n=== GRAND TOTALS ({}) [{:.2}s] ===", board_path, t_start.elapsed().as_secs_f64());
    for ((ns, cls), cnt) in &grand_counts {
        let rc = grand_reached.get(&(*ns, cls.clone())).copied().unwrap_or(0);
        let nrc = grand_not_reached.get(&(*ns, cls.clone())).copied().unwrap_or(0);
        println!(
            "  scars={} {:<26} total={:<5} reached_corner={:<5} not_reached={:<5}",
            ns, cls, cnt, rc, nrc
        );
    }
}
