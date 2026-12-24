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

type J = (isize, Vec<u8>, Option<isize>);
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
    let n = t.len().saturating_sub(1);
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

    #[inline]
    fn step_exact(&mut self, n: usize) {
        for _ in 0..n {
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
    }

    #[inline]
    fn apply_more_flips(&mut self, f2: &[usize]) {
        for &x in f2 {
            self.flips.push(x);
            self.g.g[x] ^= 1;
        }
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
            self.step_exact(chunk);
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

    fn run_staggered(
        &mut self,
        b: &St,
        f0: &[usize],
        delay: usize,
        f1: &[usize],
        v: &[u8],
        m1: usize,
        m2: usize,
    ) -> (Res, Vec<CornerInfo>, Vec<Tok>) {
        self.reset(b, f0);
        if delay > 0 && !f1.is_empty() {
            self.step_exact(delay);
            self.apply_more_flips(f1);
        }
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

fn combos3(c: &[usize]) -> Vec<Vec<usize>> {
    let mut r = Vec::new();
    for i in 0..c.len() {
        for j in i + 1..c.len() {
            for l in j + 1..c.len() {
                r.push(vec![c[i], c[j], c[l]]);
            }
        }
    }
    r
}

fn sample4(c: &[usize], count: usize, seed: u64) -> Vec<Vec<usize>> {
    let mut s = seed;
    let mut rn = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s as usize
    };
    let n = c.len();
    let mut set: HashSet<[usize; 4]> = HashSet::with_capacity(count);
    while set.len() < count {
        let mut a = [c[rn() % n], c[rn() % n], c[rn() % n], c[rn() % n]];
        a.sort();
        if a[0] < a[1] && a[1] < a[2] && a[2] < a[3] {
            set.insert(a);
        }
    }
    let mut res: Vec<Vec<usize>> = set.into_iter().map(|a| a.to_vec()).collect();
    res.sort();
    res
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

fn canon_writer_mod_dv(flips: &[usize], c0_pos: usize, dv: isize) -> Vec<usize> {
    let (r0, c0) = rc_of(c0_pos);
    let (dr, dc) = {
        let p2 = rc_of((c0_pos as isize + dv) as usize);
        ((p2.0 - r0) / 4, (p2.1 - c0) / 4)
    };
    let min_proj = flips
        .iter()
        .map(|&idx| {
            let (r, c) = rc_of(idx);
            (r - r0) * dr + (c - c0) * dc
        })
        .min()
        .unwrap();
    let shift_v = min_proj.div_euclid(4);
    let mut res: Vec<usize> = flips
        .iter()
        .map(|&idx| (idx as isize - shift_v * dv) as usize)
        .collect();
    res.sort();
    res
}

fn shift_flips(flips: &[usize], d: isize, dv: isize) -> Vec<usize> {
    let mut r: Vec<usize> = flips.iter().map(|&c| (c as isize + dv * d) as usize).collect();
    r.sort();
    r
}

fn xor_merge(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut f = a.to_vec();
    for &c in b {
        if let Some(pos) = f.iter().position(|&x| x == c) {
            f.remove(pos);
        } else {
            f.push(c);
        }
    }
    f.sort();
    f
}

struct WallCtx {
    r: usize,
    is_in: bool,
    name: &'static str,
    n: usize,
    c0: usize,
    c0_pos: usize,
    dv: isize,
    c1: usize, // next lap same wall middle
    writers: Vec<(Vec<usize>, Vec<usize>)>, // (canon_flips, len_seq)
}

fn analyze_near_any(
    t: &[Tok],
    bw: &HashSet<Vec<u8>>,
    conc_word: &[u8],
    check_in: bool,
    check_out: bool,
) -> (usize, usize, usize) {
    // returns (scar_laps, init_v, min_v)
    let mut scar_laps = 0usize;
    let mut init_v = 999usize;
    let mut min_v = 999usize;
    let mut chaos = false;
    for i in 0..t.len() {
        if !bw.contains(&t[i].1) {
            let n = t[i].1.len();
            if n > 1000 {
                chaos = true;
                continue;
            }
            if chaos {
                continue;
            }
            let mut dist = 999usize;
            if check_in {
                if let Some(nxt) = t.get(i + 1) {
                    if nxt.1 == conc_word {
                        dist = dist.min(nxt.0);
                    }
                }
            }
            if check_out && i > 0 && t[i - 1].1 == conc_word {
                dist = dist.min(t[i].0);
            }
            if dist < 999 {
                scar_laps += 1;
                if init_v == 999 {
                    init_v = dist;
                }
                min_v = min_v.min(dist);
            }
        }
    }
    (scar_laps, init_v, min_v)
}

fn find_standard_writers(
    b: &St,
    tq: &[u32],
    base_tk: &[Tok],
    p: usize,
    bw: &HashSet<Vec<u8>>,
    conc_word: &[u8],
    v: &[u8],
    check_steps: usize,
    min_last_step: usize,
    min_extra_laps: usize,
) -> Vec<WallCtx> {
    let mut out = Vec::new();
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
        let name = if is_in { "IN(X->C)" } else { "OUT(C->X)" };
        let c0 = base_tk[r].2 + 32 * (n / 2);
        let c1 = base_tk[r + p].2 + 32 * (n / 2);
        let dv = tq[c0 + 32] as isize - tq[c0] as isize;
        let c0_pos = tq[c0] as usize;
        let mut cells: Vec<usize> = tq[c0 - 32..c0 + 64].iter().map(|&x| x as usize).collect();
        cells.sort();
        cells.dedup();
        let js = combos3(&cells);
        let ws = par2(b, &js, |wk, q| {
            wk.reset(b, q);
            if wk.run_until(check_steps).is_some() {
                return None;
            }
            let toks = tokens(&wk.w, v);
            let extra: Vec<(usize, usize)> = toks
                .iter()
                .filter(|tok| !bw.contains(&tok.1))
                .map(|tok| (tok.2, tok.1.len()))
                .collect();
            if extra.len() < min_extra_laps || extra.last().unwrap().0 < min_last_step {
                return None;
            }
            if extra.iter().rev().take(3).any(|x| x.1 > 1000) {
                return None;
            }
            Some((extra.iter().map(|x| x.1).collect::<Vec<_>>(), q.clone()))
        });
        let mut by_canon: BTreeMap<Vec<usize>, Vec<usize>> = BTreeMap::new();
        for x in ws.into_iter().flatten() {
            let cq = canon_writer_mod_dv(&x.1, c0_pos, dv);
            by_canon.entry(cq).or_insert(x.0);
        }
        let writers = by_canon.into_iter().collect();
        out.push(WallCtx {
            r,
            is_in,
            name,
            n,
            c0,
            c0_pos,
            dv,
            c1,
            writers,
        });
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let g_dir = &args[1];
    let f_dir = &args[2];
    let v: Vec<u8> = VS.bytes().map(|c| (c == b'L') as u8).collect();
    let t_start = Instant::now();
    let mut non_hw_log = BufWriter::new(File::create(format!("{}/deep_non_highway.log", g_dir)).unwrap());
    writeln!(
        non_hw_log,
        "# coord_convention=(row,col) 0-indexed board file"
    )
    .unwrap();

    // =========================================================================
    // PART 1: Diagnose the 10 not_reached single-scar runs on B27_w30
    // =========================================================================
    println!("=== PART 1: Diagnose B27_w30 single-scar not_reached runs ===");
    {
        let p27 = format!("{}/B27_w30.txt", g_dir);
        let (mut b, _) = load_board(&p27);
        let mut ww = Vec::new();
        b.go(200_000, &mut ww);
        let mut wk = Worker::new(&b);
        let (base_res, base_ci, base_tk) = wk.run_staggered(&b, &[], 0, &[], &v, 800_000, 800_000);
        let Res::Reg(ref bj) = base_res else { panic!() };
        let p = bj.len();
        let bw: HashSet<Vec<u8>> = bj.iter().map(|x| x.1.clone()).collect();
        let conc = base_ci.iter().find(|x| x.2 == 'C' && x.3.len() == 27).unwrap().3.clone();
        let tq = wk.q.clone();
        let walls = find_standard_writers(&b, &tq, &base_tk, p, &bw, &conc, &v, 160_000, 120_000, 4);
        for wc in &walls {
            for (wi, (wf, _)) in wc.writers.iter().enumerate() {
                for d in -11isize..=11 {
                    let f = shift_flips(wf, d, wc.dv);
                    let (res, _ci, toks) = wk.run_staggered(&b, &f, 0, &[], &v, 2_500_000, 2_500_000);
                    let (sl, iv, mv) = analyze_near_any(&toks, &bw, &conc, wc.is_in, !wc.is_in);
                    if !(mv <= 4 && sl >= 1) {
                        let nonbase: Vec<(usize, usize, usize)> = toks
                            .iter()
                            .filter(|t| !bw.contains(&t.1))
                            .take(6)
                            .map(|t| (t.2, t.0, t.1.len()))
                            .collect();
                        println!(
                            "  NOT_REACHED {} w{} d={:+} res={:?} steps={} scar_laps={} init_v={} min_v={} first_nonbase(step,V_before,len)={:?}",
                            wc.name, wi, d, res, wk.w.len(), sl, iv, mv, nonbase
                        );
                    }
                }
            }
        }
    }

    // =========================================================================
    // PART 2: Direct test on F/B27_long.txt (10 V constant walls)
    // =========================================================================
    println!("\n=== PART 2: Direct test on F/B27_long.txt (10 V constant walls) [{:.2}s] ===", t_start.elapsed().as_secs_f64());
    {
        let p_orig = format!("{}/B27_long.txt", f_dir);
        let (mut b, blk) = load_board(&p_orig);
        let mut ww = Vec::new();
        b.go(200_000, &mut ww);
        let mut t0 = 200_000usize;
        for parity in 0..2 {
            let mut wk = Worker::new(&b);
            let (base_res, base_ci, base_tk) = wk.run_staggered(&b, &[], 0, &[], &v, 800_000, 800_000);
            let Res::Reg(ref bj) = base_res else { panic!() };
            let p = bj.len();
            let bw: HashSet<Vec<u8>> = bj.iter().map(|x| x.1.clone()).collect();
            let conc = base_ci.iter().find(|x| x.2 == 'C' && x.3.len() == 27).unwrap().3.clone();
            let tq = wk.q.clone();
            println!(
                "  B27_long (black={}) parity={} t0={} control=[{}]",
                blk, parity, t0, show_corners(&base_ci)
            );
            // At 160k steps on 10V wall, scar already hit corner! Check both 55k (pre-collision) and 160k
            let walls_160 = find_standard_writers(&b, &tq, &base_tk, p, &bw, &conc, &v, 160_000, 120_000, 4);
            let walls_55 = find_standard_writers(&b, &tq, &base_tk, p, &bw, &conc, &v, 55_000, 35_000, 3);
            for (w160, w55) in walls_160.iter().zip(walls_55.iter()) {
                println!(
                    "    {} V={} writers@160k={} writers@55k={}",
                    w55.name, w55.n, w160.writers.len(), w55.writers.len()
                );
                for (wi, (wf, lens)) in w55.writers.iter().enumerate() {
                    println!(
                        "      w[{}] flips={:?} lens@55k={:?}",
                        wi,
                        wf.iter().map(|&x| rc_of(x)).collect::<Vec<_>>(),
                        lens
                    );
                }
                // Run single scars d in -2..=2 and pairs s in 0..=3 fitting on 10V wall
                let mut jobs = Vec::new();
                let wflips: Vec<Vec<usize>> = w55.writers.iter().map(|x| x.0.clone()).collect();
                for i in 0..wflips.len() {
                    for d in -2isize..=2 {
                        jobs.push((1usize, format!("w{}@{}", i, d), shift_flips(&wflips[i], d, w55.dv)));
                    }
                }
                for i in 0..wflips.len() {
                    for j in 0..wflips.len() {
                        for s in 0..=3isize {
                            if s == 0 && i >= j {
                                continue;
                            }
                            let f = xor_merge(
                                &shift_flips(&wflips[i], -(s / 2), w55.dv),
                                &shift_flips(&wflips[j], s - s / 2, w55.dv),
                            );
                            if !f.is_empty() {
                                jobs.push((2usize, format!("w{}+w{}(sp={})", i, j, s), f));
                            }
                        }
                    }
                }
                let res = par2(&b, &jobs, |wk, (_ns, _desc, f)| {
                    let (r, ci, toks) = wk.run_staggered(&b, f, 0, &[], &v, 2_500_000, 6_000_000);
                    let (sl, iv, mv) = analyze_near_any(&toks, &bw, &conc, w55.is_in, !w55.is_in);
                    (r, ci, sl, iv, mv, wk.w.len())
                });
                let mut cnt: BTreeMap<(usize, String, bool), usize> = BTreeMap::new();
                for ((ns, desc, f), (r, ci, sl, iv, mv, st)) in jobs.iter().zip(res) {
                    let reached = mv <= 4 && sl >= 1;
                    let cn = match &r {
                        Res::Highway => "highway",
                        Res::Reg(j) if j == bj => "original_spiral_absorbed",
                        Res::Reg(_) => "new_regular_spiral",
                        Res::Transient(_) => "transient",
                        Res::Other => "other",
                        Res::Edge => "edge",
                    };
                    *cnt.entry((*ns, cn.to_string(), reached)).or_default() += 1;
                    if r != Res::Highway {
                        let frc: Vec<_> = f.iter().map(|&x| rc_of(x)).collect();
                        writeln!(
                            non_hw_log,
                            "BOARD=B27_long CLASS={} REACHED={} parity={} t0={} wall={} scars={} desc={} sl={} iv={} mv={} steps={} flips={:?} corners=[{}]",
                            cn, reached, parity, t0, w55.name, ns, desc, sl, iv, mv, st, frc, show_corners(&ci)
                        ).unwrap();
                    }
                }
                println!("      B27_long sweep outcomes: {:?}", cnt);
            }
            let lap_steps = base_tk[1 + p].2 - base_tk[1].2;
            b.go(lap_steps, &mut ww);
            t0 += lap_steps;
        }
    }

    // =========================================================================
    // PART 3: Hunt for ANY new scar types on B27_w30 via:
    //   (3a) 2-lap 3-cell window (exhaustive)
    //   (3b) 100,000 sampled 4-cell flips in 3-V window (per wall)
    // =========================================================================
    println!("\n=== PART 3: Hunt for new scar types (2-lap 3-cell & 100k 4-cell) on B27_w30 [{:.2}s] ===", t_start.elapsed().as_secs_f64());
    let mut new_scar_flips: Vec<(bool, Vec<usize>, Vec<usize>)> = Vec::new(); // (is_in, flips, len_seq)
    {
        let p27 = format!("{}/B27_w30.txt", g_dir);
        let (mut b, _) = load_board(&p27);
        let mut ww = Vec::new();
        b.go(200_000, &mut ww);
        let mut wk = Worker::new(&b);
        let (base_res, base_ci, base_tk) = wk.run_staggered(&b, &[], 0, &[], &v, 800_000, 800_000);
        let Res::Reg(ref bj) = base_res else { panic!() };
        let p = bj.len();
        let bw: HashSet<Vec<u8>> = bj.iter().map(|x| x.1.clone()).collect();
        let conc = base_ci.iter().find(|x| x.2 == 'C' && x.3.len() == 27).unwrap().3.clone();
        let tq = wk.q.clone();
        let walls = find_standard_writers(&b, &tq, &base_tk, p, &bw, &conc, &v, 160_000, 120_000, 4);

        for wc in &walls {
            // (3a) 2-lap window: 2 V on lap 0 + 2 V on lap 1
            let mut c2: Vec<usize> = tq[wc.c0..wc.c0 + 64]
                .iter()
                .chain(tq[wc.c1..wc.c1 + 64].iter())
                .map(|&x| x as usize)
                .collect();
            c2.sort();
            c2.dedup();
            let js2 = combos3(&c2);
            let res2 = par2(&b, &js2, |wk, q| {
                wk.reset(&b, q);
                if wk.run_until(160_000).is_some() {
                    return None;
                }
                let toks = tokens(&wk.w, &v);
                let extra: Vec<(usize, usize)> = toks
                    .iter()
                    .filter(|tok| !bw.contains(&tok.1))
                    .map(|tok| (tok.2, tok.1.len()))
                    .collect();
                if extra.len() < 4 || extra.last().unwrap().0 < 120_000 {
                    return None;
                }
                if extra.iter().rev().take(3).any(|x| x.1 > 1000) {
                    return None;
                }
                let lens: Vec<usize> = extra.iter().map(|x| x.1).collect();
                Some((lens, q.clone()))
            });
            let mut tails_2lap: BTreeMap<Vec<usize>, (usize, Vec<usize>, Vec<usize>)> = BTreeMap::new();
            let mut w2_cnt = 0usize;
            for (lens, q) in res2.into_iter().flatten() {
                w2_cnt += 1;
                let tail: Vec<usize> = lens.iter().rev().take(4).rev().copied().collect();
                let ent = tails_2lap.entry(tail).or_insert((0, lens, q));
                ent.0 += 1;
            }
            println!(
                "  (3a) 2-lap 3-cell {}: cells={} trials={} writers={} distinct_tail4={}",
                wc.name, c2.len(), js2.len(), w2_cnt, tails_2lap.len()
            );
            for (tail, (cnt, lens, q)) in &tails_2lap {
                let is_88_152 = tail.iter().all(|&x| x == 88 || x == 152);
                println!(
                    "       tail={:?} count={} is_88_152={} ex_lens={:?} flips={:?}",
                    tail, cnt, is_88_152, &lens[..lens.len().min(12)], q.iter().map(|&x| rc_of(x)).collect::<Vec<_>>()
                );
                if !is_88_152 {
                    new_scar_flips.push((wc.is_in, q.clone(), lens.clone()));
                }
            }

            // (3b) 100,000 sampled 4-cell flips in 3-V window
            let mut c3v: Vec<usize> = tq[wc.c0 - 32..wc.c0 + 64].iter().map(|&x| x as usize).collect();
            c3v.sort();
            c3v.dedup();
            let js4 = sample4(&c3v, 100_000, if wc.is_in { 0x123456789abcdef1 } else { 0xfedcba9876543211 });
            let res4 = par2(&b, &js4, |wk, q| {
                wk.reset(&b, q);
                if wk.run_until(160_000).is_some() {
                    return None;
                }
                let toks = tokens(&wk.w, &v);
                let extra: Vec<(usize, usize)> = toks
                    .iter()
                    .filter(|tok| !bw.contains(&tok.1))
                    .map(|tok| (tok.2, tok.1.len()))
                    .collect();
                if extra.len() < 4 || extra.last().unwrap().0 < 120_000 {
                    return None;
                }
                if extra.iter().rev().take(3).any(|x| x.1 > 1000) {
                    return None;
                }
                let lens: Vec<usize> = extra.iter().map(|x| x.1).collect();
                Some((lens, q.clone()))
            });
            let mut tails_4c: BTreeMap<Vec<usize>, (usize, Vec<usize>, Vec<usize>)> = BTreeMap::new();
            let mut w4_cnt = 0usize;
            for (lens, q) in res4.into_iter().flatten() {
                w4_cnt += 1;
                let tail: Vec<usize> = lens.iter().rev().take(4).rev().copied().collect();
                let ent = tails_4c.entry(tail).or_insert((0, lens, q));
                ent.0 += 1;
            }
            println!(
                "  (3b) 4-cell sampled {}: cells={} trials={} writers={} distinct_tail4={} [{:.2}s]",
                wc.name, c3v.len(), js4.len(), w4_cnt, tails_4c.len(), t_start.elapsed().as_secs_f64()
            );
            for (tail, (cnt, lens, q)) in &tails_4c {
                let is_88_152 = tail.iter().all(|&x| x == 88 || x == 152);
                println!(
                    "       tail={:?} count={} is_88_152={} ex_lens={:?} flips={:?}",
                    tail, cnt, is_88_152, &lens[..lens.len().min(12)], q.iter().map(|&x| rc_of(x)).collect::<Vec<_>>()
                );
                if !is_88_152 {
                    new_scar_flips.push((wc.is_in, q.clone(), lens.clone()));
                }
            }
        }

        // If any non-(88/152) scar was found, immediately test it hitting C27 across d in -8..=8!
        if !new_scar_flips.is_empty() {
            println!("  *** TESTING {} NEW NON-(88/152) SCARS ON B27_w30 ***", new_scar_flips.len());
            for (idx, (is_in, q, _lens)) in new_scar_flips.iter().enumerate() {
                let wc = walls.iter().find(|w| w.is_in == *is_in).unwrap();
                for d in -8isize..=8 {
                    let f = shift_flips(q, d, wc.dv);
                    let (r, ci, toks) = wk.run_staggered(&b, &f, 0, &[], &v, 2_500_000, 6_000_000);
                    let (sl, iv, mv) = analyze_near_any(&toks, &bw, &conc, wc.is_in, !wc.is_in);
                    if r != Res::Highway {
                        let frc: Vec<_> = f.iter().map(|&x| rc_of(x)).collect();
                        println!(
                            "    NEW SCAR #{} {} d={:+} NON-HIGHWAY: {:?} sl={} iv={} mv={} steps={} flips={:?} corners=[{}]",
                            idx, wc.name, d, r, sl, iv, mv, wk.w.len(), frc, show_corners(&ci)
                        );
                        writeln!(
                            non_hw_log,
                            "BOARD=B27_w30 CLASS=newscar_{:?} REACHED={} parity=0 t0=200000 wall={} scars=1 desc=newscar{}@{} sl={} iv={} mv={} steps={} flips={:?} corners=[{}]",
                            r, mv <= 4 && sl >= 1, wc.name, idx, d, sl, iv, mv, wk.w.len(), frc, show_corners(&ci)
                        ).unwrap();
                    }
                }
            }
        }
    }

    // =========================================================================
    // PART 4 & 5: Staggered opposite-phase (half-V) scar pairs AND Bilateral (IN+OUT) collisions
    //             on BOTH B27_w30 (warm=200000) and B57_w30 (warm=204000)
    // =========================================================================
    for &(bname, conc_len, warm0) in &[
        ("B27_w30", 27usize, 200_000usize),
        ("B57_w30", 57usize, 204_000usize),
    ] {
        println!(
            "\n=== PART 4 & 5: Staggered half-V pairs & Bilateral IN+OUT on {} (warm={}) [{:.2}s] ===",
            bname, warm0, t_start.elapsed().as_secs_f64()
        );
        let bpath = format!("{}/{}.txt", g_dir, bname);
        let (mut b, _) = load_board(&bpath);
        let mut ww = Vec::new();
        b.go(warm0, &mut ww);
        let mut t0 = warm0;

        let mut tot_stag: BTreeMap<(String, bool), usize> = BTreeMap::new();
        let mut tot_bilat: BTreeMap<(String, bool), usize> = BTreeMap::new();

        for parity in 0..2 {
            let mut wk = Worker::new(&b);
            let (base_res, base_ci, base_tk) = wk.run_staggered(&b, &[], 0, &[], &v, 800_000, 800_000);
            let Res::Reg(ref bj) = base_res else { panic!() };
            let p = bj.len();
            let bw: HashSet<Vec<u8>> = bj.iter().map(|x| x.1.clone()).collect();
            let conc = base_ci.iter().find(|x| x.2 == 'C' && x.3.len() == conc_len).unwrap().3.clone();
            let tq = wk.q.clone();
            let lap_steps = base_tk[1 + p].2 - base_tk[1].2;

            // Find writers on parity (lap 0) AND parity+1 (lap 1, i.e., after lap_steps)
            let walls0 = find_standard_writers(&b, &tq, &base_tk, p, &bw, &conc, &v, 160_000, 120_000, 4);
            let mut b1 = b.clone();
            let mut ww1 = Vec::new();
            b1.go(lap_steps, &mut ww1);
            let mut wk1 = Worker::new(&b1);
            let (_r1, _ci1, tk1) = wk1.run_staggered(&b1, &[], 0, &[], &v, 800_000, 800_000);
            let tq1 = wk1.q.clone();
            let walls1 = find_standard_writers(&b1, &tq1, &tk1, p, &bw, &conc, &v, 160_000, 120_000, 4);

            // PART 4: Staggered pairs on each wall (scar1 at lap 0, scar2 at lap 1, d2 in -12..=12)
            for is_in in [true, false] {
                let w0 = walls0.iter().find(|w| w.is_in == is_in).unwrap();
                let w1 = walls1.iter().find(|w| w.is_in == is_in).unwrap();
                // (desc, f0, f1)
                let mut jobs: Vec<(String, Vec<usize>, Vec<usize>)> = Vec::new();
                for (i, (wf0, _)) in w0.writers.iter().enumerate() {
                    for (j, (wf1, _)) in w1.writers.iter().enumerate() {
                        for d2 in -12isize..=12 {
                            // Center pair roughly: shift both by -d2/2 so neither is too close to ends!
                            let sh0 = -(d2 / 2);
                            let sh1 = d2 - (d2 / 2);
                            let f0 = shift_flips(wf0, sh0, w0.dv);
                            let f1 = shift_flips(wf1, sh1, w1.dv);
                            jobs.push((format!("stag_w{}@{}+L1w{}@{}(d={:+})", i, sh0, j, sh1, d2), f0, f1));
                        }
                    }
                }
                let res = par2(&b, &jobs, |wk, (_desc, f0, f1)| {
                    let (r, ci, toks) = wk.run_staggered(&b, f0, lap_steps, f1, &v, 2_500_000, 6_000_000);
                    let (sl, iv, mv) = analyze_near_any(&toks, &bw, &conc, is_in, !is_in);
                    (r, ci, sl, iv, mv, wk.w.len())
                });
                let mut cl: BTreeMap<(String, bool), usize> = BTreeMap::new();
                for ((desc, f0, f1), (r, ci, sl, iv, mv, st)) in jobs.iter().zip(res) {
                    let reached = mv <= 4 && sl >= 1;
                    let cn = match &r {
                        Res::Highway => "highway",
                        Res::Reg(j) if j == bj => "original_spiral_absorbed",
                        Res::Reg(_) => "new_regular_spiral",
                        Res::Transient(_) => "transient",
                        Res::Other => "other",
                        Res::Edge => "edge",
                    };
                    *cl.entry((cn.to_string(), reached)).or_default() += 1;
                    *tot_stag.entry((cn.to_string(), reached)).or_default() += 1;
                    if r != Res::Highway {
                        let f0rc: Vec<_> = f0.iter().map(|&x| rc_of(x)).collect();
                        let f1rc: Vec<_> = f1.iter().map(|&x| rc_of(x)).collect();
                        println!(
                            "    *** STAGGERED NON-HIGHWAY {} p={} {} {}: {} reached={} sl={} iv={} mv={} steps={} f0={:?} f1(@+{})={:?} corners=[{}]",
                            bname, parity, w0.name, desc, cn, reached, sl, iv, mv, st, f0rc, lap_steps, f1rc, show_corners(&ci)
                        );
                        let new_words: Vec<String> = ci
                            .iter()
                            .filter(|x| !bw.contains(&x.3))
                            .map(|x| format!("{}{}={}", x.2, x.3.len(), sw(&x.3)))
                            .collect();
                        writeln!(
                            non_hw_log,
                            "BOARD={} MODE=staggered CLASS={} REACHED={} parity={} t0={} delay={} wall={} desc={} sl={} iv={} mv={} steps={} f0={:?} f1={:?} corners=[{}] new_words=[{}]",
                            bname, cn, reached, parity, t0, lap_steps, w0.name, desc, sl, iv, mv, st, f0rc, f1rc, show_corners(&ci), new_words.join(";")
                        ).unwrap();
                    }
                }
                println!("  [{} p={} {}] staggered pairs ({} jobs): {:?}", bname, parity, w0.name, jobs.len(), cl);
            }

            // PART 5: Bilateral IN + OUT collisions (same-lap AND 1-lap staggered)
            {
                let win0 = walls0.iter().find(|w| w.is_in).unwrap();
                let wout0 = walls0.iter().find(|w| !w.is_in).unwrap();
                let wout1 = walls1.iter().find(|w| !w.is_in).unwrap();
                let mut jobs: Vec<(String, Vec<usize>, usize, Vec<usize>)> = Vec::new();
                for (i, (fi, _)) in win0.writers.iter().enumerate() {
                    for (j, (fo0, _)) in wout0.writers.iter().enumerate() {
                        for d_out in -6isize..=6 {
                            let f = xor_merge(fi, &shift_flips(fo0, d_out, wout0.dv));
                            jobs.push((format!("bilat_same_in{}@0+out{}@{:+}", i, j, d_out), f, 0, vec![]));
                        }
                    }
                    for (j, (fo1, _)) in wout1.writers.iter().enumerate() {
                        for d_out in -6isize..=6 {
                            jobs.push((
                                format!("bilat_stag_in{}@0+L1out{}@{:+}", i, j, d_out),
                                fi.clone(),
                                lap_steps,
                                shift_flips(fo1, d_out, wout1.dv),
                            ));
                        }
                    }
                }
                let res = par2(&b, &jobs, |wk, (_desc, f0, delay, f1)| {
                    let (r, ci, toks) = wk.run_staggered(&b, f0, *delay, f1, &v, 2_500_000, 6_000_000);
                    let (sl, iv, mv) = analyze_near_any(&toks, &bw, &conc, true, true);
                    (r, ci, sl, iv, mv, wk.w.len())
                });
                let mut cl: BTreeMap<(String, bool), usize> = BTreeMap::new();
                for ((desc, f0, delay, f1), (r, ci, sl, iv, mv, st)) in jobs.iter().zip(res) {
                    let reached = mv <= 4 && sl >= 1;
                    let cn = match &r {
                        Res::Highway => "highway",
                        Res::Reg(j) if j == bj => "original_spiral_absorbed",
                        Res::Reg(_) => "new_regular_spiral",
                        Res::Transient(_) => "transient",
                        Res::Other => "other",
                        Res::Edge => "edge",
                    };
                    *cl.entry((cn.to_string(), reached)).or_default() += 1;
                    *tot_bilat.entry((cn.to_string(), reached)).or_default() += 1;
                    if r != Res::Highway {
                        let f0rc: Vec<_> = f0.iter().map(|&x| rc_of(x)).collect();
                        let f1rc: Vec<_> = f1.iter().map(|&x| rc_of(x)).collect();
                        println!(
                            "    *** BILATERAL NON-HIGHWAY {} p={} {}: {} reached={} sl={} iv={} mv={} steps={} f0={:?} delay={} f1={:?} corners=[{}]",
                            bname, parity, desc, cn, reached, sl, iv, mv, st, f0rc, delay, f1rc, show_corners(&ci)
                        );
                        writeln!(
                            non_hw_log,
                            "BOARD={} MODE=bilateral CLASS={} REACHED={} parity={} t0={} delay={} desc={} sl={} iv={} mv={} steps={} f0={:?} f1={:?} corners=[{}]",
                            bname, cn, reached, parity, t0, delay, desc, sl, iv, mv, st, f0rc, f1rc, show_corners(&ci)
                        ).unwrap();
                    }
                }
                println!("  [{} p={}] bilateral IN+OUT ({} jobs): {:?}", bname, parity, jobs.len(), cl);
            }

            b.go(lap_steps, &mut ww);
            t0 += lap_steps;
        }
        println!("  TOTAL {} staggered: {:?} | bilateral: {:?}", bname, tot_stag, tot_bilat);
    }

    non_hw_log.flush().unwrap();
    println!("\nALL DEEP EXPERIMENTS DONE in {:.2}s", t_start.elapsed().as_secs_f64());
}
