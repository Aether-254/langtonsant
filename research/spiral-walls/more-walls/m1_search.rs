// Fast exact 1-lap periodic wall search by horizontal period p, vertical span bound D, and exact step count N.
// Usage: m1_search_v2 <p_list_csv> <D> <N_min> <N_max>
// Example: m1_search_v2 2,4,6 7 4 48   (control)
//
// Exact optimizations over m1_search_orig.rs (100% mathematically equivalent):
// 1. Fixed arrays instead of heap Vec push/pop in DFS.
// 2. Unrolled even (horizontal move) / odd (vertical move) DFS steps with pre-recursion reachability checks.
// 3. Exact row-0 white pruning: physical cell (x,0) is white before the lap, so period 0 can only enter (x,0)
//    on black (t=0) at its first visit in period 0 if some earlier period j <= -1 visited physical (x,0),
//    which means period 0 must visit (x + q*s, 0) for some q >= 1 (either already visited or still reachable).

use std::collections::BTreeMap;
use std::time::Instant;

const W: usize = 128;
const OFF: i32 = 64;
const H: usize = 32;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];

struct State {
    n: usize,
    s: i32,
    depth: i32,
    cell: [u8; W * H],
    fc: [u8; W * H],
    count: [u8; W * H],
    first: [usize; 96],
    n_first: usize,
    word: [u8; 96],
    nodes: u64,
    closed: u64,
    found: BTreeMap<(usize, String, bool), (i32, Vec<(i32, i32)>, i32)>,
}

#[inline(always)]
fn run_exact(word: &[u8], s: i32) -> Option<(BTreeMap<(i32, i32), (u8, u32)>, i32)> {
    let mut pos = Vec::with_capacity(word.len());
    let (mut x, mut y, mut d) = (0i32, 0i32, 0usize);
    let mut min_y = 0i32;
    for &t in word {
        pos.push((x, y));
        if y < min_y {
            min_y = y;
        }
        d = (d + if t == 1 { 1 } else { 3 }) & 3;
        x += DX[d];
        y += DY[d];
    }
    if (x, y, d) != (s, 0, 0) {
        return None;
    }
    let m = s.abs();
    let mut v: BTreeMap<(i32, i32), Vec<(i32, usize, u8)>> = BTreeMap::new();
    for (i, &(px, py)) in pos.iter().enumerate() {
        let r = px.rem_euclid(m);
        let k = (px - r) / s;
        v.entry((r, py)).or_default().push((-k, i, word[i]));
    }
    let mut out = BTreeMap::new();
    for (c, mut l) in v {
        l.sort_unstable();
        if l.windows(2).any(|w| w[0].2 == w[1].2) {
            return None;
        }
        out.insert(c, (l[0].2 ^ 1, l.len() as u32));
    }
    if out.iter().any(|(&(_, py), &(col, _))| py == 0 && col != 0) {
        return None;
    }
    Some((out, 1 - min_y))
}

fn shifts(v: &BTreeMap<(i32, i32), (u8, u32)>, s: i32) -> Vec<(i32, i32)> {
    let m = s.abs();
    let low = v.keys().map(|c| c.1).min().unwrap();
    let mut res = Vec::new();
    for h in 1..=(1 - low) {
        for t in 0..m {
            if (t + h) % 2 != 0 {
                continue;
            }
            let ok = v.iter().all(|(&(x, y), &(col, _))| {
                let (mut sum, mut yy, mut xx) = (0u32, y + h, x + t);
                while yy <= 0 {
                    sum += v.get(&(xx.rem_euclid(m), yy)).map_or(0, |c| c.1);
                    yy += h;
                    xx += t;
                }
                (sum & 1) == col as u32
            });
            if ok {
                res.push((t, h));
            }
        }
    }
    res
}

#[inline(always)]
fn quick(st: &State) -> bool {
    let s = st.s;
    let m = s.abs();
    let same_row = |a: usize, b: i32| b >= 0 && (b as usize) < W * H && a / W == (b as usize) / W;
    let first = &st.first[..st.n_first];
    for &a in first {
        let mut b = a as i32 - s;
        while same_row(a, b) {
            if st.cell[b as usize] != 0 {
                if st.fc[b as usize] != st.cell[a] {
                    return false;
                }
                break;
            }
            b -= s;
        }
    }
    let mut v = [[(0u8, 0u8); 32]; 32];
    let mut low = 0usize;
    for &a in first {
        let x = (a % W) as i32 - OFF;
        let y = a / W;
        if y > low {
            low = y;
        }
        let e = &mut v[y][x.rem_euclid(m) as usize];
        e.1 += st.count[a];
        let mut b = a as i32 + s;
        let mut newest = true;
        while same_row(a, b) {
            if st.cell[b as usize] != 0 {
                newest = false;
                break;
            }
            b += s;
        }
        if newest {
            e.0 = st.fc[a];
        }
    }
    for x in 0..(m as usize) {
        if v[0][x].0 == 2 {
            return false;
        }
    }
    for h in 1..=(low as i32 + 1) {
        for t in 0..m {
            if (t + h) % 2 != 0 {
                continue;
            }
            let mut ok = true;
            'outer: for y in 0..=low {
                for x in 0..(m as usize) {
                    let e = v[y][x];
                    if e.1 == 0 {
                        continue;
                    }
                    let (mut n, mut yy, mut xx) = (0u8, y as i32 - h, x as i32 + t);
                    while yy >= 0 {
                        n += v[yy as usize][(xx % m) as usize].1;
                        yy -= h;
                        xx += t;
                    }
                    if (n & 1) != e.0 - 1 {
                        ok = false;
                        break 'outer;
                    }
                }
            }
            if ok {
                return true;
            }
        }
    }
    false
}

fn canon_primitive(w: &[u8]) -> Option<String> {
    let n = w.len();
    let mut best: Option<Vec<u8>> = None;
    for r in 0..n {
        let c: Vec<u8> = (0..n).map(|i| w[(r + i) % n]).collect();
        if r > 0 && c == w {
            return None;
        }
        if best.as_ref().map_or(true, |b| c > *b) {
            best = Some(c);
        }
    }
    Some(
        best.unwrap()
            .iter()
            .map(|&t| if t == 1 { 'R' } else { 'L' })
            .collect(),
    )
}

#[inline(always)]
fn row0_black_possible(st: &State, x: i32, nx: i32, rem_h_next: i32) -> bool {
    let s = st.s;
    let max_x = (st.n >> 1) as i32;
    let mut tx = x + s;
    if s > 0 {
        while tx <= max_x {
            if tx >= -max_x {
                if st.count[(tx + OFF) as usize] > 0 {
                    return true;
                }
                if (nx - tx).abs() + (tx - s).abs() <= rem_h_next {
                    return true;
                }
            }
            tx += s;
        }
    } else {
        while tx >= -max_x {
            if tx <= max_x {
                if st.count[(tx + OFF) as usize] > 0 {
                    return true;
                }
                if (nx - tx).abs() + (tx - s).abs() <= rem_h_next {
                    return true;
                }
            }
            tx += s;
        }
    }
    false
}

// Even step: d is 0 (North) or 2 (South); next move is horizontal (ny == y).
fn dfs_even(st: &mut State, x: i32, y: i32, d: usize, i: usize, rem_h: i32, rem_v: i32) {
    st.nodes += 1;
    if i == st.n {
        if x == st.s && y == 0 && d == 0 {
            st.closed += 1;
            if quick(st) {
                let w = &st.word[..st.n];
                if let Some(cw) = canon_primitive(w) {
                    if let Some((v, span_y)) = run_exact(w, st.s) {
                        let sh = shifts(&v, st.s);
                        if !sh.is_empty() {
                            st.found
                                .entry((st.n, cw, st.s < 0))
                                .or_insert((st.s, sh, span_y));
                        }
                    }
                }
            }
        }
        return;
    }
    let a = ((-y) as usize) * W + ((x + OFF) as usize);
    let c = st.cell[a];
    let rem_h_next = rem_h - 1;

    // t = 1 (R): requires c != 2 (not black)
    if c != 2 {
        let nd = d | 1; // 0->1 (E), 2->3 (W)
        let nx = x + if nd == 1 { 1 } else { -1 };
        if (nx - st.s).abs() <= rem_h_next {
            st.cell[a] = 2;
            st.word[i] = 1;
            st.count[a] += 1;
            if c == 0 {
                st.fc[a] = 1;
                st.first[st.n_first] = a;
                st.n_first += 1;
            }
            dfs_odd(st, nx, y, nd, i + 1, rem_h_next, rem_v);
            if c == 0 {
                st.n_first -= 1;
            }
            st.count[a] -= 1;
            st.cell[a] = c;
        }
    }

    // t = 0 (L): requires c != 1 (not white) and i != 0
    if c != 1 && i != 0 {
        let nd = (d + 3) & 3; // 0->3 (W), 2->1 (E)
        let nx = x + if nd == 1 { 1 } else { -1 };
        if (nx - st.s).abs() <= rem_h_next {
            if y != 0 || c != 0 || row0_black_possible(st, x, nx, rem_h_next) {
                st.cell[a] = 1;
                st.word[i] = 0;
                st.count[a] += 1;
                if c == 0 {
                    st.fc[a] = 2;
                    st.first[st.n_first] = a;
                    st.n_first += 1;
                }
                dfs_odd(st, nx, y, nd, i + 1, rem_h_next, rem_v);
                if c == 0 {
                    st.n_first -= 1;
                }
                st.count[a] -= 1;
                st.cell[a] = c;
            }
        }
    }
}

// Odd step: d is 1 (East) or 3 (West); next move is vertical (nx == x).
fn dfs_odd(st: &mut State, x: i32, y: i32, d: usize, i: usize, rem_h: i32, rem_v: i32) {
    st.nodes += 1;
    let a = ((-y) as usize) * W + ((x + OFF) as usize);
    let c = st.cell[a];
    let rem_v_next = rem_v - 1;

    // t = 1 (R): requires c != 2
    if c != 2 {
        let nd = (d + 1) & 3; // 1->2 (S), 3->0 (N)
        let ny = y + if nd == 0 { 1 } else { -1 };
        if ny <= 0 && -ny < st.depth && -ny <= rem_v_next {
            st.cell[a] = 2;
            st.word[i] = 1;
            st.count[a] += 1;
            if c == 0 {
                st.fc[a] = 1;
                st.first[st.n_first] = a;
                st.n_first += 1;
            }
            dfs_even(st, x, ny, nd, i + 1, rem_h, rem_v_next);
            if c == 0 {
                st.n_first -= 1;
            }
            st.count[a] -= 1;
            st.cell[a] = c;
        }
    }

    // t = 0 (L): requires c != 1
    if c != 1 {
        let nd = (d + 3) & 3; // 1->0 (N), 3->2 (S)
        let ny = y + if nd == 0 { 1 } else { -1 };
        if ny <= 0 && -ny < st.depth && -ny <= rem_v_next {
            if y != 0 || c != 0 || row0_black_possible(st, x, x, rem_h) {
                st.cell[a] = 1;
                st.word[i] = 0;
                st.count[a] += 1;
                if c == 0 {
                    st.fc[a] = 2;
                    st.first[st.n_first] = a;
                    st.n_first += 1;
                }
                dfs_even(st, x, ny, nd, i + 1, rem_h, rem_v_next);
                if c == 0 {
                    st.n_first -= 1;
                }
                st.count[a] -= 1;
                st.cell[a] = c;
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 4 {
        eprintln!("Usage: m1_search_v2 <p_csv> <D> <N_min> <N_max>");
        std::process::exit(1);
    }
    let ps: Vec<i32> = args[0].split(',').map(|s| s.parse().unwrap()).collect();
    let depth: i32 = args[1].parse().unwrap();
    let n_min: usize = args[2].parse().unwrap();
    let n_max: usize = args[3].parse().unwrap();
    assert!(depth >= 2 && depth <= 24 && n_max <= 80);

    let t0 = Instant::now();
    let mut all_found: BTreeMap<(usize, String, bool), (i32, Vec<(i32, i32)>, i32)> =
        BTreeMap::new();
    let mut total_nodes = 0u64;
    let mut total_closed = 0u64;

    for &p in &ps {
        assert!(p > 0 && p % 2 == 0 && p <= 24);
        let mut n = n_min;
        while n <= n_max {
            if n % 4 == 0 && n >= (2 * p) as usize {
                let tn = Instant::now();
                let mut n_nodes = 0u64;
                let mut n_new = 0usize;
                for &s in &[-p, p] {
                    let mut st = State {
                        n,
                        s,
                        depth,
                        cell: [0; W * H],
                        fc: [0; W * H],
                        count: [0; W * H],
                        first: [0; 96],
                        n_first: 0,
                        word: [0; 96],
                        nodes: 0,
                        closed: 0,
                        found: BTreeMap::new(),
                    };
                    let half = (n >> 1) as i32;
                    dfs_even(&mut st, 0, 0, 0, 0, half, half);
                    n_nodes += st.nodes;
                    total_nodes += st.nodes;
                    total_closed += st.closed;
                    for (k, v) in st.found {
                        if !all_found.contains_key(&k) {
                            n_new += 1;
                            println!(
                                "FOUND N={} p={} {} span_y={} shifts(along,rows)={:?} word={}",
                                k.0,
                                v.0.abs(),
                                if k.2 { "west" } else { "east" },
                                v.2,
                                v.1,
                                k.1
                            );
                            all_found.insert(k, v);
                        }
                    }
                }
                eprintln!(
                    "# p={} D={} N={}: {} nodes, {} new, {:.2}s (total {:.2}s)",
                    p,
                    depth,
                    n,
                    n_nodes,
                    n_new,
                    tn.elapsed().as_secs_f64(),
                    t0.elapsed().as_secs_f64()
                );
            }
            n += 4;
        }
    }
    println!(
        "# DONE ps={:?} D={} N={}..{}: {} total nodes, {} closed, {} unique primitive walls, {:.2}s",
        ps,
        depth,
        n_min,
        n_max,
        total_nodes,
        total_closed,
        all_found.len(),
        t0.elapsed().as_secs_f64()
    );
}
