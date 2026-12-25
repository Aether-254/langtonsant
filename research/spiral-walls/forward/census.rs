// Census of walls that repeat after any number of laps.   ./census S D [maxnodes] [variants] [minrise] [seconds]
//
// A node is a wall: S columns, repeated; its D top rows, each cell black, white or unknown; white above. The ant's parity
// x+y+heading is even (moving one column right swaps the parity, so this fixes the wall up to moves by two columns).
// An edge is one lap: the ant is put somewhere on the wall, falls into a periodic run along it, and leaves a new wall.
// With minrise = 1 only laps that gain at least one row are used.
// Reading an unknown cell splits the node in two, so all walls are covered. Cycles of the graph are the walls that repeat.
use std::collections::{BTreeMap, HashMap};
const W: i32 = 4096;
const H: i32 = 96;
const UP: i32 = 24; // rows above the wall
const CAP: usize = 4000;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
type Node = (u64, u64); // known, black; bit r*S+x, row r counted downwards from the top black row
type Edge = (u32, u32, i32, bool, u32, [i8; 4]); // from, to, rows gained, west?, turn word, start of the ant (x, y, heading, variant)
enum Out { Split(usize), Fail(usize), Run(Node, i32, bool, String) }
struct Sim { s: i32, depth: i32, stamp: Vec<u32>, col: Vec<bool>, id: u32, turns: Vec<bool>, fails: [u64; 6] }
const WHY: [&str; 6] = ["left upwards", "deeper than D", "step cap", "period multiplied", "wall gone", "sides"];

impl Sim {
    fn go(&mut self, n: Node, x0: i32, y0: i32, d0: usize, variant: u8) -> Out {
        let s = self.s;
        self.id += 1;
        self.turns.clear();
        let (mut x, mut y, mut d) = (x0, y0, d0);
        // records: for both directions the times at which the ant first is j*S columns away
        let mut rec: [Vec<(usize, i32, usize)>; 2] = [vec![], vec![]];
        let mut back: [Vec<i32>; 2] = [vec![0], vec![0]]; // largest way back during each interval
        let mut far = [x0, x0]; // least and greatest column
        while self.turns.len() < CAP {
            if y >= UP { return Out::Fail(0); }
            if -y >= self.depth { return Out::Fail(1); }
            let a = ((UP - y) * W + x + W / 2) as usize;
            let c = if self.stamp[a] == self.id { self.col[a] } else if y > 0 { false }
                else if variant == 1 && x > x0 + 1 || variant == 2 && x < x0 - 1 { false } else {
                    let b = ((-y) * s + x.rem_euclid(s)) as usize;
                    if n.0 >> b & 1 == 0 { return Out::Split(b); }
                    n.1 >> b & 1 == 1 };
            self.stamp[a] = self.id;
            self.col[a] = !c;
            self.turns.push(!c);
            d = if c { (d + 3) % 4 } else { (d + 1) % 4 };
            x += DX[d]; y += DY[d];
            for side in 0..2 {
                let dist = if side == 0 { x0 - x } else { x - x0 };
                let best = if side == 0 { x0 - far[0] } else { far[1] - x0 };
                if dist <= best { let b = back[side].last_mut().unwrap(); *b = (*b).max(best - dist); continue; }
                far[side] = x;
                if dist % s != 0 { continue; }
                let t = self.turns.len();
                rec[side].push((t, y, d));
                back[side].push(0);
                if let Some(o) = self.periodic(n, side, &rec[side], &back[side], far[side], variant) { return o; }
                if dist > W / 2 - 200 { return Out::Fail(2); }
            }
        }
        Out::Fail(2)
    }
    fn periodic(&self, n: Node, side: usize, rec: &[(usize, i32, usize)], back: &[i32], far: i32, _v: u8) -> Option<Out> {
        let (s, k) = (self.s, rec.len());
        for p in 1..=4usize {
            if k < 3 * p + 1 { return None; }
            let (a, b, c) = (rec[k - 1], rec[k - 1 - p], rec[k - 1 - 2 * p]);
            if (a.1, a.2) != (b.1, b.2) || a.0 - b.0 != b.0 - c.0 { continue; }
            let len = a.0 - b.0;
            // back[j] is the interval that ends with record j; the last entry has just been opened
            let mut m = 3;
            let mut way = 0;
            loop {
                if k < m * p + 1 || rec[k - 1].0 < m * len || rec[k - 1 - m * p].0 != a.0 - m * len { break; }
                way = way.max(*back[k - m * p..k].iter().max().unwrap());
                if m as i32 * p as i32 * s >= way + 2 * p as i32 * s { // regular for long enough
                    let e = a.0;
                    if self.turns[e - (m - 1) * len..e] != self.turns[e - m * len..e - len] { break; }
                    if p > 1 { return Some(Out::Fail(3)); }
                    return Some(self.wall(n, side, far, way, &self.turns[e - len..e]));
                }
                m += 1;
            }
        }
        None
    }
    fn wall(&self, n: Node, side: usize, far: i32, way: i32, word: &[bool]) -> Out {
        let s = self.s;
        // colour of the new wall: 0 white, 1 black, 2 unknown
        let cell = |xc: i32, y: i32| -> u8 {
            let base = if side == 0 { far + way + 1 } else { far - way - s };
            let x = base + (xc - base).rem_euclid(s);
            let a = ((UP - y) * W + x + W / 2) as usize;
            if self.stamp[a] == self.id { return self.col[a] as u8; }
            if y > 0 { return 0; }
            if -y >= self.depth { return 2; }
            let b = ((-y) * s + x.rem_euclid(s)) as usize;
            if n.0 >> b & 1 == 0 { 2 } else { (n.1 >> b & 1) as u8 }
        };
        let mut top = UP - 1;
        loop {
            if -top >= self.depth { return Out::Fail(4); }
            let mut any = false;
            for x in 0..s { match cell(x, top) { 1 => any = true, 2 => return Out::Split(((-top) * s + x) as usize), _ => {} } }
            if any { break; }
            top -= 1;
        }
        let shift = top.rem_euclid(2);
        let (mut known, mut black) = (0u64, 0u64);
        for r in 0..self.depth { for x in 0..s {
            let c = cell(x - shift, top - r);
            let b = r * s + x;
            if c < 2 { known |= 1 << b; }
            if c == 1 { black |= 1 << b; }
        } }
        let w: String = word.iter().map(|&t| if t { 'R' } else { 'L' }).collect();
        Out::Run(canon((known, black), s, self.depth), top, side == 0, w)
    }
}
fn canon(n: Node, s: i32, depth: i32) -> Node {
    let full = if s == 64 { !0 } else { (1u64 << s) - 1 };
    let mv = |v: u64, t: i32| (0..depth).fold(0u64, |a, r| { let w = v >> (r * s) & full; a | ((w << t | w >> (s - t)) & full) << (r * s) });
    (0..s / 2).map(|i| if i == 0 { n } else { (mv(n.0, 2 * i), mv(n.1, 2 * i)) }).min().unwrap()
}
fn rot(w: &str) -> String {
    let n = w.len(); let ww = format!("{w}{w}");
    let r = (0..n).map(|i| &ww[i..i + n]).max().unwrap();
    let q = (1..=n).find(|q| n % q == 0 && r[*q..] == r[..n - q]).unwrap();
    if q == n { r.into() } else { format!("({})^{}", &r[..q], n / q) }
}
fn show(n: Node, s: i32, d: i32) -> String {
    let mut v: Vec<String> = (0..d).map(|r| (0..s).map(|x| { let b = r * s + x;
        if n.0 >> b & 1 == 0 { '?' } else if n.1 >> b & 1 == 1 { 'X' } else { '.' } }).collect()).collect();
    while v.last().map_or(false, |l| l.chars().all(|c| c == '?')) { v.pop(); }
    v.join("/")
}
fn main() {
    let arg: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let (s, depth) = (arg[0] as i32, arg[1] as i32);
    let maxn = *arg.get(2).unwrap_or(&3_000_000);
    let variants = *arg.get(3).unwrap_or(&3) as u8;
    let minrise = arg.get(4).map_or(-99, |&a| a as i32);
    assert!(s % 2 == 0 && s * depth <= 64 && depth < H - UP);
    let mut sim = Sim { s, depth, stamp: vec![0; (W * H) as usize], col: vec![false; (W * H) as usize], id: 0, turns: vec![], fails: [0; 6] };
    let mut ids: HashMap<Node, u32> = HashMap::new();
    let mut nodes: Vec<Node> = vec![];
    let mut edges: Vec<Edge> = vec![];
    let mut words: HashMap<String, u32> = HashMap::new();
    let mut list: Vec<String> = vec![];
    let row = (1u64 << s) - 1;
    for b in 1..=row { let n = canon((row, b), s, depth); if !ids.contains_key(&n) { ids.insert(n, nodes.len() as u32); nodes.push(n); } }
    let mut i = 0;
    let mut runs = 0u64;
    let (clock, seconds) = (std::time::Instant::now(), *arg.get(5).unwrap_or(&usize::MAX) as u64);
    while i < nodes.len() && nodes.len() < maxn && clock.elapsed().as_secs() < seconds {
        let mut stack: Vec<Node> = vec![];
        let mut seen = std::collections::HashSet::new();
        for y in -(depth - 1)..=1 { for x in 0..s { for d in 0..4usize { for v in 0..variants {
            if (x + y + d as i32).rem_euclid(2) != 0 { continue; }
            stack.push(nodes[i]);
            while let Some(n) = stack.pop() {
                match sim.go(n, x, y, d, v) {
                    Out::Split(b) => { stack.push((n.0 | 1 << b, n.1)); stack.push((n.0 | 1 << b, n.1 | 1 << b)); }
                    Out::Fail(w) => sim.fails[w] += 1,
                    Out::Run(m, h, west, w) => {
                        runs += 1;
                        if h < minrise { continue; }
                        let w = rot(&w);
                        let k = *words.entry(w).or_insert_with_key(|w| { list.push(w.clone()); list.len() as u32 - 1 });
                        let j = *ids.entry(m).or_insert_with(|| { nodes.push(m); nodes.len() as u32 - 1 });
                        if seen.insert((j, h, west, k)) { edges.push((i as u32, j, h, west, k, [x as i8, y as i8, d as i8, v as i8])); }
                    }
                }
            }
        } } } }
        i += 1;
        if i % 20000 == 0 { eprintln!("{i} of {} nodes, {} edges, {} words", nodes.len(), edges.len(), list.len()); }
    }
    println!("# S={s} D={depth} variants={variants} minrise={minrise}: {} nodes, {} expanded{}, {} edges, {} runs, {} turn words", nodes.len(), i,
        if i == nodes.len() { " (queue empty)" } else { " (STOPPED BY A CAP, NOT EXHAUSTIVE)" }, edges.len(), runs, list.len());
    println!("# starts that gave no lap: {}", (0..5).map(|k| format!("{} {}", WHY[k], sim.fails[k])).collect::<Vec<_>>().join(", "));
    for (name, keep) in [("west", 1u8), ("east", 2), ("both directions", 3)] {
        let e: Vec<&Edge> = edges.iter().filter(|e| keep >> (if e.3 { 0 } else { 1 }) & 1 == 1).collect();
        let comp = scc(nodes.len(), &e.iter().map(|e| (e.0, e.1)).collect::<Vec<_>>());
        // edges inside a component, by first node
        let mut inner: Vec<&Edge> = e.into_iter().filter(|e| comp[e.0 as usize] == comp[e.1 as usize]).collect();
        inner.sort_by_key(|e| (e.0, e.1));
        let mut start = vec![0usize; nodes.len() + 1];
        for e in &inner { start[e.0 as usize + 1] += 1; }
        for i in 0..nodes.len() { start[i + 1] += start[i]; }
        let out = |n: u32| &inner[start[n as usize]..start[n as usize + 1]];
        // cycles of one, two and three laps that gain rows, grouped by their turn words
                type Groups<'a> = BTreeMap<(usize, Vec<(String, i32, bool)>), (Vec<&'a Edge>, u64)>;
        fn add<'a>(groups: &mut Groups<'a>, list: &[String], keep: u8, c: Vec<&'a Edge>) {
            if c.iter().map(|e| e.2).sum::<i32>() <= 0 || keep == 3 && c.iter().all(|e| e.3 == c[0].3) { return; }
            let k = c.len();
            let (key, r) = (0..k).map(|r| ((0..k).map(|i| { let e = c[(i + r) % k]; (prim(&list[e.4 as usize]), e.2, e.3) }).collect::<Vec<_>>(), r)).min().unwrap();
            if k > 1 && key.iter().all(|x| *x == key[0]) { return; }
            groups.entry((k, key)).or_insert_with(|| ((0..k).map(|i| c[(i + r) % k]).collect(), 0)).1 += 1;
        }
        let mut groups: Groups = BTreeMap::new();
        let three = inner.len() < 400_000;
        for &a in &inner {
            if a.1 == a.0 { add(&mut groups, &list, keep, vec![a]); continue; }
            for &b in out(a.1) {
                if b.1 == a.0 { if a.0 < b.0 { add(&mut groups, &list, keep, vec![a, b]); } continue; }
                if three && a.0 < b.0 && a.0 < b.1 && b.1 != b.0 { for &c in out(b.1) { if c.1 == a.0 { add(&mut groups, &list, keep, vec![a, b, c]); } } }
            }
        }
        println!("== {name}: {} laps inside components; cycles of up to {} laps that gain rows, by turn words: {}", inner.len(), if three { 3 } else { 2 }, groups.len());
        for ((k, _), (c, n)) in groups {
            println!("{k} laps ({n} walls)");
            for e in c {
                let w = &list[e.4 as usize];
                let p = prim(w); let m = if p.len() == w.len() { 1 } else { w[w.find(")^").unwrap() + 2..].parse::<i32>().unwrap() };
                println!("  {} steps {} squares {} +{} rows | {} -> {} | start {:?} | {}", p.len(), s / m, if e.3 { "west" } else { "east" }, e.2, show(nodes[e.0 as usize], s, depth), show(nodes[e.1 as usize], s, depth), e.5, p);
            }
        }
    }
}
fn prim(w: &str) -> String { w.find(")^").map_or(w.to_string(), |k| w[1..k].to_string()) }
/// Strongly connected components (Tarjan, without recursion).
fn scc(n: usize, edges: &[(u32, u32)]) -> Vec<u32> {
    let mut start = vec![0usize; n + 1];
    for e in edges { start[e.0 as usize + 1] += 1; }
    for i in 0..n { start[i + 1] += start[i]; }
    let mut to = vec![0u32; edges.len()]; let mut at = start.clone();
    for e in edges { to[at[e.0 as usize]] = e.1; at[e.0 as usize] += 1; }
    let (mut idx, mut low, mut comp) = (vec![0u32; n], vec![0u32; n], vec![u32::MAX; n]);
    let (mut t, mut c, mut st, mut call) = (0, 0, vec![], vec![]);
    for r in 0..n { if idx[r] != 0 { continue; }
        call.push((r, start[r])); t += 1; idx[r] = t; low[r] = t; st.push(r);
        while let Some(&(v, p)) = call.last() {
            if p < start[v + 1] {
                call.last_mut().unwrap().1 += 1;
                let w = to[p] as usize;
                if idx[w] == 0 { t += 1; idx[w] = t; low[w] = t; st.push(w); call.push((w, start[w])); }
                else if comp[w] == u32::MAX { low[v] = low[v].min(idx[w]); }
            } else {
                call.pop();
                if let Some(&(u, _)) = call.last() { low[u] = low[u].min(low[v]); }
                if low[v] == idx[v] { loop { let w = st.pop().unwrap(); comp[w] = c; if w == v { break; } } c += 1; }
            }
        }
    }
    comp
}
