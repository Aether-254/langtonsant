use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Instant;

const V_STR: &str = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const DIRS: [(i32, i32); 4] = [(1, 0), (0, -1), (-1, 0), (0, 1)]; // 0:+x, 1:-y, 2:-x, 3:+y

// Normalized state with ant translated to (0, 0):
// - m_minus_fant: M - f_ant in 0..=B
// - dir: 0..=3
// - diags: B+1 diagonals, index i corresponds to f_rel = i (so f - f_ant = i - (B - m_minus_fant))
//   Each diagonal is a sorted Vec of (y_rel: i16, code: u8) where code = 1 + (req << 1) + flip in 1..=4.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct State {
    m_minus_fant: u8,
    dir: u8,
    diags: Vec<Vec<(i16, u8)>>,
}

impl State {
    fn diag_satisfied(cells: &[(i16, u8)]) -> bool {
        // cells are sorted by y_rel ascending.
        // Note: on a fixed diagonal f = y - x, x = y - f, so cx > x <=> cy > y,
        // and (cx - x) % 2 == 0 <=> (cy - y) % 2 == 0!
        let mut xor_even = 0u8;
        let mut xor_odd = 0u8;
        for &(y, code) in cells.iter().rev() {
            let v = code - 1;
            let req = (v >> 1) & 1;
            let fl = v & 1;
            let parity = (y & 1) != 0;
            let acc = if parity { xor_odd } else { xor_even };
            if acc != req {
                return false;
            }
            if parity {
                xor_odd ^= fl;
            } else {
                xor_even ^= fl;
            }
        }
        true
    }

    // Try advancing one step with turn `t` (0 = R, 1 = L) under bounds (b, max_span)
    // where max_span = max allowed (max_y - min_y + 1) on any diagonal.
    // Returns None if inconsistent revisit, H violated, B violated, or finalized diagonal failed.
    fn step(&self, t: u8, b: usize, max_span: i16, check_final: bool) -> Option<State> {
        let m_minus_fant = self.m_minus_fant as usize;
        // Ant is currently at (0, 0), so f_ant = 0, and M = m_minus_fant.
        // Active diagonals are f in [M - B, M] = [m_minus_fant - B, m_minus_fant].
        // Index of current ant diagonal f = 0 is `cur_idx = B - m_minus_fant`.
        let cur_idx = b - m_minus_fant;

        let mut new_diags = self.diags.clone();
        // Visit cell (0, 0) on diagonal cur_idx (y_rel = 0)
        {
            let diag = &mut new_diags[cur_idx];
            match diag.binary_search_by_key(&0i16, |&(y, _)| y) {
                Ok(pos) => {
                    let v = diag[pos].1 - 1;
                    let req = (v >> 1) & 1;
                    let fl = v & 1;
                    let expected = req ^ fl;
                    if t != expected {
                        return None;
                    }
                    let new_fl = fl ^ 1;
                    diag[pos].1 = 1 + (req << 1) + new_fl;
                }
                Err(pos) => {
                    let new_code = 1 + (t << 1) + 1; // req = t, flip = 1
                    diag.insert(pos, (0, new_code));
                    // Check H constraint on this diagonal
                    let min_y = diag[0].0;
                    let max_y = diag[diag.len() - 1].0;
                    if max_y - min_y + 1 > max_span {
                        return None;
                    }
                }
            }
        }

        // Turn and move
        let nd = if t == 0 {
            (self.dir + 1) & 3
        } else {
            (self.dir + 3) & 3
        };
        let (dx, dy) = DIRS[nd as usize];
        let df = dy - dx; // +1 or -1

        // New ant f is df (in old coords). Old M was m_minus_fant.
        let mut new_m = m_minus_fant as i32;
        if df > new_m {
            // M increases by +1! (since df <= 1 and new_m >= 0, df > new_m iff new_m == 0 && df == 1)
            debug_assert_eq!(df, 1);
            debug_assert_eq!(new_m, 0);
            if check_final {
                // Diagonal 0 (f = old_M - B) is scrolling off and becoming final!
                if !Self::diag_satisfied(&new_diags[0]) {
                    return None;
                }
            }
            new_diags.remove(0);
            new_diags.push(Vec::new());
            new_m = 1;
        }

        // Check B constraint: new_m - df <= B
        let new_m_minus_fant = new_m - df;
        if new_m_minus_fant > b as i32 {
            return None;
        }
        debug_assert!(new_m_minus_fant >= 0);

        // Translate all y_rel by -dy so new ant is at (0, 0)
        if dy != 0 {
            let dy16 = dy as i16;
            for diag in &mut new_diags {
                for cell in diag.iter_mut() {
                    cell.0 -= dy16;
                }
            }
        }

        Some(State {
            m_minus_fant: new_m_minus_fant as u8,
            dir: nd,
            diags: new_diags,
        })
    }
}

fn steady_wall_state(start_dir: u8, b: usize, max_span: i16) -> State {
    let mut v_turns = [0u8; 32];
    for (i, ch) in V_STR.bytes().enumerate() {
        v_turns[i] = if ch == b'R' { 0 } else { 1 };
    }
    let mut st = State {
        m_minus_fant: 0,
        dir: start_dir,
        diags: vec![Vec::new(); b + 1],
    };
    // Warm up for 25 periods (without finality check for first 5 periods to bypass empty-start boundary)
    for period in 0..25 {
        for i in 0..32 {
            st = st
                .step(v_turns[i], b, max_span, period >= 5)
                .expect("V wall failed step!");
        }
    }
    // Verify it is an exact 32-cycle!
    let snap = st.clone();
    for i in 0..32 {
        st = st
            .step(v_turns[i], b, max_span, true)
            .expect("V wall failed cycle check!");
    }
    assert_eq!(st, snap, "V wall did not reach exact 32-cycle!");
    snap
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let b: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(3);
    let max_span: i16 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5);
    let max_states: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(2_000_000);

    let t0 = Instant::now();
    let vin0 = steady_wall_state(3, b, max_span); // incoming wall: dir=+y
    let vout0 = steady_wall_state(0, b, max_span); // outgoing wall: dir=+x

    // Collect full 32-cycles of V_in and V_out
    let mut v_turns = [0u8; 32];
    for (i, ch) in V_STR.bytes().enumerate() {
        v_turns[i] = if ch == b'R' { 0 } else { 1 };
    }
    let mut vin_cycle = Vec::new();
    {
        let mut s = vin0.clone();
        for i in 0..32 {
            vin_cycle.push(s.clone());
            s = s.step(v_turns[i], b, max_span, true).unwrap();
        }
    }
    let mut vout_cycle = Vec::new();
    {
        let mut s = vout0.clone();
        for i in 0..32 {
            vout_cycle.push(s.clone());
            s = s.step(v_turns[i], b, max_span, true).unwrap();
        }
    }

    // Forward BFS from vin0
    let mut id_map: HashMap<State, usize> = HashMap::new();
    let mut states: Vec<State> = Vec::new();
    let mut edges: Vec<[Option<usize>; 2]> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    id_map.insert(vin0.clone(), 0);
    states.push(vin0.clone());
    edges.push([None, None]);
    queue.push_back(0);

    let mut hit_cap = false;
    while let Some(u) = queue.pop_front() {
        let st = states[u].clone();
        for t in 0..=1u8 {
            if let Some(nst) = st.step(t, b, max_span, true) {
                let v = if let Some(&id) = id_map.get(&nst) {
                    id
                } else {
                    if states.len() >= max_states {
                        hit_cap = true;
                        continue;
                    }
                    let id = states.len();
                    id_map.insert(nst.clone(), id);
                    states.push(nst);
                    edges.push([None, None]);
                    queue.push_back(id);
                    id
                };
                edges[u][t as usize] = Some(v);
            }
        }
    }

    println!(
        "BFS (B={}, max_span={} [max_y-min_y<={}]): states={}, hit_cap={}, elapsed={:.3}s",
        b,
        max_span,
        max_span - 1,
        states.len(),
        hit_cap,
        t0.elapsed().as_secs_f64()
    );

    let vout_id = match id_map.get(&vout0) {
        Some(&id) => id,
        None => {
            println!("vout0 NOT reached!");
            return;
        }
    };

    // Build reverse adjacency and backward BFS from vout_id
    let n = states.len();
    let mut rev_adj: Vec<Vec<(usize, u8)>> = vec![Vec::new(); n];
    for u in 0..n {
        for t in 0..=1u8 {
            if let Some(v) = edges[u][t as usize] {
                rev_adj[v].push((u, t));
            }
        }
    }

    let mut can_reach_vout = vec![false; n];
    let mut bq = VecDeque::new();
    can_reach_vout[vout_id] = true;
    bq.push_back(vout_id);
    while let Some(v) = bq.pop_front() {
        for &(u, _) in &rev_adj[v] {
            if !can_reach_vout[u] {
                can_reach_vout[u] = true;
                bq.push_back(u);
            }
        }
    }

    let good_nodes: Vec<usize> = (0..n).filter(|&u| can_reach_vout[u]).collect();
    let mut good_edges = 0usize;
    let mut branch_nodes = Vec::new();
    for &u in &good_nodes {
        let mut outs = Vec::new();
        for t in 0..=1u8 {
            if let Some(v) = edges[u][t as usize] {
                if can_reach_vout[v] {
                    good_edges += 1;
                    outs.push((t, v));
                }
            }
        }
        if outs.len() > 1 {
            branch_nodes.push((u, outs));
        }
    }

    let vin_ids: HashSet<usize> = vin_cycle.iter().filter_map(|s| id_map.get(s).copied()).collect();
    let vout_ids: HashSet<usize> = vout_cycle.iter().filter_map(|s| id_map.get(s).copied()).collect();

    println!(
        "Trimmed automaton (reachable from V_in AND can reach V_out): {} states, {} edges, {} branching states",
        good_nodes.len(),
        good_edges,
        branch_nodes.len()
    );

    // Map vin_cycle phase and vout_cycle phase for printing
    let mut vin_phase: HashMap<usize, usize> = HashMap::new();
    for (p, s) in vin_cycle.iter().enumerate() {
        if let Some(&id) = id_map.get(s) {
            vin_phase.insert(id, p);
        }
    }
    let mut vout_phase: HashMap<usize, usize> = HashMap::new();
    for (q, s) in vout_cycle.iter().enumerate() {
        if let Some(&id) = id_map.get(s) {
            vout_phase.insert(id, q);
        }
    }

    // Print all branching states and trace each branch until next branching state or V_in/V_out!
    let branch_set: HashSet<usize> = branch_nodes.iter().map(|&(u, _)| u).collect();
    let mut special: HashSet<usize> = branch_set.clone();
    // Also mark any node with in-degree > 1 inside Good as special!
    let mut in_deg = vec![0usize; n];
    for &u in &good_nodes {
        for t in 0..=1u8 {
            if let Some(v) = edges[u][t as usize] {
                if can_reach_vout[v] {
                    in_deg[v] += 1;
                }
            }
        }
    }
    for &u in &good_nodes {
        if in_deg[u] > 1 {
            special.insert(u);
        }
    }

    println!("Special nodes (in_deg>1 or out_deg>1 in Good): {}", special.len());
    let mut special_sorted: Vec<usize> = special.iter().copied().collect();
    special_sorted.sort();
    for &u in &special_sorted {
        let label_u = if let Some(&p) = vin_phase.get(&u) {
            format!("V_in[{}]", p)
        } else if let Some(&q) = vout_phase.get(&u) {
            format!("V_out[{}]", q)
        } else {
            format!("S{}", u)
        };
        for t in 0..=1u8 {
            if let Some(mut v) = edges[u][t as usize] {
                if !can_reach_vout[v] {
                    continue;
                }
                let mut word = String::new();
                word.push(if t == 0 { 'R' } else { 'L' });
                while !special.contains(&v) {
                    // Must have out_deg == 1 in Good
                    let mut next = None;
                    for nt in 0..=1u8 {
                        if let Some(w) = edges[v][nt as usize] {
                            if can_reach_vout[w] {
                                next = Some((nt, w));
                            }
                        }
                    }
                    let (nt, w) = next.unwrap();
                    word.push(if nt == 0 { 'R' } else { 'L' });
                    v = w;
                }
                let label_v = if let Some(&p) = vin_phase.get(&v) {
                    format!("V_in[{}]", p)
                } else if let Some(&q) = vout_phase.get(&v) {
                    format!("V_out[{}]", q)
                } else {
                    format!("S{}", v)
                };
                println!("  {} --({}) [len={}]--> {}", label_u, word, word.len(), label_v);
            }
        }
    }
}
