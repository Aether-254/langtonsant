// Finite bands: a few black lines of length L above each other with random ends, and the ant somewhere on them.
//   ./bands SECONDS SEED [CAP]
// Along lines the ant can run both ways (E4 to the east, L20a and L20b to the west), so it may go to and fro and push the
// band outwards. Every run ends in the highway (the last 2080 turns have period 104 and move by (+-2,+-2)) or is unresolved
// at CAP steps. A crossing is a way from the left third of the band to the right third or back.
const N: i32 = 3000;
const DX: [i32; 4] = [0, 1, 0, -1];
const DY: [i32; 4] = [1, 0, -1, 0];
fn at(x: i32, y: i32) -> usize { ((y + N / 2) * N + x + N / 2) as usize }
fn main() {
    let arg: Vec<u64> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let (seconds, mut rng, cap) = (arg[0], arg[1] * 0x9E3779B97F4A7C15 + 1, *arg.get(2).unwrap_or(&1_000_000) as usize);
    let mut next = move || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
    let mut cell = vec![0u8; (N * N) as usize];
    let mut log: Vec<u32> = vec![];
    let mut turns: Vec<u8> = vec![];
    let clock = std::time::Instant::now();
    let (mut trials, mut best, mut hist, mut open) = (0u64, 0usize, std::collections::BTreeMap::<usize, u64>::new(), 0u64);
    while trials % 256 != 0 || clock.elapsed().as_secs() < seconds {
        trials += 1;
        for i in log.drain(..) { cell[i as usize] = 0; }
        turns.clear();
        let len = 24 + (next() % 50) as i32;
        let rows = 1 + (next() % 7) as i32;
        let mut black = std::collections::BTreeSet::new();
        let mut lines = 0u32;
        for r in 0..rows { if r == 0 || next() % 8 < 5 { lines |= 1 << r; let (a, b) = ((next() % 4) as i32, (next() % 4) as i32); for x in a..len - b { black.insert((x, -r)); } } }
        for end in 0..2 { let size = (next() % 5) as i32; let share = next() % 32;
            for x in -size..=size { for y in -rows - 1..=2 { if (next() >> 20) % 64 < share { let p = (if end == 0 { x } else { len + x }, y); if !black.remove(&p) { black.insert(p); } } } } }
        for &(x, y) in &black { let i = at(x, y); cell[i] = 1; log.push(i as u32); }
        let start = (len / 2 + (next() % 2) as i32, 1 - (next() % (rows + 2) as u64) as i32, (next() % 4) as usize);
        let (mut x, mut y, mut d) = start;
        let (mut side, mut cross, mut why) = (0, 0usize, 0);
        'run: while turns.len() < cap {
            for _ in 0..2600 {
                let k = at(x, y); let c = cell[k];
                cell[k] = c ^ 1; log.push(k as u32); turns.push(c ^ 1);
                d = (d + 3 + 2 * (c ^ 1) as usize) & 3; x += DX[d]; y += DY[d];
                if x * 3 < len { if side == 2 { cross += 1; } side = 1; } else if x * 3 > 2 * len { if side == 1 { cross += 1; } side = 2; }
                if x.abs() > N / 2 - 3 || y.abs() > N / 2 - 3 { why = 1; break 'run; }
            }
            let n = turns.len();
            if turns[n - 2080..] == turns[n - 2184..n - 104] {
                let (mut a, mut b, mut e) = (0, 0, 0);
                for &r in &turns[n - 104..] { e = (e + 3 + 2 * r as usize) & 3; a += DX[e]; b += DY[e]; }
                if a.abs() == 2 && b.abs() == 2 { why = 2; break; }
            }
        }
        *hist.entry(cross / 5 * 5).or_default() += 1;
        if why != 2 { open += 1; }
        if cross > best || why != 2 {
            best = best.max(cross);
            println!("trial {trials}: {} after {} steps, {cross} crossings, length {len}, lines {lines:b} (lowest bit = top), ant {start:?}, black {}", ["CAP", "LEFT THE BOARD", "highway"][why], turns.len(),
                black.iter().map(|(x, y)| format!("{x} {y}")).collect::<Vec<_>>().join(" "));
        }
    }
    println!("# {trials} bands in {seconds} s, cap {cap}: {open} without a highway; crossings (in fives): {hist:?}");
}
