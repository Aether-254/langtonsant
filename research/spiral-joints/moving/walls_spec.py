"""Writes walls.spec: one line per reproducible wall, in the form forward.rs reads.

Frame: the ant travels towards -x with the outside of the wall at +y. For the wall that lies on the
ant's right the picture is mirrored (x -> -x) and the ant's turns are swapped (flag 1).
Columns are 64-bit masks, bit 40 = top black row of the clean wall. `shift a b` = one lap moves the
wall by (a mod px, b). `start` = (x mod px, bit, heading) at the first arrival in a new column, with
the masks of the 2*B+1 columns around the ant at that moment (template).
Needs https://github.com/nasqret/langton (path of its tools directory as argument)."""
import sys; sys.path.insert(0, sys.argv[1])
import walls as W
B, L, TOP = 60, W.LENGTH, 40
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]

def run(black, x, y, h, mir, goal):
    b, tr = set(black), []
    while x > goal:
        q = (x, y) in b; tr.append((x, y, h, q)); b ^= {(x, y)}
        h = (h + (3 if q != mir else 1)) % 4; x += STEP[h][0]; y += STEP[h][1]
        if len(tr) > 60000 or abs(y) > 200: return None
    return b, tr

def top(b): return max(y for x, y in b if 300 <= x < 400)
def mask(b, x, t): return sum(1 << (y - t + TOP) for y in range(t - TOP, t + 23) if (x, y) in b)

for name, steps, way, rows in W.WALLS:
    mir, wide = way == "east", len(rows[0])
    b = {((-x if mir else x) + L if mir else x, -j) for j, r in enumerate(rows) for x in range(L) if r[x % wide] == "X"}
    hist, par, goal = [], None, 40
    for lap in range(14):
        best = None
        for up in (-1, 0, 1):
            for al in range(wide):
                for h in range(4):
                    x, y = L - 40 - 20 * lap - al, top(b) + up
                    if par is not None and (x + y + h) % 2 != par: continue
                    r = run(b, x, y, h, mir, goal + 14 * lap)
                    if not r or W.period([q for *_, q in r[1]]) != steps: continue
                    if top(r[0]) <= top(b): continue
                    w = [q for *_, q in r[1]]; i = len(w) - steps
                    while i and w[i - 1] == w[i - 1 + steps]: i -= 1
                    if best is None or i < best[0]: best = i, r, (x + y + h) % 2
        i, r, par = best; hist.append((b, r)); b = r[0]
    # steady state: last laps
    b0, (b1, tr) = hist[-2]; t0, t1 = top(b0), top(b1)
    px = next(p for p in (1, 2, 4, 8, 12, 16) if all(mask(b0, x, t0) == mask(b0, x + p, t0) for x in range(300, 380)))
    i = next(i for i, s in enumerate(tr) if s[0] == 380 and i > 0 and s[0] < min(q[0] for q in tr[:i]))
    adv = tr[i][0] - tr[i + steps][0]; assert adv % px == 0 and tr[i][1:] == tr[i + steps][1:], (adv, px)
    # one recorded start per lap, all at the same phase of the word; the lap shift follows from it
    word = "".join("L" if q != mir else "R" for *_, q in tr[i:i + steps]); colours = [q for *_, q in tr[i:i + steps]]
    b2, (b3, tr2) = hist[-1]
    j = next(j for j in range(50, len(tr2)) if [q for *_, q in tr2[j:j + 2 * steps]] == colours * 2 and tr2[j][2] == tr[i][2] and tr2[j][0] < min(q[0] for q in tr2[:j]))
    px = max(px, 2)    # keep the parity of x + y
    a, up = (tr2[j][0] - tr[i][0]) % px, tr2[j][1] - tr[i][1]
    assert up == t1 - t0 and all(mask(b1, x + a, t1) == mask(b0, x, t0) for x in range(260, 380)), (a, up, t1 - t0)
    b = set(b0)
    for x, y, h, q in tr[:i]: b ^= {(x, y)}
    x, y, h = tr[i][:3]
    reads = [c[0] - x for c in tr[i:]]; back = max(reads); ahead = min(c[0] for c in tr[:i]) - x
    rb = [c[1] - t0 + TOP for c in tr[i:i + steps]]
    assert back <= 2 and ahead == 1 and (a + up) % 2 == 0
    P = [mask(b0, 300 - 300 % px + c, t0) for c in range(px)]
    T = [mask(b, x + c, t0) for c in range(-B, B + 1)]
    S = [sum((-1) ** (c + k) for k in range(64) if m >> k & 1) for c, m in enumerate(P)]
    print(name.replace(" ", "_").replace(",", ""), steps, int(mir), px, a, up, adv, x % px, y - t0 + TOP, h, B, *P, *T)
    print(f"{name}: period {px}, advance {adv}, lap shift ({a} mod {px}, {up}), backtrack {back}, rows read {min(rb)-TOP}..{max(rb)-TOP}, "
          f"column charges {S}, word {word}", file=sys.stderr)
