"""Independent check of moving joints (Python sets of cells; shares no code with forward.rs or dfs.rs).

A long wall is drawn from its picture: a clean right half, a few given columns, a clean left half that may
be shifted. The ant is put back to the right end after every lap, as a corner would do: any start that keeps
the parity of x + y + heading and settles on the clean step word is accepted. For every lap the program
prints between which columns the step word is not the clean one, and it compares the board around the joint
with the board one repeat earlier, shifted by the drift.
usage: verify_mover.py CASE LAPS     (cases in cases.txt)"""
import sys, os
WALLS = {"V": (["XX..", "XXXX", "XX.."], 32, 2, 2), "24": (["XX..", "....", "..XX"], 24, 1, 3), "3": (["XXXX"] * 3, 20, 1, 1),
         "R": (["XXXX"], 4, 1, 1)}      # R: one line, the wall on the ant's right. Drawn mirrored (x -> -x), so the turns are swapped
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]

MIRROR = False
def lap(black, x, y, h, goal, limit=60000):
    b, word, xs = set(black), [], []
    while x > goal:
        q = (x, y) in b; word.append(q); xs.append(x); b ^= {(x, y)}
        h = (h + (3 if q != MIRROR else 1)) % 4; x += STEP[h][0]; y += STEP[h][1]
        if len(word) > limit or abs(y) > 900: return None
    return b, word, xs

def board(wall, cols, phase, dx, dy, length):
    """cols[x] = mask, bit k = row k-8 relative to the top row of the right half."""
    lt, rt = (wall.split("/") * 2)[:2]; b = set()                              # wall "24/3": left half 24, right half 3
    for x in range(-length, length):
        if 0 <= x < len(cols): b |= {(x, k - 8) for k in range(20) if cols[x] >> k & 1}; continue
        u, v, rows = (x - phase - dx, dy, WALLS[lt][0]) if x < 0 else (x - phase, 0, WALLS[rt][0])
        b |= {(x, v - j) for j, r in enumerate(rows) if r[u % 4] == "X"}
    return b

def run(wall, cols, phase, dx, dy, laps, length=700, show=True):
    return laps_of(wall, board(wall, cols, phase, dx, dy, length), laps, length, show)

def laps_of(wall, b, laps, length, show=False, parity=None):
    global MIRROR; MIRROR = wall == "R"
    _, U, up, a = WALLS[wall.split("/")[-1]]; UL = WALLS[wall.split("/")[0]][1]; hist = []
    for n in range(laps):
        edge, goal, t, best = length - 40 - 6 * n, -length + 40 + 6 * n, up * n, None
        for v in (-1, 0, 1):
            for al in range(4):
                for h in range(4):
                    x, y = edge - al, t + v
                    if parity is not None and (x + y + h) % 2 != parity: continue
                    r = lap(b, x, y, h, edge - 100)
                    if r is None: continue
                    w = r[1]; reg = next((i for i in range(0, len(w) - 6 * U, U // 4) if w[i:-U] == w[i + U:]), None)
                    if reg is None or any(((c, t + up) in r[0]) != ((c - a, t) in b) for c in range(edge - 60, edge - 40)): continue
                    if max(q for c, q in r[0] if edge - 60 <= c < edge - 40) != t + up: continue
                    if best is None or reg < best[0]: best = reg, x, y, h
        if not best: return hist, "no start"
        _, x, y, h = best; parity = (x + y + h) % 2; r = lap(b, x, y, h, goal)
        if r is None: return hist, "wall destroyed"
        b, w, xs = r
        i = next(k for k, c in enumerate(xs) if c < edge - 100); j = i          # end of the clean run from the right
        while j < len(w) and w[j] == w[j - U]: j += 1
        k = len(w)                                                            # start of the clean run to the left
        while k > UL and w[k - 1] == w[k - 1 - UL]: k -= 1
        k -= UL
        if k > len(w) - 5 * UL: return hist, "left end not periodic"
        hist.append((xs[j], xs[k], k - j, "".join("RL"[q] for q in w[j - U:k + UL]), b))
        if show: print(f"lap {n+1}: clean word breaks at column {xs[j]}, returns at column {xs[k]}, {k-j} steps between")
    return hist, "ok"

def same(b0, b1, x0, x1, shift, depth_top, depth):
    """b1 is b0 shifted by `shift`, on columns x0..x1 and the `depth` rows below depth_top (rows of b0)."""
    f = lambda b, sx, sy: {(x - sx, y - sy) for x, y in b if x0 <= x - sx <= x1 and depth_top - depth < y - sy <= depth_top + 9}
    return f(b0, 0, 0) == f(b1, *shift)

if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    for l in open(os.path.join(here, "cases.txt")):
        f = l.split("#")[0].split()
        if not f or sys.argv[1] not in (f[0], "all"): continue
        name, wall, phase, dx, dy, m, s = f[0], f[1], *map(int, f[2:7]); cols = [int(v) for v in f[7].split(",")]; up = WALLS[wall.split("/")[-1]][2]
        print("==", name, "wall", wall, "expected: repeats every", m, "laps with shift", s)
        hist, end = run(wall, cols, phase, dx, dy, int(sys.argv[2])); n = len(hist) - m - 1
        good = [same(hist[i][4], hist[i + m][4], hist[i][1] - 60, hist[i][0] + 60, (s, up * m), up * (i + 1), 12) for i in range(n + 1)] if n > 0 else []
        print(end, "| board around the joint (60 columns on each side, top 12 rows) equals the board", m, "laps before, shifted by", (s, up * m), ": from lap", next((i + 1 for i in range(len(good)) if all(good[i:])), None), "to", len(good))
