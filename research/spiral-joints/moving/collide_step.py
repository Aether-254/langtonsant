"""Collisions in the V wall: a down-step (runs with the ant) meets a standing joint or the up-step U7 on its left;
the up-step (runs against the ant) meets a standing joint on its right.
Boards are put together from pieces taken out of steady runs, then simulated with verify_mover.laps_of.
Prints the parts of the last lap words that are not V: (number of steps, column where they start).
usage: collide_step.py [LAPS [NAME]]"""
import sys
import verify_mover as M
LAPS = int(sys.argv[1]) if len(sys.argv) > 1 else 60
VW = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; N = 700

def steady(cols, phase, dx, dy, n):
    """columns of the settled defect after n laps, relative to the right half: (x0, {x: rows below top}, dx, dy)"""
    h, e = M.run("V", cols, phase, dx, dy, n, length=400, show=False); assert e == "ok", e
    x1, x0, *_, b = h[-1]; off = phase + 2 * n; lo, hi = x0 - 12, x1 + 24
    return lo - off, hi - off, {(x - off, y - 2 * n) for x, y in b if lo <= x <= hi and y - 2 * n > -16}, dx, dy

def compose(pieces, gaps):
    """pieces from right to left; gaps: number of extra V periods between them."""
    b, right, ox, oy = set(), N, 0, 0
    for (lo, hi, cells, dx, dy), g in zip(pieces, gaps):
        k = 0
        while hi + ox + k >= right - 4 * g: k -= 4
        b |= {(x + ox + k, y + oy) for x, y in cells}
        fill(b, hi + ox + k + 1, right, ox, oy); right = lo + ox + k; ox, oy = ox + dx, oy + dy
    fill(b, -N, right, ox, oy); return b
def fill(b, x0, x1, ox, oy):
    for x in range(x0, x1):
        for j, r in enumerate(M.WALLS["V"][0]):
            if r[(x - ox) % 4] == "X": b.add((x, oy - j))
def parts(w):
    """lengths of the pieces that are not V, with the number of V between them"""
    r, i, last = [], 0, 0
    while True:
        i = w.find(VW, i)
        if i < 0: break
        k = 0
        while w.startswith(VW, i): i += 32; k += 1
        r += [i - 32 * k - last, "V%d" % k]; last = i
    return r + [len(w) - last]

if __name__ == "__main__":
    T = {l.split()[0]: l.split() for l in open("cases.txt") if l[0] in "SDU"}
    step = {k: steady([int(v) for v in t[7].split(",")], int(t[2]), int(t[3]), int(t[4]), 12) for k, t in T.items()}
    st = {}
    for name, cols, dx in (("44/76", [128, 96, 0, 0], 2), ("88/152", [192, 32, 256, 256], 0), ("120/120", [32, 480, 608, 256], 0)):
        for ph in range(4):
            for n in (6, 7):
                try: st[name, n % 2] = steady(cols, ph, dx, 0, n)
                except AssertionError: pass
    U = {n: steady([int(v) for v in T["U7"][7].split(",")], 1, 3, 7, n) for n in (12, 13)}
    runs = [(k + " + " + j, q, [S, J]) for k, S in sorted(step.items()) if k != "U7" for (j, q), J in sorted(st.items())]
    runs += [(j + " + U7", q, [J, U[12]]) for (j, q), J in sorted(st.items())]
    runs += [(k + " + U7", n - 12, [S, U[n]]) for k, S in sorted(step.items()) if k != "U7" for n in U]
    for name, q, pieces in runs:
        if len(sys.argv) > 2 and sys.argv[2] not in name: continue
        h, e = M.laps_of("V", compose(pieces, [50, 3]), LAPS, N)
        print(f"{name} (timing {q}): {e} after {len(h)} laps", "" if len(h) < 4 else f"| lap 3 {parts(h[2][3])} | last lap {parts(h[-1][3])}", flush=True)
