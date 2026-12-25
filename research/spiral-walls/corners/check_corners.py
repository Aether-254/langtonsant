"""Second, separately written check of the corners found by grow.rs.   python3 check_corners.py corners.txt

Each line of corners.txt: A B kind m offA offB "x,y x,y ..." (squares flipped at the corner).
1. Plain simulation: two straight walls of 700 squares, no repair of the walls. Every lap starts on wall A one step later
   along the wall and ends on wall B a little earlier. The corner must do the same turns every m laps, up to lap 40.
2. The last m laps are then checked as an infinite object: a square's colour before lap 0 is the parity of all visits to its
   outward images x + k*sigma (k >= 1, sigma = displacement after m laps). Every read must agree with that colour.
"""
import sys, shlex
from collections import Counter
from rot_data import W
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
FR = {(True, "convex"): (3, 0, 2, 3), (True, "concave"): (3, 0, 0, 1), (False, "convex"): (1, 0, 2, 1), (False, "concave"): (1, 0, 0, 3)}
class Side:
    def __init__(s, wall, t, n, off): s.w, s.t, s.n, s.off = W[wall], STEP[t], STEP[n], off; s.th = t
    def u(s, p): return p[0] * s.t[0] + p[1] * s.t[1]
    def v(s, p): return p[0] * s.n[0] + p[1] * s.n[1]
    def black(s, p):
        d = -s.v(p); w = s.w; k = s.u(p) - s.off
        return 0 <= d < len(w["rows"]) and w["rows"][d][(-k if w["west"] else k) % w["P"]] == "X"
    def pose(s, lap, near):
        w = s.w; x, y, h = w["pose"]; per = max(w["P"], w["L"]); g = -1 if w["west"] else 1
        u = g * x + s.off + w["s"] * lap; u += (near - u + per - 1) // per * per; v = y + w["r"] * lap
        at = lambda u, v: (u * s.t[0] + v * s.n[0], u * s.t[1] + v * s.n[1])
        patch = w["patch"] and at(u + g * w["patch"][0], v + w["patch"][1])
        return at(u, v), (h - (3 if w["west"] else 1) + s.th) % 4, patch
def walk(bl, p, h, stop, cap=60000):
    out = []
    while not stop(p):
        b = p in bl; bl ^= {p}; out.append("L" if b else "R"); h = (h + (3 if b else 1)) % 4; p = (p[0] + STEP[h][0], p[1] + STEP[h][1])
        if len(out) > cap: return None
    return "".join(out)
def core(w, a, b):
    p = 0
    while p < len(w) and w[p] == a[p % len(a)]: p += 1
    # the end of the walk is cut anywhere inside a period of wall B
    best = 0
    for rot in range(len(b)):
        q = 0
        while q < len(w) - p and w[-1 - q] == b[(rot - q) % len(b)]: q += 1
        best = max(best, q)
    return p, w[p:len(w) - best]
def check(A, B, kind, m, oa, ob, junk, laps=40, N=700):
    ta, na, tb, nb = FR[W[A]["west"], kind]; a, b = Side(A, ta, na, oa), Side(B, tb, nb, ob); bl = set()
    for x in range(-N, N + 1):
        for y in range(-60, 61):
            for p in ((x, y), (y, x)):
                d1, d2 = -a.v(p), -b.v(p)
                if kind == "convex": s = None if min(d1, d2) < 0 else a if d1 <= d2 else b
                else: s = None if max(d1, d2) < 0 else a if d2 < 0 or 0 <= d1 <= d2 else b
                if s and s.black(p): bl.add(p)
    bl ^= junk; hist = []
    for n in range(laps):
        p, h, patch = a.pose(n, -N + 40 + 12 * n)
        if patch: bl ^= {patch}
        w = walk(bl, p, h, lambda q: b.u(q) >= N - 40 - 12 * n)
        if w is None: return f"lost in lap {n}"
        k, c = core(w, a.w["word"], b.w["word"]); q, hh = p, h
        for ch in w[:k]: hh = (hh + (3 if ch == "L" else 1)) % 4; q = (q[0] + STEP[hh][0], q[1] + STEP[hh][1])
        hist.append((c, q, p, h, w))
    sg = tuple(m * (W[A]["r"] * a.n[i] + W[B]["r"] * b.n[i]) for i in (0, 1))
    rep = all(hist[i][0] == hist[i - m][0] and tuple(hist[i][1][j] - hist[i - m][1][j] for j in (0, 1)) == sg for i in range(laps - 3 * m, laps))
    if not rep: return f"corner does not repeat after {m} laps; core lengths {[len(z[0]) for z in hist[-6:]]}"
    paths, tot = [], Counter()                 # infinite check
    for c, q, p, h, w in hist[-m:]:
        path = []
        for ch in w: path.append((p, ch)); h = (h + (3 if ch == "L" else 1)) % 4; p = (p[0] + STEP[h][0], p[1] + STEP[h][1])
        paths.append(path); tot.update(z for z, _ in path)
    now, bad, seen = {}, 0, 0
    far = lambda p: a.u(p) < -N + 700 or b.u(p) > N - 700       # stay away from both cut ends
    corner = hist[-1][1]
    for path in paths:
        for p, ch in path:
            if p not in now:
                now[p] = sum(tot[(p[0] + k * sg[0], p[1] + k * sg[1])] for k in range(1, 90)) % 2
            if max(abs(p[0] - corner[0]), abs(p[1] - corner[1])) < 50: seen += 1; bad += now[p] != (ch == "L")
            now[p] ^= 1
    return f"repeats after m={m} laps, sigma={sg}, core lengths {[len(z[0]) for z in hist[-m:]]}; infinite check: {seen} reads, {bad} errors"
if __name__ == "__main__":
    for line in open(sys.argv[1]):
        if line.strip() and line[0] != "#":
            A, B, kind, m, oa, ob, j = shlex.split(line)
            print(A, B, kind, check(A, B, kind, int(m), int(oa), int(ob), {tuple(map(int, z.split(","))) for z in j.split()}))
