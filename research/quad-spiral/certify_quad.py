"""Self-contained 8-lap folding induction certifier & 4-lap revolution checker for quadruple spirals.

Usage:
    python3 certify_quad.py quad_board.txt
    python3 certify_quad.py --neg-control quad_board.txt

Conventions: ant starts at (0, 0) facing north (h=0); x grows east, y north.
White (0): turn right, flip, step. Black (1): turn left, flip, step.
"""
import math
import sys
import time

V = tuple(1 if c == "L" else 0 for c in "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR")
DIR = ((0, 1), (1, 0), (0, -1), (-1, 0))


class Fail(Exception):
    pass


class Ant:
    def __init__(self, black, pos=(0, 0), h=0):
        self.b = set(black)
        self.x, self.y = pos
        self.h = h

    def run(self, n):
        out = []
        b = self.b
        x, y, h = self.x, self.y, self.h
        for _ in range(n):
            z = (x, y)
            if z in b:
                b.remove(z)
                out.append(1)
                h = (h - 1) & 3
            else:
                b.add(z)
                out.append(0)
                h = (h + 1) & 3
            x += DIR[h][0]
            y += DIR[h][1]
        self.x, self.y, self.h = x, y, h
        return out

    def pose(self):
        return (self.x, self.y, self.h)


def path(word, pose):
    x, y, h = pose
    sq = []
    for t in word:
        sq.append((x, y))
        h = (h + (3 if t else 1)) & 3
        x += DIR[h][0]
        y += DIR[h][1]
    return sq, (x, y, h)


def wall_runs(turns):
    s = bytes(turns)
    v = bytes(V)
    runs = []
    i = s.find(v)
    while i >= 0:
        j = i + 32
        while s.startswith(v, j):
            j += 32
        runs.append((i, (j - i) // 32))
        i = s.find(v, j)
    return runs


def lap_word(seg, m):
    w = []
    for a, k, W in seg:
        w += list(V) * (a + k * m) + list(W)
    return w


def labels(seg, m, pose):
    out = []
    for a, k, W in seg:
        c = a + k * m
        if c < 1:
            raise Fail("a wall run is empty")
        sq, end = path(V, pose)
        dx, dy = end[0] - pose[0], end[1] - pose[1]
        if end[2] != pose[2] or sorted((abs(dx), abs(dy))) != [0, 4]:
            raise Fail("V is not a straight wall step")
        for x, y in sq:
            X, Y = x + dx * (c - 1), y + dy * (c - 1)
            out.append((min(x, X), max(x, X), min(y, Y), max(y, Y)))
        pose = (pose[0] + dx * c, pose[1] + dy * c, pose[2])
        sq, pose = path(W, pose)
        out += [(x, x, y, y) for x, y in sq]
    return out, pose


def fold(v, lo, hi):
    return v + 4 if v < lo else v - 4 if v >= hi else v


def preimage(u, v, lo, hi):
    inside = lambda w: u <= fold(w, lo, hi) <= v
    left = next((w for w in (u - 4, u, u + 4) if inside(w)), None)
    right = next((w for w in (v + 4, v, v - 4) if inside(w)), None)
    if left is None or right is None or not all(inside(w) for w in range(left, right + 1, 4)):
        return None
    return left, right


def fast_bands(pairs, step=4):
    lo_min, lo_max = -10**9, 10**9
    hi_min, hi_max = -10**9, 10**9
    for (u0, v0), (u1, v1) in pairs:
        du, dv = u1 - u0, v1 - v0
        if du == -step and dv == -step:
            lo_min = max(lo_min, v0 + 1)
        elif du == step and dv == step:
            hi_max = min(hi_max, u0)
        elif du == -step and dv == step:
            lo_min = max(lo_min, u0 + 1)
            hi_max = min(hi_max, v0)
        elif du == 0 and dv == 0:
            lo_max = min(lo_max, u0)
            hi_min = max(hi_min, v0 + 1)
        elif du == -step and dv == 0:
            lo_min = max(lo_min, u0 + 1)
            lo_max = min(lo_max, v0)
            hi_min = max(hi_min, v0 + 1)
        elif du == 0 and dv == step:
            lo_max = min(lo_max, u0)
            hi_min = max(hi_min, u0 + 1)
            hi_max = min(hi_max, v0)
    pairs_list = list(pairs)
    vals = [t for (u, v), _ in pairs_list for t in (u, v)]
    lo_min = max(lo_min, min(vals) - step)
    lo_max = min(lo_max, max(vals) + step)
    hi_min = max(hi_min, min(vals) - step)
    hi_max = min(hi_max, max(vals) + step)
    if lo_min > lo_max or hi_min > hi_max:
        return []
    lo_cands = sorted(set(list(range(lo_min, min(lo_min + 20, lo_max + 1))) + list(range(max(lo_min, lo_max - 19), lo_max + 1))))
    hi_cands = sorted(set(list(range(max(hi_min, hi_max - 19), hi_max + 1)) + list(range(hi_min, min(hi_min + 20, hi_max + 1)))), reverse=True)
    out = []
    for lo in lo_cands:
        for hi in hi_cands:
            if hi < lo + step:
                continue
            if all(preimage(u, v, lo, hi) == want for (u, v), want in pairs_list):
                out.append((lo, hi))
                if len(out) >= 60:
                    return out
    out.sort(key=lambda w: (-(w[1] - w[0]), abs(w[0] + w[1])))
    return out[:60]


def verify_fold(e0, e1, B0, B1, read0, bx, by):
    for a, b in zip(e0, e1):
        if preimage(a[0], a[1], *bx) != (b[0], b[1]) or preimage(a[2], a[3], *by) != (b[2], b[3]):
            raise Fail("a label is not a preimage")
    f = lambda z: (fold(z[0], *bx), fold(z[1], *by))
    cand = set(B1)
    for x, y in B0:
        for u in (x - 4, x, x + 4):
            for v in (y - 4, y, y + 4):
                cand.add((u, v))
    D = {z for z in cand if (z in B1) != (f(z) in B0)}
    for z in D:
        seen = set()
        w = f(z)
        while w not in seen:
            seen.add(w)
            if w in read0:
                raise Fail("a mismatched square is read")
            w = f(w)
    return len(D)


def check_fold(black, t0, seg):
    q0, q1, q2 = lap_word(seg, 0), lap_word(seg, 1), lap_word(seg, 2)
    ant = Ant(black)
    ant.run(t0)
    p0 = ant.pose()
    B0 = set(ant.b)
    if ant.run(len(q0)) != q0:
        raise Fail("lap 0 is not read")
    p1 = ant.pose()
    B1 = set(ant.b)
    if ant.run(len(q1)) != q1:
        raise Fail("lap 1 is not read")
    p2 = ant.pose()
    if not (p0[2] == p1[2] == p2[2]):
        raise Fail("heading changes")
    shift = (p1[0] - p0[0], p1[1] - p0[1])
    if (p2[0] - p1[0], p2[1] - p1[1]) != shift:
        raise Fail("poses are not in arithmetic progression")
    e0, end0 = labels(seg, 0, p0)
    e1, end1 = labels(seg, 1, p1)
    if end0 != p1 or end1 != p2 or len(e0) != len(e1):
        raise Fail("geometry")
    px = {((a[0], a[1]), (b[0], b[1])) for a, b in zip(e0, e1)}
    py = {((a[2], a[3]), (b[2], b[3])) for a, b in zip(e0, e1)}
    X, Y = fast_bands(px), fast_bands(py)
    if not X or not Y:
        raise Fail("no fold")
    read0 = set(path(q0, p0)[0])
    why = None
    for bx, by in sorted(((i, j) for i in X for j in Y), key=lambda c: (X.index(c[0]) + Y.index(c[1])))[:200]:
        try:
            nd = verify_fold(e0, e1, B0, B1, read0, bx, by)
            break
        except Fail as e:
            why = e
    else:
        raise why
    if seg[0][1] < 1:
        raise Fail("first run does not grow")
    if all(t == V[i % 32] for i, t in enumerate(seg[0][2])):
        raise Fail("W1 continues V")
    if ant.run(len(q2)) != q2:
        raise Fail("lap 2 is not as predicted")
    return {
        "t0": t0,
        "lap": len(q0),
        "growth": len(q1) - len(q0),
        "shift": shift,
        "black_gained_per_8laps": len(B1) - len(B0),
        "runs": len(seg),
        "labels": len(e0),
        "read": len(read0),
        "mismatched_squares": nd,
        "bands": (bx, by),
    }


def certify_quad(cells, sim_n=3_200_000):
    cells = [tuple(c) for c in cells]
    if len(set(cells)) != len(cells):
        raise Fail("duplicate square")
    turns = Ant(cells).run(sim_n)
    R = wall_runs(turns)[:-1]
    why = "no 8-lap fold pattern"
    for n in range(16, 600):
        if len(R) < 3 * n + 1:
            break
        base = len(R) - 3 * n - 1
        gap = lambda i: tuple(turns[R[i][0] + 32 * R[i][1] : R[i + 1][0]])
        k = [R[base + n + i][1] - R[base + i][1] for i in range(n)]
        if min(k) < 0 or sum(k) == 0 or max(k) > 4:
            continue
        if any(R[base + 2 * n + i][1] - R[base + n + i][1] != k[i] for i in range(n)):
            continue
        if any(gap(base + i) != gap(base + n + i) or gap(base + i) != gap(base + 2 * n + i) for i in range(n)):
            continue
        r = next(i for i in range(n) if k[i] >= 1)
        seg = [(R[base + r + i][1], k[(r + i) % n], gap(base + r + i)) for i in range(n)]
        t0 = R[base + r][0]
        try:
            res = check_fold(cells, t0, seg)
            if res["growth"] == 2048:
                return res
            why = f"wrong growth {res['growth']}"
        except Fail as e:
            why = str(e)
    raise Fail(why)


def check_revolutions(cells, n_groups=4, center=None):
    if center is None:
        xs = [c[0] for c in cells]
        ys = [c[1] for c in cells]
        center = ((min(xs) + max(xs)) / 2.0 + 0.5, (min(ys) + max(ys)) / 2.0 + 0.5)
    cx, cy = center
    b = set(cells)
    x, y, h = 0, 0, 0
    prev_ang = math.atan2(y - cy, x - cx)
    total_ang = 0.0
    out = []
    k_next = 1
    for step in range(1, 3_000_000):
        z = (x, y)
        if z in b:
            b.remove(z)
            h = (h - 1) & 3
        else:
            b.add(z)
            h = (h + 1) & 3
        x += DIR[h][0]
        y += DIR[h][1]
        ang = math.atan2(y - cy, x - cx)
        da = ang - prev_ang
        if da > math.pi:
            da -= 2 * math.pi
        elif da < -math.pi:
            da += 2 * math.pi
        total_ang += da
        prev_ang = ang
        if (x, y, h) == (-2 * k_next, 2 * k_next, 0):
            dt = step - (out[-1][1] if out else 0)
            out.append((k_next, step, dt, round(total_ang / (2 * math.pi), 4), len(b)))
            k_next += 1
            if k_next > n_groups:
                break
    return out


if __name__ == "__main__":
    neg = "--neg-control" in sys.argv
    paths = [a for a in sys.argv[1:] if not a.startswith("--")]
    for arg in paths:
        cells = [tuple(map(int, l.replace(",", " ").split()[:2])) for l in open(arg) if l.strip()]
        if neg:
            s = set(cells)
            if (0, 0) in s:
                s.remove((0, 0))
            else:
                s.add((0, 0))
            cells = sorted(s)
        t = time.time()
        try:
            res = certify_quad(cells)
            revs = check_revolutions(cells)
            print(f"{len(cells)} squares: PROVED (quadruple spiral, growth=2048) in {time.time()-t:.2f}s")
            print("  fold:", res)
            print("  groups:", revs)
        except Fail as e:
            print(f"{len(cells)} squares: NOT proved ({e}) in {time.time()-t:.2f}s")
            if not neg:
                sys.exit(1)
