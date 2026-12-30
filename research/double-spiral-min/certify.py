"""certify.py "x,y x,y ..." [...]   or   certify.py file [...] (one square "x y" per line)   -- proof that Langton's ant never builds a highway from these black squares.

Conventions: the ant starts at (0,0) facing north, x grows east, y north. White: turn right, black: turn left, flip, step.

What is proved.  From a step t0 on, the turns are the words Q_0 Q_1 Q_2 ... with
        Q_m = V^(a1+k1 m) W1  V^(a2+k2 m) W2 ... V^(an+kn m) Wn ,      V = 32 fixed turns = 4 squares along a wall.
Let f be the fold of the plane that, in each coordinate, fixes a band [lo,hi) and moves everything outside it 4 squares towards it.
  (1) Q_0 and Q_1 are read by the real ant (plain simulation from the literal start).
  (2) The start poses of laps 0,1,2 form an arithmetic progression with constant heading, so all label positions are affine in m.
  (3) For every label (letter l of run i, or letter of W_i) the squares it occupies in lap 1 are exactly the preimage under f of
      those it occupies in lap 0.  Endpoints move away from the band by 4 or stay, so the same holds from lap m to lap m+1.
      Hence at a square z of lap m+1 the ant makes the same turns in the same order as at f(z) in lap m.
  (4) D = squares where the board before lap 1 differs from the folded board before lap 0.  By (3) D is the same for every m.
      Lap m+1 reads z exactly if f^(m+1)(z) is read in lap 0.  No image f^n(z), n>=1, of a z in D is read in
      lap 0; so no lap after lap 0 ever reads a square of D.
  (1)-(4) give by induction that the ant reads Q_m for every m.
  (5) k1>=1 and W1 is not a continuation of V.  A sequence with an eventual period P that contains V-runs longer than P+32 would have
      period gcd(P,32) (Fine-Wilf) and be V-periodic for ever, which (5) excludes.  So the turns are never eventually periodic;
      in particular there is no highway (period 104).
Written independently for this search; only the published idea of the folding induction (Gundersen, double laps by offroad-ant) is used.
"""
import os, sys, time

V = tuple(1 if c == "L" else 0 for c in "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR")
DIR = ((0, 1), (1, 0), (0, -1), (-1, 0))


class Fail(Exception):
    pass


class Ant:
    def __init__(self, black, pos=(0, 0), h=0):
        self.b = set(black); self.x, self.y = pos; self.h = h

    def run(self, n):
        out = []
        b = self.b; x, y, h = self.x, self.y, self.h
        for _ in range(n):
            z = (x, y)
            if z in b:
                b.remove(z); out.append(1); h = (h - 1) % 4
            else:
                b.add(z); out.append(0); h = (h + 1) % 4
            x += DIR[h][0]; y += DIR[h][1]
        self.x, self.y, self.h = x, y, h
        return out

    def pose(self):
        return (self.x, self.y, self.h)


def path(word, pose):
    """squares on which the letters of a word are read, and the final pose (geometry only)"""
    x, y, h = pose; sq = []
    for t in word:
        sq.append((x, y)); h = (h + (3 if t else 1)) % 4; x += DIR[h][0]; y += DIR[h][1]
    return sq, (x, y, h)


# ---------------------------------------------------------------- finding the pattern (not part of the proof)
def wall_runs(turns):
    """maximal stretches V V V ... beginning in phase 0: (start, copies)"""
    s = bytes(turns); v = bytes(V); runs = []; i = s.find(v)
    while i >= 0:
        j = i + 32
        while s.startswith(v, j):
            j += 32
        runs.append((i, (j - i) // 32)); i = s.find(v, j)
    return runs


def guess(turns):
    """propose (t0, [(a,k,W)...]) from the recorded turns"""
    R = wall_runs(turns)
    if len(R) < 14:
        return
    R = R[:-1]                                                   # the last run may be cut
    for n in range(4, 41):
        if len(R) < 3 * n + 1:
            break
        base = len(R) - 3 * n - 1
        gap = lambda i: tuple(turns[R[i][0] + 32 * R[i][1]:R[i + 1][0]])
        k = [R[base + n + i][1] - R[base + i][1] for i in range(n)]
        if min(k) < 0 or sum(k) == 0 or max(k) > 4:
            continue
        if any(R[base + 2 * n + i][1] - R[base + n + i][1] != k[i] for i in range(n)):
            continue
        if any(gap(base + i) != gap(base + n + i) or gap(base + i) != gap(base + 2 * n + i) for i in range(n)):
            continue
        for r in range(n):                                       # rotate so that the first run grows
            if k[r] >= 1:
                seg = [(R[base + r + i][1], k[(r + i) % n], gap(base + r + i)) for i in range(n)]
                yield R[base + r][0], seg
                break


# ---------------------------------------------------------------- the proof check
def lap_word(seg, m):
    w = []
    for a, k, W in seg:
        w += list(V) * (a + k * m) + list(W)
    return w


def labels(seg, m, pose):
    """for every label the squares it occupies, as (x0,x1,y0,y1): a progression of step 4 in one coordinate, or a single square"""
    out = []
    for a, k, W in seg:
        c = a + k * m
        if c < 1:
            raise Fail("a wall run is empty")
        sq, end = path(V, pose); dx, dy = end[0] - pose[0], end[1] - pose[1]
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
    """ends of f^-1({u,u+4,...,v}); None unless the preimage is exactly a progression of step 4"""
    inside = lambda w: u <= fold(w, lo, hi) <= v                 # the fold keeps residues mod 4
    left = next((w for w in (u - 4, u, u + 4) if inside(w)), None); right = next((w for w in (v + 4, v, v - 4) if inside(w)), None)
    if left is None or right is None or not all(inside(w) for w in range(left, right + 1, 4)):
        return None
    return left, right


def all_bands(pairs, most=60):
    """bands [lo,hi) for which every (u,v) of lap 0 pulls back to its partner in lap 1 (any valid band serves the proof)"""
    pairs = sorted(pairs, key=lambda p: p[0][1] - p[0][0]); vals = [t for (u, v), _ in pairs for t in (u, v)]; out = []
    for lo in range(min(vals) - 1, max(vals) + 2):
        for hi in range(lo + 4, max(vals) + 6):
            for i, ((u, v), want) in enumerate(pairs):
                if preimage(u, v, lo, hi) != want:
                    pairs.insert(0, pairs.pop(i)); break
            else:
                out.append((lo, hi))
    out.sort(key=lambda w: (-(w[1] - w[0]), abs(w[0] + w[1])))
    return out[:most]


def verify_fold(e0, e1, B0, B1, read0, bx, by):
    """points (3) and (4) for one choice of the bands; returns the number of mismatched squares"""
    for a, b in zip(e0, e1):                                     # (3), stated once more in full
        if preimage(a[0], a[1], *bx) != (b[0], b[1]) or preimage(a[2], a[3], *by) != (b[2], b[3]):
            raise Fail("a label is not a preimage")
    f = lambda z: (fold(z[0], *bx), fold(z[1], *by))
    cand = set(B1)
    for (x, y) in B0:                                            # every square that can fold onto a black square of B0
        for u in (x - 4, x, x + 4):
            for v in (y - 4, y, y + 4):
                cand.add((u, v))
    D = {z for z in cand if (z in B1) != (f(z) in B0)}
    for z in D:                                                  # (4)
        seen = set(); w = f(z)                                   # lap m+1 reads z only if f^(m+1)(z) is read in lap 0, so n >= 1
        while w not in seen:
            seen.add(w)
            if w in read0:
                raise Fail("a mismatched square is read")
            w = f(w)
    return len(D)


def check(black, t0, seg):
    q0, q1, q2 = lap_word(seg, 0), lap_word(seg, 1), lap_word(seg, 2)
    ant = Ant(black); ant.run(t0); p0 = ant.pose(); B0 = set(ant.b)
    if ant.run(len(q0)) != q0:
        raise Fail("lap 0 is not read")
    p1 = ant.pose(); B1 = set(ant.b)
    if ant.run(len(q1)) != q1:
        raise Fail("lap 1 is not read")
    p2 = ant.pose()
    if not (p0[2] == p1[2] == p2[2]):
        raise Fail("heading changes")
    shift = (p1[0] - p0[0], p1[1] - p0[1])
    if (p2[0] - p1[0], p2[1] - p1[1]) != shift:
        raise Fail("poses are not in arithmetic progression")
    e0, end0 = labels(seg, 0, p0); e1, end1 = labels(seg, 1, p1)
    if end0 != p1 or end1 != p2 or len(e0) != len(e1):
        raise Fail("geometry")
    px = {((a[0], a[1]), (b[0], b[1])) for a, b in zip(e0, e1)}; py = {((a[2], a[3]), (b[2], b[3])) for a, b in zip(e0, e1)}
    X, Y = all_bands(px), all_bands(py)
    if not X or not Y:
        raise Fail("no fold")
    read0 = set(path(q0, p0)[0]); why = None
    for bx, by in sorted(((i, j) for i in X for j in Y), key=lambda c: (X.index(c[0]) + Y.index(c[1])))[:400]:
        try:
            nd = verify_fold(e0, e1, B0, B1, read0, bx, by); break
        except Fail as e:
            why = e
    else:
        raise why
    if seg[0][1] < 1:
        raise Fail("first run does not grow")
    if all(t == V[i % 32] for i, t in enumerate(seg[0][2])):
        raise Fail("W1 continues V")
    # extra evidence, not needed for the proof: lap 2 as predicted
    if ant.run(len(q2)) != q2:
        raise Fail("lap 2 is not as predicted (should be impossible)")
    return {"t0": t0, "lap": len(q0), "growth": len(q1) - len(q0), "shift": shift, "black gained per lap": len(B1) - len(B0), "runs": len(seg), "labels": len(e0), "read": len(read0), "mismatched squares": nd, "bands": (bx, by)}


def certify(black, limit=160_000):
    black = [tuple(c) for c in black]
    if len(set(black)) != len(black):
        raise Fail("a square is listed twice")
    n = 40_000; why = "no regular pattern"
    while n <= limit:
        turns = Ant(black).run(n)
        if turns[-1040:] == turns[-1144:-104]:
            t = n - 1
            while t >= 104 and turns[t] == turns[t - 104]:
                t -= 1
            raise Fail("highway from step %d" % (t - 103))
        for t0, seg in guess(turns):
            try:
                return check(black, t0, seg)
            except Fail as e:
                why = str(e)
        n *= 2
    raise Fail(why)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        if os.path.isfile(arg):
            cells = [tuple(map(int, l.replace(",", " ").split()[:2])) for l in open(arg) if l.strip()]
        else:
            cells = [tuple(map(int, c.split(","))) for c in arg.split()]
        t = time.time()
        try:
            print(len(cells), "squares: PROVED, the ant never builds a highway.", certify(cells), "%.1fs" % (time.time() - t))
        except Fail as e:
            print(len(cells), "squares: not proved:", e, "%.1fs" % (time.time() - t))
