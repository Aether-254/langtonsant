"""Checks behind the conservation law in README.md.

1. The clean wall: the only lap of V that fits on a clean wall is shifted by (2 mod 4, +2).
2. Class (dx mod 2, dy mod 2, dx+dy mod 4) of every known concave corner word and of the wall joints.
3. Runs of T_2888.txt with flips, in which the 49-step corner turns into other corners: lap by lap,
   the class between the walls never changes. (Needs T_2888.txt; give its path as argument.)
4. The same during collisions of joints with the moving step and with the 141/221 corner, for every lap
   that still begins and ends on clean walls."""
import os, re, sys
from collections import Counter
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'single_joint'))
from local import V, J, D, walk, corners
S = open(os.path.join(H, 'step_words.txt')).read().split()


def clean_wall():
    """Colours after a lap that starts at (0,0), period 4 in x: parity of the visits of this lap and all earlier
    ones (the lap k laps earlier is shifted by (-2k mod 4, -2k)). Read far from the cut ends of the word."""
    n = 60; vis = Counter(walk(V * n, 0, 0, 0)[0]); col = {}
    for c in range(4):
        for y in range(-60, 12):
            s = 0; x = -4 * (n // 2) + c
            for k in range(40): s += vis.get((x + (2 * k) % 4, y + 2 * k), 0)
            col[c, y] = s % 2
    return col


def lemma():
    """All offsets of the next lap for which the ant, after two forced periods of V, goes on with V for six more."""
    col = clean_wall(); ok = []
    before = lambda x, y: col.get((x % 4, y), 0)
    for dx in range(4):
        for dy in range(-60, 21):
            g = {}; x, y, h = dx, dy, 0; good = True
            for t in range(32 * 8):
                v = g.get((x, y), before(x, y))
                if t < 64: v = 'RL'.index(V[t % 32])
                if 'RL'[v] != V[t % 32]: good = False; break
                g[x, y] = 1 - v; h = (h + (3 if v else 1)) % 4; x += D[h][0]; y += D[h][1]
            if good: ok.append((dx, dy))
    rows = [y for (c, y), v in col.items() if v]
    return ok, (min(rows), max(rows))


def cls(w, turn=1):
    dx, dy, h = walk(w, 0, 0, 0)[1:]; assert h == turn, h
    return dx % 2, dy % 2, (dx + dy) % 4


def words(path, flips, N):
    L = open(path).read().split('\n'); r, c, h = map(int, L[0].split())
    g = {(j, -i): 1 for i, l in enumerate(L[1:]) for j, ch in enumerate(l) if ch == 'X'}; x, y = c, -r; w = []; P = []
    for t in range(N):
        for q in flips.get(t, ()): g[q] = 1 - g.get(q, 0)
        v = g.get((x, y), 0); w.append('RL'[v]); P.append((x, y)); g[x, y] = 1 - v; h = (h + (3 if v else 1)) % 4; x += D[h][0]; y += D[h][1]
    w = ''.join(w); R = []; i = 0
    while True:
        i = w.find(V * 3, i)
        if i < 0: break
        j = i
        while w[j:j + 32] == V: j += 32
        R.append((i, j)); i = j
    return [(w[b:c], P[a:a + 33]) for (a, b), (c, _) in zip(R, R[1:])]


def middle(t):
    """class of everything between the first and the last run of V^3 in one lap (tokens from local.toks)"""
    k = [i for i, a in enumerate(t) if isinstance(a, int)]
    dx, dy, h = walk(''.join(V * a if isinstance(a, int) else a for a in t[k[0] + 1:k[-1]]), 0, 0, 0)[1:]
    return h, dx % 2, dy % 2, (dx + dy) % 4


def collisions():
    import step, alternating as alt
    for name, f, inn, outs in (('step', step, step.inj, None), ('141/221 corner', alt, lambda g, p: 4 * g + 6 - 2 * p, lambda g, p: alt.DY + 4 * g + 2 * p)):
        for kind, side in (('single', 0), ('double', 0), ('single', 1), ('double', 1)):
            if side and not outs: continue
            C = Counter(); ends = Counter(); broken = 0
            for q in (0, 1):
                for p in (0, 1):
                    a = (outs if side else inn)(10, p); two = kind == 'double'
                    j = [(a, p)] + ([(a + 6, p)] if two else []); j = j if side else j[::-1]
                    r, m, log = f.run(q, [] if side else j, j if side else [], 80, full=True); ends[r] += 1
                    n = next((i for i, t in enumerate(log) if len(t[-1]) >= 32 or t[1] < 20 or t[-2] < 20), len(log))   # laps that begin and end on clean walls
                    broken += len(log) - n; C[tuple(sorted({middle(t) for t in log[:n]}))] += n
            print('collision:', name, kind, 'after' if side else 'before', dict(ends), 'laps by (turn, class) of the middle part', dict(C), '; laps left out:', broken)


if __name__ == '__main__':
    print('clean wall: black rows', lemma()[1], '; offsets (x mod 4, y) of a next lap that follows V:', lemma()[0])
    T = {}
    for n, w in corners(8, 4).items(): T.setdefault(cls(w), []).append('%s:%d' % (n, len(w)))
    two = set()
    for f in os.listdir(os.path.join(H, '..', 'results')):
        two |= {w for w in re.findall(r'[RL]{100,}', open(os.path.join(H, '..', 'results', f)).read()) if len(w) in (141, 221)}
    for w in two: T.setdefault(cls(w), []).append('alternating:%d' % len(w))
    for k in sorted(T): print('concave class (dx,dy mod 2, dx+dy mod 4) =', k, len(T[k]), 'words:', ' '.join(T[k]))
    print('wall words: V', cls(V, 0), ' 44', cls(J[0], 0), ' 76', cls(J[1], 0))
    for f in ('step_words', 'step_words2', 'step_words3', 'step_words4', 'mover_words', 'corner_words2', 'corner_words3'):
        w = open(os.path.join(H, f + '.txt')).read().split(); print(f, [(len(z), walk(z, 0, 0, 0)[1:], cls(z, 'corner' in f)) for z in w])
    collisions()
    if len(sys.argv) > 1:
        for name, fl in (('49 -> 137', {200000: ((255, -237), (257, -237), (258, -234)), 485826: ((297, -240), (297, -236), (298, -236))}),
                         ('49 -> 141/221', {200000: ((341, -193), (340, -191), (344, -190)), 604026: ((338, -270), (340, -270))})):
            seen = {}
            for w, P in words(sys.argv[1], fl, 1500000):
                x, y, h = walk(w, 0, 0, 0)[1:]
                if h != 1: continue                # concave corners only; rotate so that the wall before runs in -x
                a = (P[32][0] - P[0][0]) // 4, (P[32][1] - P[0][1]) // 4
                seen.setdefault(a, Counter())[len(w), cls(w)] += 1
            for a in seen: print(name, 'wall direction', a, dict(seen[a]))
