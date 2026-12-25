"""The moving step (words of 476 and 556 turns in turn) against joints in a LONG wall. Local model.

Frame: both walls run in direction -x, outside is +y. The step (concave corner, then convex corner) goes
38 squares outwards and moves by (+2, +2) per lap, against the ant, so it eats the wall before it. Every lap
starts far upstream on a clean wall (first three V forced) and is cut off far downstream.

Usage: python step.py control|single|pair|multi [step_words2.txt]   (second file: the 468/548 step)"""
import os, sys, collections
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
J = ["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR",
     "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]
S = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), next((a for a in sys.argv if a.startswith('step_words')), 'step_words.txt'))).read().split()
XS, XE = 700, -700


def walk(w, x, y, h):
    P = []
    for c in w:
        P.append((x, y)); h = (h + (3 if c == 'L' else 1)) & 3; x += D[h][0]; y += D[h][1]
    return P, x, y, h


SX, SY = walk(S[0], 0, 0, 0)[1:3]; assert walk(S[1], 0, 0, 0)[1:] == (SX, SY, 0)


def laps_for(q, inn, out, n):
    """q: which step word comes first; inn/out: joints (x of the 44 word, parity), upstream first."""
    laps = []; X0 = XS + (2 if len(inn) % 2 else 0)
    for m in range(n):
        xs = x = X0 - 6 * m; w = ''
        for xj, p in inn:
            t = (m + p) % 2; a = xj + 2 * t; assert (x - a) % 4 == 0 and x >= a; w += V * ((x - a) // 4) + J[t]; x = a - 6
        a = 2 * m; assert (x - a) % 4 == 0 and x >= a; w += V * ((x - a) // 4) + S[(m + q) % 2]; x = a + SX
        for xj, p in out:
            t = (m + p) % 2; a = xj + 2 * t; assert (x - a) % 4 == 0 and x >= a; w += V * ((x - a) // 4) + J[t]; x = a - 6
        w += V * ((x - XE) // 4 + 1 - 2 * m); laps.append((w, xs, 2 * m, 0))
    return laps


def paint(laps):
    init = {}; now = {}
    for w, x, y, h in laps:
        for p, c in zip(walk(w, x, y, h)[0], w):
            b = c == 'L'
            if now.setdefault(p, b) != b: return None
            init.setdefault(p, b); now[p] = not b
    return init


def toks(w):
    r = []; i = 0
    while True:
        k = w.find(V * 3, i)
        if k < 0: return r + [w[i:]]
        r.append(w[i:k]); j = k
        while w[j:j + 32] == V: j += 32
        r.append((j - k) // 32); i = j


def run(q, inn, out, M, kpred=12, lim=400000, full=False):
    init = paint(laps_for(q, inn, out, kpred))
    if init is None: return 'BADPAINT', 0, []
    g = dict(init); log = []; X0 = XS + (2 if len(inn) % 2 else 0)
    for m in range(M):
        x, y, h = X0 - 6 * m, 2 * m, 0; w = []; stop = XE + 8 * m; n = 0
        while x > stop:
            b = (V[n % 32] == 'L') if n < 96 else g.get((x, y), False)
            g[x, y] = not b; w.append('L' if b else 'R'); h = (h + (3 if b else 1)) & 3; x += D[h][0]; y += D[h][1]; n += 1
            if n % 2000 == 0:
                if n > 8000 and w[-1200:-104] == w[-1096:]: return 'highway', m, log
                if n > lim: return 'limit', m, log
                if max(abs(x), abs(y)) > 1600: return 'edge', m, log
        t = toks(''.join(w)); log.append(t if full else [a if isinstance(a, int) else len(a) for a in t])
        if t[0] != '': return 'startcut', m, log
    return 'ALIVE', M, log


def inj(g, p): return 4 * g + 6 - 2 * p      # x of the 44 word, g periods of V before the step on lap 0
def outj(g, p): return SX - 4 * g - 2 * p    # g periods of V after the step on lap 0


def short(l): return [z for z in l if z != 0 and z != '']


if __name__ == '__main__':
    mode = sys.argv[1]; T = []
    if mode == 'control':
        for q in (0, 1):
            T.append(('no joint q%d' % q, q, [], [], 50))
            for p in (0, 1):
                T.append(('single AFTER the step q%d p%d' % (q, p), q, [], [(outj(12, p), p)], 50))
                T.append(('pair AFTER the step q%d p%d' % (q, p), q, [], [(outj(12, p), p), (outj(12, p) - 6, p)], 50))
    if mode == 'single':
        for g in (12, 13, 17):
            for q in (0, 1):
                for p in (0, 1): T.append(('single g%d q%d p%d' % (g, q, p), q, [(inj(g, p), p)], [], 100))
    if mode == 'pair':
        for g in (12, 15):
            for q in (0, 1):
                for p in (0, 1): T.append(('double joint g%d q%d p%d' % (g, q, p), q, [(inj(g, p) + 6, p), (inj(g, p), p)], [], 100))
    if mode == 'multi':
        for q in (0, 1):
            for p in (0, 1):
                for p2 in (0, 1):
                    for e in range(13):
                        a = inj(12, p); b = a + 6 + 4 * e + 2 * p - 2 * p2
                        T.append(('two q%d p%d,%d gap%d' % (q, p, p2, e), q, [(b, p2), (a, p)], [], 110))
                    for p3 in (0, 1):
                        for e, f in ((0, 0), (0, 1), (1, 0), (1, 1), (0, 3), (3, 0), (2, 2), (5, 5)):
                            a = inj(12, p); b = a + 6 + 4 * e + 2 * p - 2 * p2; c = b + 6 + 4 * f + 2 * p2 - 2 * p3
                            T.append(('three q%d p%d,%d,%d gaps%d,%d' % (q, p, p2, p3, e, f), q, [(c, p3), (b, p2), (a, p)], [], 110))
    C = collections.Counter()
    for n, q, i, o, M in T:
        try: r, m, log = run(q, i, o, M)
        except AssertionError: r, m, log = 'PHASE', 0, []
        C[n.split()[0], r] += 1
        if mode != 'multi' or r != 'highway': print(n, '->', r, 'lap', m, [short(l) for l in (log[:1] + log[-5:])], flush=True)
    print(dict(C))
