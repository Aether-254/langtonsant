"""The concave corner that alternates between 141 and 221 turns (period two laps) against joints. Local model
of ../single_joint/local.py, with the corner word depending on the lap. 
Usage: python alternating.py [WORDFILE]   (two lap words, for example corner_words2.txt = the 165/245 corner)"""
import collections, os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'single_joint'))
from local import V, J, D, walk, paint, toks, XS, YS
if len(sys.argv) > 1 and sys.argv[1].startswith('corner_words'): A = open(os.path.join(H, sys.argv[1])).read().split()
else: A = sorted({w for w in re.findall(r'[RL]{100,}', open(os.path.join(H, '..', 'results', 'mutate_staircase_3044.txt')).read()) if len(w) in (141, 221)}, key=len)
assert walk(A[0], 0, 0, 0)[1:] == walk(A[1], 0, 0, 0)[1:]
DY = walk(A[0], 0, 0, 0)[2]


def laps_for(q, inn, out, n):
    laps = []; X0 = XS + (2 if len(inn) % 2 else 0)
    for m in range(n):
        xs = x = X0 - 6 * m; w = ''
        for xj, p in inn:
            t = (m + p) % 2; a = xj + 2 * t; assert (x - a) % 4 == 0 and x >= a; w += V * ((x - a) // 4) + J[t]; x = a - 6
        a = 2 * m; assert (x - a) % 4 == 0 and x >= a; w += V * ((x - a) // 4) + A[(m + q) % 2]; y = 2 * m + DY
        for yj, p in out:
            t = (m + p) % 2; b = yj - 2 * t; assert (b - y) % 4 == 0 and b >= y; w += V * ((b - y) // 4) + J[t]; y = b + 6
        laps.append((w + V * ((YS + 100 - 6 * m - y) // 4 + 1), xs, 2 * m, 0))
    return laps


def run(q, inn, out, M, kpred=14, full=False):
    init = paint(laps_for(q, inn, out, kpred))
    if init is None: return 'BADPAINT', 0, []
    g = dict(init); log = []; X0 = XS + (2 if len(inn) % 2 else 0)
    for m in range(M):
        x, y, h = X0 - 6 * m, 2 * m, 0; w = []; n = 0
        while y < YS - 6 * m:
            b = (V[n % 32] == 'L') if n < 96 else g.get((x, y), False)
            g[x, y] = not b; w.append('L' if b else 'R'); h = (h + (3 if b else 1)) & 3; x += D[h][0]; y += D[h][1]; n += 1
            if n % 2000 == 0:
                if n > 8000 and w[-1200:-104] == w[-1096:]: return 'highway', m, log
                if n > 400000: return 'limit', m, log
                if max(abs(x), abs(y)) > 1500: return 'edge', m, log
        t = toks(''.join(w)); log.append(t if full else [a if isinstance(a, int) else len(a) for a in t])
    return 'ALIVE', M, log


if __name__ == '__main__':
    T = []; xi = lambda g, p: 4 * g + 6 - 2 * p; yo = lambda g, p: DY + 4 * g + 2 * p
    for q in (0, 1):
        T.append(('none', 'q%d' % q, q, [], [], 45))
        for p in (0, 1):
            T.append(('single-in', 'q%d p%d' % (q, p), q, [(xi(10, p), p)], [], 70)); T.append(('single-out', 'q%d p%d' % (q, p), q, [], [(yo(10, p), p)], 70))
            T.append(('double-in', 'q%d p%d' % (q, p), q, [(xi(10, p) + 6, p), (xi(10, p), p)], [], 70)); T.append(('double-out', 'q%d p%d' % (q, p), q, [], [(yo(10, p), p), (yo(10, p) + 6, p)], 70))
            for p2 in (0, 1):
                for e in range(-7, 8): T.append(('one-each-side', 'q%d p%d,%d d%d' % (q, p, p2, e), q, [(xi(11, p), p)], [(yo(11 + e, p2), p2)], 70))
                for e in range(9):
                    a = xi(10, p); T.append(('two-in', 'q%d p%d,%d gap%d' % (q, p, p2, e), q, [(a + 6 + 4 * e + 2 * p - 2 * p2, p2), (a, p)], [], 80))
                    a = yo(10, p); T.append(('two-out', 'q%d p%d,%d gap%d' % (q, p, p2, e), q, [], [(a, p), (a + 6 + 4 * e - 2 * p + 2 * p2, p2)], 80))
    C = collections.Counter()
    for k, n, q, i, o, M in T:
        try: r, m, log = run(q, i, o, M)
        except AssertionError: r, m, log = 'does-not-fit', 0, []
        C[k, r] += 1
        if k in ('none', 'single-in', 'single-out', 'double-in', 'double-out') or r not in ('highway', 'does-not-fit'):
            print(k, n, '->', r, 'lap', m, [[z for z in l if z] for l in log[-6:]], flush=True)
    for k in sorted(C): print(k, C[k])
