"""The two-lap corners of families2.py against one single or one double joint on the wall before or after them, all phases."""
import collections, sys
sys.argv = ['x']
import alternating as M, collide as K
from local import V, Q, C, walk
N = [w[:-27] for w in K.rd('corner_words3.txt')]; T = [w[22:-27] for w in M.A]; S = {}
for pn, p in (('', ''), ('V22 ', V[:22])):
    for i in range(3):
        for j in range(3): S['%sQ%d N Q%d C' % (pn, i, j)] = [p + Q * i + n + Q * j + C for n in N]
        S['%sQ%d T C' % (pn, i)] = [p + Q * i + n + C for n in T]
for k in range(3): S['N V[22:] V%d C' % k] = [n + V[22:] + V * k + C for n in N]
tot = collections.Counter()
for name, w in S.items():
    M.A = w; M.DY = walk(w[0], 0, 0, 0)[2]; R = collections.Counter()
    for q in (0, 1):
        for p in (0, 1):
            for c in (1, 2):
                a = 4 * 10 + 6 - 2 * p; b = M.DY + 4 * 10 + 2 * p
                for side, i, o in (('before', [(a + 6 * z, p) for z in reversed(range(c))], []), ('after', [], [(b + 6 * z, p) for z in range(c)])):
                    r, m, log = M.run(q, i, o, 60); R[('', 'single', 'double')[c] + ' ' + side, r] += 1
                    if r != 'highway': print('  ', name, 'q', q, 'p', p, c, side, r, m, log[-3:], flush=True)
    print(name, len(w[0]), len(w[1]), dict(R), flush=True); tot.update(R)
print(dict(tot))
