"""Two-lap concave corners built from the pieces N (86/166 turns) and T (92/172 turns); 30 laps each in the local model."""
import collections, sys
import collide as K
from local import V, Q, C, walk
N = [w[:-27] for w in K.rd('corner_words3.txt')]; T = [w[22:-27] for w in K.KIND['c141'][0]]
print('N', *N); print('T', *T); bad = collections.Counter()


def test(name, w):
    dx, dy, h = walk(w[0], 0, 0, 0)[1:]
    if walk(w[1], 0, 0, 0)[1:] != (dx, dy, h): r = 'laps do not fit'
    else:
        K.KIND['x'] = (w, (0, 0), 2)
        for t in (0, 1): K.DISP['x', t] = (dx, dy, h)
        try: r = K.outcome([('x', 0, 12)], 30)[0]
        except TypeError: r = 'laps contradict each other'
    print(name, len(w[0]), len(w[1]), (dx, dy), 'class', (dx % 2, dy % 2, (dx + dy) % 4), r, flush=True); bad[name.split()[0], r] += 1


for pn, p in (('', ''), ('V[0:22]', V[:22])):
    for i in range(4):
        for j in range(6): test('N-corner: %s Q^%d N Q^%d C' % (pn, i, j), [p + Q * i + n + Q * j + C for n in N])
        for j in range(2): test('T-corner%s: %s Q^%d T Q^%d C' % (j or '', pn, i, j), [p + Q * i + n + Q * j + C for n in T])
for i in range(3):
    for k in range(4): test('N-wall-corner: Q^%d N V[22:] V^%d C' % (i, k), [Q * i + n + V[22:] + V * k + C for n in N])
    for pn, p in (('', ''), ('V[0:22]', V[:22])): test('N-step: %s Q^%d N V[22:]' % (pn, i), [p + Q * i + n + V[22:] for n in N])
print(dict(bad))
