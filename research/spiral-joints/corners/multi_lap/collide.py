"""Local model of one long wall carrying several objects, optionally ending in a concave corner.
Frame: the ant runs in direction -x, outside is +y. Objects are given upstream first.

  j   single joint 44/76, fixed             s96  s182 s468 s476   moving steps, +2 per lap (against the ant)
  jj  double joint 88/152, fixed            m    moving joint 62/134, -2 per lap on average (with the ant)
  c27 c49 c57 c113 c137 c141 c165           concave corners (last object only), +2 per lap

An object is (kind, parity, V): parity = which of its two lap words comes first, V = periods of V before it on lap 0.
Usage: python collide.py "[('m',0,20),('j',1,16)]" [LAPS]      one run, prints every lap
       python collide.py sweep                                  all pairs that can meet, all parities and gaps 16, 17
       python collide.py sweep3                                 three objects"""
import ast, collections, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'single_joint'))
from local import V, J, C, Q, C137, D, walk, paint, toks
rd = lambda f: open(os.path.join(H, f)).read().split()
KIND = {'j': (J, (0, 2), 0), 'jj': ([a * 2 for a in J], (0, 2), 0), 'm': (rd('mover_words.txt'), (0, 4), -2)}
for n, f in (('s476', 'step_words.txt'), ('s468', 'step_words2.txt'), ('s96', 'step_words3.txt'), ('s182', 'step_words4.txt'), ('c165', 'corner_words2.txt'), ('c113', 'corner_words3.txt')): KIND[n] = (rd(f), (0, 0), 2)
KIND['c141'] = ([w[:-335] for w in rd('step_words.txt')], (0, 0), 2)     # the 476/556 step is this corner, one V, and the 303 convex corner
for n, w in (('c27', C), ('c49', V[:22] + C), ('c57', Q + C), ('c137', C137)): KIND[n] = ([w, w], (0, 0), 2)
DISP = {(k, t): walk(v[0][t], 0, 0, 0)[1:] for k, v in KIND.items() for t in (0, 1)}


class Setup:
    def __init__(s, objs, xc=0):
        """the last object starts at x = xc on lap 0"""
        s.objs = []; x = 0
        for k, p, n in objs:
            words, off, v = KIND[k]; x -= 4 * n; s.objs.append([words, off, v, p, x - off[p % 2]]); x += DISP[k, p % 2][0]
        sh = xc - s.objs[-1][4] - s.objs[-1][1][s.objs[-1][3] % 2]
        for o in s.objs: o[4] += sh
        s.turn = DISP[objs[-1][0], 0][2]; first = s.objs[0]; a = first[4] + first[1][first[3] % 2]; s.X0 = a + 4 * ((900 - a) // 4)

    def laps(s, n):
        r = []
        for m in range(n):
            xs = x = s.X0 - 6 * m; w = ''
            for words, off, v, p, c in s.objs:
                t = (m + p) % 2; a = c + v * m + off[t]; assert (x - a) % 4 == 0 and x >= a, ('objects too close', m, x, a)
                w += V * ((x - a) // 4) + words[t]; x = a + walk(words[t], 0, 0, 0)[1]
            r.append((w + V * (300 - 2 * m if not s.turn else 230 - 2 * m), xs, 2 * m, 0))
        return r

    def run(s, n, kpred=12, lim=200000):
        """yields (lap, tokens, start squares of the tokens) or (lap, 'highway'/'unresolved', None)"""
        g = dict(paint(s.laps(kpred)))
        for m in range(n):
            x, y, h = s.X0 - 6 * m, 2 * m, 0; w = []; P = []
            while (y < 700 - 6 * m) if s.turn else (x > -800 + 8 * m):
                k = len(w); b = (V[k % 32] == 'L') if k < 96 else g.get((x, y), False)
                P.append((x, y)); g[x, y] = not b; w.append('L' if b else 'R'); h = (h + (3 if b else 1)) & 3; x += D[h][0]; y += D[h][1]
                if k % 2000 == 1999 and (k > lim or max(abs(x), abs(y)) > 1900 or k > 14000 and w[-3120:-104] == w[-3016:]):
                    yield m, 'highway' if w[-3120:-104] == w[-3016:] else 'unresolved', None; return
            t = toks(''.join(w)); q = 0; pos = []
            for a in t: pos.append(P[q] if q < len(P) else None); q += 32 * a if isinstance(a, int) else len(a)
            yield m, t, pos


def show(t, pos): return [(len(a), pos[i], t[i + 1]) for i, a in enumerate(t[:-1]) if not isinstance(a, int) and a]


def outcome(objs, n=80):
    log = []
    for m, t, pos in Setup(objs).run(n):
        if pos is None: return t, m, log
        log.append([(len(a), t[i + 1]) for i, a in enumerate(t[:-1]) if not isinstance(a, int) and a])
    return 'SURVIVES', n, log


if __name__ == '__main__':
    if not sys.argv[1].startswith('sweep'):
        for m, t, pos in Setup(ast.literal_eval(sys.argv[1])).run(int((sys.argv + ['60'])[2])): print(m, t if pos is None else show(t, pos), flush=True)
        sys.exit()
    C_ = collections.Counter(); T = []; many = sys.argv[1] == 'sweep3'
    for a, bs in (('m', ('j', 'jj', 's96', 's182', 's468', 's476', 'c27', 'c49', 'c57', 'c113', 'c137', 'c141', 'c165')), ('j', ('s96', 's182', 's468', 's476', 'c27', 'c49', 'c57', 'c113', 'c137', 'c141', 'c165')), ('jj', ('s96', 's182', 's468', 's476', 'c27', 'c49', 'c57', 'c113', 'c137', 'c141', 'c165'))):
        for b in bs:
            for p in (0, 1):
                for q in ((0,) if b in ('c27', 'c49', 'c57', 'c137') else (0, 1)):
                    for gap in (16, 17): T.append([(a, p, 20), (b, q, gap)])
    if many:                                         # a moving joint against two fixed joints, or two moving joints against one
        T = [[('m', p, 20), ('j', q, 16), ('j', r, g)] for p in (0, 1) for q in (0, 1) for r in (0, 1) for g in range(1, 10)]
        T += [[('m', p, 20), ('m', r, g), ('j', q, 16)] for p in (0, 1) for q in (0, 1) for r in (0, 1) for g in range(1, 10)]
    for o in T:
        try: r, m, log = outcome(o)
        except (AssertionError, TypeError): r, m, log = 'does-not-fit', 0, []
        C_[' '.join(k for k, *_ in o), r] += 1
        print(o, '->', r, 'lap', m, log[-1] if log else '', flush=True)
    for k in sorted(C_): print(*k, C_[k])
