"""Finite spirals with the moving joint, e periods of V before a convex corner:  python3 find_start.py [emax]
Prints e, (black squares, A, e, B, C, D, corner indices); lap words as in gen.py; tested for 12 laps."""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'corners', 'l-shape-lean'))
from shape import V, ev, K, fin
M = open(os.path.join(H, '..', 'corners', 'multi_lap', 'mover_words.txt')).read().split()


def paint(lap, n):
    col, black, x, y, dx, dy = {}, 0, 0, 0, 0, 1
    for k in range(n):
        E, (x, y, dx, dy) = ev(lap(k), x, y, dx, dy); new = 0
        for a, b, c in E:
            if col.get((a, b)) == c: return None
            if (a, b) not in col: new += c
            col[a, b] = c
        black += new
    return black, new


for e in range(int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 12):
    best = None
    for js in itertools.product(range(3, 7), repeat=4):
        if sum(js) > 16: continue
        P = [fin(K(j), h) for j, h in zip(js, ((0, 1), (-1, 0), (0, -1), (1, 0)))]
        for a in range(3):
            q = fin(V * a + M[0] + V * e, (0, 1)); X = q[0] + sum(p[0] for p in P); Y = q[1] + sum(p[1] for p in P)
            if (2 - X) % 4 or (2 - Y) % 4: continue
            c = (2 - X) // 4
            for b in range(1, 8):
                d = (2 - Y) // 4 + b
                if c < 1 or d < 1: continue
                lap = lambda k: (V * (a + k // 2 * 2) + M[k % 2] + V * e + K(js[0]) + V * (b + k) + K(js[1]) + V * (c + k) + K(js[2])
                                 + V * (d + k) + K(js[3]))
                if paint(lap, 2) is None: continue
                z = paint(lap, 12)
                if z and not z[1]: best = min(best or (10**9,), (z[0], a, e, b, c, d, js))
    print(e, best, flush=True)
