"""Separate simulator for squares that are black from the start (lap 0) and lie outside the wall until the corner arrives.

Usage: python check_buried.py CORNER PHASE none|in|out|double "x,y x,y ..." [LAPS]
"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'single_joint'))
from local import V, J, paint, walk, toks

CORNERS = {l.split()[0]: l.split()[1:] for l in open(os.path.join(here, 'corners.txt'))}
G = 5


def simulate(corner, phase, kind, squares, laps=130, tail=None):
    words = CORNERS[corner]; dy = walk(words[0], 0, 0, 0)[2]; size = 1200
    start = size + (2 if kind == 'in' else 0)
    inn = {'in': [(4 * G + 6, 0)], 'double': [(4 * G + 12, 0), (4 * G + 6, 0)]}.get(kind, [])
    out = [(dy + 4 * G, 0)] if kind == 'out' else []

    def lap(m):
        t, x, w = m % 2, start - 6 * m, ''
        for a, p in inn:
            a += 2 * t; assert (x - a) % 4 == 0 <= x - a
            w += V * ((x - a) // 4) + J[t]; x = a - 6
        assert (x - 2 * m) % 4 == 0 <= x - 2 * m
        w += V * ((x - 2 * m) // 4) + words[(m + phase) % len(words)]; y = 2 * m + dy
        for b, p in out:
            b -= 2 * t; assert (b - y) % 4 == 0 <= b - y
            w += V * ((b - y) // 4) + J[t]; y = b + 6
        return w + V * ((size + 60 - 6 * m - y) // 4 + 1)

    g = paint([(lap(m), start - 6 * m, 2 * m, 0) for m in range(9)]); assert g is not None
    first, res, visited = {}, [], set()
    for q in squares: assert not g.get(q, False), 'square already black'; g[q] = True
    for m in range(laps):
        x, y, h, w, n = start - 6 * m, 2 * m, 0, [], 0
        while y < size - 6 * m:
            if (x, y) in squares: first.setdefault((x, y), m)
            b = V[n % 32] == 'L' if n < 96 else g.get((x, y), False)
            g[x, y] = not b; w.append('L' if b else 'R'); n += 1
            h = (h + (3 if b else 1)) % 4
            x += (0, 1, 0, -1)[h]; y += (1, 0, -1, 0)[h]
            if n > 80000 or max(abs(x), abs(y)) > 6000: return 'lost in lap %d' % m, res, first
        t = toks(''.join(w)); res.append([len(z) for z in t if isinstance(z, str) and z])
        if len(res[-1]) and res[-1][-1] > 2500: return 'lost in lap %d' % m, res, first
    return 'regular', res, first


if __name__ == '__main__':
    c, p, k, s = sys.argv[1:5]; sq = [tuple(map(int, z.split(','))) for z in s.split()]
    for kind, q in ((k, sq), (k, []), ('none', sq)):
        e, r, f = simulate(c, int(p), kind, q, int(sys.argv[5]) if len(sys.argv) > 5 else 130)
        print(c, 'phase', p, kind, q, '->', e, '| first read in laps', f, '|', r[4:20], '...', r[-4:])
