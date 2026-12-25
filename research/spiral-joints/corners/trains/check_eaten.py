"""Separate simulator: the 113/193 corner eats one single 44/76 joint after two flips and becomes the 49-step corner."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'single_joint'))
from local import V, J, paint, walk, toks

W = [l.split()[1:] for l in open(os.path.join(here, 'corners.txt')) if l.startswith('two113_193 ')][0]
A, START, FLIPS, LAP, LAPS, WALL = 26, 1202, [(20, 27), (8, 17)], 9, 130, 1200


def lap_word(m, joint):
    x, w = START - 6 * m, ''
    if joint:
        t = m % 2; a = A + 2 * t; assert (x - a) % 4 == 0
        w = V * ((x - a) // 4) + J[t]; x = a - 6
    assert (x - 2 * m) % 4 == 0
    return w + V * ((x - 2 * m) // 4) + W[m % 2] + V * ((WALL + 60 - 6 * m - 2 * m - walk(W[m % 2], 0, 0, 0)[2]) // 4 + 1)


def run(joint, flips):
    global START
    START = 1202 if joint else 1200
    g = paint([(lap_word(m, joint), START - 6 * m, 2 * m, 0) for m in range(9)]); assert g is not None
    out = []
    for m in range(LAPS):
        if m == LAP:
            for q in flips: g[q] = not g.get(q, False)
        x, y, h, w, n = START - 6 * m, 2 * m, 0, [], 0
        while y < WALL - 6 * m:
            b = V[n % 32] == 'L' if n < 96 else g.get((x, y), False)
            g[x, y] = not b; w.append('L' if b else 'R'); n += 1
            h = (h + (3 if b else 1)) % 4
            x += (0, 1, 0, -1)[h]; y += (1, 0, -1, 0)[h]
            if n > 60000: return out, 'lost in lap %d' % m
        out.append([len(t) for t in toks(''.join(w)) if isinstance(t, str) and t])
    return out, 'regular'


for name, j, f in (('corner alone', 0, []), ('joint, no flips', 1, []), ('flips, no joint', 0, FLIPS), ('joint and flips', 1, FLIPS)):
    out, end = run(j, f)
    print(name, '->', end, len(out), 'laps; laps 6..20', out[6:21], 'last', out[-2:])
