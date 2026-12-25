#!/usr/bin/env python3
"""slot.py table    prints the table `tab` of WallWrite.lean (12 states of a slot of six blocks)
slot.py spacing  four slots, all 16 patterns, for each distance between slots (simulation of a long clean wall)
Wall frame: pass k starts at (0 or 2, 2k) heading north and runs in direction -x; black squares are a set."""
import sys
from itertools import product
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
J0 = "RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR"
J1 = "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"
S = 6 if sys.argv[1] == 'table' else 40       # blocks simulated; blocks outside are taken as clean
sx = lambda k: 2 * (k % 2)
def ev(w, x, y):
    dx, dy, o = 0, 1, []
    for c in w:
        o.append((x, y)); dx, dy = (-dy, dx) if c == 'L' else (dy, -dx); x += dx; y += dy
    return o
def force(b, k, i, j):
    for p in ev(V * (j - i), -4 * i + sx(k), 2 * k): b ^= {p}
def clean():
    b = set()
    for k in range(-8, 0): force(b, k, -10, S + 10)
    return b
def half(b, k):                                # one pass; None if the ant leaves the wall
    force(b, k, -10, 0)
    x, y, dx, dy = sx(k), 2 * k, 0, 1; w = ''; end = (x - 4 * S, y, 0, 1)
    while not w or (x, y, dx, dy) != end:
        if len(w) > 20000 or not -4 * S - 3 <= x <= 6: return None
        c = 'L' if (x, y) in b else 'R'; w += c; b ^= {(x, y)}
        dx, dy = (-dy, dx) if c == 'L' else (dy, -dx); x += dx; y += dy
    force(b, k, S, S + 10)
    return w
def dec(w):
    o = ''
    while w:
        for n, s in ('V', V), ('J', J0), ('j', J1):
            if w.startswith(s): o += n; w = w[len(s):]; break
        else: return o + '?'
    return o
MV = [[(-9,-4),(-9,-2),(-12,-1)], [(-13,-2),(-14,-3),(-17,0)], [(-12,0),(-14,-1),(-16,0)]]
NX = [0, 1, 2, 4, 5, 1, 7, 8, 2, 10, 11, 1]
def table():
    inn = lambda x: -20 <= x <= -1
    low = lambda b, k: {(x, y - 2 * k) for x, y in b if inn(x)}
    def lap(b, k): p = low(b, k); w = half(b, k); q = low(b, k + 1); return p, w, q, half(b, k + 1)
    st = {0: lap(clean(), 0)}; b = clean(); k = 0
    for s, fin in (0, 1), (1, 2), (2, 1):
        b ^= {(x, y + 2 * k) for x, y in MV[s]}
        for i in range(7):
            r = lap(b, k); k += 2
            if i < 3: st[3 + 3 * s + i] = r
        st.setdefault(fin, r)
    dep = {(s, h): -min(y for x, y in ev(st[s][1 + 2 * h], sx(h), 0)) for s in range(12) for h in (0, 1)}
    for _ in range(9):                         # depth to which the colours must be known
        for s in range(12):
            for a, c in ((s, 0), (s, 1)), ((s, 1), (NX[s], 0)): dep[a] = max(dep[a], dep[c] - 2)
        for s in range(3): dep[s, 0] = max(dep[s, 0], dep[3 + 3 * s, 0])
    dep[1, 0] = dep[2, 0] = 6
    n = lambda p, d: sum(1 << ((y + 9) * 24 + x + 24) for x, y in p if y >= -d)
    w = lambda w: (sum(1 << i for i, c in enumerate(w) if c == 'L'), len(w))
    h = lambda s, i: '⟨%d, 0x%x, 0x%x, %d⟩' % (dep[s, i], n(st[s][2 * i], dep[s, i]), *w(st[s][1 + 2 * i]))
    print('def tab : List (Half × Half) := [\n' + ',\n'.join('  (%s,\n   %s)' % (h(s, 0), h(s, 1)) for s in range(12)) + ']')
def spacing():
    for m in MV[0], [(-9,-2),(-11,-3),(-12,-1)]:
        for d in range(1, 9):
            bad = []
            for bits in product((0, 1), repeat=4):
                b = clean(); want = ''; i = 0
                for q in range(4):
                    if bits[q]: b ^= {(x - 4 * d * q, y) for x, y in m}
                while i < S:
                    on = (i - 1) % d == 0 and 0 <= (i - 1) // d < 4 and bits[(i - 1) // d]
                    want += 'JJ' if on else 'V'; i += 3 if on else 1
                for k in range(13):
                    w = half(b, k)
                    if w is None: break
                if w is None or dec(w) != want: bad.append(''.join(map(str, bits)))
            print('flips', m, 'distance', d, 'blocks:', 'all 16 patterns ok' if not bad else 'fails for %d of 16' % len(bad))
table() if sys.argv[1] == 'table' else spacing()
