#!/usr/bin/env python3
"""Checks, by plain simulation (set of black squares), of the definitions used in WallMemory.lean.
1. In the real 19-square spiral, find the joint words after flipping three squares.
2. Random block sequences (V / joint) in a finite piece of wall: run the ant over it lap after lap.
3. The finite starts of WallMemoryFinite.lean: build the board, run the ant, read the bits."""
import itertools, os, random, re
V  = 'RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
J0 = 'RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR'
J1 = 'RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR'
WORD = [(V, J0), (V, J1)]; WID = (4, 6)

def go(black, x, y, dx, dy, n):
    out = []
    for _ in range(n):
        if (x, y) in black: black.discard((x, y)); dx, dy = -dy, dx; out.append('L')
        else: black.add((x, y)); dx, dy = dy, -dx; out.append('R')
        x += dx; y += dy
    return ''.join(out), x, y, dx, dy

def spiral():
    here = os.path.dirname(os.path.abspath(__file__))
    line = [l for l in open(here + '/../seeds.txt') if l.startswith('19 ')][0].split()
    assert line[1:4] == ['0', '0', '0']
    b = {tuple(map(int, c.split(','))) for c in line[4:]}
    _, *s = go(b, 0, 0, 0, 1, 1200000)
    for c in [(-269, -31), (-267, -30), (-268, -28)]: b ^= {c}
    w, *s = go(b, *s, 300000)
    for j in (J0, J1):
        n1 = w.count(V + V + j + V + V); n2 = w.count(V + V + j + j + V + V)
        print(len(j), 'steps: single joints', n1, ' adjacent pairs', n2)
        assert n1 and n2

def random_walls(trials, blocks, laps, seed=1):
    rng = random.Random(seed)
    for t in range(trials):
        c = [rng.random() < rng.choice((.1, .5, .9)) for _ in range(blocks)]
        x0 = [0]
        for q in c: x0.append(x0[-1] - WID[q])
        def visits(k, i, j):    # squares visited by blocks i .. j-1 on lap k, from the words only
            x, y, dx, dy = x0[i] + 2 * (k % 2), 2 * k, 0, 1
            for q in c[i:j]:
                for ch in WORD[k % 2][q]:
                    yield x, y
                    dx, dy = (-dy, dx) if ch == 'L' else (dy, -dx)
                    x += dx; y += dy
        b = set()               # board before lap 0: parity of the visits of 5 earlier laps
        for k in range(-5, 0):
            for p in visits(k, 0, blocks): b ^= {p}
        i, j = 5, blocks - 5    # the outer blocks are not simulated, their visits are just applied
        for k in range(laps):
            for p in visits(k, 0, i): b ^= {p}
            w = ''.join(WORD[k % 2][q] for q in c[i:j])
            turns, x, y, dx, dy = go(b, x0[i] + 2 * (k % 2), 2 * k, 0, 1, len(w))
            assert turns == w and (x, y, dx, dy) == (x0[j] + 2 * (k % 2), 2 * k, 0, 1)
            for p in visits(k, j, blocks): b ^= {p}
            m = (k + 1) // 2    # read the bits before lap k + 1 (read_even / read_odd in Lean)
            for q in range(i, j):
                v = (x0[q] - 2, 4 * m - 4) not in b if k % 2 else (x0[q] - 2, 4 * m - 3) in b
                assert v == c[q]
    print(trials, 'random walls of', blocks, 'blocks,', laps, 'laps: all turns and bits as predicted')

def finite_starts(nbits, laps):
    here = os.path.dirname(os.path.abspath(__file__))
    src = open(here + '/../../../TwelveSquareSpiral.lean').read()     # word lengths and 12 squares only
    size = {n: len(re.findall('[LR]', w)) for n, w in re.findall(r'def (w\d+) : List Bool :=\s*\[([^\]]*)\]', src)}
    segs = [(int(a), w) for a, w in re.findall(r'⟨(\d+), (w\d+),', src)]
    lap = lambda m: sum(32 * (a + m) + size[w] for a, w in segs)
    q = 4 * nbits + 2
    base = {tuple(map(int, c)) for c in re.findall(r'\((-?\d+), (-?\d+)\)', src.split('def cells')[1].split(']')[0])}
    assert len(base) == 12 and len(segs) == 16
    _, *pos = go(base, 0, 0, 0, 1, 17393 + sum(lap(m) for m in range(q)))
    assert pos == [33 + 4 * q, 4, 1, 0]
    for bits in itertools.product((0, 1), repeat=nbits):
        c = [0] + [v for b in bits for v in (b, 1 - b, 1)] + [0]
        strip, x = set(), 0
        for k in range(2 * q - 6, 2 * q):       # the wall of c before lap 2q: parity of six earlier passes
            x, y, dx, dy = 2 * (k % 2) + 12, 2 * k, 0, 1
            for t in [0] * 3 + c + [0] * 3:
                for ch in WORD[k % 2][t]:
                    strip ^= {(x - 5, y + 33)}
                    dx, dy = (-dy, dx) if ch == 'L' else (dy, -dx)
                    x += dx; y += dy
        inside = lambda p: -4 * q + 4 <= p[0] + 5 <= -1 and p[1] >= 27 + 4 * q
        b = {p for p in base if not inside(p)} | {p for p in strip if inside(p)}
        n0, s = len(b), pos
        for j in range(laps):
            got = [(-11 - 16 * t, 37 + 16 * nbits + 4 * j) not in b for t in range(nbits)]
            assert got == [bool(v) for v in bits]
            assert s == [33 + 4 * (q + j), 4, 1, 0]
            # each joint is 12 (J0) or 44 (J1) steps longer than V, and four V of a bit become V and two joints
            _, *s = go(b, *s, lap(q + j) + nbits * (32 + 88 - 128 + 32 + 152 - 128))
        print('finite start for bits', bits, 'with', n0, 'black squares: read correctly at', laps, 'laps')

if __name__ == '__main__':
    spiral()
    random_walls(60, 120, 20)
    random_walls(60, 121, 21, 2)
    finite_starts(1, 12)
    finite_starts(2, 8)
