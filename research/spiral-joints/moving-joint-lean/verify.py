"""Independent check of the Lean statements with a plain ant (set of cells).  python3 verify.py [laps] [LEAN FOLDER]
Reads the words and the start from the Lean files.  1: the finite start of MovingJointFinite; 2: the infinite wall of
MovingJoint, cut off far away; 3: outside the strip it is the clean wall."""
import os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); laps = int(sys.argv[1]) if len(sys.argv) > 1 else 80
root = sys.argv[2] if len(sys.argv) > 2 else os.path.join(H, '..', '..', '..')
rd = lambda f: open(os.path.join(root, f)).read()
wl = lambda s: ''.join(re.findall('[LR]', s))
t = rd('MovingJoint.lean'); M = [wl(re.search(r'def M%d : List Bool :=\s*\[([LR,\s]*)\]' % i, t).group(1)) for i in (0, 1)]
b = re.findall(r'\[([LR,\s]+)\]', re.search(r'def K \(j : Nat\).*?\n\n', rd('LShapedSpiralBase.lean'), re.S).group())
K = lambda j: wl(b[0]) + wl(b[1]) * j + wl(b[2])
V = 'RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
assert [len(M[0]), len(M[1]), len(K(3)), len(K(6))] == [62, 134, 303, 393]
d = rd('MovingJointFiniteData.lean')
cells = {(int(a), int(c)) for a, c in re.findall(r'\((-?\d+), (-?\d+)\)', d[:d.index('def cells :')])}


def go(black, z, word):   # follow the ant, compare each turn with the word
    x, y, dx, dy = z
    for i, w in enumerate(word):
        left = (x, y) in black
        assert left == (w == 'L'), ('wrong turn', i)
        black ^= {(x, y)}; dx, dy = (-dy, dx) if left else (dy, -dx); x += dx; y += dy
    return x, y, dx, dy


# 1
B, z, n = set(cells), (0, 0, 0, 1), 0
for k in range(laps):
    e, h = k % 2, k // 2
    assert z == (2 * k, 2 * k, 0, 1)
    z = go(B, z, V * (2 * h)); assert z == (2 * e - 4 * h, 2 * k, 0, 1), 'column of the joint'
    z = go(B, z, M[e]); assert z == (2 * e - 4 * h - 9 - 4 * e, 2 * k - 1, 0, 1)
    w = V * 6 + K(3) + V * (1 + k) + K(3) + V * (5 + k) + K(6) + V * (1 + k) + K(3)
    z = go(B, z, w); n += 64 * h + len(M[e]) + len(w)
print(f'finite start: {len(cells)} black squares, {laps} laps, {n} steps as stated')

# 2: walls of 2 N + 1 blocks; the board of `wall k` is painted by its definition
P = lambda e, i: (-4 * i + 2 * e, 2 * e) if i <= 0 else (-4 * i - 5 - 2 * e, 2 * e - 1)


def path(w, x, y):
    dx, dy = 0, 1; out = []
    for c in w: out.append((x, y)); dx, dy = (-dy, dx) if c == 'L' else (dy, -dx); x += dx; y += dy
    return out


def wall(k, joint=True, N=60, back=8):
    B = set()
    for q in range(k - back, k):
        e, h = q % 2, q // 2
        for i in range(-N, N + 1):
            x, y = P(e, i) if joint else (-4 * i + 2 * e, 2 * e)
            for c in path(M[e] if joint and i == 0 else V, x - 4 * h, y + 4 * h): B ^= {c}
    return B


for k in range(-3, 5):
    e, h = k % 2, k // 2; I = 40
    B = wall(k)
    for i in range(-60, -I):                                   # the part of the lap before block -I
        x, y = P(e, i)
        for c in path(V, x - 4 * h, y + 4 * h): B ^= {c}
    x, y = P(e, -I); go(B, (x - 4 * h, y + 4 * h, 0, 1), V * I + M[e] + V * I)
    cut = lambda s: {(a, b) for a, b in s if abs(a) < 100 and 2 * k - 8 <= b}
    assert cut(B) == cut(wall(k + 1)), 'board after the pass'
    B, C = wall(k), wall(k, False)
    assert {(a, b) for a, b in cut(B) if a + b >= 6} == {(a, b) for a, b in cut(C) if a + b >= 6}
    D = {(a - 5, b - 1) for a, b in C}
    assert {(a, b) for a, b in cut(B) if a + b <= -20} == {(a, b) for a, b in cut(D) if a + b <= -20}
    assert min(a for a, b in B if b == 2 * k - 2) == -2 * k - 2, 'column of the edge'
    assert cut(wall(k + 2)) == cut({(a - 4, b + 4) for a, b in B})
print('infinite wall: turns, next board, clean sides, edge column and shift (-4, 4) as stated, laps -3 .. 4')
