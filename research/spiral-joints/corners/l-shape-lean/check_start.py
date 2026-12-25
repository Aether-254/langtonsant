"""Independent check of the Lean data: read the cells and the corner words from the Lean files,
run a plain set-of-cells ant and compare it with the predicted laps.  python3 check_start.py [laps]"""
import re, sys, os
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), *['..'] * 4)
root = sys.argv[2] if len(sys.argv) > 2 else root
laps = int(sys.argv[1]) if len(sys.argv) > 1 else 60
base = open(os.path.join(root, 'LShapedSpiralBase.lean')).read()
lists = lambda name: [''.join(re.findall('[LR]', w)) for w in
    re.findall(r'\[([LR,\s]+)\]', re.search(r'def %s\b.*?(?=\n\n|\n/--|\ntheorem)' % name, base, re.S).group())]
C, = lists('C'); A, r, B = lists('K')
V = 'RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
word = lambda s: C if s == 'C' else A + r * int(s.split()[1]) + B
for f in ('LShapedSpiralData', 'LShapedSpiralTData', 'LShapedSpiralPlusData'):
    t = open(os.path.join(root, f + '.lean')).read()
    cells = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (-?\d+)\)', t[:t.index('def cells :')])]
    lap = re.search(r'def lap .*?:=(.*?)\n\n', t, re.S).group(1)
    parts = re.findall(r'reps (?:(\d+)|\((\d+) \+ k\)) \+\+ \(?(K \d|C)', lap)
    black, x, y, dx, dy, time = set(cells), 0, 0, 0, 1, 0
    assert len(black) == len(cells)
    for k in range(laps):
        for const, grow, w in parts:
            for turn in V * (int(const) if const else int(grow) + k) + word(w):
                left = (x, y) in black
                assert left == (turn == 'L'), (f, k, time)
                black ^= {(x, y)}
                dx, dy = (-dy, dx) if left else (dy, -dx)
                x += dx; y += dy; time += 1
    print(f, len(cells), 'black squares,', len(parts), 'walls,', sum(p[2] == 'C' for p in parts),
          'concave corners,', laps, 'laps and', time, 'steps as predicted')
