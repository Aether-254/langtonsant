"""Check walls with the separate simulator of https://github.com/nasqret/langton (tools/walls.py).

    python3 check_walls.py /path/to/langton/tools

From the turn word and the shift per lap it builds the wall that endless laps leave behind, prints its rows, and lets
walls.check() run 8 laps along a piece of 900 columns. It also prints after how many laps a corner can repeat at the earliest.
"""
import sys
from math import gcd
sys.path.insert(0, sys.argv[1])
import walls

STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
# name, turn word, shift per lap: columns to the east, rows up
WORDS = [("V32", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2), ("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3),
         ("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1), ("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1),
         ("W48", "RRRRLRRRRLLLLRLRRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRL", 2, 4), ("E4", "RRLL", 1, 1),
         ("W16 (new)", "RRRRLRLRLLLLRLRL", 3, 1), ("E40 (new)", "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL", 5, 1),
         ("E44 (new)", "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRLLRRL", 7, 1),
         ("E48 (new)", "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 3, 1),
         ("W48b (new)", "RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL", 5, 1),
         ("E48b (new)", "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRLLRRLLRRL", 9, 1)]


def rows(word, t, h, depth=14):
    for start in range(4):
        x = y = 0; d = start; seen = {}
        for c in word:
            seen[x, y] = seen.get((x, y), 0) + 1
            d = (d + (1 if c == "R" else 3)) % 4
            x, y = x + STEP[d][0], y + STEP[d][1]
        if d != start or y or not x:
            continue
        s = abs(x); v = {}
        for (a, b), n in seen.items():
            v[a % s, b] = v.get((a % s, b), 0) + n
        top = max(b for _, b in v)
        black = lambda a, b: sum(v.get(((a + j * t) % s, b + j * h), 0) for j in range(1, 60)) % 2
        out = ["".join(".X"[black(a, b)] for a in range(s)) for b in range(top + 1, top - depth - 9, -1)]
        while out and "X" not in out[0]:
            out.pop(0)
        if out:
            yield ("west" if x < 0 else "east"), s, out[:depth]


for name, word, t, h in WORDS:
    for way, s, wall in rows(word, t, h):
        laps = walls.check(len(word), way, wall)
        if len(laps) < 8:
            continue
        # one lap moves the corner at the end of the side by h columns onwards, the wall by t columns to the east
        end, begin = (t + h, t - h) if way == "west" else (t - h, t + h)
        m = next(m for m in range(1, s + 1) if m * end % s == 0 == m * begin % s)
        print(f"{name}: {way}, {len(word)} steps for {s} squares, new rows per lap {sorted(set(laps))} ({len(laps)} laps), "
              f"corners between two such walls repeat after a multiple of {m} laps\n    {' / '.join(wall[:8])}")
        break
    else:
        print(name, "NOT CONFIRMED")
