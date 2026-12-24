"""Independent simulator: run every J_*.txt from its picture; test the wall phase and the period-104 highway.

File format: first line "row column heading" (0 = up), then the picture, X = black, row 0 on top.
"""
import glob, os
here = os.path.dirname(os.path.abspath(__file__))
STEPS, TAIL = 900_000, 100_000
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
for f in sorted(glob.glob(os.path.join(here, "J_*.txt"))):
    lines = open(f).read().split("\n")
    y, x, d = map(int, lines[0].split())
    black = {(i, j) for j, r in enumerate(lines[1:]) for i, c in enumerate(r) if c == "X"}
    n = len(black); turns = []; pos = []
    for _ in range(STEPS):
        if (x, y) in black: black.discard((x, y)); d = (d - 1) % 4; turns.append("L")
        else: black.add((x, y)); d = (d + 1) % 4; turns.append("R")
        x += (0, 1, 0, -1)[d]; y += (-1, 0, 1, 0)[d]; pos.append((x, y))
    t = STEPS - 1
    while t >= 104 and turns[t] == turns[t - 104]: t -= 1
    w = "".join(turns)
    shift = (pos[-1][0] - pos[-105][0], pos[-1][1] - pos[-105][1])
    print(os.path.basename(f), n, "highway", STEPS - t > TAIL and shift != (0, 0), "from step", t - 104,
          "shift", shift, "last long wall run at", w.rfind(V * 5), flush=True)
