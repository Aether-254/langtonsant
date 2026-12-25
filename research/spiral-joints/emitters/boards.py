"""Picture boards ("row column heading", then rows of . and X) as lines for emit.rs and check.py.   python3 boards.py FILE... """
import sys, os
for f in sys.argv[1:]:
    head, *rows = open(f).read().split("\n"); r0, c0, h = map(int, head.split())
    cells = [(c, -r) for r, row in enumerate(rows) for c, ch in enumerate(row) if ch == "X"]
    ax = (min(x for x, _ in cells) + max(x for x, _ in cells)) // 2; ay = (min(y for _, y in cells) + max(y for _, y in cells)) // 2
    print(os.path.basename(f)[:-4], c0 - ax, -r0 - ay, h, " ".join(f"{x-ax},{y-ay}" for x, y in cells))
