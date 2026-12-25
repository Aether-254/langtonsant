"""Check the ends found by ends.rs with a separate, plain simulation (a set of black squares).

    python3 check_ends.py results/ends_1_right_36.txt [turns]

The board is made from white squares by 14 earlier turns, whose turns are forced. Then the ant runs alone: it is put at the
far start of every run in, and has to make the run in, the word and the run out exactly.
"""
import sys
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
BANDS = {1: [("XXX.X..", (1, -1, 2), False), ("XXX..X.", (0, -5, 1), False), (1, 0)],
         2: [("X.XXX..", (1, -3, 2), False), ("XXXX...", (0, -4, 0), True), (0, 1)]}


def go(ant, turns):
    """The squares of a path with given turns, and the ant after it."""
    x, y, d = ant; cells = []
    for t in turns:
        cells.append((x, y)); d = (d + (1 if t == "R" else 3)) % 4
        x, y = x + STEP[d][0], y + STEP[d][1]
    return cells, (x, y, d)


def clean(run, west, a, b):
    """The run over the endless band from column a to column b: list of (ant, turn)."""
    rows, (x, y, d), cut = run
    x += (a - x) // 2 * 2
    black = {(c, -r) for r, ch in enumerate(rows) if ch == "X" for c in range(min(a, b) - 30, max(a, b) + 30) if not (cut and c < x - 1)}
    out = []
    while (x > b) if west else (x < b):
        t = "L" if (x, y) in black else "R"; out.append(((x, y, d), t))
        (_, (x, y, d)), _ = go((x, y, d), t), black.__ixor__({(x, y)})
    return out


def check(band, left, dx, phase, word, turns):
    west, east, rise = BANDS[band]
    sg, first, second = (1, west, east) if left else (-1, east, west)
    run = clean(first, left, sg * 1400, -sg * 60)
    zero = next(i for i, (a, _) in enumerate(run) if a[0] == 0) + phase

    leave = clean(second, not left, -sg * 40, sg * 200)
    end = go(run[zero][0], word)[1]                        # the ant after the word: where is it on the run out?
    up = rise[0 if left else 1]
    k = next(i for i, ((x, y, d), _) in enumerate(leave) if (y + up, d) == end[1:] and (x + up - end[0]) % 2 == 0 and i > 40)
    out = "".join(t for _, t in leave[k:k + 40]) * 400      # both runs have periods 4 or 20
    black, steps = set(), 0
    for lap in range(-14, turns):
        far = 1000 - 12 * (lap + 14)
        s = next(i for i, (a, _) in enumerate(run) if a[0] + lap * dx == sg * far)
        x, y, d = run[s][0]; x, y = x + lap * dx, y + lap
        plan = "".join(t for _, t in run[s:zero]) + word + out
        for i, t in enumerate(plan):
            if lap >= 0 and i > 60 and ((x, y) in black) != (t == "L"):
                return f"turn {lap}: step {i} is wrong ({zero - s} steps run in, {len(word)} steps word)"
            steps += lap >= 0
            black ^= {(x, y)}
            d = (d + (1 if t == "R" else 3)) % 4
            x, y = x + STEP[d][0], y + STEP[d][1]
            if i > zero - s + len(word) and x * sg > far - 6:
                break
    return f"{turns} turns right, {steps} steps"


if __name__ == "__main__":
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    for line in open(sys.argv[1]):
        w = line.replace(",", "").split()
        if w[0] == "#":
            band, left = int(w[2]), w[3] == "left"
        else:
            print(f"band {band} {'left' if left else 'right'} dx {w[1]} {w[-1]}: {check(band, left, int(w[1]), int(w[8]), w[-1], n)}")
