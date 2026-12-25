"""Two kinds of wall that carry any sequence of bits.

    python3 data_wall.py [random trials]

West (wall on the left):  pieces A = RRRRLRRRRLLLLRLLLLRL and B = LRRL, two squares each.
    A lap whose turns are any sequence of A and B leaves a wall that serves the sequence with A and B exchanged, one row
    further out and one column further east.
East (wall on the right): pieces X = RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL (six squares) and B = LRRL (two squares).
    A lap whose turns are any sequence of X and B leaves a wall that serves the same sequence, one row further out and one
    column further west.

Part 1 checks this exactly for all periodic sequences of up to 12 pieces. That is enough for all sequences, also not periodic
ones, if every check only looks at a bounded number of neighbouring pieces; part 1 prints these bounds.
Part 2 is a plain simulation of random sequences on a finite strip, by a set of black squares.
"""
import itertools, random, sys
A, B, X = "RRRRLRRRRLLLLRLLLLRL", "LRRL", "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL"
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
KINDS = {"west": ({"0": A, "1": B}, 1, 1, True), "east": ({"0": X, "1": B}, -1, 1, False)}   # pieces, shift, exchanged?


def heading(piece, way):
    """The heading with which a piece begins, so that it goes the right way."""
    for d0 in range(4):
        x, y, d = track(piece, 0, 0, d0)[1]
        if d == d0 and y == 0 and (x < 0) == (way == "west"):
            return d0


def track(word, x, y, d):
    cells = []
    for c in word:
        cells.append((x, y))
        d = (d + (1 if c == "R" else 3)) % 4
        x, y = x + STEP[d][0], y + STEP[d][1]
    return cells, (x, y, d)


def swap(bits):
    return "".join("10"[int(b)] for b in bits)


def exact(way, bits):
    """Periodic sequence: does a lap over the wall made by all earlier laps give exactly the predicted turns?"""
    pieces, t, h, exchanged = KINDS[way]
    d0 = heading(B, way)
    laps = []
    for b in (bits, swap(bits) if exchanged else bits):
        word = "".join(pieces[c] for c in b)
        cells, (dx, dy, d) = track(word, 0, 0, d0)
        assert (dy, d) == (0, d0)
        laps.append((word, cells, abs(dx), dx))
    # visits[k][cell class] = how often a lap of kind k comes to the squares of this class
    visits = []
    for word, cells, m, dx in laps:
        v = {}
        for x, y in cells:
            v[x % m, y] = v.get((x % m, y), 0) + 1
        visits.append((v, m))
    word, cells, m, dx = laps[0]
    if exchanged:                                               # the two laps differ in length only in steps, not in squares
        assert laps[1][2] == m
    top = max(y for _, c, _, _ in laps for _, y in c)
    seen = {}
    for i, (x, y) in enumerate(cells):                          # order: earlier periods first
        r = x % m
        seen.setdefault((r, y), []).append((-((x - r) // dx), i, word[i]))
    for (x, y), l in seen.items():
        l.sort()
        turns = "".join(c for _, _, c in l)
        if "RR" in turns or "LL" in turns:
            return False
        n, j = 0, 1
        while y + j * h <= top:                                 # the lap j laps before this one
            n += visits[j % 2 if exchanged else 0][0].get(((x + j * t) % m, y + j * h), 0)
            j += 1
        if (n % 2 == 1) != (turns[0] == "L"):
            return False
    return True


def strip(way, n, laps, rng):
    """n random pieces, 12 forced laps to build the wall, then `laps` laps in which the ant is only put to the start."""
    pieces, t, h, exchanged = KINDS[way]
    d0 = heading(B, way)
    bits = "".join(rng.choice("01") for _ in range(n))
    black = {(x, y) for x in range(-7 * n, 7 * n) for y in range(-24, -18) if rng.random() < .5}   # dirt far below
    steps = 0
    for lap in range(-12, laps):
        b = swap(bits) if exchanged and lap % 2 else bits
        x, y, d = lap * t, lap * h, d0
        skip = 5 * (lap + 13)                                   # every lap begins and ends inside the one before it
        x, y, d = track("".join(pieces[c] for c in b[:skip]), x, y, d)[1]
        for number, c in enumerate(b[skip:len(b) - skip]):
            for turn in pieces[c]:
                if lap >= 0 and number >= 5:                    # the ant alone
                    if ((x, y) in black) != (turn == "L"):
                        return False, lap, number
                    steps += 1
                black ^= {(x, y)}
                d = (d + (1 if turn == "R" else 3)) % 4
                x, y = x + STEP[d][0], y + STEP[d][1]
    return True, laps, steps


if __name__ == "__main__":
    for way, (pieces, t, h, _) in KINDS.items():
        d0 = heading(B, way)
        for c, p in pieces.items():
            cells = track(p, 0, 0, d0)[0]
            print(f"{way}: piece {p} columns {min(x for x, _ in cells)}..{max(x for x, _ in cells)}, "
                  f"rows {min(y for _, y in cells)}..{max(y for _, y in cells)}")
        good = [exact(way, "".join(b)) for n in range(1, 13) for b in itertools.product("01", repeat=n)]
        print(f"{way}: {sum(good)} of {len(good)} periodic sequences of up to 12 pieces are right")
    rng, trials = random.Random(1), int(sys.argv[1]) if len(sys.argv) > 1 else 30
    for way in KINDS:
        r = [strip(way, 400, 20, rng) for _ in range(trials)]
        print(f"{way}: {sum(x[0] for x in r)} of {trials} random strips of 400 pieces ran 20 laps as predicted "
              f"({sum(x[2] for x in r if x[0])} steps)", [x for x in r if not x[0]][:3])
