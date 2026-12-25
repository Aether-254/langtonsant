"""Bands of black lines that the ant pushes outwards by running to and fro (both runs found by census.rs).

    python3 band.py

Plain simulation by a set of black squares. After each run the ant is put to the start of the way back by hand, as an end
that turns it round would do. No such end that works again and again is known.
"""
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
# rows from the top (X = black line), then the start of the ant: column mod 2, row under the top row, heading,
# is the band behind the ant missing?, is it the way west?
BANDS = {"three lines and one": [("XXX.X..", 1, 1, 2, False, True), ("XXX..X.", 0, 5, 1, False, False)],
         "four lines": [("X.XXX..", 1, 3, 2, False, True), ("XXXX...", 0, 4, 0, True, False)]}
WIDE = 1200

for name, runs in BANDS.items():
    top, steps, words = 0, 0, set()
    trips = 0
    for trip in range(40):
        rows, column, down, d, cut, west = runs[trip % 2]
        if trip == 0:
            black = {(x, -r) for x in range(WIDE) for r, c in enumerate(rows) if c == "X"}
        lo, hi = 20 + 12 * trip, WIDE - 20 - 12 * trip
        x = hi if west else lo
        while (x - column - top) % 2:
            x += 1
        y = top - down
        x0 = x
        if cut:
            black = {p for p in black if p[0] >= x0 - 1}
        turns = ""
        while (x > lo + 3) if west else (x < hi - 3):
            c = (x, y) in black
            turns += "L" if c else "R"
            black ^= {(x, y)}
            d = (d + (3 if c else 1)) % 4
            x, y = x + STEP[d][0], y + STEP[d][1]
            if len(turns) > 100 * WIDE:
                break
        steps += len(turns)
        new = runs[(trip + 1) % 2][0]
        a, b = lo + 12, hi - 12
        found = {(x, y) for x, y in black if a <= x < b}
        top = max(y for _, y in found)
        good = found == {(x, top - r) for x in range(a, b) for r, c in enumerate(new) if c == "X"}
        if not good:
            break
        n = len(turns) // 3
        words.add(("west" if west else "east", next(q for q in range(2, 200) if turns[n:n + 60] == turns[n + q:n + q + 60])))
        trips += 1
    print(f"{name}: {trips} of 40 runs left exactly the predicted band, {top} rows higher, steps per period {sorted(words)}")
