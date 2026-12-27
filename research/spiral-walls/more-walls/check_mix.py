# Lays laps of random walls made of B and X_k on top of each other. Shares no code with check_tables.py or test_plain_ant.py.
# Lap m of the whole row starts at (-m, m). Every square has to be used R, L, R, L, ... or L, R, L, R, ... through all laps, and no square above
# the first lap may be needed black.
import random
from collections import Counter
B = "LRRL"
X = lambda k: "RRRRL" + "RRLL"*k + "RRRR" + "LLRR"*k + "LLLL" + "RRLL"*k + "RLLRRRRLLRLRRRRLLLLRLLRLRRL"

def test(seq, laps):
    word, colour, first = "".join(seq), {}, {}
    for m in range(laps):
        x, y, h = -m, m, 1
        for c in word:
            need = c == "L"
            if (x, y) not in colour:
                colour[x, y] = first[x, y] = need
            if colour[x, y] != need:
                return "conflict"
            colour[x, y] = not need
            h = (h + (3 if need else 1)) % 4
            dx, dy = ((0, 1), (1, 0), (0, -1), (-1, 0))[h]
            x += dx; y += dy
        if (y, h) != (m, 1):
            return "wrong end"
        if m == 0:
            width = x
    # the 40 columns at each end are left out: there the row of pieces stops
    if any(need and y > 3 and 40 < x < width - 40 for (x, y), need in first.items()):
        return "black square outside"
    return "ok"

random.seed(5)
count = Counter()
for _ in range(150):
    seq = [B if random.random() < .4 else X(random.randrange(13)) for _ in range(40)]
    count[test([B]*30 + seq + [B]*30, 30)] += 1
print("random walls:", dict(count))
w = X(2)
bad = w[:9] + ("L" if w[9] == "R" else "R") + w[10:]
control = test([B]*20 + [bad] + [B]*20, 30)
print("one turn changed:", control)
assert count == {"ok": 150} and control != "ok"
