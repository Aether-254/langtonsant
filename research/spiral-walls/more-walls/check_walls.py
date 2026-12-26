"""Separate check of the new walls; shares no code with the searches.   python check_walls.py
Lays the laps of a wall word on top of each other, each lap shifted, on columns -40..39 of an infinite wall. Every square that was
visited before must have the colour that visit left; from lap 15 on a square visited for the first time must be white."""
import itertools
D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
def path(w, h):
    x = y = 0; o = []
    for t in w:
        o.append((x, y, t)); h = (h + (1 if t == "R" else 3)) % 4; x += D[h][0]; y += D[h][1]
    return o, x, y, h
def heads(w): return [h for h in range(4) for q in [path(w, h)] if q[2] == 0 and q[3] == h and q[1]]
def fits(words, hs, shifts, laps):
    col = {}; ox = oy = 0; P = [path(w, h) for w, h in zip(words, hs)]
    for n in range(laps):
        o, X, Y, _ = P[n % len(P)]; k = 120 // abs(X) + 3
        for r in range(-k, k):
            for a, b, t in o:
                x = ox + r * X + a
                if -40 <= x < 40:
                    c = (x, oy + b)
                    if c in col:
                        if col[c] != t: return False
                    elif t == "L" and n >= 15: return False
                    col[c] = "R" if t == "L" else "L"
        s = shifts[n % len(P)]; ox = (ox + s[0]) % abs(X); oy += s[1]
    return True
def search(words, nets):   # all shifts between the laps, with the given rise per cycle
    out = []; p = abs(path(words[0], heads(words[0])[0])[1])
    for hs in itertools.product(*[heads(w) for w in words]):
        if len({path(w, h)[1] > 0 for w, h in zip(words, hs)}) > 1: continue
        for net in nets:
            for dx in itertools.product(range(p), repeat=len(words)):
                for dy in itertools.product(range(-5, 6), repeat=len(words) - 1):
                    sh = list(zip(dx, dy + (net - sum(dy),)))
                    if all(fits(words, hs, sh, n) for n in (4, 18, 60)): out.append((hs, sh))
    return out
def X(k): return "RRRRL" + "RRLL" * k + "RRRR" + "LLRR" * k + "LLLL" + "RRLL" * k + "RLLRRRRLLRLRRRRLLLLRLLRLRRL"
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
if __name__ == "__main__":
    assert X(1) == "RRRRLRRLLRRRRLLRRLLLLRRLLRLLRRRRLLRLRRRRLLLLRLLRLRRL"
    print("V", search([V], (2, -2))); print("V with one pair of turns exchanged", search([V[:-2] + "RL"], (1, -1, 2, -2)))
    for k in range(4): print("X", k, len(X(k)), search([X(k)], (1, -1)))
    print("32/32", search(["RRRRLLRRRRLLRLRRRRLLLLRLLLLRLRLL", "RRRRLRRRRLLLLRLRRLLLLRRLLLLRRLRL"], (1, -1)))
    print("36/36/56", search(["RRRRLRLLRRRRLLRRRRLLRLRLLRRRRLLRLLLL", "RRRRLRRLLLLRRLRLRRLLLLRRLLLLRRLRLLLL", "RRRRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLLRRRRLLRLLLLRRRRLRLLLL"], (1, -1)))
