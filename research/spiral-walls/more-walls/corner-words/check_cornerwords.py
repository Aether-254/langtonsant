"""Runs corners printed by cornerwords.rs with a plain ant on a set of black squares: start on wall A, 60 laps, nothing repaired.
usage: python check_cornerwords.py LOG [MAX]     (a line "SUMMARY convex N tail=c ..." after the corners tells the mode)"""
import re, sys
def piece(n):
    if n == "B": return "LRRL"
    k = int(n[1:]); return "RRRRL"+"RRLL"*k+"RRRR"+"LLRR"*k+"LLLL"+"RRLL"*k+"RLLRRRRLLRLRRRRLLLLRLLRLRRL"
def path(w, x, y, dx, dy):
    o = []
    for c in w:
        o.append((x, y)); dx, dy = (dy, -dx) if c == "R" else (-dy, dx); x += dx; y += dy
    return o, (x, y, dx, dy)
def run(word, row, convex, tail, a="B", laps=60, spoil=None):
    # one lap: 150 pieces of wall A, the corner, the row, then B; the board is what 200 earlier laps leave
    wa, na = piece(a), 150; wd = path(wa, 0, 0, 1, 0)[1][0]
    lap = wa*na + word + "".join(map(piece, row)) + "LRRL"*150
    sq, _ = path(lap, -na*wd, 0, 1, 0); sx, sy = (1, 1) if convex else (-1, 1)
    odd = set()
    for q in sq: odd ^= {q}
    g = set()
    if tail is not None: g = {(tail + t, t) for t in range(-300, 300)} if convex else {(tail - t, t) for t in range(-300, 300)}
    for n in range(1, 201): g ^= {(x - n*sx, y - n*sy) for x, y in odd}
    if spoil: g ^= {spoil}
    for n in range(laps):
        # the ant is put on wall A, 80 pieces before the corner, and one piece less for each lap
        i = (na - 80 + n)*len(wa); x, y = sq[i]; x += n*sx; y += n*sy; dx, dy = 1, 0
        if a != "B": g |= {(x - 1, y + 1)}; g -= {(x - 1, y), (x - 1, y - 1)}   # what the piece before would have left
        for c in lap[i:len(lap) - 4*(n + 5)]:
            if ((x, y) in g) != (c == "L"): return n
            g ^= {(x, y)}; dx, dy = (dy, -dx) if c == "R" else (-dy, dx); x += dx; y += dy
    return laps
if __name__ == "__main__":
    L = open(sys.argv[1]).read().split("\n"); s = [l for l in L if l.startswith("SUMMARY")][0]; convex = " convex " in s
    t = re.search(r"tail=(-?\d+)", s); a = re.search(r" a=(\w+)", s); C = [l for l in L if l.startswith("CORNER")]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else len(C); r = {}; b = {}
    for l in C[:mx]:
        w, row = re.search(r"word=(\S+) row=(.*)", l).groups(); w = "" if w == "-" else w; A = (w, row.split(), convex, int(t[1]) if t else None, a[1] if a else "B")
        k = run(*A); r[k] = r.get(k, 0) + 1; k = run(*A, spoil=(0, -1 if convex else 0)); b[k] = b.get(k, 0) + 1
    print("corners by laps survived:", r, "| with one square flipped:", b)
