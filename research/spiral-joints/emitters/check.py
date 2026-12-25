"""Separate simulator (dictionary of black squares) for the boards written by emit.rs.
python3 check.py BOARDS LAPS [ID ...]      BOARDS: lines "id x y heading x,y x,y ..." (a leading word POOL is ignored)
Cuts the turns into V V.. and other words, groups them into laps, and prints for each board: black squares, laps, period m,
the words of the last m laps (r = right turn, l = left turn, no letter = joint) and the displacement of every word.
A board counts as regular only if in the last half of the laps every word equals the word m laps before and all gaps grow linearly.
A gap that shrinks is reported as NOT REGULAR: two pieces will meet later."""
import sys, re
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
def turns(black, x, y, h, n):
    black = dict.fromkeys(black, 1); out = []; pos = []
    for _ in range(n):
        pos.append((x, y, h))
        if black.pop((x, y), None): out.append("L"); h = (h - 1) % 4
        else: black[x, y] = 1; out.append("R"); h = (h + 1) % 4
        x += STEP[h][0]; y += STEP[h][1]
    return "".join(out), pos
def disp(w):                                  # displacement of a word, ant going west like the wall before a corner
    x = y = 0; h = 0
    for c in w: h = (h + (1 if c == "R" else 3)) % 4; x += STEP[h][0]; y += STEP[h][1]
    return x, y, h
REF = disp(V)
ROT = next(r for r in range(4) if (lambda x, y: [(x, y), (y, -x), (-x, -y), (-y, x)][r])(REF[0], REF[1]) == (-4, 0))
def along(w): x, y, h = disp(w); x, y = [(x, y), (y, -x), (-x, -y), (-y, x)][ROT]; return x, y
def pieces(w):
    runs = [(m.start(), m.end()) for m in re.finditer("(?:%s){2,}" % V, w)]
    return [((b - a) // 32, w[b:c]) for (a, b), (c, _) in zip(runs, runs[1:])]
def laps(ps):
    out = [[]]; turn = 0
    for run, w in ps:
        out[-1].append((run, w)); t = (w.count("R") - w.count("L")) % 4; turn += -1 if t == 3 else t
        if -turn >= 4 * len(out): out.append([])
    return out[:-1]
def period(ls, limit=16):
    n = len(ls)
    for m in range(1, limit + 1):
        if n // 2 > 2 * m and all(len(ls[i]) == len(ls[i - m]) == len(ls[i - 2 * m]) and all(a[1] == b[1] == c[1] and a[0] - b[0] == b[0] - c[0] >= 0
            for a, b, c in zip(ls[i], ls[i - m], ls[i - 2 * m])) for i in range(n // 2, n)): return m
def main():
    want = set(sys.argv[3:]); L = int(sys.argv[2])
    for line in open(sys.argv[1]):
        f = line.split()
        if f and f[0] == "POOL": f = f[1:]
        if len(f) < 5 or "," not in f[4] or (want and f[0] not in want): continue
        x, y, h = map(int, f[1:4]); black = [tuple(map(int, z.split(","))) for z in f[4:]]; n = 60000; ls = []
        while len(ls) < L and n < 3e7:
            n *= 2; w, _ = turns(black, x, y, h, n); ls = laps(pieces(w))
            if w[-1040:] == w[-1144:-104]: print(f[0], len(black), "black: HIGHWAY"); break
        else:
            ls = ls[:L]; m = period(ls); print(f[0], len(black), "black,", len(ls), "laps,", n, "steps:", f"regular, period {m}" if m else "NOT REGULAR")
            for l in ls[-(m or 6):]:
                print("   ", "  ".join(f"V^{r} {len(w)}{ {0:'',1:'r',3:'l',2:'u'}[(w.count('R')-w.count('L'))%4]}{along(w)}" for r, w in l))
if __name__ == "__main__": main()
