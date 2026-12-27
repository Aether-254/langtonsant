"""Second look at what mixtree.rs reports. Shares no code with it: a plain ant on a set of black squares, one long run, no repair.
usage: python check_mixtree.py LOGFILE [LINES]      (lines "CANDIDATE" or "long" of mixtree, family X or V)
Walls are laid as boards that many earlier laps would have left; the ant is put back on the incoming wall after each lap, as in mixtree."""
import re, sys
V = "LLLLRLRRRRLLLLRLRRRRLRLLLLRRRRLR"  # mirrored: outside on the left like the other pieces, so the ant turns left on white
def word(n):
    if n == "B": return "LRRL"
    if n == "V": return V
    k = int(n[1:]); return "RRRRL" + "RRLL"*k + "RRRR" + "LLRR"*k + "LLLL" + "RRLL"*k + "RLLRRRRLLRLRRRRLLLLRLLRLRRL"
def walk(w):
    x = y = 0; dx, dy = 1, 0; out = []
    for c in w:
        out.append((x, y))
        dx, dy = (dy, -dx) if c == "R" else (-dy, dx)
        x += dx; y += dy
    assert (y, dx, dy) == (0, 1, 0); return out, x
def row(txt, far):
    names, start = txt.rsplit(" @", 1); start = int(start); names = names.split(); f = "V" if "V" in names[0] else "B"
    wd = walk(word(f))[1]; r = []; p = start
    while p > -far: p -= wd; r.append((p, f))
    r.reverse(); p = start
    for n in names: r.append((p, n)); p += walk(word(n))[1]
    while p < far: r.append((p, f)); p += wd
    return r
def lay(r, t, h):
    b = set()
    for m in range(1, 90//h + 1):
        for p, n in r:
            for u, v in walk(word(n))[0]: b ^= {(p - m*t + u, -m*h + v)}
    return b
def run(line, laps=60):
    a, b = re.search(r"\[(.*) \| (.*)\] flips", line).groups(); fl = re.search(r"flips=(.*) steps", line).group(1).split()
    v = "V" in a; t, h = (-2, 2) if v else (-1, 1); A, B = row(a, 700), row(b, 700); LA, LB = lay(A, t, h), lay(B, t, h)
    g = {c for c in LA if c[1] >= c[0]} | {(v_, -u) for u, v_ in LB if v_ > -u}
    for f in fl: g ^= {tuple(map(int, f.split(",")))}
    ia = min(i for i, e in enumerate(A) if e[0] >= -30); jb = min(i for i, e in enumerate(B) if e[0] >= 30); out = []
    for n in range(laps):
        x, y, dx, dy = A[ia+n][0] + n*t, n*h, 1, 0; goal = (n*h, -(B[jb+n][0] + n*t)); s = 0
        while not ((x, y) == goal and (dx, dy) == (0, -1)):
            blk = (x, y) in g; g ^= {(x, y)}
            dx, dy = (dy, -dx) if blk == v else (-dy, dx)
            x += dx; y += dy; s += 1
            if s > 20000: return out
        out.append(s)
        for p, nm in B[jb+n: jb + 6 + 2*laps - n]:
            for c in word(nm):
                blk = (x, y) in g; g ^= {(x, y)}
                if blk != (c == ("R" if v else "L")): return out[:-1]
                dx, dy = (dy, -dx) if c == "R" else (-dy, dx); x += dx; y += dy
    return out
if __name__ == "__main__":
    n = 0
    for l in open(sys.argv[1], encoding="utf8"):
        if not l.startswith(("CAND", "long")): continue
        want = eval(re.search(r"steps=(\[.*\])", l).group(1)); got = run(l, 60 if l[0] == "C" else len(want) + 1)
        ok = got[:len(want)] == want
        d = [got[i+2] - got[i] for i in range(len(got) - 2)]
        print("same" if ok else "DIFFERENT", "laps:", len(got), "| change of the lap length over two laps, at the end:", d[-6:]); n += 1
        if len(sys.argv) > 2 and n >= int(sys.argv[2]): break
