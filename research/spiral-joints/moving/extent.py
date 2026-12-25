"""How large a window does each joint of cases.txt need? Backtrack behind the furthest column, and rows read
relative to the top black row of the right half, in two settled laps (in ../fold.rs coordinates, V rows -4..0, add -2 per lap)."""
import verify_mover as M
orig = M.lap; log = []
def lap(black, x, y, h, goal, limit=60000):
    b, r, mn, back = black, [], x, 0
    out = orig(black, x, y, h, goal, limit)
    if out and goal < -100:
        c = set(black)
        while x > goal:
            q = (x, y) in c; r.append((x, y)); c ^= {(x, y)}; h = (h + (3 if q else 1)) % 4; x += M.STEP[h][0]; y += M.STEP[h][1]
        b2, m = 0, 10**9
        for u, v in r:
            m = min(m, u)
            if abs(u) < 90: b2 = max(b2, u - m)
        log.append((b2, min(v for u, v in r if abs(u) < 90), max(v for u, v in r if abs(u) < 90)))
    return out
M.lap = lap
for l in open("cases.txt"):
    f = l.split("#")[0].split()
    if not f: continue
    log.clear(); up = M.WALLS[f[1].split("/")[-1]][2]
    M.run(f[1], [int(v) for v in f[7].split(",")], *map(int, f[2:5]), 14, length=400, show=False)
    print(f[0], "dy", f[4], [(b, lo - up * (k + 12), hi - up * (k + 12)) for k, (b, lo, hi) in enumerate(log[-2:])], "(backtrack, lowest row, highest row)")
