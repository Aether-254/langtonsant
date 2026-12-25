"""Test of README statements 1 and 3 on real walls (cases.txt), 40 laps each:
(a) the column charge S_x = sum of (-1)^(x+y) over the black squares of column x changes by 2 mod 4 in every lap;
(b) in every column that the joint has crossed, the charge of what is left behind below the wall is the
    difference of the clean charges of the two sides."""
import verify_mover as M
N = 40
def charge(b, x, hi=10**9): return sum((-1) ** (x + y) for y in range(-70, 400) if y < hi and (x, y) in b) % 4
for l in open("cases.txt"):
    f = l.split("#")[0].split()
    if not f or "/" in f[1]: continue
    name, wall, ph, dx, dy, m, s = f[0], f[1], *map(int, f[2:7]); cols = [int(v) for v in f[7].split(",")]; _, _, up, a = M.WALLS[wall]
    h, e = M.run(wall, cols, ph, dx, dy, N, length=600, show=False); assert e == "ok", (name, e)
    bs = [M.board(wall, cols, ph, dx, dy, 600)] + [x[4] for x in h]
    law = all((charge(bs[i + 1], x) - charge(bs[i], x)) % 4 == 2 for i in range(N) for x in range(-150, 150))
    far = []
    if s < 0: far = range(max(h[-1][0], h[-1][1]) + 30, min(h[12][0], h[12][1]) - 2)
    if s > 0: far = range(max(h[12][0], h[12][1]) + 4, min(h[-1][0], h[-1][1]) - 30)
    side = lambda ox, oy: {(x, y + oy) for x, y in M.board(wall, [], ph + a * N + ox, 0, 0, 200)}
    R, L = side(0, up * N), side(dx, up * N + dy); top = up * N + (0 if s < 0 else dy) - 4
    ok = all((charge(bs[-1], x, top) - (charge(L, x) - charge(R, x))) % 4 == 0 for x in far) if far else "-"
    print(f"{name}: wall {wall}, dx {dx}, dy {dy}, drift {s} per {m} laps | (a) {law} | (b) {ok} in {len(far)} columns, charges {sorted({charge(bs[-1], x, top) for x in far})}, black squares per column {sorted({sum(1 for y in range(-70, top) if (x, y) in bs[-1]) for x in far})}")
