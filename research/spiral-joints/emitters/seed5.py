"""What does the convex corner in ../../spiral-walls/corners/results/convex_V_V_seed5.txt leave on the wall?
Two straight walls of 900 squares, squares flipped once at the corner, no repair of any wall. Every lap starts on wall A by
hand and ends far down wall B. Prints every piece that is not V with the distance from the corner.   python3 seed5.py [laps]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../spiral-walls/corners"))
import check_corners as cc
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; N = 900; LAPS = int(sys.argv[1]) if len(sys.argv) > 1 else 60
JUNK = "2,-6 2,-4 2,-3 3,-10 3,-9 4,-11 4,-3 4,-2 5,-10 5,-6 5,-2"
junk = {tuple(map(int, z.split(","))) for z in JUNK.split()}
ta, na, tb, nb = cc.FR[True, "convex"]; a, b = cc.Side("V", ta, na, 0), cc.Side("V", tb, nb, 1); bl = set()
for x in range(-N, N + 1):
    for y in range(-60, 61):
        for p in ((x, y), (y, x)):
            d1, d2 = -a.v(p), -b.v(p); s = None if min(d1, d2) < 0 else a if d1 <= d2 else b
            if s and s.black(p): bl.add(p)
bl ^= junk
for lap in range(LAPS):
    p, h, _ = a.pose(lap, -N + 40 + 2 * lap); z, d = p, h
    w = cc.walk(bl, p, h, lambda q: b.u(q) >= N - 40 - 8 * lap)
    if w is None: print("lost in lap", lap); break
    pos = []
    for c in w: pos.append(z); d = (d + (3 if c == "L" else 1)) % 4; z = (z[0] + cc.STEP[d][0], z[1] + cc.STEP[d][1])
    i = w.find(V * 2); out = []; i0 = i
    while i >= 0:
        j = i
        while w[j:j + 32] == V: j += 32
        k = w.find(V * 2, j)
        if k < 0: break
        out.append((k - j, (w[j:k].count("R") - w[j:k].count("L")) % 4, pos[j], pos[k])); i = k
    if lap < 8 or lap % 10 < 2: print(lap, [(f"{n} turns", "corner" if t else "joint", f"from {q} to {r}") for n, t, q, r in out])
