"""Independent check that a corner word between V-walls repeats every lap, shifted by (2, 2).

A square's colour before a lap is the parity of the visits to its outward images x + k(2, 2), k >= 1.
A lap is consistent when every read agrees with that colour and with the flips made during the lap.
"""
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
Q = "LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"
C = "LLLLRRRRLRLLLLRLRRRRLLLLRLR"
# the 303-step convex corner of the L, T and staircase spirals
K = "RRRLRLLLLRRRRLRRRRLRLLRRRRLLRLRLRLRLRLRRLRRLLLLRRLLLLRRLRRRRLRRRRLLLLRLRRLLRLRRLLLLRRLLLLRRLRRRRLRLRRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"
D = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def errors(core, wall=40):
    word = V * wall + core + V * wall
    x = y = h = 0
    path = []
    for c in word:
        path.append((x, y))
        h = (h + (3 if c == "L" else 1)) % 4
        x += D[h][0]
        y += D[h][1]
    total = {}
    for p in path:
        total[p] = total.get(p, 0) + 1
    lo, hi = 32 * (wall - 12), 32 * (wall + 12) + len(core)  # keep away from the cut ends
    top = max(max(p) for p in path)
    now, bad = {}, 0
    for t, (p, c) in enumerate(zip(path, word)):
        if p not in now:
            n, q = 0, (p[0] + 2, p[1] + 2)
            while q[0] <= top and q[1] <= top:
                n += total.get(q, 0)
                q = (q[0] + 2, q[1] + 2)
            now[p] = n % 2
        if lo <= t < hi and now[p] != (c == "L"):
            bad += 1
        now[p] ^= 1
    return bad


if __name__ == "__main__":
    for name, w in [("V[0:22] C", V[:22] + C), ("C", C), ("Q^5 C", Q * 5 + C)]:
        print(name, len(w), errors(w))
    for k in range(4):
        for m in range(4):
            print("C V^%d K V^%d C" % (k, m), 54 + 303 + 32 * (k + m), errors(C + V * k + K + V * m + C))
    print("control, one letter changed:", errors(C[:5] + "L" + C[6:]), errors(C + K[:100] + "RL"[K[100] == "R"] + K[101:] + C))
