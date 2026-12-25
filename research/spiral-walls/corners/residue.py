"""Which corners between two walls are possible at all? Necessary conditions for a corner that repeats after m laps.

A lap leaves wall X as X(u - s, v - r) (u along the travel, v outwards, pattern period P along u). If the corner repeats
after m laps, it has moved by m*r_A outwards of wall A and m*r_B outwards of wall B. Along the travel this is
  convex : +m*r_B on A, -m*r_A on B          concave: -m*r_B on A, +m*r_A on B.
(1) phase : this shift must be m*s modulo P on each wall.
(2) parity: x + y + heading is an invariant of the ant, so m*(r_A + r_B) is even.
The third number printed is the trail: R - L turns = new black squares, and R - L is -m (left turn) or +m (right turn)
modulo 4. The clean walls fix the rest of the gain, so the number of black squares that the corner leaves behind for good
in m laps is known modulo 4. It is 3 or 1 for m = 1: no corner that repeats every lap is clean.
"""
import rot_data as rd
from wallinfo import STEP
def cells(X, u0, u1):                         # clean wall, u along travel
    return {(u, -j) for j, row in enumerate(X["rows"]) for u in range(u0, u1) if row[(-u if X["west"] else u) % X["P"]] == "X"}
def steady(X, laps_m):
    """black gain left of the middle cut and right of it, over m laps that start and end in the same pose, in wall units"""
    # ant in canonical coordinates, travel = +u; for west walls mirror x -> -u keeps v, so convert headings by hand
    P, s, r = X["P"], X["s"], X["r"]; per = max(P, X["L"]); N = 200; tot_l = tot_r = 0
    for n in range(laps_m):
        x, y, d = X["pose"]; sg = -1 if X["west"] else 1
        u0 = sg * x + s * n; lo = -100 + (u0 + 100) % per
        x = sg * lo; y += r * n
        bl = {(sg * u, v) for u, v in ((a + 0, b) for a, b in cells(X, -N - 40, N + 40))}
        bl = {(xx + sg * s * n, yy + r * n) for xx, yy in bl}
        if X["patch"]: bl ^= {(x + X["patch"][0], y + X["patch"][1])}
        before = set(bl)
        k = (200 // X["L"]) ; k -= k % (per // X["L"])
        for ch in X["word"] * k:
            b = (x, y) in bl; assert b == (ch == "L"); bl ^= {(x, y)}; d = (d + (3 if b else 1)) % 4; x += STEP[d][0]; y += STEP[d][1]
        for (xx, yy) in bl ^ before:
            g = 1 if (xx, yy) in bl else -1
            if sg * xx < 0: tot_l += g
            else: tot_r += g
    return tot_l, tot_r
def count(X, a, b):                            # black squares in the columns a <= u < b, negative if b < a
    return len(cells(X, a, b)) if b >= a else -len(cells(X, b, a))
def possible(A, B, convex, m):
    e = 1 if convex else -1; why = []
    if (m * A["s"] - e * m * B["r"]) % A["P"] or (m * B["s"] + e * m * A["r"]) % B["P"]: why.append("phase")
    if m * (A["r"] + B["r"]) % 2: why.append("parity")
    if not why:
        # cut at u = 0 on both walls; the middle part gains the columns by which the walls grow
        G = steady(A, m)[0] + count(A, -e * m * B["r"], 0) + count(B, 0, e * m * A["r"]) + steady(B, m)[1]
        turn = -1 if (A["west"] == convex) else 1
        why.append(f"trail {(m * turn - G) % 4}")
    return why
if __name__ == "__main__":
    W = rd.W
    for convex in (True, False):
        print("convex" if convex else "concave")
        for a in W:
            for b in W:
                if W[a]["west"] == W[b]["west"]:
                    print(f"  {a:>5} -> {b:<5}", " | ".join(f"m={m}: {','.join(possible(W[a], W[b], convex, m))}" for m in (1, 2, 3, 4)))
