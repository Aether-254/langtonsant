"""Data of the six walls: every steady lap along a clean, infinite wall.

Travel is along +u, the outside is +v (after rotation). For a start pose the ant runs along the periodic wall; if the
turns become periodic, print the turn word, squares gained per period L, wall period P, and the shift (s mod P, r) with
    wall after(u, v) = wall before(u - s, v - r).
"""
import sys
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
WALLS = {
 "V":     ("west", ["XX..", "XXXX", "XX.."]),
 "24":    ("west", ["XX..", "....", "..XX"]),
 "48":    ("west", "XX.. ..XX X..X XX.. XX.. X..X .XX. ..XX ..XX .XX. X..X XX.. XX.. ...X".split()),
 "line":  ("west", ["X"]),
 "three": ("west", ["X", "X", "X"]),
 "right": ("east", ["X"]),
}
def rows_set(wall, n0, n1):
    P = len(wall[0])
    return {(x, -j) for j, row in enumerate(wall) for x in range(n0, n1) if row[x % P] == "X"}
def small(P, black):                       # smallest period of a set of (x mod P, y)
    for q in range(1, P + 1):
        if P % q == 0 and {((x + q) % P, y) for x, y in black} == black: return q
def laps(name, N=500, down=2, up=2):
    way, wall = WALLS[name]; west = way == "west"; P = len(wall[0]); out = {}
    base = {(x % P, y) for x, y in rows_set(wall, 0, P)}
    for x0 in range(P * (1 if P > 1 else 2)):
        for y0 in range(-down, up + 1):
            for d0 in range(4):
                x, y, d = x0, y0, d0; bl = rows_set(wall, -N, N); w = []; pos = []
                while abs(x) < N - 40 and len(w) < 40000 and abs(y) < 60:
                    b = (x, y) in bl; pos.append((x, y, d)); w.append("L" if b else "R"); bl ^= {(x, y)}
                    d = (d + (3 if b else 1)) % 4; x += STEP[d][0]; y += STEP[d][1]
                if not (x <= -N + 40 if west else x >= N - 40): continue
                w = "".join(w); T = len(w)
                q = next((q for q in range(2, 400, 2) if T > 8 * q and w[-7 * q:] == w[-8 * q:-q]), None)
                if not q: continue
                i = T - 6 * q
                L = pos[i + q][0] - pos[i][0]; assert pos[i + q][1:] == pos[i][1:]
                # trace left behind, away from both ends
                mid = pos[T - 4 * q][0]
                k = abs(L) * P * 4; a = (mid + 40) if west else (mid - 40 - k); a -= a % P
                win = {(xx % (k), yy) for xx, yy in bl if a <= xx < a + k}
                per = None
                for s in range(P):
                    for r in range(-6, 9):
                        if win == {((u + s + P * j) % k, v + r) for u, v in base for j in range(k // P)}: per = (s, r); break
                    if per: break
                word = w[i:i + q]; rot = min(word[j:] + word[:j] for j in range(q))
                j = next(j for j in range(q) if word[j:] + word[:j] == rot); X, Y, D = pos[i + j]
                if per and west: per = (-per[0] % P, per[1])
                key = (q, rot, abs(L), P, per, (X % P, Y, D))
                out[key] = out.get(key, 0) + 1
    return out
if __name__ == "__main__":
    for n in WALLS:
        print("==", n, WALLS[n][0])
        for (q, w, L, P, per, pose), c in sorted(laps(n).items(), key=lambda z: str(z)):
            print(f"  T={q} L={L} P={P} (s,r)={per} pose at word start={pose} starts={c}\n     {w}")
