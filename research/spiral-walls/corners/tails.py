"""An L-shaped spiral whose walls are single black lines. It lives as long as its diagonal tails.

Time reversal turns a concave corner into a convex corner that eats a diagonal tail (one black square per lap here).
The board is an L-shaped outline, one square thick, with a tail at each of its five convex corners. The sixth corner is
concave and needs no tail. The ant starts at (0, 0) facing north.     python3 tails.py
"""
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
def board(tail, l=12, r=26, h1=29, a=7, h2=12):
    b = set()
    def line(x0, y0, x1, y1): b.update((x, y) for x in range(min(x0, x1), max(x0, x1) + 1) for y in range(min(y0, y1), max(y0, y1) + 1))
    for s in [(-l, 0, 0, 0), (0, -1, r, -1), (-l, 0, -l, h1), (-l, h1, a, h1), (a, h1, a, h2), (a, h2, r, h2), (r, h2, r, -1)]: line(*s)
    for cx, cy, sx, sy in [(-l, 0, -1, -1), (r, -1, 1, -1), (-l, h1, -1, 1), (a, h1, 1, 1), (r, h2, 1, 1)]:
        b |= {(cx + sx * k, cy + sy * k) for k in range(1, tail + 1)}
    return b
def corners(b, steps):
    """number of LLRR groups between consecutive corners; stops when the ant turns three times the same way or RLRL"""
    b = set(b); p, h, w = (0, 0), 0, ""
    for _ in range(steps):
        k = p in b; b ^= {p}; w += "L" if k else "R"; h = (h + (3 if k else 1)) % 4; p = (p[0] + STEP[h][0], p[1] + STEP[h][1])
        if w[-3:] in ("LLL", "RRR") or w[-4:] == "RLRL": break
    out, i, c = [], 0, 0
    while i < len(w):
        if w.startswith("LLRR", i): c += 1; i += 4
        else: out.append((c, w[i])); c = 0; i += 1
    return out, len(w)
if __name__ == "__main__":
    for t in (5, 10, 14, 50, 200):
        b = board(t); c, n = corners(b, 4000000)
        print("tail", t, "black squares", len(b), "regular for", n, "steps,", len(c), "corner turns"); 
    c, _ = corners(board(200), 4000000)
    for i in range(0, 42, 7): print(c[i:i + 7])
