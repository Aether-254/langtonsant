"""Are there more corners in the family 383/311 + 30j ?   python3 family.py
Takes the two words apart as head Q^k tail (Q = the 30-turn piece of ../corners/README.md) and tests every k. Test: draw the path of 24 laps along two long walls with the
corner words in turn, and demand that the colours fit: a square visited before has the colour that visit left, and in the last 12
laps a square never visited before is white (except in the first two V of a lap, where the path starts by hand). 24 laps in a local model, not a proof for all laps."""
from check import V, STEP, disp, along, REF
Q = "LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"; t = open("results/corners.txt").read().split("\n")
H0 = next(h for h in range(4) if (lambda x, y, n: [(x, y), (y, -x), (-x, -y), (-y, x)][h])(*REF) == (-4, 0))
def fits(words, laps=24, side=100):
    m = len(words); d = [along(w) for w in words]; c = (0, 0); col = {}
    for n in range(laps):
        w = words[n % m]; a = (4 * side - c[0]) // 4 - 2 * n; b = side + (c[1] + d[n % m][1]) // 4 - 2 * n
        x, y, h = c[0] + 4 * a, c[1], H0; full = V * a + w + V * b
        for k, ch in enumerate(full):
            old = col.get((x, y))
            if (old is None and ch == "L" and n >= laps // 2 and k >= 64) or (old is not None and old != ch): return f"no: lap {n}, turn {k - 32 * a} of the corner"
            col[x, y] = "R" if ch == "L" else "L"          # colour left behind: black (L) after a right turn
            h = (h + (1 if ch == "R" else 3)) % 4; x += STEP[h][0]; y += STEP[h][1]
        e = d[(n + 1) % m]; c = (c[0] - 2 - (e[0] - d[n % m][0]), c[1] + 2)
    return "fits"
def main():
    i = next(i for i, l in enumerate(t) if l.startswith("convex 383/311")); A, B = t[i + 1].strip(), t[i + 2].strip()
    K = "RRRLRLLLLRRRRLRRRRLRLLRRRRLLRLRLRLRLRLRRLRRLLLLRRLLLLRRLRRRRLRRRRLLLLRLRRLLRLRRLLLLRRLLLLRRLRRRRLRLRRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"
    print("control 303:", fits([K]), "| 303 with one turn changed:", fits([K[:150] + ("L" if K[150] == "R" else "R") + K[151:]]), "| 383/311:", fits([A, B]))
    def split(w):
        best = max(((k, i) for i in range(len(w)) for k in range(1, 6) if w[i:i + 30 * k] == Q * k), default=None); k, i = best; return w[:i], k, w[i + 30 * k:]
    (h0, k0, e0), (h1, k1, e1) = split(A), split(B); print("Q in 383:", k0, " Q in 311:", k1)
    for j in range(-min(k0, k1), 8):
        ws = [h0 + Q * (k0 + j) + e0, h1 + Q * (k1 + j) + e1]; print(f"{len(ws[0])}/{len(ws[1])}", [along(w) for w in ws], fits(ws))
if __name__ == "__main__": main()
