"""Numerical test of the column and row laws (README, statement 1) and of the exact two-cell form.
Random boards, random starts, random stretches of 1..400 steps."""
import random
from collections import Counter
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
random.seed(1); seen, bad = Counter(), 0
for trial in range(20000):
    n, p = random.choice([4, 6, 9]), random.random()
    b0 = {(x, y) for x in range(-n, n + 1) for y in range(-n, n + 1) if random.random() < p}
    b, x, y, h = set(b0), random.randint(-n, n), random.randint(-n, n), random.randrange(4); x0, y0 = x, y
    for _ in range(random.randint(1, 400)):
        q = (x, y) in b; b ^= {(x, y)}; h = (h + (3 if q else 1)) % 4; x += STEP[h][0]; y += STEP[h][1]
    d = {c: (c in b) - (c in b0) for c in b ^ b0}
    for axis, s, e in ((0, x0, x), (1, y0, y)):
        t = Counter()
        for c, v in d.items(): t[c[axis]] += v * (-1) ** (c[0] + c[1])
        for k in range(min(s, e, *t, 0) - 2, max(s, e, *t, 0) + 3):
            if k in (s, e): continue
            crossed = (s < k) != (e < k); seen[axis, crossed, t[k]] += 1; bad += t[k] % 4 != 2 * crossed
print("violations", bad); print({k: v for k, v in sorted(seen.items())})
