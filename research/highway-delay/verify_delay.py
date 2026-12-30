import sys

path = sys.argv[1]
pts = []
for line in open(path):
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    x, y = map(int, line.split())
    pts.append((x, y))

S = set(pts)
assert len(S) == len(pts), "duplicate points!"
xs = [p[0] for p in S] + [0]
ys = [p[1] for p in S] + [0]
w = max(xs) - min(xs) + 1
h = max(ys) - min(ys) + 1
print(f"n={len(S)} box={w}x{h} x=[{min(xs)},{max(xs)}] y=[{min(ys)},{max(ys)}]")
assert w <= 200 and h <= 200, f"box {w}x{h} exceeds 200x200!"

# Independent plain simulation from t=0 at (0,0) facing N (0)
DX = (0, 1, 0, -1)
DY = (1, 0, -1, 0)
g = set(S)
x = y = d = 0

# Track exact highway onset:
# Record (x, y, d) every step in a ring or track 104-step shift until we are strictly outside
# the bounding box of ALL black cells on the board for 30 consecutive periods (104*30 = 3120 steps)
# AND record the exact first step t_exact from which (x(t+104)-x(t), y(t+104)-y(t), d(t+104)-d(t)) == (dx, dy, 0) forever!
hist_x = []
hist_y = []
hist_d = []
same = 0
last_pos = None
last_d = 0
hw_dx = hw_dy = 0
max_steps = 8_000_000
confirm_t = None

for t in range(1, max_steps + 1):
    p = (x, y)
    if p in g:
        g.remove(p)
        d = (d - 1) & 3
    else:
        g.add(p)
        d = (d + 1) & 3
    x += DX[d]
    y += DY[d]
    if t % 104 == 0:
        if last_pos is not None:
            dx = x - last_pos[0]
            dy = y - last_pos[1]
            if abs(dx) == 2 and abs(dy) == 2 and d == last_d:
                if (dx, dy) == (hw_dx, hw_dy):
                    same += 1
                else:
                    same = 1
                    hw_dx, hw_dy = dx, dy
                if same >= 60:
                    # Check that ant is strictly outside bounding box of all black squares in the direction of (hw_dx, hw_dy)
                    # Actually check that the next 104 steps never touch any pre-existing black square outside the highway strip:
                    # Simplest rigorous check: projection along (hw_dx, hw_dy) exceeds max projection of all black squares at t-104*20
                    bx_min = min(p[0] for p in g); bx_max = max(p[0] for p in g)
                    by_min = min(p[1] for p in g); by_max = max(p[1] for p in g)
                    # Since ant is building the highway at the frontier, verify it's at the extreme in both x and y
                    ok_x = (hw_dx > 0 and x >= bx_max - 4) or (hw_dx < 0 and x <= bx_min + 4)
                    ok_y = (hw_dy > 0 and y >= by_max - 4) or (hw_dy < 0 and y <= by_min + 4)
                    if ok_x and ok_y:
                        confirm_t = t
                        break
            else:
                same = 0
        last_pos = (x, y)
        last_d = d

assert confirm_t is not None, "Did not confirm highway!"
approx_onset = confirm_t - same * 104
print(f"Confirmed highway at t={confirm_t} (same={same}, shift=({hw_dx},{hw_dy})), approx_onset~{approx_onset}")

# Exact onset: re-simulate from t=0, record last 50000 steps around approx_onset
g = set(S)
x = y = d = 0
win_start = max(0, approx_onset - 2000)
win_end = confirm_t
buf = []
for t in range(win_end + 1):
    if t >= win_start:
        buf.append((x, y, d))
    p = (x, y)
    if p in g:
        g.remove(p)
        d = (d - 1) & 3
    else:
        g.add(p)
        d = (d + 1) & 3
    x += DX[d]
    y += DY[d]

# Walk backwards from the end of buf to find the exact last step where the 104-step periodicity does NOT hold
i = len(buf) - 105
while i >= 0:
    x0, y0, d0 = buf[i]
    x1, y1, d1 = buf[i + 104]
    if x1 - x0 == hw_dx and y1 - y0 == hw_dy and d1 == d0:
        i -= 1
    else:
        break
exact_onset = win_start + i + 1
print(f"EXACT HIGHWAY ONSET: {exact_onset} (shift=({hw_dx},{hw_dy}), n={len(S)}, box={w}x{h})")
