#!/usr/bin/env python3
"""
Independent 60-lap plain-ant verification (forward AND time-reversed via J) and exact trail
measurement for ALL newly discovered white-wake concave corners:
  - E48 -> E4  (m=1, T_1 = 4, 0 mod 4)
  - L20b -> W16 (m=2, T_2 = 8, 0 mod 4)
  - W24 -> W16  (m=2, T_2 = 4, 0 mod 4)
  - V -> V      (m=1 T_1=5, m=2 T_2=34 control!)
Uses ONLY standard Langton's ant (R on white, L on black) on a Python set, zero repairs.
"""

from collections import Counter

DX = [0, 1, 0, -1]  # 0=N, 1=E, 2=S, 3=W
DY = [1, 0, -1, 0]


def swap_rev(w: str) -> str:
    return "".join("L" if c == "R" else "R" for c in reversed(w))


def walk(word: str, d0: int):
    x = y = 0
    d = d0
    pts = []
    for ch in word:
        pts.append((x, y, d))
        d = (d + (1 if ch == "R" else 3)) % 4
        x += DX[d]
        y += DY[d]
    return pts, (x, y, d)


def orient_1lap(raw_word: str, west: bool):
    for d0 in range(4):
        pts, (dx, dy, fd) = walk(raw_word, d0)
        if fd == d0 and dy == 0 and dx != 0 and ((dx < 0) == west):
            i = max(range(len(pts)), key=lambda idx: (pts[idx][1], -idx))
            rot = raw_word[i:] + raw_word[:i]
            d_rot = pts[i][2]
            pts2, (dx2, dy2, fd2) = walk(rot, d_rot)
            assert fd2 == d_rot and dy2 == 0 and dx2 == dx
            return rot, d_rot, abs(dx), pts2
    raise ValueError(raw_word)


class Simple1LapWall:
    def __init__(self, name: str, raw_word: str, t_east: int, h: int, west: bool):
        self.name = name
        self.west = west
        self.h = h
        self.word, self.d0, self.s, pts = orient_1lap(raw_word, west)
        self.t_east = t_east % self.s
        self.visits = Counter((px % self.s, py) for px, py, _ in pts)
        self.min_y = min(py for _, py, _ in pts)

        bd = {}
        self.patch = []
        cx, cy, cd = 0, 0, self.d0
        for step in range(len(self.word) * 20):
            ch = self.word[step % len(self.word)]
            want = 1 if ch == "L" else 0
            if (cx, cy) not in bd:
                bd[(cx, cy)] = self.pre0(cx, cy)
            if bd[(cx, cy)] != want:
                assert step < len(self.word) * 8
                self.patch.append((cx, cy))
                bd[(cx, cy)] = want
            bd[(cx, cy)] ^= 1
            cd = (cd + (1 if ch == "R" else 3)) % 4
            cx += DX[cd]
            cy += DY[cd]

    def pre0(self, xx: int, yy: int) -> int:
        if yy > 0:
            return 0
        tot = 0
        cx, cy = xx + self.t_east, yy + self.h
        while cy <= 0:
            tot += self.visits[(cx % self.s, cy)]
            cx += self.t_east
            cy += self.h
        return tot % 2

    def ideal(self, lap: int, p_off: int, x: int, y: int) -> int:
        return self.pre0(x - p_off - lap * self.t_east, y - lap * self.h)


def verify_1lap_concave_and_rev(label: str, wa: Simple1LapWall, wb: Simple1LapWall, p1_sim: int, p2_sim: int,
                                flips_sim: list[tuple[int, int]], laps: int = 60):
    assert wa.west == wb.west
    flip_e = not wa.west
    p1 = (-p1_sim) % wa.s if flip_e else p1_sim % wa.s
    p2 = (-p2_sim) % wb.s if flip_e else p2_sim % wb.s
    flips = {((-x if flip_e else x), y) for (x, y) in flips_sim}

    def clean(x: int, y: int) -> int:
        if flip_e:
            o1, o2 = y, -x
            xb, yb = y, -x
        else:
            o1, o2 = y, x
            xb, yb = -y, x
        if o1 > 0 and o2 > 0:
            return 0
        if o2 > 0:
            return wa.ideal(0, p1, x, y)
        if o1 > 0:
            return wb.ideal(0, p2, xb, yb)
        if o1 >= o2:
            return wa.ideal(0, p1, x, y)
        return wb.ideal(0, p2, xb, yb)

    board = {}
    def read(p):
        if p not in board:
            board[p] = clean(p[0], p[1]) ^ (1 if p in flips else 0)
        return board[p]

    mids = []
    recs = []
    for n in range(laps):
        h1 = n * wa.h
        h2 = n * wb.h
        cx = (-h2 if flip_e else h2)
        cy = h1
        dist = 130 + (laps - n) * (max(wa.s, wb.s) + 4)
        target = (p1 + n * wa.t_east) % wa.s
        if flip_e:
            x_approx = cx - dist
            sx = x_approx - (x_approx - target) % wa.s
        else:
            x_approx = cx + dist
            sx = x_approx + (target - x_approx) % wa.s
        sy = h1
        sd = wa.d0
        pcells = []
        for dxp, dyp in wa.patch:
            pc = (sx + dxp, sy + dyp)
            board[pc] = 1 - read(pc)
            pcells.append(pc)
        ax, ay, ad = sx, sy, sd
        turns = []
        stop_y = cy + dist
        while ay < stop_y:
            c = read((ax, ay))
            board[(ax, ay)] = 1 - c
            if c:
                turns.append("L"); ad = (ad + 3) % 4
            else:
                turns.append("R"); ad = (ad + 1) % 4
            ax += DX[ad]; ay += DY[ad]
            assert len(turns) < 500000
        w = "".join(turns)
        ia = 0
        while ia < len(w) and w[ia] == wa.word[ia % len(wa.word)]:
            ia += 1
        nb = len(wb.word)
        best_b = 0
        for k in range(nb):
            cnt = 0
            while cnt < len(w) - ia and w[-1 - cnt] == wb.word[(k - cnt) % nb]:
                cnt += 1
            best_b = max(best_b, cnt)
        assert best_b >= 4 * nb, f"{label}: Lap {n} failed to settle on B"
        mids.append(w[ia : len(w) - best_b])
        recs.append((sx, sy, sd, ax, ay, ad, w, pcells))

    found_m = None
    for m in range(1, 13):
        if all(mids[i] == mids[i - m] for i in range(laps - 2 * m - 6, laps)):
            found_m = m
            break
    assert found_m is not None, f"{label}: No period detected!"

    # Measure EXACT settled trail over TWO consecutive sigma-bands deep behind BOTH walls!
    sy_m = found_m * wa.h
    sx_m = found_m * (-wb.h if flip_e else wb.h)
    mid_lap = laps // 2
    y_band = mid_lap * wa.h
    x_center = mid_lap * (-wb.h if flip_e else wb.h)
    bands = []
    for sh in (0, 1):
        yb0 = y_band + sh * sy_m
        xb0 = x_center + sh * sx_m
        cells = []
        for yy in range(yb0, yb0 + sy_m):
            for xx in range(xb0 - 60, xb0 + 61):
                if yy < laps * wa.h + wa.min_y - 4:
                    o2_end = (-xx if flip_e else xx) - laps * wb.h
                    if o2_end < wb.min_y - 4:
                        if read((xx, yy)) == 1:
                            cells.append((xx - xb0, yy - yb0))
        bands.append(sorted(cells))
    assert bands[0] == bands[1], f"{label}: Trail not periodic: {len(bands[0])} vs {len(bands[1])}"

    # Verify EXACT 60-lap time reversal via J!
    rev_b = dict(board)
    for n in range(laps - 1, -1, -1):
        sx, sy, sd, ex, ey, ed, w, pcells = recs[n]
        rx, ry, rd = ex - DX[ed], ey - DY[ed], (ed + 2) % 4
        rturns = []
        for _ in range(len(w)):
            c = rev_b.get((rx, ry), 0)
            rev_b[(rx, ry)] = 1 - c
            if c:
                rturns.append("L"); rd = (rd + 3) % 4
            else:
                rturns.append("R"); rd = (rd + 1) % 4
            rx += DX[rd]; ry += DY[rd]
        assert (rx, ry, rd) == (sx - DX[sd], sy - DY[sd], (sd + 2) % 4)
        assert "".join(rturns) == swap_rev(w)
        for pc in pcells:
            rev_b[pc] = 1 - rev_b[pc]
    for p, val in rev_b.items():
        assert val == (clean(p[0], p[1]) ^ (1 if p in flips else 0))

    print(
        f"[{label}] VERIFIED {laps} laps fwd + {laps} laps TIME-REVERSED (exact!) | "
        f"m={found_m} | EXACT T_m={len(bands[0])} (mod4={len(bands[0])%4}) | mid_lens={[len(z) for z in mids[-found_m:]]}"
    )
    print(f"    trail cells (rel to band): {bands[0]}")


if __name__ == "__main__":
    E4 = Simple1LapWall("E4", "LRRL", 1, 1, west=False)
    E48 = Simple1LapWall("E48", "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 3, 1, west=False)
    W16 = Simple1LapWall("W16", "RRRRLRLRLLLLRLRL", 3, 1, west=True)
    W24 = Simple1LapWall("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, west=True)
    L20a = Simple1LapWall("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3, west=True)
    L20b = Simple1LapWall("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1, west=True)
    W48b = Simple1LapWall("W48b", "RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL", 5, 1, west=True)
    V = Simple1LapWall("V", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, west=True)

    # 1. E48 -> E4 (m=1, T_1=4)
    verify_1lap_concave_and_rev("E48->E4 #1", E48, E4, 0, 1, [(-1, 0), (6, -5)], laps=60)
    verify_1lap_concave_and_rev("E48->E4 #2", E48, E4, 2, 1, [(1,-9),(-1,5),(-1,-13),(-1,-9),(3,0)], laps=60)
    # 2. L20b -> W16 (m=2, T_2=8)
    verify_1lap_concave_and_rev("L20b->W16 #1", L20b, W16, 0, 1, [(-15,-3),(-8,-5),(-10,-7),(-15,2),(-14,0),(-2,0),(0,1)], laps=60)
    # 3. W24 -> W16 (m=2, T_2=4; mid_lens repeats every 1 lap with phase shift +2 mod 4)
    verify_1lap_concave_and_rev("W24->W16 #1", W24, W16, 2, 1, [(0,-1),(0,-11),(0,-5),(-9,5),(-11,-2),(-10,-3),(-3,9)], laps=60)
    # 4. W48b -> W16 (m=2, T_2=4)
    verify_1lap_concave_and_rev("W48b->W16 #1", W48b, W16, 4, 1, [(-13,0),(-11,-2),(-11,-1),(-7,-1),(-12,-2),(4,-5),(-15,-1),(-7,-5),(-1,-2)], laps=60)
    # 5. W16 -> L20a (m=1, T_1=2)
    verify_1lap_concave_and_rev("W16->L20a #1", W16, L20a, 1, 0, [(-1,-3),(-1,-2),(-1,-1),(0,-1),(-14,0),(-7,-2),(-3,14),(-1,15),(7,-3)], laps=60)
    # 6. V -> V (m=1 T_1=5, control!)
    verify_1lap_concave_and_rev("V->V ctrl", V, V, 2, 1, [(0, -2)], laps=60)
